import Mathlib
import SPLP.AvgTiesCount

/-!
# Rules that depend on the query point alone: tables of coins indexed by points

In `SPLP/AvgCount.lean` the coin of a query is indexed by the *number* of the query
(`Strat.coinsRule`), so a point asked twice gets two coins. Here the coins are attached to the
points: a table `τ : Q → C` on a finite set `Q` of points, and the rule
`Strat.tableRule ans d Q τ`, which answers a query at `x ∈ Q` by `ans x (τ x)` whatever the
number of the query is (outside `Q` it uses the fixed coin `d`). Such a rule is a function of
the point alone, so a repeated query gets the same answer.

* `Strat.PHits ρ m S`: the run of `S` under the point rule `ρ` contains a query at `m`
  (`Strat.phits_iff_run` relates it to `Strat.run` with the rule `fun _ => ρ`).
* `Strat.NoRepeat S`: no point is queried twice on a branch of `S`.
  `Strat.queries_finite`, `Strat.exists_queries_subset`: a tree has finitely many query
  points, so a finite set `Q` containing them exists.
* `Strat.dedup S g`: the tree `S` with every repeated query removed: a query at a point `x`
  that was already answered `z` on the branch (recorded in `g`) is replaced by its child `z`.
  `Strat.dedup_noRepeat`, `Strat.dedup_queries`, `Strat.dedup_height_le`: the result has no
  repeated query, no new query point and no larger height. `Strat.phits_dedup`: under every
  point rule it queries every point that `S` queries.
* `Strat.card_filter_coord`: one entry of a table is independent of everything that does not
  read it.
* `Strat.tableCount_mul`: **tables indexed by points count like coins indexed by query
  numbers.** For a tree `S` without repeated queries, of height at most `h`, whose queries
  lie in `Q`:
  `tableCount ans d Q m S · |C| ^ h = hitCount ans m S h · |C| ^ |Q|`,
  where `tableCount` is the number of tables `τ : Q → C` with which the run queries `m` and
  `hitCount` the number of sequences of `h` coins with which it does.
* `Strat.tableCount_le_of_queries`: so for **every** tree `S` of height at most `h` with
  queries in `Q`, `tableCount ans d Q m S · |C| ^ h ≤ hitCount ans m (S.dedup _) h · |C| ^ |Q|`.

Nothing here mentions hypotheses; `SPLP/PointRule.lean` applies it to the pinned hypotheses.
-/

namespace SPLP

open Finset

variable {ι α C : Type*}

namespace Strat

/-- The run of `S` under the rule `ρ`, a function of the query point alone, contains a query
at the point `m`. -/
def PHits (ρ : (ι → ℝ) → (ι → Bool)) (m : ι → ℝ) : Strat ι α → Prop
  | .done _ => False
  | .ask x next => x = m ∨ PHits ρ m (next (ρ x))

/-- Under a rule that ignores the number of the query, the numbering does not matter. -/
theorem run_const (ρ : (ι → ℝ) → (ι → Bool)) (t : ℕ) (S : Strat ι α) :
    S.run (fun _ => ρ) t = S.run (fun _ => ρ) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_shift]
    exact ih

/-- `PHits` in terms of `Strat.run`. -/
theorem phits_iff_run (ρ : (ι → ℝ) → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α) (t : ℕ) :
    PHits ρ m S ↔ ∃ e ∈ (S.run (fun _ => ρ) t).1, e.1 = m := by
  induction S generalizing t with
  | done a => simp [PHits]
  | ask x next ih =>
    rw [run_ask]
    simp only [PHits, List.mem_cons, exists_eq_or_imp]
    rw [ih (ρ x) (t + 1)]

/-- `PHits` reads the rule only at the queries of the tree. -/
theorem phits_congr {ρ ρ' : (ι → ℝ) → (ι → Bool)} (m : ι → ℝ) (S : Strat ι α)
    (h : ∀ x ∈ S.Queries, ρ x = ρ' x) : PHits ρ m S ↔ PHits ρ' m S := by
  induction S with
  | done a => exact Iff.rfl
  | ask x next ih =>
    have hx : ρ x = ρ' x := h x (Or.inl rfl)
    simp only [PHits]
    rw [hx, ih (ρ' x) fun y hy => h y (Or.inr (Set.mem_iUnion.2 ⟨_, hy⟩))]

/-- A point that is hit is a query of the tree. -/
theorem PHits.mem_queries {ρ : (ι → ℝ) → (ι → Bool)} {m : ι → ℝ} {S : Strat ι α}
    (h : PHits ρ m S) : m ∈ S.Queries := by
  induction S with
  | done a => exact absurd h id
  | ask x next ih =>
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, ih _ h⟩)

/-- A tree on finitely many coordinates has finitely many query points. -/
theorem queries_finite [Finite ι] (S : Strat ι α) : S.Queries.Finite := by
  induction S with
  | done a => exact Set.finite_empty
  | ask x next ih => exact (Set.finite_singleton x).union (Set.finite_iUnion ih)

/-- Every tree has a finite set of points containing its queries. -/
theorem exists_queries_subset [Finite ι] (S : Strat ι α) :
    ∃ Q : Finset (ι → ℝ), S.Queries ⊆ (Q : Set (ι → ℝ)) :=
  ⟨S.queries_finite.toFinset, by simp⟩

/-- No point is queried twice on a branch. -/
def NoRepeat : Strat ι α → Prop
  | .done _ => True
  | .ask x next => ∀ z, x ∉ (next z).Queries ∧ NoRepeat (next z)

section Dedup

variable [DecidableEq (ι → ℝ)]

/-- Remove the repeated queries: `g` records the answers already received on the branch; a
query at a point with a recorded answer `z` is replaced by its child `z`. -/
def dedup : Strat ι α → ((ι → ℝ) → Option (ι → Bool)) → Strat ι α
  | .done a, _ => .done a
  | .ask x next, g =>
    match g x with
    | some z => dedup (next z) g
    | none => .ask x fun z => dedup (next z) (Function.update g x (some z))

theorem dedup_ask_some (x : ι → ℝ) (next : (ι → Bool) → Strat ι α)
    (g : (ι → ℝ) → Option (ι → Bool)) (z : ι → Bool) (hg : g x = some z) :
    dedup (.ask x next) g = dedup (next z) g := by
  simp only [dedup, hg]

theorem dedup_ask_none (x : ι → ℝ) (next : (ι → Bool) → Strat ι α)
    (g : (ι → ℝ) → Option (ι → Bool)) (hg : g x = none) :
    dedup (.ask x next) g =
      .ask x fun z => dedup (next z) (Function.update g x (some z)) := by
  simp only [dedup, hg]

/-- The queries of `S.dedup g` are queries of `S` without a recorded answer. -/
theorem dedup_queries (S : Strat ι α) (g : (ι → ℝ) → Option (ι → Bool)) :
    ∀ y ∈ (S.dedup g).Queries, y ∈ S.Queries ∧ g y = none := by
  induction S generalizing g with
  | done a =>
    intro y hy
    exact absurd hy (by simp [dedup, Queries])
  | ask x next ih =>
    intro y hy
    cases hg : g x with
    | some z =>
      rw [dedup_ask_some x next g z hg] at hy
      exact ⟨Or.inr (Set.mem_iUnion.2 ⟨z, (ih z g y hy).1⟩), (ih z g y hy).2⟩
    | none =>
      rw [dedup_ask_none x next g hg] at hy
      rcases hy with hy | hy
      · have hyx : y = x := hy
        exact ⟨Or.inl hyx, hyx ▸ hg⟩
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hy
        have h1 := ih z _ y hz
        have hne : y ≠ x := by
          rintro rfl
          rw [Function.update_self] at h1
          exact Option.some_ne_none _ h1.2
        rw [Function.update_of_ne hne] at h1
        exact ⟨Or.inr (Set.mem_iUnion.2 ⟨z, h1.1⟩), h1.2⟩

/-- `S.dedup g` has no repeated query. -/
theorem dedup_noRepeat (S : Strat ι α) (g : (ι → ℝ) → Option (ι → Bool)) :
    (S.dedup g).NoRepeat := by
  induction S generalizing g with
  | done a => exact trivial
  | ask x next ih =>
    cases hg : g x with
    | some z =>
      rw [dedup_ask_some x next g z hg]
      exact ih z g
    | none =>
      rw [dedup_ask_none x next g hg]
      intro z
      refine ⟨fun hx => ?_, ih z _⟩
      have h1 := (dedup_queries (next z) _ x hx).2
      rw [Function.update_self] at h1
      exact Option.some_ne_none _ h1

/-- Removing repeated queries does not increase the height. -/
theorem dedup_height_le [Fintype ι] [DecidableEq ι] (S : Strat ι α)
    (g : (ι → ℝ) → Option (ι → Bool)) : (S.dedup g).height ≤ S.height := by
  induction S generalizing g with
  | done a => exact le_rfl
  | ask x next ih =>
    cases hg : g x with
    | some z =>
      rw [dedup_ask_some x next g z hg]
      have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
        Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _)
      have := ih z g
      simp only [height]
      omega
    | none =>
      rw [dedup_ask_none x next g hg]
      simp only [height]
      exact Nat.succ_le_succ (Finset.sup_mono_fun fun z _ => ih z _)

/-- **Removing repeated queries loses nothing under a point rule.** If the recorded answers
are the answers of `ρ` and `m` has no recorded answer, then `S.dedup g` queries `m` under `ρ`
whenever `S` does. -/
theorem phits_dedup (ρ : (ι → ℝ) → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α)
    (g : (ι → ℝ) → Option (ι → Bool)) (hg : ∀ x z, g x = some z → ρ x = z) (hm : g m = none)
    (h : PHits ρ m S) : PHits ρ m (S.dedup g) := by
  induction S generalizing g with
  | done a => exact absurd h id
  | ask x next ih =>
    cases hgx : g x with
    | some z =>
      rw [dedup_ask_some x next g z hgx]
      rcases h with rfl | h
      · rw [hm] at hgx
        exact absurd hgx (Option.some_ne_none _).symm
      · rw [hg x z hgx] at h
        exact ih z g hg hm h
    | none =>
      rw [dedup_ask_none x next g hgx]
      rcases h with rfl | h
      · exact Or.inl rfl
      · by_cases hxm : x = m
        · exact Or.inl hxm
        · refine Or.inr (ih (ρ x) _ (fun y z hy => ?_) ?_ h)
          · by_cases hyx : y = x
            · subst hyx
              rw [Function.update_self] at hy
              exact Option.some.inj hy
            · rw [Function.update_of_ne hyx] at hy
              exact hg y z hy
          · rw [Function.update_of_ne (Ne.symm hxm)]
            exact hm

end Dedup

/-! ### Tables -/

/-- One entry of a table is independent of everything that does not read it: if `P` does not
depend on the entry `j`, the tables with `τ j = w` and `P τ` are one in `|C|` of the tables
with `P τ`. -/
theorem card_filter_coord {J : Type*} [Fintype J] [DecidableEq J] [Fintype C] (j : J) (w : C)
    (P : (J → C) → Prop) (hP : ∀ τ c, P (Function.update τ j c) ↔ P τ) :
    open Classical in
    (univ.filter fun τ : J → C => τ j = w ∧ P τ).card * Fintype.card C =
      (univ.filter fun τ : J → C => P τ).card := by
  classical
  have hfib : ∀ c : C, (univ.filter fun τ : J → C => τ j = c ∧ P τ).card =
      (univ.filter fun τ : J → C => τ j = w ∧ P τ).card := by
    intro c
    refine Finset.card_nbij' (fun τ => Function.update τ j w) (fun τ => Function.update τ j c)
      ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_coe, Finset.mem_filter] at hτ ⊢
      exact ⟨Finset.mem_univ _, Function.update_self _ _ _, (hP τ w).2 hτ.2.2⟩
    · intro τ hτ
      rw [Finset.mem_coe, Finset.mem_filter] at hτ ⊢
      exact ⟨Finset.mem_univ _, Function.update_self _ _ _, (hP τ c).2 hτ.2.2⟩
    · intro τ hτ
      rw [Finset.mem_coe, Finset.mem_filter] at hτ
      beta_reduce
      rw [Function.update_idem, ← hτ.2.1, Function.update_eq_self]
    · intro τ hτ
      rw [Finset.mem_coe, Finset.mem_filter] at hτ
      beta_reduce
      rw [Function.update_idem, ← hτ.2.1, Function.update_eq_self]
  have hsum : (univ.filter fun τ : J → C => P τ).card =
      ∑ c : C, (univ.filter fun τ : J → C => τ j = c ∧ P τ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun τ : J → C => τ j) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext τ
    simp [and_comm]
  rw [hsum, Finset.sum_congr rfl (fun c _ => hfib c), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

section Table

variable [DecidableEq (ι → ℝ)]

/-- The rule of a table of coins indexed by points: a query at `x ∈ Q` is answered
`ans x (τ x)`, whatever its number is; outside `Q` the coin is `d`. -/
def tableRule (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ)) (τ : Q → C) :
    (ι → ℝ) → (ι → Bool) :=
  fun x => ans x (if hx : x ∈ Q then τ ⟨x, hx⟩ else d)

theorem tableRule_mem (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (τ : Q → C) {x : ι → ℝ} (hx : x ∈ Q) : tableRule ans d Q τ x = ans x (τ ⟨x, hx⟩) := by
  simp [tableRule, hx]

/-- Changing the entry of `y` does not change the answer at another point. -/
theorem tableRule_update_ne (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (τ : Q → C) (y : Q) (c : C) {x : ι → ℝ} (hx : x ≠ y.1) :
    tableRule ans d Q (Function.update τ y c) x = tableRule ans d Q τ x := by
  unfold tableRule
  by_cases hxQ : x ∈ Q
  · have hne : (⟨x, hxQ⟩ : Q) ≠ y := fun h => hx (congrArg Subtype.val h)
    simp only [hxQ, ↓reduceDIte, Function.update_of_ne hne]
  · simp only [hxQ, ↓reduceDIte]

variable [Fintype C]

open Classical in
/-- The number of tables `τ : Q → C` with which the run of `S` under the point rule of `τ`
queries `m`. -/
noncomputable def tableCount (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (m : ι → ℝ) (S : Strat ι α) : ℕ :=
  (univ.filter fun τ : Q → C => PHits (tableRule ans d Q τ) m S).card

theorem tableCount_done (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (m : ι → ℝ) (a : α) : tableCount ans d Q m (.done a : Strat ι α) = 0 := by
  classical
  unfold tableCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun τ _ => id

/-- The root is the hidden point: every table counts. -/
theorem tableCount_ask_self (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (m : ι → ℝ) (next : (ι → Bool) → Strat ι α) :
    tableCount ans d Q m (.ask m next) = Fintype.card C ^ Q.card := by
  classical
  have hall : (univ.filter fun τ : Q → C => PHits (tableRule ans d Q τ) m (.ask m next)) =
      univ := Finset.filter_true_of_mem fun τ _ => Or.inl rfl
  unfold tableCount
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

omit [DecidableEq (ι → ℝ)] in
/-- The root is the hidden point: every coin sequence counts. -/
theorem hitCount_ask_self (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (h : ℕ) :
    hitCount ans m (.ask m next) (h + 1) = Fintype.card C ^ (h + 1) := by
  classical
  have hall : (univ.filter fun ω : Fin (h + 1) → C => Hits ans m (.ask m next) (h + 1) ω) =
      univ :=
    Finset.filter_true_of_mem fun ω _ => (hits_ask_succ ans m m next h ω).2 (Or.inl rfl)
  unfold hitCount
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- The root `x ∈ Q` is not the hidden point and is not queried again: the entry of `x` is
used once, at the root. -/
theorem tableCount_ask_ne (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (Q : Finset (ι → ℝ))
    (m x : ι → ℝ) (next : (ι → Bool) → Strat ι α) (hx : x ∈ Q) (hne : x ≠ m)
    (hrep : ∀ z, x ∉ (next z).Queries) :
    tableCount ans d Q m (.ask x next) * Fintype.card C =
      ∑ w : C, tableCount ans d Q m (next (ans x w)) := by
  classical
  have h1 : tableCount ans d Q m (.ask x next) =
      ∑ w : C, (univ.filter fun τ : Q → C =>
        τ ⟨x, hx⟩ = w ∧ PHits (tableRule ans d Q τ) m (next (ans x w))).card := by
    unfold tableCount
    rw [Finset.card_eq_sum_card_fiberwise (f := fun τ : Q → C => τ ⟨x, hx⟩) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun τ _ => ?_)
    simp only [PHits, tableRule_mem ans d Q τ hx]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h.resolve_left hne⟩
    · rintro ⟨rfl, h⟩
      exact ⟨Or.inr h, rfl⟩
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact card_filter_coord (⟨x, hx⟩ : Q) w
    (fun τ => PHits (tableRule ans d Q τ) m (next (ans x w)))
    (fun τ c => phits_congr m _ fun y hy =>
      tableRule_update_ne ans d Q τ ⟨x, hx⟩ c (fun hyx => hrep _ (hyx ▸ hy)))

/-- **Tables indexed by points count like coins indexed by query numbers.** For a tree `S`
without repeated queries, of height at most `h`, with all queries in `Q`: the number of
tables `τ : Q → C` with which `S` queries `m`, times `|C| ^ h`, is the number of sequences of
`h` coins with which `S` queries `m`, times `|C| ^ |Q|`. -/
theorem tableCount_mul [Fintype ι] [DecidableEq ι] (ans : (ι → ℝ) → C → (ι → Bool)) (d : C)
    (Q : Finset (ι → ℝ)) (m : ι → ℝ) (S : Strat ι α) (hrep : S.NoRepeat)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) (h : ℕ) (hS : S.height ≤ h) :
    tableCount ans d Q m S * Fintype.card C ^ h =
      hitCount ans m S h * Fintype.card C ^ Q.card := by
  induction S generalizing h with
  | done a => rw [tableCount_done, hitCount_done, zero_mul, zero_mul]
  | ask x next ih =>
    cases h with
    | zero => simp [height] at hS
    | succ h =>
      by_cases hxm : x = m
      · subst hxm
        rw [tableCount_ask_self, hitCount_ask_self, mul_comm]
      · have hx : x ∈ Q := hQ (Or.inl rfl)
        have hheight : ∀ z, (next z).height ≤ h := by
          intro z
          have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
            Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _)
          simp only [height] at hS
          omega
        have hih : ∀ z, tableCount ans d Q m (next z) * Fintype.card C ^ h =
            hitCount ans m (next z) h * Fintype.card C ^ Q.card := fun z =>
          ih z (hrep z).2 (fun y hy => hQ (Or.inr (Set.mem_iUnion.2 ⟨z, hy⟩))) h (hheight z)
        calc tableCount ans d Q m (.ask x next) * Fintype.card C ^ (h + 1)
            = tableCount ans d Q m (.ask x next) * Fintype.card C * Fintype.card C ^ h := by
              ring
          _ = ∑ w : C, tableCount ans d Q m (next (ans x w)) * Fintype.card C ^ h := by
              rw [tableCount_ask_ne ans d Q m x next hx hxm fun z => (hrep z).1,
                Finset.sum_mul]
          _ = ∑ w : C, hitCount ans m (next (ans x w)) h * Fintype.card C ^ Q.card :=
              Finset.sum_congr rfl fun w _ => hih _
          _ = hitCount ans m (.ask x next) (h + 1) * Fintype.card C ^ Q.card := by
              rw [hitCount_ask_sum ans m x next h hxm, Finset.sum_mul]

/-- **Every tree.** For a tree `S` of height at most `h` with all queries in `Q` (repeated
queries allowed): the number of tables with which `S` queries `m`, times `|C| ^ h`, is at
most the number of sequences of `h` coins with which the tree `S.dedup _` (the same tree
without its repeated queries) queries `m`, times `|C| ^ |Q|`. -/
theorem tableCount_le_of_queries [Fintype ι] [DecidableEq ι] (ans : (ι → ℝ) → C → (ι → Bool))
    (d : C) (Q : Finset (ι → ℝ)) (m : ι → ℝ) (S : Strat ι α)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) (h : ℕ) (hS : S.height ≤ h) :
    tableCount ans d Q m S * Fintype.card C ^ h ≤
      hitCount ans m (S.dedup fun _ => none) h * Fintype.card C ^ Q.card := by
  classical
  rw [← tableCount_mul ans d Q m (S.dedup fun _ => none) (dedup_noRepeat S _)
    (fun y hy => hQ (dedup_queries S _ y hy).1) h ((dedup_height_le S _).trans hS)]
  refine Nat.mul_le_mul_right _ (Finset.card_le_card fun τ hτ => ?_)
  rw [Finset.mem_filter] at hτ ⊢
  exact ⟨hτ.1, phits_dedup _ m S _ (fun x z hxz => absurd hxz (by simp)) rfl hτ.2⟩

end Table

end Strat

end SPLP
