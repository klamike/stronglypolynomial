import Mathlib
import SPLP.FixedRule

/-!
# Counting the instances on which a tree finds a hidden point

An abstract counting lemma for strategies run against a family of instances fixed in advance.
An instance is a hidden point `pts c` (`c` in a finite type `κ`) together with a sequence of
`h` "coins" from a finite type `C`; the answer to a query at `x` is `ans c x w`, where `w` is
the coin of that query. The tree *hits* the instance when one of its first `h` queries is the
hidden point.

* `Strat.Hits ans m S h ω`: one of the first `h` queries of `S`, answered with the coins `ω`,
  is the point `m`.
* `Strat.Mult pts ans μ S`: at every node of `S` with query `x`, for every answer `z` and
  every hidden point other than `x` that is queried again below the child `z`, at most `μ`
  coins produce the answer `z`.
* `Strat.card_hits_le`: if the hidden points are distinct and `S.Mult pts ans μ`, the number
  of instances `(c, ω)` that `S` hits is at most `hitBound |C| (2 ^ N) μ h`, where
  `hitBound q b μ 0 = 0` and `hitBound q b μ (h + 1) = q ^ (h + 1) + b μ · hitBound q b μ h`.
  There is no hypothesis on the height of `S`: only its first `h` queries count.
* `hitBound_closed`: `hitBound q q (A + 1) h · A + q ^ h = (A + 1) ^ h q ^ h`. So with
  `|C| = 2 ^ N` coins per query and multiplicity `2` the bound is `(2 ^ h - 1) · |C| ^ h`
  out of `|κ| · |C| ^ h` instances.

* `Strat.coinsRule ans d h ω`: the rule (in the sense of `Strat.run`) given by the coins;
  `Strat.hits_of_run_mem`: a tree of height at most `h` whose run under that rule queries `m`
  hits `m`.

Nothing here mentions hypotheses or the meaning of labels; `SPLP/AvgTieFree.lean` applies it to the
pinned hypotheses.
-/

namespace SPLP

open Finset

variable {ι α C κ : Type*}

namespace Strat

/-- One of the first `h` queries of `S` is the point `m`, when the `t`-th query, made at `x`,
is answered `ans x (ω t)`. -/
def Hits (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) :
    Strat ι α → (h : ℕ) → (Fin h → C) → Prop
  | .done _, _, _ => False
  | .ask _ _, 0, _ => False
  | .ask x next, h + 1, ω => x = m ∨ Hits ans m (next (ans x (ω 0))) h (Fin.tail ω)

theorem hits_done (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (a : α) (h : ℕ)
    (ω : Fin h → C) : ¬ Hits ans m (.done a : Strat ι α) h ω := by
  cases h <;> exact id

theorem hits_ask_zero (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (ω : Fin 0 → C) : ¬ Hits ans m (.ask x next) 0 ω := id

theorem hits_ask_succ (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (h : ℕ) (ω : Fin (h + 1) → C) :
    Hits ans m (.ask x next) (h + 1) ω ↔
      x = m ∨ Hits ans m (next (ans x (ω 0))) h (Fin.tail ω) := Iff.rfl

/-- A point that is hit is a query of the tree. -/
theorem Hits.mem_queries {ans : (ι → ℝ) → C → (ι → Bool)} {m : ι → ℝ} {S : Strat ι α} {h : ℕ}
    {ω : Fin h → C} (hh : Hits ans m S h ω) : m ∈ S.Queries := by
  induction S generalizing h with
  | done a => exact absurd hh (hits_done ans m a h ω)
  | ask x next ih =>
    cases h with
    | zero => exact absurd hh (hits_ask_zero ans m x next ω)
    | succ h =>
      rcases (hits_ask_succ ans m x next h ω).1 hh with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion.2 ⟨_, ih _ h'⟩)

/-- The recursion of `Strat.card_hits_le`: `q` coins, `b` answers, multiplicity `μ`. -/
def _root_.SPLP.hitBound (q b μ : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => q ^ (h + 1) + b * μ * hitBound q b μ h

/-- `hitBound q q (A + 1) h · A + q ^ h = (A + 1) ^ h q ^ h`. -/
theorem _root_.SPLP.hitBound_closed (q A : ℕ) (h : ℕ) :
    hitBound q q (A + 1) h * A + q ^ h = (A + 1) ^ h * q ^ h := by
  induction h with
  | zero => simp [hitBound]
  | succ h ih =>
    calc hitBound q q (A + 1) (h + 1) * A + q ^ (h + 1)
        = q * (A + 1) * (hitBound q q (A + 1) h * A + q ^ h) := by
          simp only [hitBound]; ring
      _ = (A + 1) ^ (h + 1) * q ^ (h + 1) := by rw [ih]; ring

/-- Multiplicity `2`: `hitBound q q 2 h + q ^ h = 2 ^ h q ^ h`. -/
theorem _root_.SPLP.hitBound_two (q : ℕ) (h : ℕ) :
    hitBound q q 2 h + q ^ h = 2 ^ h * q ^ h := by
  have := hitBound_closed q 1 h
  simpa using this

section Count

open Classical

variable [Fintype C]

/-- The number of coin sequences with which `S` hits `m`. -/
noncomputable def hitCount (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α)
    (h : ℕ) : ℕ :=
  (univ.filter fun ω : Fin h → C => Hits ans m S h ω).card

/-- Splitting a sequence of `h + 1` coins into the first coin and the rest. -/
theorem card_filter_cons (h : ℕ) (P : C → (Fin h → C) → Prop) :
    (univ.filter fun ω : Fin (h + 1) → C => P (ω 0) (Fin.tail ω)).card =
      ∑ w : C, (univ.filter fun ω : Fin h → C => P w ω).card := by
  have h1 : (univ.filter fun ω : Fin (h + 1) → C => P (ω 0) (Fin.tail ω)).card =
      (univ.filter fun q : C × (Fin h → C) => P q.1 q.2).card := by
    refine Finset.card_nbij' (fun ω => (ω 0, Fin.tail ω)) (fun q => Fin.cons q.1 q.2) ?_ ?_ ?_ ?_
    · intro ω hω
      simpa using hω
    · intro q hq
      simpa using hq
    · intro ω _
      exact Fin.cons_self_tail ω
    · intro q _
      simp
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.card_filter]

theorem hitCount_done (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (a : α) (h : ℕ) :
    hitCount ans m (.done a : Strat ι α) h = 0 := by
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun ω _ => hits_done ans m a h ω

theorem hitCount_ask_zero (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) : hitCount ans m (.ask x next) 0 = 0 := by
  unfold hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun ω _ => hits_ask_zero ans m x next ω

/-- A positive count means the point is a query of the tree. -/
theorem mem_queries_of_hitCount_pos {ans : (ι → ℝ) → C → (ι → Bool)} {m : ι → ℝ}
    {S : Strat ι α} {h : ℕ} (hp : 0 < hitCount ans m S h) : m ∈ S.Queries := by
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 hp
  exact (Finset.mem_filter.1 hω).2.mem_queries

/-- The root is the hidden point: every coin sequence counts. -/
theorem hitCount_ask_le (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (h : ℕ) :
    hitCount ans m (.ask x next) (h + 1) ≤ Fintype.card C ^ (h + 1) := by
  unfold hitCount
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_pi_const]

/-- The root is not the hidden point: sort the coin sequences by the first answer. -/
theorem hitCount_ask_ne [Fintype ι] (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (h : ℕ) (hx : x ≠ m) :
    hitCount ans m (.ask x next) (h + 1) =
      ∑ z : ι → Bool, (univ.filter fun w : C => ans x w = z).card * hitCount ans m (next z) h := by
  have h1 : hitCount ans m (.ask x next) (h + 1) =
      (univ.filter fun ω : Fin (h + 1) → C =>
        Hits ans m (next (ans x (ω 0))) h (Fin.tail ω)).card := by
    unfold hitCount
    congr 1
    refine Finset.filter_congr fun ω _ => ?_
    rw [hits_ask_succ]
    exact or_iff_right hx
  rw [h1, card_filter_cons h (fun w ω => Hits ans m (next (ans x w)) h ω)]
  have h2 : ∀ w : C, (univ.filter fun ω : Fin h → C => Hits ans m (next (ans x w)) h ω).card =
      hitCount ans m (next (ans x w)) h := fun w => rfl
  simp only [h2]
  rw [← Finset.sum_fiberwise (univ : Finset C) (fun w => ans x w)
    (fun w => hitCount ans m (next (ans x w)) h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2]),
    Finset.sum_const, smul_eq_mul]

end Count

/-- At every node with query `x`, for every answer `z` and every hidden point other than `x`
that is queried again below the child `z`, at most `μ` coins produce the answer `z`. -/
def Mult (pts : κ → ι → ℝ) (ans : κ → (ι → ℝ) → C → (ι → Bool)) (μ : ℕ) :
    Strat ι α → Prop
  | .done _ => True
  | .ask x next => ∀ z, (∀ c, pts c ≠ x → pts c ∈ (next z).Queries →
      Set.ncard {w : C | ans c x w = z} ≤ μ) ∧ Mult pts ans μ (next z)

section Main

open Classical

variable [Fintype C] [Fintype κ] [Fintype ι]

/-- The counting lemma, summed over the hidden points. -/
theorem sum_hitCount_le (pts : κ → ι → ℝ) (hinj : Function.Injective pts)
    (ans : κ → (ι → ℝ) → C → (ι → Bool)) (μ : ℕ) (S : Strat ι α) (hS : S.Mult pts ans μ)
    (h : ℕ) :
    ∑ c, hitCount (ans c) (pts c) S h ≤ hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ h := by
  induction S generalizing h with
  | done a => simp [hitCount_done]
  | ask x next ih =>
    cases h with
    | zero => simp [hitCount_ask_zero]
    | succ h =>
      have hterm : ∀ c, hitCount (ans c) (pts c) (.ask x next) (h + 1) ≤
          (if pts c = x then Fintype.card C ^ (h + 1) else 0) +
            ∑ z : ι → Bool, μ * hitCount (ans c) (pts c) (next z) h := by
        intro c
        by_cases hc : pts c = x
        · simp only [hc, ↓reduceIte]
          exact (hitCount_ask_le _ _ _ _ _).trans (Nat.le_add_right _ _)
        · simp only [hc, ↓reduceIte, zero_add]
          rw [hitCount_ask_ne _ _ _ _ _ (Ne.symm hc)]
          refine Finset.sum_le_sum fun z _ => ?_
          rcases Nat.eq_zero_or_pos (hitCount (ans c) (pts c) (next z) h) with h0 | hpos
          · rw [h0]; simp
          · have hm := (hS z).1 c hc (mem_queries_of_hitCount_pos hpos)
            have he : (univ.filter fun w : C => ans c x w = z).card =
                Set.ncard {w : C | ans c x w = z} := by
              rw [← Set.ncard_coe_finset]
              congr 1
              ext w
              simp
            exact Nat.mul_le_mul_right _ (he ▸ hm)
      have hroot : ∑ c, (if pts c = x then Fintype.card C ^ (h + 1) else 0)
          ≤ Fintype.card C ^ (h + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have h1 : (univ.filter fun c => pts c = x).card ≤ 1 := by
          refine Finset.card_le_one.2 fun a ha b hb => hinj ?_
          rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
        calc (univ.filter fun c => pts c = x).card * Fintype.card C ^ (h + 1)
            ≤ 1 * Fintype.card C ^ (h + 1) := Nat.mul_le_mul_right _ h1
          _ = Fintype.card C ^ (h + 1) := one_mul _
      have hrest : ∑ c, ∑ z : ι → Bool, μ * hitCount (ans c) (pts c) (next z) h
          ≤ 2 ^ Fintype.card ι * μ *
            hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ h := by
        rw [Finset.sum_comm]
        have h2 : ∀ z : ι → Bool, ∑ c, μ * hitCount (ans c) (pts c) (next z) h
            ≤ μ * hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ h := by
          intro z
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ (ih z (hS z).2 h)
        refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          mul_assoc]
      calc ∑ c, hitCount (ans c) (pts c) (.ask x next) (h + 1)
          ≤ ∑ c, ((if pts c = x then Fintype.card C ^ (h + 1) else 0) +
              ∑ z : ι → Bool, μ * hitCount (ans c) (pts c) (next z) h) :=
            Finset.sum_le_sum fun c _ => hterm c
        _ = ∑ c, (if pts c = x then Fintype.card C ^ (h + 1) else 0) +
              ∑ c, ∑ z : ι → Bool, μ * hitCount (ans c) (pts c) (next z) h :=
            Finset.sum_add_distrib
        _ ≤ Fintype.card C ^ (h + 1) + 2 ^ Fintype.card ι * μ *
              hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ h := Nat.add_le_add hroot hrest
        _ = hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ (h + 1) := rfl

/-- **The counting lemma.** Distinct hidden points `pts c`, coins from `C`, answers
`ans c x w`. If at most `μ` coins produce any given answer (`S.Mult pts ans μ`), then `S`
hits, within its first `h` queries, at most `hitBound |C| (2 ^ N) μ h` of the `|κ| · |C| ^ h`
instances `(c, ω)`. -/
theorem card_hits_le (pts : κ → ι → ℝ) (hinj : Function.Injective pts)
    (ans : κ → (ι → ℝ) → C → (ι → Bool)) (μ : ℕ) (S : Strat ι α) (hS : S.Mult pts ans μ)
    (h : ℕ) :
    (univ.filter fun j : κ × (Fin h → C) => Hits (ans j.1) (pts j.1) S h j.2).card
      ≤ hitBound (Fintype.card C) (2 ^ Fintype.card ι) μ h := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (sum_hitCount_le pts hinj ans μ S hS h)
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold hitCount
  rw [Finset.card_filter]

end Main

/-- The rule defined by a sequence of `h` coins: query number `t < h` at `x` is answered
`ans x (ω t)`; later queries use the coin `d`. It is fixed before the strategy is chosen. -/
def coinsRule (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (h : ℕ) (ω : Fin h → C) :
    ℕ → (ι → ℝ) → (ι → Bool) :=
  fun t x => ans x (if ht : t < h then ω ⟨t, ht⟩ else d)

theorem coinsRule_succ (ans : (ι → ℝ) → C → (ι → Bool)) (d : C) (h : ℕ)
    (ω : Fin (h + 1) → C) :
    (fun s => coinsRule ans d (h + 1) ω (s + 1)) = coinsRule ans d h (Fin.tail ω) := by
  funext s x
  unfold coinsRule
  by_cases hs : s < h
  · have hs' : s + 1 < h + 1 := Nat.succ_lt_succ hs
    simp only [hs, hs', ↓reduceDIte]
    rfl
  · have hs' : ¬ s + 1 < h + 1 := fun h' => hs (Nat.lt_of_succ_lt_succ h')
    simp only [hs, hs', ↓reduceDIte]

/-- **Runs and hits.** If the run of a tree of height at most `h` under the rule of the coins
`ω` contains a query at `m`, the tree hits `m` with the coins `ω`. -/
theorem hits_of_run_mem [Fintype ι] [DecidableEq ι] (ans : (ι → ℝ) → C → (ι → Bool)) (d : C)
    (m : ι → ℝ) (S : Strat ι α) (h : ℕ) (ω : Fin h → C) (hS : S.height ≤ h)
    (e : (ι → ℝ) × (ι → Bool)) (he : e ∈ (S.run (coinsRule ans d h ω) 0).1) (hm : e.1 = m) :
    Hits ans m S h ω := by
  induction S generalizing h with
  | done a => simp at he
  | ask x next ih =>
    cases h with
    | zero => simp [height] at hS
    | succ h =>
      rw [hits_ask_succ]
      rw [run_ask] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl hm
      · right
        have h0 : coinsRule ans d (h + 1) ω 0 x = ans x (ω 0) := by
          simp [coinsRule]
        rw [h0, run_shift, coinsRule_succ] at he
        refine ih _ h (Fin.tail ω) ?_ he
        have hz : (next (ans x (ω 0))).height ≤ Finset.univ.sup fun z => (next z).height :=
          Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _)
        simp only [height] at hS
        omega

end Strat

end SPLP
