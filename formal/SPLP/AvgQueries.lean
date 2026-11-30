import Mathlib
import SPLP.PointRule

/-!
# The average number of queries before an instance fixed in advance is refuted

`N` coordinates, integer demands in `[-R, R]`, the family of instances `(v, τ)` of
`SPLP/PointRule.lean`: a pinned hypothesis and a table of coins indexed by the points of a
finite set `Q`; the rule of an instance is a function of the query point alone.

* `Strat.queriesUntil val H r S h`: the number of queries the run of `S` under `r` makes up
  to and including the first one whose answer disagrees with `H`, capped at `h`; it is `h`
  if no answer of the run disagrees with `H` (a run that fails to refute counts `h`).
  `Strat.queriesUntil_le`, `Strat.queriesUntil_of_not_refutes`,
  `Strat.queriesUntil_of_refutes` (for a tree of height at most `h` that refutes, the cap is
  not active), `Strat.queriesUntil_single` (one query at the centre: the value is `1`).
* `Strat.trunc S t`: the tree cut after `t` queries; `Strat.refutes_trunc_iff`: it refutes
  exactly when one of the first `t` answers of the run of `S` does.
* `Strat.queriesUntil_eq_card`, `Strat.sum_queriesUntil`: the capped number of queries is
  the number of `t < h` such that the first `t` answers do not refute; so its sum over a
  family of instances is the sum over `t < h` of the number of instances not refuted within
  `t` queries.
* `Strat.sum_queriesUntil_ge_of_tail`, `Strat.avg_queriesUntil_ge_of_tail`,
  `Strat.mixture_queriesUntil_ge`: for any finite family of instances, from a bound
  `(2 ^ t - 1) / P` on the fraction refuted within `t` queries to the sum, to the average
  `≥ h - 1` (for `P = 2 ^ h`), and from the average to mixtures of trees.
* `sum_queriesUntil_point_ge`: for every tree with queries in `Q` and every `h`,
  `∑ over t < h of ((2 R) ^ N - (2 ^ t - 1) (1 + 2 N² t) ^ N) · (2 ^ N) ^ |Q|` is at most the
  sum of `queriesUntil … h` over the family (natural subtraction).
* `sum_queriesUntil_point_ge_pow`: if `N² (N k + 1) 2 ^ k ≤ R` and `h ≤ k N`, the sum `T` of
  `queriesUntil … h` over the `M = (2 R) ^ N (2 ^ N) ^ |Q|` instances satisfies
  `h · M · 2 ^ (k N) ≤ T · 2 ^ (k N) + (2 ^ h - 1 - h) · M`: the average is at least
  `h - (2 ^ h - 1 - h) / 2 ^ (k N)`.
* `avg_queries_point_ge`: for `h = k N` the average is at least `k N - 1`.
* `mixture_avg_queries_point`: for nonnegative weights on finitely many trees whose queries
  lie in `Q`, some instance has weighted number of queries at least `k N - 1` times the
  total weight.

There is no hypothesis on the height of the trees: `queriesUntil … h` looks at the first `h`
queries only.
-/

namespace SPLP

open Finset DimLogLower

variable {ι α V : Type*}

/-- An entry among the first `t` satisfies `p` exactly when the first index with `p` is less
than `t` (and exists). -/
theorem List.exists_mem_take_iff_findIdx {X : Type*} (p : X → Bool) (L : List X) (t : ℕ) :
    (∃ e ∈ L.take t, p e = true) ↔ L.findIdx p < t ∧ L.findIdx p < L.length := by
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 he
    have hjt : j < t := lt_of_lt_of_le hj (min_le_left _ _)
    have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
    have hle : L.findIdx p ≤ j := by
      by_contra hlt
      have := List.not_of_lt_findIdx (not_le.1 hlt)
      rw [hp] at this
      exact Bool.noConfusion this
    exact ⟨lt_of_le_of_lt hle hjt, lt_of_le_of_lt hle hjl⟩
  · rintro ⟨ht, hl⟩
    exact ⟨L[L.findIdx p], List.mem_take_iff_getElem.2 ⟨_, lt_min ht hl, rfl⟩,
      List.findIdx_getElem⟩

/-- `∑ over t < h of (2 ^ t - 1) = 2 ^ h - 1 - h`. -/
theorem sum_two_pow_sub_one (h : ℕ) : ∑ t ∈ range h, (2 ^ t - 1) = 2 ^ h - 1 - h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : h < 2 ^ h := Nat.lt_two_pow_self
    have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    omega

namespace Strat

/-- The tree cut after `t` queries. -/
def trunc : Strat ι α → ℕ → Strat ι Unit
  | .done _, _ => .done ()
  | .ask _ _, 0 => .done ()
  | .ask x next, t + 1 => .ask x fun z => trunc (next z) t

theorem trunc_height_le [Fintype ι] [DecidableEq ι] (S : Strat ι α) (t : ℕ) :
    (S.trunc t).height ≤ t := by
  induction S generalizing t with
  | done a => exact Nat.zero_le _
  | ask x next ih =>
    cases t with
    | zero => exact le_rfl
    | succ t =>
      simp only [trunc, height]
      exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih z t)

theorem trunc_queries (S : Strat ι α) (t : ℕ) : (S.trunc t).Queries ⊆ S.Queries := by
  induction S generalizing t with
  | done a => exact fun y hy => absurd hy (by simp [trunc, Queries])
  | ask x next ih =>
    cases t with
    | zero => exact fun y hy => absurd hy (by simp [trunc, Queries])
    | succ t =>
      intro y hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hy
        exact Or.inr (Set.mem_iUnion.2 ⟨z, ih z t hz⟩)

theorem trunc_noRepeat (S : Strat ι α) (t : ℕ) (h : S.NoRepeat) : (S.trunc t).NoRepeat := by
  induction S generalizing t with
  | done a => exact trivial
  | ask x next ih =>
    cases t with
    | zero => exact trivial
    | succ t => exact fun z => ⟨fun hx => (h z).1 (trunc_queries _ _ hx), ih z t (h z).2⟩

/-- The run of the cut tree is the beginning of the run. -/
theorem run_trunc (r : ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (t s : ℕ) :
    ((S.trunc t).run r s).1 = ((S.run r s).1).take t := by
  induction S generalizing t s with
  | done a => simp [trunc]
  | ask x next ih =>
    cases t with
    | zero => simp [trunc]
    | succ t =>
      simp only [trunc, run_ask, List.take_succ_cons]
      rw [ih]

/-- Within the first `t` queries the cut tree hits what the tree hits. -/
theorem hits_trunc {C : Type*} (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α)
    (t : ℕ) (ω : Fin t → C) : Hits ans m (S.trunc t) t ω ↔ Hits ans m S t ω := by
  induction S generalizing t with
  | done a =>
    exact ⟨fun h => absurd h (hits_done ans m () t ω), fun h => absurd h (hits_done ans m a t ω)⟩
  | ask x next ih =>
    cases t with
    | zero =>
      exact ⟨fun h => absurd h (hits_done ans m () 0 ω),
        fun h => absurd h (hits_ask_zero ans m x next ω)⟩
    | succ t =>
      simp only [trunc]
      rw [hits_ask_succ, hits_ask_succ, ih]

theorem hitCount_trunc {C : Type*} [Fintype C] (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ)
    (S : Strat ι α) (t : ℕ) : hitCount ans m (S.trunc t) t = hitCount ans m S t := by
  classical
  unfold hitCount
  exact congrArg Finset.card (Finset.filter_congr fun ω _ => hits_trunc ans m S t ω)

/-- The cut tree refutes exactly when one of the first `t` answers of the run does. -/
theorem refutes_trunc_iff (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool))
    (S : Strat ι α) (t : ℕ) :
    (S.trunc t).Refutes val H r ↔
      ∃ e ∈ ((S.run r 0).1).take t, ¬ H.ConsistentAtPos val e.1 e.2 := by
  unfold Refutes
  rw [run_trunc]

open Classical in
/-- The number of queries the run of `S` under `r` makes up to and including the first one
whose answer disagrees with `H`, capped at `h`; `h` if no answer of the run disagrees. -/
noncomputable def queriesUntil (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool))
    (S : Strat ι α) (h : ℕ) : ℕ :=
  if S.Refutes val H r then
    min h ((S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2)) + 1)
  else h

theorem queriesUntil_le (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool))
    (S : Strat ι α) (h : ℕ) : S.queriesUntil val H r h ≤ h := by
  unfold queriesUntil
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem queriesUntil_of_not_refutes (val : V → ℝ) (H : Hyp ι V)
    (r : ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (h : ℕ) (hr : ¬ S.Refutes val H r) :
    S.queriesUntil val H r h = h := by
  unfold queriesUntil
  simp only [hr, ↓reduceIte]

open Classical in
/-- For a tree of height at most `h` that refutes, the cap is not active: the value is the
position (counted from `1`) of the first answer that disagrees with `H`. -/
theorem queriesUntil_of_refutes [Fintype ι] [DecidableEq ι] (val : V → ℝ) (H : Hyp ι V)
    (r : ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (h : ℕ) (hS : S.height ≤ h)
    (hr : S.Refutes val H r) :
    S.queriesUntil val H r h =
      (S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2)) + 1 := by
  unfold queriesUntil
  simp only [hr, ↓reduceIte]
  have h1 : (S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2))
      < (S.run r 0).1.length := by
    obtain ⟨e, he, hb⟩ := hr
    exact List.findIdx_lt_length_of_exists ⟨e, he, by simpa using hb⟩
  have h2 := run_length_le r 0 S
  exact min_eq_right (by omega)

open Classical in
/-- **The capped number of queries, as a count.** It is the number of `t < h` such that none
of the first `t` answers of the run disagrees with `H`. -/
theorem queriesUntil_eq_card (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool))
    (S : Strat ι α) (h : ℕ) :
    S.queriesUntil val H r h =
      ((range h).filter fun t => ¬ (S.trunc t).Refutes val H r).card := by
  have key : ∀ t, (S.trunc t).Refutes val H r ↔
      (S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2)) < t ∧
      (S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2))
        < (S.run r 0).1.length := by
    intro t
    rw [refutes_trunc_iff, ← List.exists_mem_take_iff_findIdx]
    simp
  unfold queriesUntil
  by_cases href : S.Refutes val H r
  · simp only [href, ↓reduceIte]
    have hlen : (S.run r 0).1.findIdx (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2))
        < (S.run r 0).1.length := by
      obtain ⟨e, he, hb⟩ := href
      exact List.findIdx_lt_length_of_exists ⟨e, he, by simpa using hb⟩
    have hset : ((range h).filter fun t => ¬ (S.trunc t).Refutes val H r) =
        range (min h ((S.run r 0).1.findIdx
          (fun e => decide (¬ H.ConsistentAtPos val e.1 e.2)) + 1)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, key, hlen, and_true, not_lt, lt_min_iff]
      omega
    rw [hset, Finset.card_range]
  · simp only [href, ↓reduceIte]
    have hset : ((range h).filter fun t => ¬ (S.trunc t).Refutes val H r) = range h := by
      refine Finset.filter_true_of_mem fun t _ => ?_
      rw [key]
      rintro ⟨-, hl⟩
      obtain ⟨e, he, hb⟩ := List.findIdx_lt_length.1 hl
      exact href ⟨e, he, by simpa using hb⟩
    rw [hset, Finset.card_range]

open Classical in
/-- **The sum over a family of instances.** The sum of the capped numbers of queries over a
finite family of instances is the sum over `t < h` of the number of instances that the first
`t` queries do not refute. -/
theorem sum_queriesUntil {J : Type*} [Fintype J] (val : V → ℝ) (Hy : J → Hyp ι V)
    (r : J → ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (h : ℕ) :
    ∑ j, S.queriesUntil val (Hy j) (r j) h =
      ∑ t ∈ range h, (univ.filter fun j => ¬ (S.trunc t).Refutes val (Hy j) (r j)).card := by
  simp only [queriesUntil_eq_card, Finset.card_filter]
  exact Finset.sum_comm

/-- A witness: one query at the centre of a pinned hypothesis costs `1`, under every rule. -/
theorem queriesUntil_single [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (v : ι → Fin (2 * R)) (r : ℕ → (ι → ℝ) → (ι → Bool)) (a : α) (h : ℕ) (hh : 1 ≤ h) :
    (Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).queriesUntil (intVal R)
      (pinHyp R v) r h = 1 := by
  classical
  have hr := refutes_single R v r a
  unfold queriesUntil
  simp only [hr, ↓reduceIte]
  have h0 : ((Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).run r 0).1.findIdx
      (fun e => decide (¬ (pinHyp R v).ConsistentAtPos (intVal R) e.1 e.2)) = 0 := by
    simp [run_ask, List.findIdx_cons, pinHyp_no_label R v]
  rw [h0]
  exact min_eq_right hh

open Classical in
/-- **From tail bounds to the sum.** If for every `t < h` at most the fraction
`(2 ^ t - 1) / P` of a finite family of instances is refuted within `t` queries, then the
sum `T` of the capped numbers of queries over the `M` instances satisfies
`h · M · P ≤ T · P + (2 ^ h - 1 - h) · M`. -/
theorem sum_queriesUntil_ge_of_tail {J : Type*} [Fintype J] (val : V → ℝ) (Hy : J → Hyp ι V)
    (r : J → ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (h P : ℕ)
    (htail : ∀ t < h, (univ.filter fun j => (S.trunc t).Refutes val (Hy j) (r j)).card * P
      ≤ (2 ^ t - 1) * Fintype.card J) :
    h * Fintype.card J * P
      ≤ (∑ j, S.queriesUntil val (Hy j) (r j) h) * P + (2 ^ h - 1 - h) * Fintype.card J := by
  rw [sum_queriesUntil]
  have hterm : ∀ t ∈ range h, Fintype.card J * P
      ≤ (univ.filter fun j => ¬ (S.trunc t).Refutes val (Hy j) (r j)).card * P
        + (2 ^ t - 1) * Fintype.card J := by
    intro t ht
    have h1 := htail t (Finset.mem_range.1 ht)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset J))
      (fun j => (S.trunc t).Refutes val (Hy j) (r j))
    rw [Finset.card_univ] at h2
    calc Fintype.card J * P
        = (univ.filter fun j => (S.trunc t).Refutes val (Hy j) (r j)).card * P
          + (univ.filter fun j => ¬ (S.trunc t).Refutes val (Hy j) (r j)).card * P := by
          rw [← add_mul, h2]
      _ ≤ (2 ^ t - 1) * Fintype.card J
          + (univ.filter fun j => ¬ (S.trunc t).Refutes val (Hy j) (r j)).card * P :=
          Nat.add_le_add_right h1 _
      _ = _ := add_comm _ _
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_two_pow_sub_one] at hs
  rw [mul_assoc]
  exact hs

open Classical in
/-- **From tail bounds to the average.** If for every `t < h` at most the fraction
`(2 ^ t - 1) / 2 ^ h` of a nonempty finite family of instances is refuted within `t`
queries, the average of the capped numbers of queries is at least `h - 1`. -/
theorem avg_queriesUntil_ge_of_tail {J : Type*} [Fintype J] [Nonempty J] (val : V → ℝ)
    (Hy : J → Hyp ι V) (r : J → ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) (h : ℕ)
    (htail : ∀ t < h, (univ.filter fun j => (S.trunc t).Refutes val (Hy j) (r j)).card * 2 ^ h
      ≤ (2 ^ t - 1) * Fintype.card J) :
    (h : ℝ) - 1 ≤ (∑ j, (S.queriesUntil val (Hy j) (r j) h : ℝ)) / Fintype.card J := by
  have hnat := sum_queriesUntil_ge_of_tail val Hy r S h (2 ^ h) htail
  have hMpos : 0 < Fintype.card J := Fintype.card_pos
  have hle : 2 ^ h - 1 - h ≤ 2 ^ h := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have h1 : h * Fintype.card J * 2 ^ h
      ≤ (∑ j, S.queriesUntil val (Hy j) (r j) h) * 2 ^ h + 2 ^ h * Fintype.card J :=
    hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)
  have h3 : ((h * Fintype.card J * 2 ^ h : ℕ) : ℝ)
      ≤ (((∑ j, S.queriesUntil val (Hy j) (r j) h) * 2 ^ h + 2 ^ h * Fintype.card J : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h3
  have h2 : ((h : ℝ) - 1) * Fintype.card J * 2 ^ h
      ≤ (∑ j, (S.queriesUntil val (Hy j) (r j) h : ℝ)) * 2 ^ h := by linarith
  have h4 : ((h : ℝ) - 1) * Fintype.card J ≤ ∑ j, (S.queriesUntil val (Hy j) (r j) h : ℝ) :=
    le_of_mul_le_mul_right h2 (by positivity)
  rw [le_div_iff₀ (by exact_mod_cast hMpos)]
  exact h4

/-- **From the average to mixtures.** If every tree `S k'` of a finite family has average
number of queries at least `c` over a nonempty finite family of instances, then for
nonnegative weights some instance has weighted number of queries at least `c` times the
total weight. -/
theorem mixture_queriesUntil_ge {J K : Type*} [Fintype J] [Nonempty J] [Fintype K]
    (val : V → ℝ) (Hy : J → Hyp ι V) (r : J → ℕ → (ι → ℝ) → (ι → Bool)) (wt : K → ℝ)
    (hw : ∀ k', 0 ≤ wt k') (S : K → Strat ι α) (c : ℝ) (h : ℕ)
    (havg : ∀ k', c ≤ (∑ j, ((S k').queriesUntil val (Hy j) (r j) h : ℝ)) / Fintype.card J) :
    ∃ j, c * ∑ k', wt k' ≤ ∑ k', wt k' * ((S k').queriesUntil val (Hy j) (r j) h : ℝ) := by
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := J))
    (f := fun _ => c * ∑ k', wt k')
    (g := fun j => ∑ k', wt k' * ((S k').queriesUntil val (Hy j) (r j) h : ℝ)) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
      have e : (Fintype.card J : ℝ) * (c * ∑ k', wt k')
          = ∑ k', wt k' * (c * Fintype.card J) := by
        rw [← Finset.sum_mul]
        ring
      rw [e]
      refine Finset.sum_le_sum fun k' _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw k')
      have := havg k'
      rwa [le_div_iff₀ hJ] at this)
  exact ⟨j, hj⟩

end Strat

section Family

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- **The sum of the numbers of queries, point rules.** `N` coordinates, integer demands in
`[-R, R]`, `Q` a finite set of points, the instances `(v, τ)` with the rules `pointRule`. For
every tree `S` with queries in `Q` and every `h`, the sum over the instances of the number of
queries until refutation (capped at `h`, and `h` when the run does not refute) is at least
`∑ over t < h of ((2 R) ^ N - (2 ^ t - 1) (1 + 2 N² t) ^ N) · (2 ^ N) ^ |Q|`. -/
theorem sum_queriesUntil_point_ge (R h : ℕ) (Q : Finset (ι → ℝ)) (S : Strat ι α)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    ∑ t ∈ range h, ((2 * R) ^ Fintype.card ι
        - (2 ^ t - 1) * (1 + 2 * Fintype.card ι ^ 2 * t) ^ Fintype.card ι)
        * (2 ^ Fintype.card ι) ^ Q.card
      ≤ ∑ j : (ι → Fin (2 * R)) × (Q → ι → Bool),
          S.queriesUntil (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j) h := by
  rw [Strat.sum_queriesUntil]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 := card_refutes_point_le R t Q (S.trunc t) (Strat.trunc_height_le S t)
    ((Strat.trunc_queries S t).trans hQ)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((ι → Fin (2 * R)) × (Q → ι → Bool))))
    (fun j => (S.trunc t).Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j))
  rw [Finset.card_univ, card_point_instances] at h2
  rw [Nat.sub_mul]
  omega

open Classical in
/-- The tail bound at the threshold, point rules: the instances refuted within `t ≤ k N`
queries. -/
theorem card_refutes_point_trunc_le (R k t : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (ht : t ≤ k * Fintype.card ι) (Q : Finset (ι → ℝ)) (S : Strat ι α)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      (S.trunc t).Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card
        * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ t - 1) * Fintype.card ((ι → Fin (2 * R)) × (Q → ι → Bool)) := by
  rw [card_point_instances]
  exact card_refutes_point_le_pow R k t hR ht Q (S.trunc t) (Strat.trunc_height_le S t)
    ((Strat.trunc_queries S t).trans hQ)

/-- **The sum of the numbers of queries at the threshold of the adaptive bound.** `N`
coordinates, integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`, and `h ≤ k N`. For
every tree `S` with queries in `Q`, the sum `T` over the `M = (2 R) ^ N · (2 ^ N) ^ |Q|`
instances of the number of queries until refutation (capped at `h`) satisfies
`h · M · 2 ^ (k N) ≤ T · 2 ^ (k N) + (2 ^ h - 1 - h) · M`. So the average `T / M` is at least
`h - (2 ^ h - 1 - h) / 2 ^ (k N)`. -/
theorem sum_queriesUntil_point_ge_pow (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (hh : h ≤ k * Fintype.card ι) (Q : Finset (ι → ℝ)) (S : Strat ι α)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    h * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card) * 2 ^ (k * Fintype.card ι)
      ≤ (∑ j : (ι → Fin (2 * R)) × (Q → ι → Bool),
          S.queriesUntil (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j) h)
          * 2 ^ (k * Fintype.card ι)
        + (2 ^ h - 1 - h) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card) := by
  have := Strat.sum_queriesUntil_ge_of_tail (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) => pinHyp R j.1)
    (fun j _ => pointRule R Q j) S h (2 ^ (k * Fintype.card ι))
    (fun t ht => card_refutes_point_trunc_le R k t hR (ht.le.trans hh) Q S hQ)
  rwa [card_point_instances] at this

/-- **The average number of queries is at least `k N - 1`.** `N` coordinates, integer demands
in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`, `Q` a finite set of points. For every tree `S`
with queries in `Q`, the average over the instances `(v, τ)` (rules `pointRule`, functions of
the query point alone) of the number of queries until refutation, capped at `k N`, is at
least `k N - 1`. -/
theorem avg_queries_point_ge (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (Q : Finset (ι → ℝ))
    (S : Strat ι α) (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    ((k * Fintype.card ι : ℕ) : ℝ) - 1 ≤
      (∑ j : (ι → Fin (2 * R)) × (Q → ι → Bool),
        (S.queriesUntil (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)
          (k * Fintype.card ι) : ℝ))
        / Fintype.card ((ι → Fin (2 * R)) × (Q → ι → Bool)) := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  exact Strat.avg_queriesUntil_ge_of_tail (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) => pinHyp R j.1)
    (fun j _ => pointRule R Q j) S (k * Fintype.card ι)
    (fun t ht => card_refutes_point_trunc_le R k t hR ht.le Q S hQ)

/-- **Mixtures of trees: the expected number of queries.** `N` coordinates, integer demands
in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. Let `S k'` (`k'` in a finite type) be trees with
nonnegative weights, all of whose queries lie in one finite set `Q`. For some instance
`j = (v, τ)` of the family on `Q`, the weighted sum of the numbers of queries until
refutation (capped at `k N`) is at least `k N - 1` times the total weight. -/
theorem mixture_avg_queries_point (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (Q : Finset (ι → ℝ))
    {K : Type*} [Fintype K] (wt : K → ℝ) (hw : ∀ k', 0 ≤ wt k') (S : K → Strat ι α)
    (hQ : ∀ k', (S k').Queries ⊆ (Q : Set (ι → ℝ))) :
    ∃ j : (ι → Fin (2 * R)) × (Q → ι → Bool),
      (((k * Fintype.card ι : ℕ) : ℝ) - 1) * ∑ k', wt k' ≤
        ∑ k', wt k' * ((S k').queriesUntil (intVal R) (pinHyp R j.1)
          (fun _ => pointRule R Q j) (k * Fintype.card ι) : ℝ) := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  exact Strat.mixture_queriesUntil_ge (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) => pinHyp R j.1)
    (fun j _ => pointRule R Q j) wt hw S _ (k * Fintype.card ι)
    (fun k' => avg_queries_point_ge R k hR Q (S k') (hQ k'))

end Family

end SPLP
