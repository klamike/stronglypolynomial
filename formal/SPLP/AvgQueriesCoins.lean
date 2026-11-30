import Mathlib
import SPLP.AvgQueries

/-!
# The average number of queries, for coins indexed by the number of the query

The statements of `SPLP/AvgQueries.lean` for the family of `SPLP/AvgLower.lean`: an instance
is a pair `(v, ω)` of a pinned hypothesis and `h` coins `ω 0, …, ω (h - 1)`, and the rule
`tieRule R h (v, ω)` answers query number `t` with the coin `ω t`.

* `Strat.hitCount_succ_of_height`, `Strat.hitCount_of_height_le`: coins beyond the height of
  the tree are not read: for a tree of height at most `t ≤ h`,
  `hitCount ans m S h = |C| ^ (h - t) · hitCount ans m S t`.
* `card_refutes_le_height`: a tree of height at most `t ≤ h` refutes at most
  `(2 ^ t - 1) (1 + 2 N² t) ^ N (2 ^ N) ^ h` of the `(2 R) ^ N · (2 ^ N) ^ h` instances with
  `h` coins (`card_refutes_le` is the case `t = h`).
* `card_refutes_le_pow_height`: at the threshold `N² (N k + 1) 2 ^ k ≤ R`, for `t ≤ k N`,
  the refuted fraction is at most `(2 ^ t - 1) / 2 ^ (k N)`.
* `sum_queriesUntil_tie_ge_pow`: for `h ≤ k N` and every tree, the sum `T` over the
  `M = (2 R) ^ N (2 ^ N) ^ h` instances of the number of queries until refutation (capped at
  `h`) satisfies `h · M · 2 ^ (k N) ≤ T · 2 ^ (k N) + (2 ^ h - 1 - h) · M`.
* `avg_queries_tie_ge`: for `h = k N` the average is at least `k N - 1`.
* `mixture_avg_queries_tie`: for nonnegative weights on finitely many trees, some instance
  has weighted number of queries at least `k N - 1` times the total weight.

There is no hypothesis on the heights of the trees and none on their query points.
-/

namespace SPLP

open Finset DimLogLower

variable {ι α C : Type*}

namespace Strat

variable [Fintype ι] [DecidableEq ι] [Fintype C]

/-- A coin beyond the height of the tree is not read. -/
theorem hitCount_succ_of_height (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α)
    (h : ℕ) (hS : S.height ≤ h) :
    hitCount ans m S (h + 1) = Fintype.card C * hitCount ans m S h := by
  induction S generalizing h with
  | done a => rw [hitCount_done, hitCount_done, mul_zero]
  | ask x next ih =>
    cases h with
    | zero => simp [height] at hS
    | succ h =>
      by_cases hx : x = m
      · subst hx
        rw [hitCount_ask_self, hitCount_ask_self]
        ring
      · have hheight : ∀ z, (next z).height ≤ h := by
          intro z
          have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
            Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _)
          simp only [height] at hS
          omega
        rw [hitCount_ask_sum ans m x next (h + 1) hx, hitCount_ask_sum ans m x next h hx,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => ih _ h (hheight _)

/-- Coins beyond the height of the tree are not read. -/
theorem hitCount_of_height_le (ans : (ι → ℝ) → C → (ι → Bool)) (m : ι → ℝ) (S : Strat ι α)
    (t h : ℕ) (hS : S.height ≤ t) (ht : t ≤ h) :
    hitCount ans m S h = Fintype.card C ^ (h - t) * hitCount ans m S t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, hitCount_succ_of_height ans m S (t + d) (by omega), ih (by omega)]
    ring

end Strat

section Family

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- **Trees shorter than the number of coins.** `N` coordinates, integer demands in
`[-R, R]`. A tree of height at most `t ≤ h` refutes at most
`(2 ^ t - 1) (1 + 2 N² t) ^ N (2 ^ N) ^ h` of the `(2 R) ^ N · (2 ^ N) ^ h` instances
`(v, ω)` with `h` coins and the rules `tieRule`. -/
theorem card_refutes_le_height (R t h : ℕ) (ht : t ≤ h) (S : Strat ι α) (hS : S.height ≤ t) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card
      ≤ (2 ^ t - 1) * (1 + 2 * Fintype.card ι ^ 2 * t) ^ Fintype.card ι
        * (2 ^ Fintype.card ι) ^ h := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (ι → ℝ)).direction ≤ Fintype.card ι := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hsum := sum_hitCount_tieAns_le (pinCtr (ι := ι) R) (pinCtr_injective R) S t
    (Fintype.card ι) ⊤ hdim Finset.univ (fun _ _ => AffineSubspace.mem_top _ _ _)
  have hcard : (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      Strat.Hits (tieAns (pinCtr R j.1)) (pinCtr R j.1) S h j.2).card =
      ∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S h := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Strat.hitCount
    rw [Finset.card_filter]
  have hproj : ∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S h =
      (2 ^ Fintype.card ι) ^ (h - t)
        * ∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Strat.hitCount_of_height_le _ _ S t h hS ht, Fintype.card_fun, Fintype.card_bool]
  have hpow : (2 ^ Fintype.card ι) ^ h
      = (2 ^ Fintype.card ι) ^ (h - t) * (2 ^ Fintype.card ι) ^ t := by
    rw [← pow_add]
    congr 1
    omega
  refine le_trans (Finset.card_le_card ?_) (hcard.le.trans ?_)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hits_of_refutes_tie R h j S (hS.trans ht) hj.2⟩
  · rw [hproj, hpow]
    calc (2 ^ Fintype.card ι) ^ (h - t)
          * ∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S t
        ≤ (2 ^ Fintype.card ι) ^ (h - t) * tieBound (Fintype.card ι) t (Fintype.card ι) :=
          Nat.mul_le_mul_left _ hsum
      _ = _ := by
          unfold tieBound
          ring

open Classical in
/-- **Trees shorter than the number of coins, at the threshold.** If `N² (N k + 1) 2 ^ k ≤ R`
and `t ≤ k N`, `t ≤ h`, a tree of height at most `t` refutes `r` of the
`(2 R) ^ N · (2 ^ N) ^ h` instances with `h` coins, where
`r · 2 ^ (k N) ≤ (2 ^ t - 1) · ((2 R) ^ N · (2 ^ N) ^ h)`. -/
theorem card_refutes_le_pow_height (R k t h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (htk : t ≤ k * Fintype.card ι) (ht : t ≤ h) (S : Strat ι α) (hS : S.height ≤ t) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ t - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) := by
  have h1 := card_refutes_le_height R t h ht S hS
  have hpow := threshold_pow_le (Fintype.card ι) R k t Fintype.card_pos hR htk
  calc (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ t - 1) * (1 + 2 * Fintype.card ι ^ 2 * t) ^ Fintype.card ι
          * (2 ^ Fintype.card ι) ^ h * 2 ^ (k * Fintype.card ι) := Nat.mul_le_mul_right _ h1
    _ = (2 ^ t - 1) * ((1 + 2 * Fintype.card ι ^ 2 * t) ^ Fintype.card ι
          * 2 ^ (k * Fintype.card ι) * (2 ^ Fintype.card ι) ^ h) := by ring
    _ ≤ (2 ^ t - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)

open Classical in
/-- The tail bound at the threshold, coins indexed by query numbers: the instances refuted
within `t` queries. -/
theorem card_refutes_tie_trunc_le (R k t h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (htk : t ≤ k * Fintype.card ι) (ht : t ≤ h) (S : Strat ι α) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      (S.trunc t).Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card
        * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ t - 1) * Fintype.card ((ι → Fin (2 * R)) × (Fin h → ι → Bool)) := by
  rw [card_instances]
  exact card_refutes_le_pow_height R k t h hR htk ht (S.trunc t) (Strat.trunc_height_le S t)

/-- **The sum of the numbers of queries, coins indexed by query numbers.** `N` coordinates,
integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`, and `h ≤ k N`. For every tree
`S`, the sum `T` over the `M = (2 R) ^ N · (2 ^ N) ^ h` instances `(v, ω)` (rules `tieRule`)
of the number of queries until refutation (capped at `h`) satisfies
`h · M · 2 ^ (k N) ≤ T · 2 ^ (k N) + (2 ^ h - 1 - h) · M`. -/
theorem sum_queriesUntil_tie_ge_pow (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (hh : h ≤ k * Fintype.card ι) (S : Strat ι α) :
    h * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) * 2 ^ (k * Fintype.card ι)
      ≤ (∑ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
          S.queriesUntil (intVal R) (pinHyp R j.1) (tieRule R h j) h)
          * 2 ^ (k * Fintype.card ι)
        + (2 ^ h - 1 - h) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) := by
  have := Strat.sum_queriesUntil_ge_of_tail (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) => pinHyp R j.1)
    (fun j => tieRule R h j) S h (2 ^ (k * Fintype.card ι))
    (fun t ht => card_refutes_tie_trunc_le R k t h hR (ht.le.trans hh) ht.le S)
  rwa [card_instances] at this

/-- **The average number of queries is at least `k N - 1`, coins indexed by query numbers.**
`N` coordinates, integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. For every tree
`S`, the average over the instances `(v, ω)` with `k N` coins (rules `tieRule`) of the number
of queries until refutation, capped at `k N`, is at least `k N - 1`. -/
theorem avg_queries_tie_ge (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (S : Strat ι α) :
    ((k * Fintype.card ι : ℕ) : ℝ) - 1 ≤
      (∑ j : (ι → Fin (2 * R)) × (Fin (k * Fintype.card ι) → ι → Bool),
        (S.queriesUntil (intVal R) (pinHyp R j.1) (tieRule R (k * Fintype.card ι) j)
          (k * Fintype.card ι) : ℝ))
        / Fintype.card ((ι → Fin (2 * R)) × (Fin (k * Fintype.card ι) → ι → Bool)) := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  exact Strat.avg_queriesUntil_ge_of_tail (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Fin (k * Fintype.card ι) → ι → Bool) => pinHyp R j.1)
    (fun j => tieRule R (k * Fintype.card ι) j) S (k * Fintype.card ι)
    (fun t ht => card_refutes_tie_trunc_le R k t _ hR ht.le ht.le S)

/-- **Mixtures of trees: the expected number of queries, coins indexed by query numbers.**
`N` coordinates, integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. For nonnegative
weights on finitely many trees `S k'`, some instance `j = (v, ω)` with `k N` coins has
weighted sum of the numbers of queries until refutation (capped at `k N`) at least `k N - 1`
times the total weight. -/
theorem mixture_avg_queries_tie (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    {K : Type*} [Fintype K] (wt : K → ℝ) (hw : ∀ k', 0 ≤ wt k') (S : K → Strat ι α) :
    ∃ j : (ι → Fin (2 * R)) × (Fin (k * Fintype.card ι) → ι → Bool),
      (((k * Fintype.card ι : ℕ) : ℝ) - 1) * ∑ k', wt k' ≤
        ∑ k', wt k' * ((S k').queriesUntil (intVal R) (pinHyp R j.1)
          (tieRule R (k * Fintype.card ι) j) (k * Fintype.card ι) : ℝ) := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  exact Strat.mixture_queriesUntil_ge (intVal R)
    (fun j : (ι → Fin (2 * R)) × (Fin (k * Fintype.card ι) → ι → Bool) => pinHyp R j.1)
    (fun j => tieRule R (k * Fintype.card ι) j) wt hw S _ (k * Fintype.card ι)
    (fun k' => avg_queries_tie_ge R k hR (S k'))

end Family

end SPLP
