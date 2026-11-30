import Mathlib
import SPLP.AvgTiesCount

/-!
# A lower bound on average: instances fixed in advance, every tree, and mixtures of trees

`N` coordinates, integer demands in `[-R, R]`. The lower bounds of `SPLP/DimLogLower.lean`
choose the hypothesis after seeing the tree. Here a family of instances is fixed first, and
every tree, and every mixture of trees, fails on most of them.

**The family.** An instance is a pair `j = (v, ω)`: a pinned hypothesis
`DimLogLower.pinHyp R v` (`(2 R) ^ N` of them, centre `pinCtr R v`) and `h` coins
`ω 0, …, ω (h - 1) : ι → Bool`. Its rule `tieRule R h j` answers query number `t` at the
point `x` by `DimLogLower.tieAns (pinCtr R v) x (ω t)`: the true direction of the centre in
every coordinate farthest from `x`; in another coordinate the true direction, flipped when
the coin of its distance class is `true`. There are `(2 R) ^ N · (2 ^ N) ^ h` instances
(`card_instances`). The rule depends on the number of the query (through the coin) and on the
query point; it does not depend on the tree.

* `tieRule_consistent`: away from the centre the answer agrees with the hypothesis, also in
  the preprint's convention. At the centre no label vector does
  (`DimLogLower.pinHyp_no_label`). `tieAns_same`: two coordinates at the same distance from
  the query keep their true relative direction in the answer.
* `card_refutes_le`: **every** tree of height at most `h` refutes at most
  `(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ h` instances, the fraction
  `(2 ^ h - 1) ((1 + 2 N² h) / (2 R)) ^ N` of the family.
* `card_refutes_le_pow`: if `N² (N k + 1) 2 ^ k ≤ R` (the threshold of
  `dim_log_lower_sharp_intVal_misses`) and `h ≤ k N`, the refuted fraction is at most
  `(2 ^ h - 1) / 2 ^ (k N)`: the number `r` of refuted instances satisfies
  `r · 2 ^ (k N) ≤ (2 ^ h - 1) · (2 R) ^ N (2 ^ N) ^ h`.
* `card_fails_ge`: on all other instances the run is a branch whose answers agree with the
  hypothesis and whose result misses a demand.
* `mixture_lower`: under the same threshold, for nonnegative weights on finitely many trees
  of height at most `h ≤ k N` some instance is refuted only by trees of total weight at most
  `(2 ^ h - 1) / 2 ^ (k N)` times the total weight. For `h < k N` this is less than half of
  the total weight.
* `exists_unrefuted`: if `(2 ^ h - 1) (1 + 2 N² h) ^ N < (2 R) ^ N`, some hypothesis agrees
  with all answers of a branch of the tree whose result misses a demand. This is the adaptive
  statement, recovered from the count.
* `dim_log_lower_avg_misses_nonneg`, `dim_log_lower_avg_misses`: if
  `N² (N k + 1) 2 ^ k ≤ R`, every tree of height at most `k N` fails in the adaptive sense
  (both label conventions). `dim_log_lower_sharp_intVal_misses` has the same threshold and
  needs `height + 3 ≤ k N`.
* `card_refutes_fin_three`: three coordinates, `R = 1872`: a tree of height at most `11`
  refutes fewer than half of the instances (`r · 2 ^ 12 ≤ (2 ^ 11 - 1) · |family|`).
  `dim_log_lower_fin_three_avg`: there, no tree of height at most `12` solves the problem.
* `tieGeneric_example`: a witness for the predicate `DimLogLower.TieGeneric`.

Not proved here: any matching upper bound. Rules that are functions of the query point alone
are treated in `SPLP/PointRule.lean`, and the average number of queries in
`SPLP/AvgQueries.lean` and `SPLP/AvgQueriesCoins.lean`.
-/

namespace SPLP

open Finset DimLogLower

variable {ι α : Type*}

namespace DimLogLower

/-- Two coordinates at the same distance from the query keep their true relative direction in
the answer. -/
theorem tieAns_same (m x : ι → ℝ) (w : ι → Bool) {i j : ι} (h : SameDist m x i j) :
    xor (tieAns m x w i) (tieAns m x w j) = xor (decide (x i < m i)) (decide (x j < m j)) := by
  classical
  have hE := sameDist_equivalence m x
  have hmax : IsMax m x i ↔ IsMax m x j := by
    unfold SameDist at h
    constructor
    · intro hi k
      rw [← h]
      exact hi k
    · intro hj k
      rw [h]
      exact hj k
  unfold tieAns
  rw [repOf_eq hE h]
  by_cases hi : IsMax m x i
  · have hj := hmax.1 hi
    simp [hi, hj]
  · have hj : ¬ IsMax m x j := fun hj => hi (hmax.2 hj)
    simp only [hi, hj, ↓reduceIte]
    generalize decide (x i < m i) = a
    generalize decide (x j < m j) = b
    generalize w (repOf (SameDist m x) j) = c
    revert a b c
    decide

/-- A witness for `TieGeneric`: in the plane, the point `(1, 2)` lies on no tie hyperplane of
the origin except the trivial ones `tie 0 i i true`, which are the whole plane. -/
theorem tieGeneric_example :
    TieGeneric (⊤ : AffineSubspace ℝ (Fin 2 → ℝ)) (fun _ => 0) ![1, 2] := by
  intro i j s hm
  rw [mem_tie] at hm
  intro c _
  rw [mem_tie]
  fin_cases i <;> fin_cases j <;> cases s <;> simp at hm ⊢ <;> norm_num at hm

end DimLogLower

section Family

variable [Fintype ι] [DecidableEq ι]

/-- The rule of the instance `j = (v, ω)`: query number `t < h` at `x` is answered
`tieAns (pinCtr R v) x (ω t)`. -/
noncomputable def tieRule (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) :
    ℕ → (ι → ℝ) → (ι → Bool) :=
  Strat.coinsRule (tieAns (pinCtr R j.1)) (fun _ => true) h j.2

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- **The rule is honest.** Away from the centre its answer agrees with the hypothesis, also
in the preprint's convention. (At the centre no label vector does:
`DimLogLower.pinHyp_no_label`.) -/
theorem tieRule_consistent (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) (t : ℕ)
    (x : ι → ℝ) (hx : pinCtr R j.1 ≠ x) :
    (pinHyp R j.1).ConsistentAt (intVal R) x (tieRule R h j t x) :=
  pinHyp_consistent_of_points R j.1 x _ (tieAns_points _ _ _ hx)

/-- A run that refutes the instance queries its centre. -/
theorem hits_of_refutes_tie (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool))
    (S : Strat ι α) (hS : S.height ≤ h)
    (hr : S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)) :
    Strat.Hits (tieAns (pinCtr R j.1)) (pinCtr R j.1) S h j.2 := by
  obtain ⟨e, he, hne⟩ := hr
  refine Strat.hits_of_run_mem _ (fun _ => true) _ S h j.2 hS e he ?_
  by_contra hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  have ha := Strat.run_answer _ 0 S k e hk
  apply hne
  rw [ha]
  exact (tieRule_consistent R h j (0 + k) e.1 (Ne.symm hx)).pos

open Classical in
/-- **Every tree.** `N` coordinates, integer demands in `[-R, R]`. A tree of height at most
`h` refutes at most `(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ h` of the
`(2 R) ^ N · (2 ^ N) ^ h` instances `(v, ω)` with the rules `tieRule`. -/
theorem card_refutes_le (R h : ℕ) (S : Strat ι α) (hS : S.height ≤ h) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card
      ≤ (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
        * (2 ^ Fintype.card ι) ^ h := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (ι → ℝ)).direction ≤ Fintype.card ι := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hsum := sum_hitCount_tieAns_le (pinCtr (ι := ι) R) (pinCtr_injective R) S h
    (Fintype.card ι) ⊤ hdim Finset.univ (fun _ _ => AffineSubspace.mem_top _ _ _)
  have hcard : (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      Strat.Hits (tieAns (pinCtr R j.1)) (pinCtr R j.1) S h j.2).card =
      ∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S h := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Strat.hitCount
    rw [Finset.card_filter]
  refine le_trans (Finset.card_le_card ?_) (hcard.le.trans hsum)
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hits_of_refutes_tie R h j S hS hj.2⟩

open Classical in
/-- **Every tree, at the threshold of the adaptive bound.** `N` coordinates, integer demands
in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. A tree of height at most `h ≤ k N` refutes `r` of
the `(2 R) ^ N · (2 ^ N) ^ h` instances, where
`r · 2 ^ (k N) ≤ (2 ^ h - 1) · ((2 R) ^ N · (2 ^ N) ^ h)`: a fraction at most
`(2 ^ h - 1) / 2 ^ (k N)`. -/
theorem card_refutes_le_pow (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (hh : h ≤ k * Fintype.card ι)
    (S : Strat ι α) (hS : S.height ≤ h) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ h - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) := by
  have h1 := card_refutes_le R h S hS
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hbase : (1 + 2 * Fintype.card ι ^ 2 * h) * 2 ^ k ≤ 2 * R := by
    have h2 : 1 + 2 * Fintype.card ι ^ 2 * h
        ≤ 2 * (Fintype.card ι ^ 2 * (Fintype.card ι * k + 1)) := by
      have h3 : Fintype.card ι ^ 2 * h ≤ Fintype.card ι ^ 2 * (Fintype.card ι * k) :=
        Nat.mul_le_mul_left _ (by rw [mul_comm]; exact hh)
      have h4 : 1 ≤ Fintype.card ι ^ 2 := Nat.one_le_pow _ _ hN
      nlinarith
    calc (1 + 2 * Fintype.card ι ^ 2 * h) * 2 ^ k
        ≤ 2 * (Fintype.card ι ^ 2 * (Fintype.card ι * k + 1)) * 2 ^ k :=
          Nat.mul_le_mul_right _ h2
      _ = 2 * (Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k) := by ring
      _ ≤ 2 * R := Nat.mul_le_mul_left _ hR
  have hpow : (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι * 2 ^ (k * Fintype.card ι)
      ≤ (2 * R) ^ Fintype.card ι := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hbase _
  calc (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
          * (2 ^ Fintype.card ι) ^ h * 2 ^ (k * Fintype.card ι) := Nat.mul_le_mul_right _ h1
    _ = (2 ^ h - 1) * ((1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
          * 2 ^ (k * Fintype.card ι) * (2 ^ Fintype.card ι) ^ h) := by ring
    _ ≤ (2 ^ h - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)

open Classical in
/-- **Where a tree fails.** On all but `(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ h` of the
`(2 R) ^ N · (2 ^ N) ^ h` instances, the run of a tree of height at most `h` is a branch all
of whose answers agree with the hypothesis of the instance, and its result misses a demand of
that hypothesis. -/
theorem card_fails_ge (R h : ℕ) (S : Strat ι (ι → ℝ)) (hS : S.height ≤ h) :
    (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (tieRule R h j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (tieRule R h j) 0).2 s).card
      + (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
        * (2 ^ Fintype.card ι) ^ h := by
  have h1 := card_refutes_le R h S hS
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((ι → Fin (2 * R)) × (Fin h → ι → Bool))))
    (fun j => S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j))
  rw [Finset.card_univ, card_instances] at h2
  have h3 : (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      ¬ S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (tieRule R h j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (tieRule R h j) 0).2 s).card := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, Strat.misses_of_not_refutes (intVal R) (pinHyp R j.1) (pinHyp_infeasible R j.1)
      (tieRule R h j) S hj.2⟩
  omega

/-- **The adaptive statement, from the count.** If
`(2 ^ h - 1) (1 + 2 N² h) ^ N < (2 R) ^ N`, a tree of height at most `h` has a branch all of
whose answers agree (weak convention) with an infeasible pinned hypothesis, and its result
misses a demand of it. -/
theorem exists_unrefuted (R h : ℕ) (S : Strat ι (ι → ℝ)) (hS : S.height ≤ h)
    (hlt : (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
      < (2 * R) ^ Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  classical
  have h1 := card_fails_ge R h S hS
  have hq : 0 < (2 ^ Fintype.card ι) ^ h := by positivity
  have h2 : (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
      * (2 ^ Fintype.card ι) ^ h < (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h :=
    Nat.mul_lt_mul_of_pos_right hlt hq
  have hpos : 0 < (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (tieRule R h j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (tieRule R h j) 0).2 s).card := by
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  exact ⟨pinHyp R j.1, _, (Finset.mem_filter.1 hj).2⟩

/-- At the threshold of the adaptive bound, a tree of height at most `h ≤ k N` leaves some
instance unrefuted. -/
theorem exists_not_refuted (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (hh : h ≤ k * Fintype.card ι)
    (S : Strat ι α) (hS : S.height ≤ h) :
    ∃ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
      ¬ S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j) := by
  classical
  by_contra hall
  have hall' : ∀ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j) := by
    intro j
    by_contra hj
    exact hall ⟨j, hj⟩
  have h1 := card_refutes_le_pow R k h hR hh S hS
  have hfull : (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)) = univ :=
    Finset.filter_true_of_mem fun j _ => hall' j
  rw [hfull, Finset.card_univ, card_instances] at h1
  have hRpos : 0 < R := by
    have h2 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have hJ : 0 < (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h := by positivity
  have h3 : 2 ^ (k * Fintype.card ι) ≤ 2 ^ h - 1 := by
    rw [mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 hJ
  have h4 : 2 ^ h ≤ 2 ^ (k * Fintype.card ι) := Nat.pow_le_pow_right (by norm_num) hh
  have h5 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

omit [DecidableEq ι] in
/-- On an instance that the run does not refute, every answer of the run agrees with the
hypothesis in the preprint's convention. -/
theorem reaches_consistentAt_of_not_refutes (R h : ℕ)
    (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) (S : Strat ι α)
    (hnr : ¬ S.Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)) :
    S.Reaches (fun p z => (pinHyp R j.1).ConsistentAt (intVal R) p z)
      (S.run (tieRule R h j) 0).2 := by
  refine Strat.reaches_run _ 0 S fun e he => ?_
  have hx : pinCtr R j.1 ≠ e.1 := by
    intro hx
    refine hnr ⟨e, he, ?_⟩
    rw [← hx]
    exact pinHyp_no_label R j.1 _
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  rw [Strat.run_answer _ 0 S k e hk]
  exact tieRule_consistent R h j (0 + k) e.1 hx

/-- **More than `N k` queries for `R ≥ N² (N k + 1) 2 ^ k`, in the preprint's convention.**
`N` coordinates, integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. Every decision
tree of height at most `k N` has a branch all of whose answers agree (convention
`Hyp.ConsistentAt`) with a hypothesis, and whose result misses a demand of it. Same threshold
as `dim_log_lower_sharp_intVal_misses_nonneg`, which needs `height + 3 ≤ k N`. -/
theorem dim_log_lower_avg_misses_nonneg (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨j, hj⟩ := exists_not_refuted R k (k * Fintype.card ι) hR le_rfl S hS
  exact ⟨pinHyp R j.1, _, reaches_consistentAt_of_not_refutes R _ j S hj,
    not_meets_of_infeasible (intVal R) _ (pinHyp_infeasible R j.1) _⟩

/-- `dim_log_lower_avg_misses_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem dim_log_lower_avg_misses (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := dim_log_lower_avg_misses_nonneg R k hR S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

end Family

/-- **Averaging.** If each of finitely many predicates `P k` holds for at most `B` of the
elements of a nonempty finite type `J`, then for nonnegative weights some `j` carries weight
at most `B / |J|` of the total: `(∑ over k with P k j, wt k) · |J| ≤ B · ∑ k, wt k`. -/
theorem exists_light_instance {J K : Type*} [Fintype J] [Nonempty J] [Fintype K]
    (P : K → J → Prop) (wt : K → ℝ) (hw : ∀ k, 0 ≤ wt k) (B : ℝ)
    (hB : ∀ k, open Classical in ((univ.filter fun j => P k j).card : ℝ) ≤ B) :
    ∃ j, open Classical in
      (∑ k ∈ univ.filter (fun k => P k j), wt k) * Fintype.card J ≤ B * ∑ k, wt k := by
  classical
  have hsum : ∑ j : J, (∑ k ∈ univ.filter (fun k => P k j), wt k) ≤ B * ∑ k, wt k := by
    have e1 : ∑ j : J, (∑ k ∈ univ.filter (fun k => P k j), wt k)
        = ∑ k, wt k * ((univ.filter fun j => P k j).card : ℝ) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB k) (hw k)
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := J))
    (f := fun j : J => (∑ k ∈ univ.filter (fun k => P k j), wt k) * Fintype.card J)
    (g := fun _ => B * ∑ k, wt k) (by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  exact ⟨j, hj⟩

section Mixture

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- **Mixtures of trees.** `N` coordinates, integer demands in `[-R, R]` with
`N² (N k + 1) 2 ^ k ≤ R`. Let `S k'` (`k'` in a finite type) be trees of height at most
`h ≤ k N` with nonnegative weights. Some instance `j` is refuted only by trees of total
weight at most `(2 ^ h - 1) / 2 ^ (k N)` times the total weight:
`(∑ over the trees that refute j, wt k') · 2 ^ (k N) ≤ (2 ^ h - 1) · ∑ k', wt k'`. -/
theorem mixture_lower (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (hh : h ≤ k * Fintype.card ι)
    {K : Type*} [Fintype K] (wt : K → ℝ) (hw : ∀ k', 0 ≤ wt k') (S : K → Strat ι α)
    (hS : ∀ k', (S k').height ≤ h) :
    ∃ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
      (∑ k' ∈ univ.filter (fun k' => (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)),
        wt k') * (2 : ℝ) ^ (k * Fintype.card ι) ≤ (2 ^ h - 1) * ∑ k', wt k' := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  set M : ℝ := (((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by
    rw [hM]
    exact_mod_cast (by positivity : 0 < (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h)
  have hB : ∀ k', ((univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card : ℝ)
      ≤ (2 ^ h - 1) * M / 2 ^ (k * Fintype.card ι) := by
    intro k'
    have h1 := card_refutes_le_pow R k h hR hh (S k') (hS k')
    have h2 : ((univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)).card : ℝ)
        * 2 ^ (k * Fintype.card ι) ≤ (2 ^ h - 1) * M := by
      have h3 : ((2 ^ h - 1 : ℕ) : ℝ) = 2 ^ h - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        norm_num
      rw [hM, ← h3]
      exact_mod_cast h1
    rw [le_div_iff₀ (by positivity)]
    exact h2
  obtain ⟨j, hj⟩ := exists_light_instance
    (fun k' (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) =>
      (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)) wt hw _ hB
  refine ⟨j, ?_⟩
  rw [card_instances] at hj
  have hj' : (∑ k' ∈ univ.filter
      (fun k' => (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)), wt k') * M
      ≤ (2 ^ h - 1) * M / 2 ^ (k * Fintype.card ι) * ∑ k', wt k' := hj
  have hpos : (0 : ℝ) < 2 ^ (k * Fintype.card ι) := by positivity
  have h4 : (∑ k' ∈ univ.filter
      (fun k' => (S k').Refutes (intVal R) (pinHyp R j.1) (tieRule R h j)), wt k')
      * 2 ^ (k * Fintype.card ι) * M ≤ ((2 ^ h - 1) * ∑ k', wt k') * M := by
    have h5 := mul_le_mul_of_nonneg_right hj' hpos.le
    have e : (2 ^ h - 1) * M / 2 ^ (k * Fintype.card ι) * (∑ k', wt k')
        * 2 ^ (k * Fintype.card ι) = ((2 ^ h - 1) * ∑ k', wt k') * M := by
      field_simp
    rw [e] at h5
    linarith
  exact le_of_mul_le_mul_right h4 hMpos

end Mixture

open Classical in
/-- An instance of `card_refutes_le_pow`: three coordinates, integer demands in
`[-1872, 1872]` (`1872 = 3² · 13 · 2⁴`). A tree of height at most `11` refutes `r` of the
instances with `r · 2 ^ 12 ≤ (2 ^ 11 - 1) · ((2 · 1872) ^ 3 · (2 ^ 3) ^ 11)`: fewer than
half. (`dim_log_lower_fin_three`: a tree of height at most `9` fails on some hypothesis.) -/
theorem card_refutes_fin_three (S : Strat (Fin 3) α) (hS : S.height ≤ 11) :
    (univ.filter fun j : (Fin 3 → Fin (2 * 1872)) × (Fin 11 → Fin 3 → Bool) =>
      S.Refutes (intVal 1872) (pinHyp 1872 j.1) (tieRule 1872 11 j)).card * 2 ^ 12
      ≤ (2 ^ 11 - 1) * ((2 * 1872) ^ 3 * (2 ^ 3) ^ 11) := by
  have h := card_refutes_le_pow (ι := Fin 3) 1872 4 11 (by simp) (by simp) S hS
  simpa using h

/-- An instance of `dim_log_lower_avg_misses`: three coordinates, integer demands in
`[-1872, 1872]`: no decision tree of height at most 12 solves the price problem
(`dim_log_lower_fin_three` has height at most 9). -/
theorem dim_log_lower_fin_three_avg (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 12) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 1872 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 1872) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 1872 (H.a s) ≤ sp x s :=
  dim_log_lower_avg_misses 1872 4 (by simp) S (by simp only [Fintype.card_fin]; omega)

end SPLP
