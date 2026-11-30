import Mathlib
import SPLP.AvgLower
import SPLP.PointTable

/-!
# Instances fixed in advance, with a rule that depends on the query point alone

`N` coordinates, integer demands in `[-R, R]`. In `SPLP/AvgLower.lean` the coins of an
instance are indexed by the number of the query (`tieRule`), so a point asked twice gets two
coins. Here an instance is a hidden hypothesis together with **one fixed label vector at
every point**.

**The family.** `Q` is a finite set of points. An instance is a pair `j = (v, τ)`: a pinned
hypothesis `DimLogLower.pinHyp R v` (`(2 R) ^ N` of them, centre `pinCtr R v`) and a table
`τ : Q → (ι → Bool)` of coins, one per point of `Q`. Its rule `pointRule R Q j` answers a
query at `x ∈ Q` by `DimLogLower.tieAns (pinCtr R v) x (τ x)`, whatever the number of the
query is (outside `Q` the coin is constant). There are `(2 R) ^ N · (2 ^ N) ^ |Q|` instances
(`card_point_instances`). The counting statements below are for trees all of whose queries
lie in `Q`; every tree has such a `Q` (`Strat.exists_queries_subset`).

* `pointRule_consistent`: away from the centre the answer agrees with the hypothesis, also in
  the preprint's convention; at the centre no label vector does
  (`DimLogLower.pinHyp_no_label`). `refutes_point_iff`: so a run refutes the instance exactly
  when it queries the centre.
* `card_refutes_point_le`: **every** tree of height at most `h` with queries in `Q` refutes
  at most `(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ |Q|` instances, the fraction
  `(2 ^ h - 1) ((1 + 2 N² h) / (2 R)) ^ N` of the family: the same fraction as
  `card_refutes_le` for coins indexed by query numbers.
* `card_refutes_point_mul`: for a tree without repeated queries the count is exactly the
  count for coins indexed by query numbers, up to the sizes of the two families.
* `card_refutes_point_le_pow`: if `N² (N k + 1) 2 ^ k ≤ R` and `h ≤ k N`, the number `r` of
  refuted instances satisfies `r · 2 ^ (k N) ≤ (2 ^ h - 1) · (2 R) ^ N (2 ^ N) ^ |Q|`.
* `card_fails_point_ge`: on all other instances the run is a branch whose answers agree with
  the hypothesis and whose result misses a demand.
* `mixture_lower_point`: under the same threshold, for nonnegative weights on finitely many
  trees of height at most `h ≤ k N` **whose queries all lie in the one set `Q`**, some
  instance is refuted only by trees of total weight at most `(2 ^ h - 1) / 2 ^ (k N)` times
  the total weight.
* `exists_light_instance_frac`: the averaging step, with the fraction given as `a / b`.

The proof removes repeated queries (`Strat.dedup`), which changes nothing under a point rule,
and then compares tables indexed by points with coins indexed by query numbers
(`Strat.tableCount_mul`).
-/

namespace SPLP

open Finset DimLogLower

variable {ι α : Type*}

/-- **Averaging, with the fraction `a / b`.** If each of finitely many predicates `P k` holds
for at most the fraction `a / b` of the elements of a nonempty finite type `J`, then for
nonnegative weights some `j` carries weight at most `a / b` of the total. -/
theorem exists_light_instance_frac {J K : Type*} [Fintype J] [Nonempty J] [Fintype K]
    (P : K → J → Prop) (wt : K → ℝ) (hw : ∀ k, 0 ≤ wt k) (a b : ℕ) (hb : 0 < b)
    (hB : ∀ k, open Classical in (univ.filter fun j => P k j).card * b ≤ a * Fintype.card J) :
    ∃ j, open Classical in
      (∑ k ∈ univ.filter (fun k => P k j), wt k) * (b : ℝ) ≤ a * ∑ k, wt k := by
  classical
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, hj⟩ := exists_light_instance P wt hw ((a : ℝ) * Fintype.card J / b) (by
    intro k
    rw [le_div_iff₀ hbR]
    exact_mod_cast hB k)
  refine ⟨j, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hj hbR.le
  have e : (a : ℝ) * Fintype.card J / b * (∑ k, wt k) * b
      = (a * ∑ k, wt k) * Fintype.card J := by
    field_simp
  rw [e] at h1
  have h2 : (∑ k ∈ univ.filter (fun k => P k j), wt k) * (b : ℝ) * Fintype.card J
      ≤ (a * ∑ k, wt k) * Fintype.card J := by linarith
  exact le_of_mul_le_mul_right h2 hJ

/-- The arithmetic of the threshold: if `N² (N k + 1) 2 ^ k ≤ R` and `h ≤ k N` then
`(1 + 2 N² h) ^ N · 2 ^ (k N) ≤ (2 R) ^ N`. -/
theorem threshold_pow_le (N R k h : ℕ) (hN : 1 ≤ N) (hR : N ^ 2 * (N * k + 1) * 2 ^ k ≤ R)
    (hh : h ≤ k * N) : (1 + 2 * N ^ 2 * h) ^ N * 2 ^ (k * N) ≤ (2 * R) ^ N := by
  have hbase : (1 + 2 * N ^ 2 * h) * 2 ^ k ≤ 2 * R := by
    have h2 : 1 + 2 * N ^ 2 * h ≤ 2 * (N ^ 2 * (N * k + 1)) := by
      have h3 : N ^ 2 * h ≤ N ^ 2 * (N * k) :=
        Nat.mul_le_mul_left _ (by rw [mul_comm]; exact hh)
      have h4 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
      nlinarith
    calc (1 + 2 * N ^ 2 * h) * 2 ^ k
        ≤ 2 * (N ^ 2 * (N * k + 1)) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 * (N ^ 2 * (N * k + 1) * 2 ^ k) := by ring
      _ ≤ 2 * R := Nat.mul_le_mul_left _ hR
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left hbase _

section Family

variable [Fintype ι] [DecidableEq ι]

/-- The rule of the instance `j = (v, τ)`: a query at `x ∈ Q` is answered
`tieAns (pinCtr R v) x (τ x)`. It is a function of the query point alone. -/
noncomputable def pointRule (R : ℕ) (Q : Finset (ι → ℝ))
    (j : (ι → Fin (2 * R)) × (Q → ι → Bool)) : (ι → ℝ) → (ι → Bool) :=
  Strat.tableRule (tieAns (pinCtr R j.1)) (fun _ => true) Q j.2

/-- The family has `(2 R) ^ N · (2 ^ N) ^ |Q|` instances. -/
theorem card_point_instances (R : ℕ) (Q : Finset (ι → ℝ)) :
    Fintype.card ((ι → Fin (2 * R)) × (Q → ι → Bool)) =
      (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- **The rule is honest.** Away from the centre its answer agrees with the hypothesis, also
in the preprint's convention. (At the centre no label vector does:
`DimLogLower.pinHyp_no_label`.) -/
theorem pointRule_consistent (R : ℕ) (Q : Finset (ι → ℝ))
    (j : (ι → Fin (2 * R)) × (Q → ι → Bool)) (x : ι → ℝ) (hx : pinCtr R j.1 ≠ x) :
    (pinHyp R j.1).ConsistentAt (intVal R) x (pointRule R Q j x) :=
  pinHyp_consistent_of_points R j.1 x _ (tieAns_points _ _ _ hx)

omit [DecidableEq ι] in
/-- A run under the rule of an instance refutes it exactly when it queries its centre. -/
theorem refutes_point_iff (R : ℕ) (Q : Finset (ι → ℝ))
    (j : (ι → Fin (2 * R)) × (Q → ι → Bool)) (S : Strat ι α) :
    S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j) ↔
      Strat.PHits (pointRule R Q j) (pinCtr R j.1) S := by
  rw [Strat.phits_iff_run _ _ S 0]
  constructor
  · rintro ⟨e, he, hne⟩
    refine ⟨e, he, ?_⟩
    by_contra hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    have ha := Strat.run_answer _ 0 S k e hk
    apply hne
    rw [ha]
    exact (pointRule_consistent R Q j e.1 (Ne.symm hx)).pos
  · rintro ⟨e, he, hm⟩
    refine ⟨e, he, ?_⟩
    rw [hm]
    exact pinHyp_no_label R j.1 _

open Classical in
/-- The refuted instances, sorted by their centre. -/
theorem card_refutes_point_eq (R : ℕ) (Q : Finset (ι → ℝ)) (S : Strat ι α) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card =
      ∑ v : ι → Fin (2 * R),
        Strat.tableCount (tieAns (pinCtr R v)) (fun _ => true) Q (pinCtr R v) S := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Strat.tableCount
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun τ _ => if_congr (refutes_point_iff R Q (v, τ) S) rfl rfl

open Classical in
/-- **Trees without repeated queries: the two families agree exactly.** For a tree `S`
without repeated queries, of height at most `h`, with queries in `Q`: the number of
instances `(v, τ)` (tables on `Q`) that `S` refutes, times `(2 ^ N) ^ h`, is the number of
pairs (centre, sequence of `h` coins) for which `S` queries the centre, times
`(2 ^ N) ^ |Q|`. -/
theorem card_refutes_point_mul (R h : ℕ) (Q : Finset (ι → ℝ)) (S : Strat ι α)
    (hrep : S.NoRepeat) (hS : S.height ≤ h) (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card
        * (2 ^ Fintype.card ι) ^ h =
      (∑ v : ι → Fin (2 * R), Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) S h)
        * (2 ^ Fintype.card ι) ^ Q.card := by
  rw [card_refutes_point_eq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := Strat.tableCount_mul (tieAns (pinCtr R v)) (fun _ => true) Q (pinCtr R v) S hrep hQ
    h hS
  rwa [Fintype.card_fun, Fintype.card_bool] at this

open Classical in
/-- **Every tree, point rules.** `N` coordinates, integer demands in `[-R, R]`, `Q` a finite
set of points. A tree of height at most `h` all of whose queries lie in `Q` refutes at most
`(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ |Q|` of the `(2 R) ^ N · (2 ^ N) ^ |Q|` instances
`(v, τ)` with the rules `pointRule`, which are functions of the query point alone. -/
theorem card_refutes_point_le (R h : ℕ) (Q : Finset (ι → ℝ)) (S : Strat ι α)
    (hS : S.height ≤ h) (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card
      ≤ (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
        * (2 ^ Fintype.card ι) ^ Q.card := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (ι → ℝ)).direction ≤ Fintype.card ι := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hsum := sum_hitCount_tieAns_le (pinCtr (ι := ι) R) (pinCtr_injective R)
    (S.dedup fun _ => none) h (Fintype.card ι) ⊤ hdim Finset.univ
    (fun _ _ => AffineSubspace.mem_top _ _ _)
  have hq : 0 < (2 ^ Fintype.card ι) ^ h := by positivity
  have hmul : (∑ v : ι → Fin (2 * R),
      Strat.tableCount (tieAns (pinCtr R v)) (fun _ => true) Q (pinCtr R v) S)
      * (2 ^ Fintype.card ι) ^ h
      ≤ tieBound (Fintype.card ι) h (Fintype.card ι) * (2 ^ Fintype.card ι) ^ Q.card := by
    rw [Finset.sum_mul]
    calc ∑ v : ι → Fin (2 * R),
          Strat.tableCount (tieAns (pinCtr R v)) (fun _ => true) Q (pinCtr R v) S
            * (2 ^ Fintype.card ι) ^ h
        ≤ ∑ v : ι → Fin (2 * R),
          Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) (S.dedup fun _ => none) h
            * (2 ^ Fintype.card ι) ^ Q.card := by
          refine Finset.sum_le_sum fun v _ => ?_
          have := Strat.tableCount_le_of_queries (tieAns (pinCtr R v)) (fun _ => true) Q
            (pinCtr R v) S hQ h hS
          rwa [Fintype.card_fun, Fintype.card_bool] at this
      _ = (∑ v : ι → Fin (2 * R),
          Strat.hitCount (tieAns (pinCtr R v)) (pinCtr R v) (S.dedup fun _ => none) h)
            * (2 ^ Fintype.card ι) ^ Q.card := by rw [Finset.sum_mul]
      _ ≤ tieBound (Fintype.card ι) h (Fintype.card ι) * (2 ^ Fintype.card ι) ^ Q.card :=
          Nat.mul_le_mul_right _ hsum
  rw [card_refutes_point_eq]
  refine Nat.le_of_mul_le_mul_right (hmul.trans (le_of_eq ?_)) hq
  unfold tieBound
  ring

open Classical in
/-- **Every tree, point rules, at the threshold of the adaptive bound.** `N` coordinates,
integer demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. A tree of height at most
`h ≤ k N` all of whose queries lie in `Q` refutes `r` of the `(2 R) ^ N · (2 ^ N) ^ |Q|`
instances, where `r · 2 ^ (k N) ≤ (2 ^ h - 1) · ((2 R) ^ N · (2 ^ N) ^ |Q|)`: a fraction at
most `(2 ^ h - 1) / 2 ^ (k N)`. -/
theorem card_refutes_point_le_pow (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (hh : h ≤ k * Fintype.card ι) (Q : Finset (ι → ℝ)) (S : Strat ι α) (hS : S.height ≤ h)
    (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card
        * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ h - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card) := by
  have h1 := card_refutes_point_le R h Q S hS hQ
  have hpow := threshold_pow_le (Fintype.card ι) R k h Fintype.card_pos hR hh
  calc (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
        S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card
          * 2 ^ (k * Fintype.card ι)
      ≤ (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
          * (2 ^ Fintype.card ι) ^ Q.card * 2 ^ (k * Fintype.card ι) :=
        Nat.mul_le_mul_right _ h1
    _ = (2 ^ h - 1) * ((1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
          * 2 ^ (k * Fintype.card ι) * (2 ^ Fintype.card ι) ^ Q.card) := by ring
    _ ≤ (2 ^ h - 1) * ((2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)

open Classical in
/-- **Where a tree fails, point rules.** On all but
`(2 ^ h - 1) (1 + 2 N² h) ^ N (2 ^ N) ^ |Q|` of the `(2 R) ^ N · (2 ^ N) ^ |Q|` instances,
the run of a tree of height at most `h` with queries in `Q` is a branch all of whose answers
agree with the hypothesis of the instance, and its result misses a demand of that
hypothesis. -/
theorem card_fails_point_ge (R h : ℕ) (Q : Finset (ι → ℝ)) (S : Strat ι (ι → ℝ))
    (hS : S.height ≤ h) (hQ : S.Queries ⊆ (Q : Set (ι → ℝ))) :
    (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ Q.card ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (fun _ => pointRule R Q j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (fun _ => pointRule R Q j) 0).2 s).card
      + (2 ^ h - 1) * (1 + 2 * Fintype.card ι ^ 2 * h) ^ Fintype.card ι
        * (2 ^ Fintype.card ι) ^ Q.card := by
  have h1 := card_refutes_point_le R h Q S hS hQ
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((ι → Fin (2 * R)) × (Q → ι → Bool))))
    (fun j => S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j))
  rw [Finset.card_univ, card_point_instances] at h2
  have h3 : (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
      ¬ S.Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)).card ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Q → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (fun _ => pointRule R Q j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (fun _ => pointRule R Q j) 0).2 s).card := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, Strat.misses_of_not_refutes (intVal R) (pinHyp R j.1) (pinHyp_infeasible R j.1)
      (fun _ => pointRule R Q j) S hj.2⟩
  omega

open Classical in
/-- **Mixtures of trees, point rules.** `N` coordinates, integer demands in `[-R, R]` with
`N² (N k + 1) 2 ^ k ≤ R`. Let `S k'` (`k'` in a finite type) be trees of height at most
`h ≤ k N`, with nonnegative weights, **all of whose queries lie in one finite set `Q`**. Some
instance `j = (v, τ)` of the family on `Q` is refuted only by trees of total weight at most
`(2 ^ h - 1) / 2 ^ (k N)` times the total weight:
`(∑ over the trees that refute j, wt k') · 2 ^ (k N) ≤ (2 ^ h - 1) · ∑ k', wt k'`. -/
theorem mixture_lower_point (R k h : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (hh : h ≤ k * Fintype.card ι) (Q : Finset (ι → ℝ)) {K : Type*} [Fintype K] (wt : K → ℝ)
    (hw : ∀ k', 0 ≤ wt k') (S : K → Strat ι α) (hS : ∀ k', (S k').height ≤ h)
    (hQ : ∀ k', (S k').Queries ⊆ (Q : Set (ι → ℝ))) :
    ∃ j : (ι → Fin (2 * R)) × (Q → ι → Bool),
      (∑ k' ∈ univ.filter (fun k' =>
        (S k').Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)), wt k')
        * (2 : ℝ) ^ (k * Fintype.card ι) ≤ (2 ^ h - 1) * ∑ k', wt k' := by
  have hRpos : 0 < R := by
    have h1 : 0 < Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    omega
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := exists_light_instance_frac
    (fun k' (j : (ι → Fin (2 * R)) × (Q → ι → Bool)) =>
      (S k').Refutes (intVal R) (pinHyp R j.1) (fun _ => pointRule R Q j)) wt hw
    (2 ^ h - 1) (2 ^ (k * Fintype.card ι)) (by positivity) (fun k' => by
      rw [card_point_instances]
      exact card_refutes_point_le_pow R k h hR hh Q (S k') (hS k') (hQ k'))
  refine ⟨j, ?_⟩
  have h3 : ((2 ^ h - 1 : ℕ) : ℝ) = 2 ^ h - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    norm_num
  rw [← h3]
  exact_mod_cast hj

end Family

end SPLP
