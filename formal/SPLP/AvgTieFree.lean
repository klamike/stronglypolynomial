import Mathlib
import SPLP.AvgCount

/-!
# Instances fixed in advance: a lower bound that holds on average, for trees with few ties

`N` coordinates, integer demands in `[-R, R]`, labels judged with the weak convention
`Hyp.ConsistentAtPos`. The lower bounds of `SPLP/DimLogLower.lean` choose the hypothesis after
seeing the tree. Here the instance is fixed first.

**The family.** An instance is a pair `j = (v, ω)`: a pinned hypothesis
`DimLogLower.pinHyp R v` (`(2 R) ^ N` of them, centre `pinCtr R v`) and `h` label vectors
`ω 0, …, ω (h - 1)` ("coins"). The rule of the instance, `coinRule R h j`, answers query
number `t` at the point `x` by the true direction of the centre in every coordinate farthest
from `x`, and by `ω t` in the other coordinates. There are `(2 R) ^ N · (2 ^ N) ^ h`
instances (`card_instances`).

* `coinRule_consistent`: away from the centre the rule's answer agrees with the hypothesis
  (also in the preprint's convention); `DimLogLower.pinHyp_no_label`: at the centre no label
  vector does. So the rule is consistent wherever some label is, and a run refutes the
  hypothesis exactly when it queries the centre.
* `Strat.TieAtMost k S`: for every query `x` of `S`, every answer `z` and every point `y ≠ x`
  queried later below the child `z` and for which `z` is a possible answer at `x`
  (`Points y x z`), at most `k` coordinates of `y` are farthest from `x`. For `k = 1` no later
  query ties with an earlier one. It is a condition on the query points of the tree only.
* `card_refutes_le_tieFree`: a tree of height at most `h` with `TieAtMost 1` refutes at most
  `(2 ^ h - 1) · (2 ^ N) ^ h` instances, a fraction `(2 ^ h - 1) / (2 R) ^ N` of the family.
* `card_refutes_le_ties`: with `TieAtMost k`: the number `r` of refuted instances
  satisfies `r · (2 ^ k - 1) + (2 ^ N) ^ h ≤ (2 ^ k) ^ h · (2 ^ N) ^ h`.
* `Strat.tieAtMost_card`, `card_refutes_le_all`: every tree has `TieAtMost N`; so for every
  tree of height at most `h`, `r · (2 ^ N - 1) + (2 ^ N) ^ h ≤ (2 ^ N) ^ h · (2 ^ N) ^ h`.
* `card_fails_ge_tieFree`: on all but `(2 ^ h - 1) · (2 ^ N) ^ h` instances the run of a
  tie-free tree is a branch that agrees with the hypothesis and its result misses a demand.
* `mixture_lower_tieFree`: for nonnegative weights on finitely many tie-free trees of height
  at most `h` there is an instance that is refuted by trees of total weight at most
  `(2 ^ h - 1) / (2 R) ^ N` times the total weight.
* Witnesses: `tieAtMost_probe_then_hit` (a tree with `TieAtMost 1` that queries a centre after
  another point) and `card_refutes_single` (one query at a centre refutes `(2 ^ N) ^ 1`
  instances of the family with `h = 1`, so the bound is attained for `h = 1`).

* `cornerTree_refutes`: the tie hypothesis cannot be dropped. For `R = 1` the tree
  `cornerTree` of height `2` (the origin, then the point named by the answer) refutes every
  instance, for every `N`.

What is **not** proved for this rule: any bound better than `card_refutes_le_all` for trees
whose queries tie. `SPLP/AvgLower.lean` has a bound for every tree, for a rule whose coins
respect ties (`tieRule`), with the factor `(1 + 2 N² h) ^ N` in place of exactness.
-/

namespace SPLP

open Finset

variable {ι α : Type*}

namespace DimLogLower

open Classical in
/-- The answer at `x` for the centre `m` and the coin `w`: the true direction of `m` in every
coordinate farthest from `x`, and `w` in the other coordinates. -/
noncomputable def coinAns (m x : ι → ℝ) (w : ι → Bool) : ι → Bool :=
  fun i => if IsMax m x i then decide (x i < m i) else w i

/-- Away from the centre the answer points to the centre in every farthest coordinate. -/
theorem coinAns_points (m x : ι → ℝ) (w : ι → Bool) (h : m ≠ x) :
    Points m x (coinAns m x w) := by
  intro i hi
  have hne : m i ≠ x i := by
    intro he
    apply h
    funext j
    have := hi j
    rw [he, sub_self, abs_zero] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  have hz : coinAns m x w i = decide (x i < m i) := by simp [coinAns, hi]
  rw [hz]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ⟨by simp [not_lt.2 hlt.le], hlt⟩
  · exact Or.inl ⟨by simp [hgt], hgt⟩

/-- At most `2 ^ k` coins produce a given answer when `k` coordinates are farthest. -/
theorem ncard_coinAns_le [Finite ι] (m x : ι → ℝ) (z : ι → Bool) :
    Set.ncard {w : ι → Bool | coinAns m x w = z} ≤ 2 ^ Set.ncard {i | IsMax m x i} := by
  classical
  have h1 : Set.ncard {w : ι → Bool | coinAns m x w = z}
      ≤ (Set.univ : Set ({i // IsMax m x i} → Bool)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun w i => w i.1) (fun _ _ => Set.mem_univ _) ?_
      Set.finite_univ
    intro w hw w' hw' hww'
    funext i
    by_cases hi : IsMax m x i
    · exact congrFun hww' ⟨i, hi⟩
    · have e1 : coinAns m x w i = w i := by simp [coinAns, hi]
      have e2 : coinAns m x w' i = w' i := by simp [coinAns, hi]
      have hw1 : coinAns m x w = z := hw
      have hw2 : coinAns m x w' = z := hw'
      rw [← e1, ← e2, hw1, hw2]
  refine h1.trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rfl

end DimLogLower

open DimLogLower

namespace Strat

/-- For every query `x` of the tree, every answer `z` and every point `y ≠ x` that is queried
below the child `z` and is still possible after the answer `z` (`Points y x z`), at most `k`
coordinates of `y` are farthest from `x`. -/
def TieAtMost (k : ℕ) : Strat ι α → Prop
  | .done _ => True
  | .ask x next => ∀ z, (∀ y ∈ (next z).Queries, y ≠ x → Points y x z →
      Set.ncard {i | IsMax y x i} ≤ k) ∧ TieAtMost k (next z)

/-- Every tree on `N` coordinates has `TieAtMost N`. -/
theorem tieAtMost_card [Fintype ι] (S : Strat ι α) : S.TieAtMost (Fintype.card ι) := by
  induction S with
  | done a => exact trivial
  | ask x next ih =>
    exact fun z => ⟨fun y _ _ _ => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le, ih z⟩

theorem TieAtMost.mono {k k' : ℕ} (hk : k ≤ k') {S : Strat ι α} (h : S.TieAtMost k) :
    S.TieAtMost k' := by
  induction S with
  | done a => exact trivial
  | ask x next ih =>
    exact fun z => ⟨fun y hy hne hp => ((h z).1 y hy hne hp).trans hk, ih z (h z).2⟩

/-- `TieAtMost k` bounds the multiplicity of the coin answers by `2 ^ k`, for any family of
centres. -/
theorem TieAtMost.mult [Finite ι] {κ : Type*} (pts : κ → ι → ℝ) {k : ℕ} {S : Strat ι α}
    (h : S.TieAtMost k) : S.Mult pts (fun c => coinAns (pts c)) (2 ^ k) := by
  induction S with
  | done a => exact trivial
  | ask x next ih =>
    refine fun z => ⟨fun c hc hq => ?_, ih z (h z).2⟩
    by_cases hp : Points (pts c) x z
    · exact (ncard_coinAns_le (pts c) x z).trans
        (Nat.pow_le_pow_right (by norm_num) ((h z).1 _ hq hc hp))
    · have he : {w : ι → Bool | coinAns (pts c) x w = z} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun w hw => hp ?_
        have hw' : coinAns (pts c) x w = z := hw
        exact hw' ▸ coinAns_points (pts c) x w hc
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _

end Strat

section Family

variable [Fintype ι] [DecidableEq ι]

/-- The rule of the instance `j = (v, ω)`: query number `t < h` at `x` is answered by the true
direction of the centre `pinCtr R v` in the coordinates farthest from `x` and by the coin
`ω t` in the other coordinates. -/
noncomputable def coinRule (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) :
    ℕ → (ι → ℝ) → (ι → Bool) :=
  Strat.coinsRule (coinAns (pinCtr R j.1)) (fun _ => true) h j.2

/-- The family has `(2 R) ^ N · (2 ^ N) ^ h` instances. -/
theorem card_instances (R h : ℕ) :
    Fintype.card ((ι → Fin (2 * R)) × (Fin h → ι → Bool)) =
      (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- **The rule is honest.** Away from the centre its answer agrees with the hypothesis, also
in the preprint's convention. (At the centre no label vector does:
`DimLogLower.pinHyp_no_label`.) -/
theorem coinRule_consistent (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool)) (t : ℕ)
    (x : ι → ℝ) (hx : pinCtr R j.1 ≠ x) :
    (pinHyp R j.1).ConsistentAt (intVal R) x (coinRule R h j t x) :=
  pinHyp_consistent_of_points R j.1 x _ (coinAns_points _ _ _ hx)

/-- A run that refutes the instance queries its centre. -/
theorem hits_of_refutes (R h : ℕ) (j : (ι → Fin (2 * R)) × (Fin h → ι → Bool))
    (S : Strat ι α) (hS : S.height ≤ h)
    (hr : S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)) :
    Strat.Hits (coinAns (pinCtr R j.1)) (pinCtr R j.1) S h j.2 := by
  obtain ⟨e, he, hne⟩ := hr
  refine Strat.hits_of_run_mem _ (fun _ => true) _ S h j.2 hS e he ?_
  by_contra hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  have ha := Strat.run_answer _ 0 S k e hk
  apply hne
  rw [ha]
  exact (coinRule_consistent R h j (0 + k) e.1 (Ne.symm hx)).pos

open Classical in
/-- The number of refuted instances is at most the count of `Strat.card_hits_le`. -/
theorem card_refutes_le_hitBound (R h k : ℕ) (S : Strat ι α) (hS : S.height ≤ h)
    (hfree : S.TieAtMost k) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card
      ≤ hitBound (2 ^ Fintype.card ι) (2 ^ Fintype.card ι) (2 ^ k) h := by
  have hcount := Strat.card_hits_le (pinCtr (ι := ι) R) (pinCtr_injective R)
    (fun v => coinAns (pinCtr R v)) (2 ^ k) S (hfree.mult _) h
  rw [Fintype.card_fun, Fintype.card_bool] at hcount
  refine le_trans (Finset.card_le_card ?_) hcount
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hits_of_refutes R h j S hS hj.2⟩

open Classical in
/-- **Trees whose queries tie in at most `k` coordinates.** `N` coordinates, integer demands
in `[-R, R]`. A tree of height at most `h` with `TieAtMost k` refutes `r` of the
`(2 R) ^ N · (2 ^ N) ^ h` instances, where
`r · (2 ^ k - 1) + (2 ^ N) ^ h ≤ (2 ^ k) ^ h · (2 ^ N) ^ h`. -/
theorem card_refutes_le_ties (R h k : ℕ) (S : Strat ι α) (hS : S.height ≤ h)
    (hfree : S.TieAtMost k) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card * (2 ^ k - 1)
      + (2 ^ Fintype.card ι) ^ h ≤ (2 ^ k) ^ h * (2 ^ Fintype.card ι) ^ h := by
  have h1 := card_refutes_le_hitBound R h k S hS hfree
  have h2 := hitBound_closed (2 ^ Fintype.card ι) (2 ^ k - 1) h
  have h3 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [h3] at h2
  rw [← h2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _

open Classical in
/-- **Tie-free trees.** `N` coordinates, integer demands in `[-R, R]`. A tree of height at
most `h` none of whose queries ties with an earlier query on its branch (`TieAtMost 1`)
refutes at most `(2 ^ h - 1) · (2 ^ N) ^ h` of the `(2 R) ^ N · (2 ^ N) ^ h` instances
`(v, ω)`: a fraction `(2 ^ h - 1) / (2 R) ^ N`. -/
theorem card_refutes_le_tieFree (R h : ℕ) (S : Strat ι α) (hS : S.height ≤ h)
    (hfree : S.TieAtMost 1) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card
      ≤ (2 ^ h - 1) * (2 ^ Fintype.card ι) ^ h := by
  have h1 := card_refutes_le_ties R h 1 S hS hfree
  simp only [pow_one, Nat.add_one_sub_one, mul_one] at h1
  rw [Nat.sub_mul, one_mul]
  exact Nat.le_sub_of_add_le h1

open Classical in
/-- **All trees.** `N` coordinates, integer demands in `[-R, R]`. Every tree of height at most
`h` refutes `r` of the `(2 R) ^ N · (2 ^ N) ^ h` instances, where
`r · (2 ^ N - 1) + (2 ^ N) ^ h ≤ (2 ^ N) ^ h · (2 ^ N) ^ h`. (This is the count of the nodes
of the tree.) -/
theorem card_refutes_le_all (R h : ℕ) (S : Strat ι α) (hS : S.height ≤ h) :
    (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card * (2 ^ Fintype.card ι - 1)
      + (2 ^ Fintype.card ι) ^ h ≤ (2 ^ Fintype.card ι) ^ h * (2 ^ Fintype.card ι) ^ h :=
  card_refutes_le_ties R h (Fintype.card ι) S hS S.tieAtMost_card

open Classical in
/-- **Where a tie-free tree fails.** On all but `(2 ^ h - 1) · (2 ^ N) ^ h` of the
`(2 R) ^ N · (2 ^ N) ^ h` instances, the run of a tie-free tree of height at most `h` is a
branch all of whose answers agree with the hypothesis of the instance, and its result misses a
demand of that hypothesis. -/
theorem card_fails_ge_tieFree (R h : ℕ) (S : Strat ι (ι → ℝ)) (hS : S.height ≤ h)
    (hfree : S.TieAtMost 1) :
    (2 * R) ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ h ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (coinRule R h j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (coinRule R h j) 0).2 s).card
      + (2 ^ h - 1) * (2 ^ Fintype.card ι) ^ h := by
  have h1 := card_refutes_le_tieFree R h S hS hfree
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((ι → Fin (2 * R)) × (Fin h → ι → Bool))))
    (fun j => S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j))
  rw [Finset.card_univ, card_instances] at h2
  have h3 : (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      ¬ S.Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        S.Reaches (fun p z => (pinHyp R j.1).ConsistentAtPos (intVal R) p z)
          (S.run (coinRule R h j) 0).2 ∧
        ¬ ∀ s ∈ (pinHyp R j.1).S,
          intVal R ((pinHyp R j.1).a s) ≤ sp (S.run (coinRule R h j) 0).2 s).card := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, Strat.misses_of_not_refutes (intVal R) (pinHyp R j.1) (pinHyp_infeasible R j.1)
      (coinRule R h j) S hj.2⟩
  omega

open Classical in
/-- **Mixtures of tie-free trees.** Let `S k` (`k` in a finite type) be tie-free trees of
height at most `h` with nonnegative weights `wt k`, and `R ≥ 1`. Some instance `j` is refuted
only by trees of total weight at most `(2 ^ h - 1) / (2 R) ^ N` times the total weight:
`(∑ over the trees that refute j, wt k) · (2 R) ^ N ≤ (2 ^ h - 1) · ∑ k, wt k`. -/
theorem mixture_lower_tieFree (R h : ℕ) (hR : 0 < R) {K : Type*} [Fintype K] (wt : K → ℝ)
    (hw : ∀ k, 0 ≤ wt k) (S : K → Strat ι α) (hS : ∀ k, (S k).height ≤ h)
    (hfree : ∀ k, (S k).TieAtMost 1) :
    ∃ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
      (∑ k ∈ univ.filter (fun k => (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)),
        wt k) * ((2 * R : ℝ)) ^ Fintype.card ι ≤ (2 ^ h - 1) * ∑ k, wt k := by
  set q : ℝ := ((2 : ℝ) ^ Fintype.card ι) ^ h with hq
  have hq0 : 0 < q := by positivity
  -- the count for each tree, in the reals
  have hcard : ∀ k, ((univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card : ℝ) ≤ (2 ^ h - 1) * q := by
    intro k
    have h1 := card_refutes_le_ties R h 1 (S k) (hS k) (hfree k)
    simp only [pow_one, Nat.add_one_sub_one, mul_one] at h1
    have h2 : ((univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
        (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card : ℝ)
        + q ≤ 2 ^ h * q := by
      rw [hq]
      exact_mod_cast h1
    linarith
  -- double counting
  have hsum : ∑ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
      (∑ k ∈ univ.filter (fun k => (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)),
        wt k) ≤ (2 ^ h - 1) * q * ∑ k, wt k := by
    have e1 : ∑ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
        (∑ k ∈ univ.filter (fun k => (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)),
          wt k) = ∑ k, wt k * ((univ.filter fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
            (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)).card : ℝ) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcard k) (hw k)
  have : Nonempty (Fin (2 * R)) := ⟨⟨0, by omega⟩⟩
  have hne : (univ : Finset ((ι → Fin (2 * R)) × (Fin h → ι → Bool))).Nonempty :=
    Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne
    (f := fun j : (ι → Fin (2 * R)) × (Fin h → ι → Bool) =>
      (∑ k ∈ univ.filter (fun k => (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)),
        wt k) * ((2 * R : ℝ)) ^ Fintype.card ι)
    (g := fun _ => (2 ^ h - 1) * ∑ k, wt k) (by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, card_instances, nsmul_eq_mul]
      push_cast
      have hR' : (0 : ℝ) ≤ (2 * (R : ℝ)) ^ Fintype.card ι := by positivity
      calc (∑ j : (ι → Fin (2 * R)) × (Fin h → ι → Bool),
            (∑ k ∈ univ.filter
              (fun k => (S k).Refutes (intVal R) (pinHyp R j.1) (coinRule R h j)), wt k))
            * (2 * (R : ℝ)) ^ Fintype.card ι
          ≤ ((2 ^ h - 1) * q * ∑ k, wt k) * (2 * (R : ℝ)) ^ Fintype.card ι :=
            mul_le_mul_of_nonneg_right hsum hR'
        _ = (2 * (R : ℝ)) ^ Fintype.card ι * ((2 : ℝ) ^ Fintype.card ι) ^ h
              * ((2 ^ h - 1) * ∑ k, wt k) := by rw [hq]; ring)
  exact ⟨j, hj⟩

/-! ### Witnesses -/

omit [Fintype ι] [Nonempty ι] in
/-- A tree with `TieAtMost 1` that queries a centre after another point: first the centre
moved by `1` in one coordinate, then the centre itself. -/
theorem tieAtMost_probe_then_hit (R : ℕ) (v : ι → Fin (2 * R)) (i₀ : ι) (a : α) :
    (Strat.ask (Function.update (pinCtr R v) i₀ (pinCtr R v i₀ + 1))
      (fun _ => Strat.ask (pinCtr R v) (fun _ => .done a)) : Strat ι α).TieAtMost 1 := by
  intro z
  refine ⟨fun y hy _ _ => ?_, fun z' => ⟨fun y hy => ?_, trivial⟩⟩
  · have hy' : y = pinCtr R v := by
      simpa [Strat.Queries] using hy
    subst hy'
    have hsub : {i | IsMax (pinCtr R v) (Function.update (pinCtr R v) i₀ (pinCtr R v i₀ + 1)) i}
        ⊆ {i₀} := by
      intro i hi
      by_contra hne
      have hne' : i ≠ i₀ := hne
      have := hi i₀
      rw [Function.update_of_ne hne', Function.update_self] at this
      norm_num at this
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
  · simp [Strat.Queries] at hy

open Classical in
/-- **The bound is attained for `h = 1`.** One query at the centre `pinCtr R v` is a tie-free
tree of height `1` that refutes at least `(2 ^ N) ^ 1 = (2 ^ 1 - 1) · (2 ^ N) ^ 1`
instances. -/
theorem card_refutes_single (R : ℕ) (v : ι → Fin (2 * R)) (a : α) :
    (Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).TieAtMost 1 ∧
    (Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).height = 1 ∧
    (2 ^ Fintype.card ι) ^ 1 ≤
      (univ.filter fun j : (ι → Fin (2 * R)) × (Fin 1 → ι → Bool) =>
        (Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).Refutes (intVal R)
          (pinHyp R j.1) (coinRule R 1 j)).card := by
  refine ⟨fun z => ⟨fun y hy => by simp [Strat.Queries] at hy, trivial⟩, by simp [Strat.height],
    ?_⟩
  have hc : Fintype.card (Fin 1 → ι → Bool) = (2 ^ Fintype.card ι) ^ 1 := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hc, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun ω => (v, ω)) (fun ω _ => ?_) (fun ω _ ω' _ h => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Strat.refutes_single R v _ a⟩
  · exact (Prod.mk.inj h).2

end Family

end SPLP

/-! ### Ties cannot be ignored: range `2 R = 2` -/

namespace SPLP

open Finset DimLogLower

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The tree for `R = 1`: ask at the origin, then at the point with coordinates `± 1/2`
given by the answer. -/
noncomputable def cornerTree (a : α) : Strat ι α :=
  .ask (fun _ => 0) fun z => .ask (fun i => if z i then 1 / 2 else -(1 / 2)) fun _ => .done a

omit [Nonempty ι] in
theorem cornerTree_height (a : α) : (cornerTree a : Strat ι α).height = 2 := by
  simp only [cornerTree, Strat.height]
  rw [Finset.sup_const Finset.univ_nonempty, Finset.sup_const Finset.univ_nonempty]

omit [DecidableEq ι] in
/-- **With ties two queries suffice for `R = 1`, whatever `N` is.** Integer demands in
`[-1, 1]`: the tree `cornerTree` of height `2` refutes every instance `(v, ω)` of the family.
At the origin every coordinate of every centre is farthest, so the first answer is the centre.
(For comparison, by `card_refutes_le_tieFree` a tie-free tree of height `2` refutes at most
`3 · (2 ^ N) ^ 2` of the `2 ^ N · (2 ^ N) ^ 2` instances.) -/
theorem cornerTree_refutes (a : α) (j : (ι → Fin (2 * 1)) × (Fin 2 → ι → Bool)) :
    (cornerTree a : Strat ι α).Refutes (intVal 1) (pinHyp 1 j.1) (coinRule 1 2 j) := by
  have hc : ∀ i, pinCtr 1 j.1 i = 1 / 2 ∨ pinCtr 1 j.1 i = -(1 / 2) := by
    intro i
    have hv : ((j.1 i : ℕ) = 0) ∨ ((j.1 i : ℕ) = 1) := by
      have := (j.1 i).2
      omega
    rcases hv with h | h
    · right
      simp only [pinCtr, h]
      norm_num
    · left
      simp only [pinCtr, h]
      norm_num
  have habs : ∀ i, |pinCtr 1 j.1 i - (fun _ : ι => (0 : ℝ)) i| = 1 / 2 := by
    intro i
    rcases hc i with h | h <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]
  have hmax : ∀ i, IsMax (pinCtr 1 j.1) (fun _ => 0) i := fun i k => by
    rw [habs i, habs k]
  have hsecond : (fun i => if coinRule 1 2 j 0 (fun _ => 0) i then (1 / 2 : ℝ) else -(1 / 2))
      = pinCtr 1 j.1 := by
    funext i
    have hz : coinRule 1 2 j 0 (fun _ => 0) i = decide ((0 : ℝ) < pinCtr 1 j.1 i) := by
      simp [coinRule, Strat.coinsRule, coinAns, hmax i]
    rw [hz]
    rcases hc i with h | h <;> rw [h] <;> norm_num
  refine ⟨(pinCtr 1 j.1, coinRule 1 2 j 1 (pinCtr 1 j.1)), ?_, pinHyp_no_label 1 j.1 _⟩
  simp only [cornerTree, Strat.run_ask, hsecond]
  simp

end SPLP
