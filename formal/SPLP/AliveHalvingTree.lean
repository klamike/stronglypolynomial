import Mathlib
import SPLP.AliveMedian
import SPLP.TargetHalving

/-!
# Halving over points with queries that are still possible

`SPLP/PinnedHalving.lean` refutes the pinned hypotheses by halving: the query minimizes the
sum of the max-norm distances to the points still in play. `SPLP/AliveMedian.lean` shows that
such a minimizer can be chosen among the points that agree with all earlier answers. Here the
two are put together into a tree. Labels are judged with the weak convention.

* `aliveHalve pick n tr A`: ask at `pick tr A`, keep the points of `A` that agree with the
  answer, append the answer to the list `tr`, at most `n` times; stop when `A` is empty.
* `alive_halving_tree`: for every finite set `P` of points with fewer than `2 ^ n` elements
  there is a tree of height at most `n` such that (1) on every branch every query agrees, as a
  pinned hypothesis, with all earlier answers of the branch, and (2) no point of `P` agrees,
  as a pinned hypothesis, with all answers of a branch.
* `alive_points_refuter`: integer `R ≤ 2 ^ k`, `N` coordinates. A tree of height at most
  `N (k + 1) + 2` with property (1) such that no point all of whose coordinates are integers
  of absolute value below `R`, and no point all of whose coordinates are half-odd of absolute
  value below `R`, agrees with all answers of a branch. The height is the one of
  `points_halving_refuter`, which has no condition on the queries.
* `alive_grid_refuter`: the same with height `N (k + 3) + 1` for all half-integral points of
  `[-R, R]^N`.

`PickHalves` is the property of the rule that chooses the query; `exists_pickHalves` shows
that a rule with this property exists.

Not proved: that these trees refute any hypothesis that is not a point.
`SPLP/AliveNoConfine.lean` shows that no tree confines the real points that agree with a
branch.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- The halving tree with a list of earlier answers: ask at `pick tr A`, keep the points of
`A` that agree with the answer, at most `n` times; stop when no point is left. -/
noncomputable def aliveHalve
    (pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ) :
    ℕ → List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → Strat ι Unit
  | 0, _, _ => .done ()
  | n + 1, tr, A =>
    if A = ∅ then .done ()
    else .ask (pick tr A) (fun z => aliveHalve pick n (tr ++ [(pick tr A, z)])
      (A.filter fun y => (pinAt y).ConsistentAtPos id (pick tr A) z))

open Classical in
/-- What the rule `pick` has to deliver: on a list of answers whose queries agree with the
earlier answers, and a nonempty set of points that agree with all of them, a query that
agrees with all answers and at which every answer keeps at most half of the points. -/
def PickHalves (pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (tr : List ((ι → ℝ) × (ι → Bool))) (A : Finset (ι → ℝ)),
    (tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) → A.Nonempty →
    (∀ y ∈ A, ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) →
    (∀ a ∈ tr, (pinAt (pick tr A)).ConsistentAtPos id a.1 a.2) ∧
      ∀ z : ι → Bool,
        2 * (A.filter fun y => (pinAt y).ConsistentAtPos id (pick tr A) z).card ≤ A.card

/-- A rule with the property `PickHalves` exists (`exists_alive_halving`). -/
theorem exists_pickHalves :
    ∃ pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ, PickHalves pick := by
  classical
  refine ⟨fun tr A => Classical.epsilon fun q : ι → ℝ =>
    (∀ a ∈ tr, (pinAt q).ConsistentAtPos id a.1 a.2) ∧
      ∀ z : ι → Bool,
        2 * (A.filter fun y => (pinAt y).ConsistentAtPos id q z).card ≤ A.card, ?_⟩
  intro tr A halive hA hagree
  exact Classical.epsilon_spec (exists_alive_halving tr halive A hA hagree)

theorem aliveHalve_height (pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ) :
    ∀ n tr A, (aliveHalve pick n tr A).height ≤ n := by
  intro n
  induction n with
  | zero => intro tr A; simp [aliveHalve, Strat.height]
  | succ n ih =>
    intro tr A
    rw [aliveHalve]
    split_ifs
    · simp [Strat.height]
    · simp only [Strat.height]
      exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih _ _)

/-- On every branch of the tree every query agrees with all earlier answers. -/
theorem aliveHalve_alive (pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ)
    (hpick : PickHalves pick) :
    ∀ n (tr : List ((ι → ℝ) × (ι → Bool))) (A : Finset (ι → ℝ)),
      (tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) →
      (∀ y ∈ A, ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) →
      ∀ tr' u, (aliveHalve pick n tr A).Trace tr' u →
        (tr ++ tr').Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2 := by
  classical
  intro n
  induction n with
  | zero =>
    intro tr A halive _ tr' u h
    rw [aliveHalve, Strat.trace_done_iff] at h
    rw [h.1, List.append_nil]
    exact halive
  | succ n ih =>
    intro tr A halive hagree tr' u h
    rw [aliveHalve] at h
    split_ifs at h with hA
    · rw [Strat.trace_done_iff] at h
      rw [h.1, List.append_nil]
      exact halive
    · obtain ⟨z, rest, rfl, hrest⟩ := Strat.trace_ask_iff.1 h
      obtain ⟨hq, -⟩ := hpick tr A halive (Finset.nonempty_iff_ne_empty.2 hA) hagree
      have halive' : (tr ++ [(pick tr A, z)]).Pairwise
          fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2 := by
        rw [List.pairwise_append]
        refine ⟨halive, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.1 hb]
        exact hq a ha
      have hagree' : ∀ y ∈ A.filter (fun y => (pinAt y).ConsistentAtPos id (pick tr A) z),
          ∀ a ∈ tr ++ [(pick tr A, z)], (pinAt y).ConsistentAtPos id a.1 a.2 := by
        intro y hy a ha
        obtain ⟨hyA, hyz⟩ := Finset.mem_filter.1 hy
        rcases List.mem_append.1 ha with ha | ha
        · exact hagree y hyA a ha
        · rw [List.mem_singleton.1 ha]
          exact hyz
      have := ih _ _ halive' hagree' rest u hrest
      rwa [List.append_assoc, List.singleton_append] at this

/-- No point of a set of fewer than `2 ^ n` points agrees with a whole branch. -/
theorem aliveHalve_no_reach (pick : List ((ι → ℝ) × (ι → Bool)) → Finset (ι → ℝ) → ι → ℝ)
    (hpick : PickHalves pick) :
    ∀ n (tr : List ((ι → ℝ) × (ι → Bool))) (A : Finset (ι → ℝ)),
      (tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) →
      (∀ y ∈ A, ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) → A.card < 2 ^ n →
      ∀ y ∈ A, ∀ u,
        ¬ (aliveHalve pick n tr A).Reaches (fun p z => (pinAt y).ConsistentAtPos id p z) u := by
  classical
  intro n
  induction n with
  | zero =>
    intro tr A _ _ hcard y hy
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hcard
    rw [hcard] at hy
    exact absurd hy (Finset.notMem_empty _)
  | succ n ih =>
    intro tr A halive hagree hcard y hy u h
    have hA : A ≠ ∅ := fun h0 => by
      rw [h0] at hy
      exact absurd hy (Finset.notMem_empty _)
    rw [aliveHalve] at h
    split_ifs at h with h0
    · exact hA h0
    obtain ⟨hq, hhalf⟩ := hpick tr A halive (Finset.nonempty_iff_ne_empty.2 hA) hagree
    cases h with
    | @ask x next z a hok rest =>
      have halive' : (tr ++ [(pick tr A, z)]).Pairwise
          fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2 := by
        rw [List.pairwise_append]
        refine ⟨halive, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.1 hb]
        exact hq a ha
      have hagree' : ∀ y ∈ A.filter (fun y => (pinAt y).ConsistentAtPos id (pick tr A) z),
          ∀ a ∈ tr ++ [(pick tr A, z)], (pinAt y).ConsistentAtPos id a.1 a.2 := by
        intro y hy a ha
        obtain ⟨hyA, hyz⟩ := Finset.mem_filter.1 hy
        rcases List.mem_append.1 ha with ha | ha
        · exact hagree y hyA a ha
        · rw [List.mem_singleton.1 ha]
          exact hyz
      refine ih _ _ halive' hagree' ?_ y (Finset.mem_filter.2 ⟨hy, hok⟩) u rest
      have := hhalf z
      rw [pow_succ] at hcard
      omega

/-- **Halving over points with queries that are still possible.** For every finite set `P` of
points with fewer than `2 ^ n` elements there is a tree of height at most `n` such that on
every branch every query agrees, as a pinned hypothesis, with all earlier answers of the
branch, and no point of `P` agrees, as a pinned hypothesis, with all answers of a branch. -/
theorem alive_halving_tree (P : Finset (ι → ℝ)) (n : ℕ) (hn : P.card < 2 ^ n) :
    ∃ K : Strat ι Unit, K.height ≤ n ∧
      (∀ tr u, K.Trace tr u →
        tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
      ∀ y ∈ P, ∀ u, ¬ K.Reaches (fun p z => (pinAt y).ConsistentAtPos id p z) u := by
  obtain ⟨pick, hpick⟩ := exists_pickHalves (ι := ι)
  refine ⟨aliveHalve pick n [] P, aliveHalve_height pick n [] P, fun tr u h => ?_,
    aliveHalve_no_reach pick hpick n [] P List.Pairwise.nil
      (fun _ _ a ha => absurd ha (by simp)) hn⟩
  have := aliveHalve_alive pick hpick n [] P List.Pairwise.nil
    (fun _ _ a ha => absurd ha (by simp)) tr u h
  simpa using this

/-! ### The points of the pinned hypotheses of gap `1` and gap `2` -/

/-- The point with coordinates `v_j - R + c`. -/
noncomputable def shiftPoint (R : ℕ) (c : ℝ) (v : ι → Fin (2 * R)) : ι → ℝ :=
  fun j => ((v j : ℕ) : ℝ) - R + c

/-- Integers `m_j` with `-R ≤ m_j < R` give a point `shiftPoint R c v` with coordinates
`m_j + c`. -/
theorem exists_shiftPoint (R : ℕ) (c : ℝ) (m : ι → ℤ) (hm : ∀ j, -(R : ℤ) ≤ m j ∧ m j < R) :
    ∃ v : ι → Fin (2 * R), shiftPoint R c v = fun j => (m j : ℝ) + c := by
  refine ⟨fun j => ⟨(m j + R).toNat, by have := hm j; omega⟩, ?_⟩
  funext j
  have h1 : (((m j + R).toNat : ℕ) : ℤ) = m j + R := Int.toNat_of_nonneg (by have := hm j; omega)
  have h2 : (((m j + R).toNat : ℕ) : ℝ) = (m j : ℝ) + R := by exact_mod_cast h1
  simp only [shiftPoint]
  rw [h2]
  ring

/-- **The points of both gaps, with queries that are still possible.** Integer `R ≤ 2 ^ k`,
`N` coordinates. There is a tree of height at most `N (k + 1) + 2` such that on every branch
every query agrees, as a pinned hypothesis, with all earlier answers of the branch, and no
point `y` with `|y_j| < R` for all `j` whose coordinates are all integers, or all integers
plus `1/2`, agrees, as a pinned hypothesis, with all answers of a branch. -/
theorem alive_points_refuter (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ K : Strat ι Unit, K.height ≤ Fintype.card ι * (k + 1) + 2 ∧
      (∀ tr u, K.Trace tr u →
        tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
      ∀ y : ι → ℝ, (∀ j, |y j| < R) →
        ((∀ j, ∃ m : ℤ, y j = m) ∨ (∀ j, ∃ m : ℤ, y j = m + 1 / 2)) →
        ∀ u, ¬ K.Reaches (fun p z => (pinAt y).ConsistentAtPos id p z) u := by
  classical
  let P : Finset (ι → ℝ) :=
    Finset.univ.image (shiftPoint (ι := ι) R 0) ∪ Finset.univ.image (shiftPoint (ι := ι) R (1 / 2))
  have hcard : P.card < 2 ^ (Fintype.card ι * (k + 1) + 2) := by
    have h1 : (Finset.univ.image (shiftPoint (ι := ι) R 0)).card ≤ (2 * R) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h2 : (Finset.univ.image (shiftPoint (ι := ι) R (1 / 2))).card
        ≤ (2 * R) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h3 : (2 * R) ^ Fintype.card ι ≤ (2 ^ (k + 1)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    have h4 : (2 ^ (k + 1)) ^ Fintype.card ι = 2 ^ (Fintype.card ι * (k + 1)) := by
      rw [← pow_mul, mul_comm]
    have h5 : 2 ^ (Fintype.card ι * (k + 1) + 2) = 4 * 2 ^ (Fintype.card ι * (k + 1)) := by
      ring
    have h6 := Finset.card_union_le (Finset.univ.image (shiftPoint (ι := ι) R 0))
      (Finset.univ.image (shiftPoint (ι := ι) R (1 / 2)))
    have h7 : 0 < 2 ^ (Fintype.card ι * (k + 1)) := by positivity
    show (Finset.univ.image (shiftPoint (ι := ι) R 0)
      ∪ Finset.univ.image (shiftPoint (ι := ι) R (1 / 2))).card < _
    omega
  obtain ⟨K, hK, halive, hno⟩ := alive_halving_tree P _ hcard
  refine ⟨K, hK, halive, fun y hy hint u => hno y ?_ u⟩
  rcases hint with hint | hint
  · choose m hm using hint
    have hb : ∀ j, -(R : ℤ) ≤ m j ∧ m j < R := by
      intro j
      obtain ⟨h1, h2⟩ := abs_lt.1 (hy j)
      rw [hm j] at h1 h2
      have h1' : (-(R : ℤ) : ℝ) < m j := by push_cast; linarith
      have h2' : (m j : ℝ) < (R : ℤ) := by push_cast; linarith
      have h1'' : -(R : ℤ) < m j := by exact_mod_cast h1'
      have h2'' : m j < (R : ℤ) := by exact_mod_cast h2'
      constructor <;> omega
    obtain ⟨v, hv⟩ := exists_shiftPoint R 0 m hb
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _, ?_⟩)
    rw [hv]
    funext j
    rw [hm j]
    ring
  · choose m hm using hint
    have hb : ∀ j, -(R : ℤ) ≤ m j ∧ m j < R := by
      intro j
      obtain ⟨h1, h2⟩ := abs_lt.1 (hy j)
      rw [hm j] at h1 h2
      have h1' : (-(R : ℤ) : ℝ) - 1 < m j := by push_cast; linarith
      have h2' : (m j : ℝ) < (R : ℤ) := by push_cast; linarith
      have h1'' : -(R : ℤ) - 1 < m j := by exact_mod_cast h1'
      have h2'' : m j < (R : ℤ) := by exact_mod_cast h2'
      constructor <;> omega
    obtain ⟨v, hv⟩ := exists_shiftPoint R (1 / 2) m hb
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _, ?_⟩)
    rw [hv]
    funext j
    rw [hm j]

/-- **All half-integral points, with queries that are still possible.** Integer
`R ≤ 2 ^ k`, `N` coordinates. There is a tree of height at most `N (k + 3) + 1` such that on
every branch every query agrees, as a pinned hypothesis, with all earlier answers of the
branch, and no half-integral point of `[-R, R]^N` agrees, as a pinned hypothesis, with all
answers of a branch. -/
theorem alive_grid_refuter (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ K : Strat ι Unit, K.height ≤ Fintype.card ι * (k + 3) + 1 ∧
      (∀ tr u, K.Trace tr u →
        tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
      ∀ y : ι → ℝ, (∀ j, |y j| ≤ R) → (∀ j, ∃ m : ℤ, 2 * y j = m) →
        ∀ u, ¬ K.Reaches (fun p z => (pinAt y).ConsistentAtPos id p z) u := by
  classical
  let P : Finset (ι → ℝ) := Finset.univ.image (gridPoint (ι := ι) R)
  have hcard : P.card < 2 ^ (Fintype.card ι * (k + 3) + 1) := by
    have h1 : P.card ≤ (4 * R + 1) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h2 : 4 * R + 1 ≤ 2 ^ (k + 3) := by
      have : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      have h0 : 0 < 2 ^ k := by positivity
      omega
    have h3 : (4 * R + 1) ^ Fintype.card ι ≤ (2 ^ (k + 3)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left h2 _
    have h4 : (2 ^ (k + 3)) ^ Fintype.card ι = 2 ^ (Fintype.card ι * (k + 3)) := by
      rw [← pow_mul, mul_comm]
    have h5 : 2 ^ (Fintype.card ι * (k + 3)) < 2 ^ (Fintype.card ι * (k + 3) + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    omega
  obtain ⟨K, hK, halive, hno⟩ := alive_halving_tree P _ hcard
  refine ⟨K, hK, halive, fun y hy hint u => hno y ?_ u⟩
  obtain ⟨n, hn⟩ := exists_gridPoint R y hy hint
  exact Finset.mem_image.2 ⟨n, Finset.mem_univ _, hn⟩

end SPLP
