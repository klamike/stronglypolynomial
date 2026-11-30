import Mathlib
import SPLP.CompressionPromise

/-!
# A block-diagonal basis of `C × C⊥` exists for every subspace `C`

The theorems about the common lift and the label test (`commonLift_transfer`,
`exists_lift_label_test`, `calib_answer_label_test`, `promise_label_test`) assume a basis `B0`
that vanishes off its two diagonal blocks (`h0`), has independent rows (`hind`) and whose
positive parts are orthogonal to its negative parts (`horth`). This file constructs such a
basis for the space of the preprint's Section 3.2, "Embed the two sides in `W = C × C⊥`, with
`C` on the positive slots and `C⊥` on the negative slots": take a basis of `C` and a basis of
`C⊥`.

* `dotPerp C`: the orthogonal complement of `C ⊆ ℝ^N` for the dot product.
* `pairedSpace C`: the space `W = C × C⊥` on the paired slots (Section 3.2).
* `blockRows C`: the rows: a basis of `C` on the positive slots, then a basis of `C⊥` on the
  negative slots.
* `blockRows_indep`, `blockRows_block`, `blockRows_orth`, `blockRows_span`: the three
  hypotheses hold, and the rows span `pairedSpace C`.
* `finrank_add_finrank_dotPerp`: `dim C + dim C⊥ = N`, so there are exactly `N` rows.
* `exists_blockBasis`: the statement with `N` rows, in the form the theorems consume.
* `promise_label_test_of_subspace`: `promise_label_test` for this basis: for every subspace
  `C` there is a row basis `B0` of `C × C⊥` with `N` rows for which the promise of Theorem 4
  at `K ≥ calibK N N` implies the label test on the computed rows; no hypothesis on the basis
  remains.
-/

namespace SPLP

open Finset Module

variable {ι : Type*} [Fintype ι]

/-- The orthogonal complement of `C` for the dot product on `ℝ^N`. -/
def dotPerp (C : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {w | ∀ v ∈ C, ∑ i, v i * w i = 0}
  add_mem' := by
    intro a b ha hb v hv
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha v hv, hb v hv, add_zero]
  zero_mem' := by
    intro v _
    simp
  smul_mem' := by
    intro c a ha v hv
    have h : ∀ i, v i * (c • a) i = c * (v i * a i) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, ha v hv, mul_zero]

/-- The space `W = C × C⊥` on the paired slots, with `C` on the positive slots and `C⊥` on the
negative slots (Section 3.2). -/
def pairedSpace (C : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι ⊕ ι → ℝ) where
  carrier := {y | (fun i => y (Sum.inl i)) ∈ C ∧ (fun i => y (Sum.inr i)) ∈ dotPerp C}
  add_mem' := by
    intro a b ha hb
    exact ⟨C.add_mem ha.1 hb.1, (dotPerp C).add_mem ha.2 hb.2⟩
  zero_mem' := ⟨C.zero_mem, (dotPerp C).zero_mem⟩
  smul_mem' := by
    intro c a ha
    exact ⟨C.smul_mem c ha.1, (dotPerp C).smul_mem c ha.2⟩

/-- The rows: a basis of `C` on the positive slots, then a basis of `C⊥` on the negative
slots. -/
noncomputable def blockRows (C : Submodule ℝ (ι → ℝ)) :
    Matrix (Fin (finrank ℝ C + finrank ℝ (dotPerp C))) (ι ⊕ ι) ℝ :=
  fun a => Fin.addCases
    (fun i => Sum.elim ((finBasis ℝ C i : C) : ι → ℝ) (0 : ι → ℝ))
    (fun j => Sum.elim (0 : ι → ℝ) ((finBasis ℝ (dotPerp C) j : dotPerp C) : ι → ℝ)) a

theorem blockRows_left (C : Submodule ℝ (ι → ℝ)) (i : Fin (finrank ℝ C)) :
    blockRows C (Fin.castAdd _ i) = Sum.elim ((finBasis ℝ C i : C) : ι → ℝ) (0 : ι → ℝ) := by
  unfold blockRows
  exact Fin.addCases_left i

theorem blockRows_right (C : Submodule ℝ (ι → ℝ)) (j : Fin (finrank ℝ (dotPerp C))) :
    blockRows C (Fin.natAdd _ j) = Sum.elim (0 : ι → ℝ) ((finBasis ℝ (dotPerp C) j : dotPerp C) : ι → ℝ) := by
  unfold blockRows
  exact Fin.addCases_right j

/-- The rows vanish off the two diagonal blocks; the rows of `C` are those with index below
`dim C`. -/
theorem blockRows_block (C : Submodule ℝ (ι → ℝ))
    (a : Fin (finrank ℝ C + finrank ℝ (dotPerp C))) (s : ι ⊕ ι)
    (h : (a.val < finrank ℝ C ∧ ¬ s.isLeft = true) ∨ (¬ a.val < finrank ℝ C ∧ s.isLeft = true)) :
    blockRows C a s = 0 := by
  induction a using Fin.addCases with
  | left i =>
    rw [blockRows_left]
    rcases h with ⟨-, hs⟩ | ⟨ha, -⟩
    · cases s with
      | inl x => simp at hs
      | inr x => rfl
    · exact absurd (by simp) ha
  | right j =>
    rw [blockRows_right]
    rcases h with ⟨ha, -⟩ | ⟨-, hs⟩
    · simp at ha
    · cases s with
      | inl x => rfl
      | inr x => simp at hs

/-- The positive part of every row is orthogonal to the negative part of every row. -/
theorem blockRows_orth (C : Submodule ℝ (ι → ℝ))
    (a b : Fin (finrank ℝ C + finrank ℝ (dotPerp C))) :
    ∑ i, blockRows C a (Sum.inl i) * blockRows C b (Sum.inr i) = 0 := by
  induction a using Fin.addCases with
  | right j => rw [blockRows_right]; simp
  | left i =>
    induction b using Fin.addCases with
    | left i' => rw [blockRows_left, blockRows_left]; simp
    | right j =>
      rw [blockRows_left, blockRows_right]
      exact (finBasis ℝ (dotPerp C) j).2 _ (finBasis ℝ C i).2

private lemma coe_indep (S : Submodule ℝ (ι → ℝ)) :
    LinearIndependent ℝ (fun i => ((finBasis ℝ S i : S) : ι → ℝ)) :=
  (finBasis ℝ S).linearIndependent.map' S.subtype (Submodule.ker_subtype S)

/-- The rows are linearly independent. -/
theorem blockRows_indep (C : Submodule ℝ (ι → ℝ)) :
    LinearIndependent ℝ (fun a => blockRows C a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  have h1 : ∑ i, c (Fin.castAdd _ i) • ((finBasis ℝ C i : C) : ι → ℝ) = 0 := by
    funext x
    have := congrFun hc (Sum.inl x)
    simpa [blockRows_left, blockRows_right, Finset.sum_apply] using this
  have h2 : ∑ j, c (Fin.natAdd _ j) • ((finBasis ℝ (dotPerp C) j : dotPerp C) : ι → ℝ) = 0 := by
    funext x
    have := congrFun hc (Sum.inr x)
    simpa [blockRows_left, blockRows_right, Finset.sum_apply] using this
  have e1 := Fintype.linearIndependent_iff.1 (coe_indep C) _ h1
  have e2 := Fintype.linearIndependent_iff.1 (coe_indep (dotPerp C)) _ h2
  intro a
  induction a using Fin.addCases with
  | left i => exact e1 i
  | right j => exact e2 j

private lemma coe_sum_repr (S : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) (hv : v ∈ S) (x : ι) :
    ∑ i, (finBasis ℝ S).repr ⟨v, hv⟩ i * ((finBasis ℝ S i : S) : ι → ℝ) x = v x := by
  have h2 : ((∑ i, (finBasis ℝ S).repr ⟨v, hv⟩ i • finBasis ℝ S i : S) : ι → ℝ) = v := by
    rw [(finBasis ℝ S).sum_repr]
  rw [Submodule.coe_sum] at h2
  have h3 := congrFun h2 x
  simpa [Finset.sum_apply] using h3

/-- The rows span `W = C × C⊥`. -/
theorem blockRows_span (C : Submodule ℝ (ι → ℝ)) :
    Submodule.span ℝ (Set.range fun a => blockRows C a) = pairedSpace C := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    induction a using Fin.addCases with
    | left i =>
      show blockRows C (Fin.castAdd _ i) ∈ pairedSpace C
      rw [blockRows_left]
      exact ⟨(finBasis ℝ C i).2, (dotPerp C).zero_mem⟩
    | right j =>
      show blockRows C (Fin.natAdd _ j) ∈ pairedSpace C
      rw [blockRows_right]
      exact ⟨C.zero_mem, (finBasis ℝ (dotPerp C) j).2⟩
  · rintro y ⟨hy1, hy2⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.addCases (fun i => (finBasis ℝ C).repr ⟨_, hy1⟩ i)
      (fun j => (finBasis ℝ (dotPerp C)).repr ⟨_, hy2⟩ j), ?_⟩
    rw [Fin.sum_univ_add]
    funext s
    cases s with
    | inl x =>
      have := coe_sum_repr C _ hy1 x
      simpa [blockRows_left, blockRows_right, Finset.sum_apply] using this
    | inr x =>
      have := coe_sum_repr (dotPerp C) _ hy2 x
      simpa [blockRows_left, blockRows_right, Finset.sum_apply] using this

/-- `dim C + dim C⊥ = N`. -/
theorem finrank_add_finrank_dotPerp (C : Submodule ℝ (ι → ℝ)) :
    finrank ℝ C + finrank ℝ (dotPerp C) = Fintype.card ι := by
  classical
  set M : Matrix (Fin (finrank ℝ C)) ι ℝ := fun i x => ((finBasis ℝ C i : C) : ι → ℝ) x with hM
  have hrank : M.rank = finrank ℝ C := by
    have := LinearIndependent.rank_matrix (M := M) (coe_indep C)
    simpa using this
  have hker : LinearMap.ker M.mulVecLin = dotPerp C := by
    ext w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h v hv
      have hrow : ∀ i, ∑ x, ((finBasis ℝ C i : C) : ι → ℝ) x * w x = 0 := fun i => by
        have := congrFun h i
        simpa [Matrix.mulVec, dotProduct, hM] using this
      have hv' : ∀ x, v x = ∑ i, (finBasis ℝ C).repr ⟨v, hv⟩ i * ((finBasis ℝ C i : C) : ι → ℝ) x :=
        fun x => (coe_sum_repr C v hv x).symm
      have hterm : ∀ x, v x * w x
          = ∑ i, (finBasis ℝ C).repr ⟨v, hv⟩ i * (((finBasis ℝ C i : C) : ι → ℝ) x * w x) := by
        intro x
        rw [hv' x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hrow i, mul_zero]
    · intro h
      funext i
      have := h _ (finBasis ℝ C i).2
      simpa [Matrix.mulVec, dotProduct, hM] using this
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, Module.finrank_fintype_fun_eq_card] at h
  have hr : finrank ℝ (LinearMap.range M.mulVecLin) = finrank ℝ C := hrank
  omega

/-- **A block-diagonal basis of `W = C × C⊥` with independent rows and orthogonal sides
exists for every subspace `C` of `ℝ^N`**, with `N` rows. -/
theorem exists_blockBasis (C : Submodule ℝ (ι → ℝ)) :
    ∃ (B0 : Matrix (Fin (Fintype.card ι)) (ι ⊕ ι) ℝ) (R : Fin (Fintype.card ι) → Prop),
      LinearIndependent ℝ (fun a => B0 a) ∧
      (∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0) ∧
      (∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0) ∧
      Submodule.span ℝ (Set.range fun a => B0 a) = pairedSpace C := by
  have key : ∀ (n : ℕ), n = finrank ℝ C + finrank ℝ (dotPerp C) →
      ∃ (B0 : Matrix (Fin n) (ι ⊕ ι) ℝ) (R : Fin n → Prop),
        LinearIndependent ℝ (fun a => B0 a) ∧
        (∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0) ∧
        (∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0) ∧
        Submodule.span ℝ (Set.range fun a => B0 a) = pairedSpace C := by
    rintro n rfl
    exact ⟨blockRows C, fun a => a.val < finrank ℝ C, blockRows_indep C, blockRows_block C,
      blockRows_orth C, blockRows_span C⟩
  exact key _ (finrank_add_finrank_dotPerp C).symm

variable [DecidableEq ι]

/-- **The promise of Theorem 4 implies the label test, for a basis of `C × C⊥` that exists.**
For every subspace `C` of `ℝ^N` there is a row basis `B0` of `W = C × C⊥` with `N` rows such
that the conclusion of `promise_label_test` holds for it: if `f` satisfies the promise of
Theorem 4 for `B0` at `K ≥ calibK N N`, `piv` picks a maximizer of `ρ(f, p)` on each nonempty
support and `t` follows `piv`, then there are prices `p̂` such that for every answer `B`
computed as in Section 4.4 with rounding error `2^-(calibE N N)`, the two facts of the label
test hold for `B` and the exact rows at `D(p̂)`. -/
theorem promise_label_test_of_subspace (C : Submodule ℝ (ι → ℝ)) :
    ∃ B0 : Matrix (Fin (Fintype.card ι)) (ι ⊕ ι) ℝ,
      LinearIndependent ℝ (fun a => B0 a) ∧
      Submodule.span ℝ (Set.range fun a => B0 a) = pairedSpace C ∧
      ∀ (K F : ℕ), calibK (Fintype.card ι) (Fintype.card ι) ≤ K →
      ∀ f : FullMinorIdx (Fintype.card ι) (ι ⊕ ι) → ℝ, CompressionPromise B0 K F f →
      ∀ (piv : (k : Fin (Fintype.card ι)) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (p : ι → ℝ),
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0) →
      (∀ k T s, cofactorVec B0 k T s ≠ 0 →
        gap (fun u => f (fullIdx u)) p k T s (piv k T) ≤ 0) →
      ∀ t : Fin (Fintype.card ι) → ι ⊕ ι, (∀ k, t k = piv k (earlierPiv t k)) →
      ∃ ph : ι → ℝ,
        ∀ B : Fin (Fintype.card ι) → (ι → ℝ) × (ι → ℝ),
          CalibAnswer B0 t (fun u => f (fullIdx u)) p
            ((1 / 2 : ℝ) ^ calibE (Fintype.card ι) (Fintype.card ι)) B →
          (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (Fintype.card ι - 1))
                (1 / (400 * (Fintype.card ι : ℝ))), (1 / 4 : ℝ) ≤ y.1 i) ∧
              (∃ y ∈ testBox B (3 ^ (Fintype.card ι - 1))
                (1 / (400 * (Fintype.card ι : ℝ))), (1 / 4 : ℝ) ≤ y.2 i))) ∧
          (∀ ξ : Fin (Fintype.card ι) → ℝ,
            (∀ i, (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ∧
                (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ≤ 1) ∧
              (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ∧
                (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ≤ 1)) →
            ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i →
                ∃ y ∈ testBox B (3 ^ (Fintype.card ι - 1))
                  (1 / (400 * (Fintype.card ι : ℝ))), (1 / 4 : ℝ) ≤ y.1 i) ∧
              ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i →
                ∃ y ∈ testBox B (3 ^ (Fintype.card ι - 1))
                  (1 / (400 * (Fintype.card ι : ℝ))), (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨B0, R, hind, h0, horth, hspan⟩ := exists_blockBasis C
  exact ⟨B0, hind, hspan, fun K F hK f hprom piv p hsupp hmax t ht =>
    promise_label_test B0 R hind h0 horth K F hK f hprom piv p hsupp hmax t ht⟩

end SPLP
