import Mathlib
import SPLP.BlockBasis

/-!
# A witness with two rows: a basis of `C × C⊥` that satisfies the promise of Theorem 4

`N = r = 2`, `C` spanned by `(1, 1)`, `C⊥` spanned by `(1, -1)`. The basis has the rows
`(1, 1 | 0, 0)` and `(0, 0 | 1, -1)`. Every nonzero minor of this matrix is `1` or `-1`
(`BlockWitness.minorLog_eq_zero`), so the true logarithms are all zero and the assignment
`f = 0` satisfies the promise of Theorem 4 (`BlockWitness.promise`, at `K = calibK 2 2`,
with `g = 0`).

* `BlockWitness.block`: the rows are independent, vanish off the two diagonal blocks, and
  have orthogonal sides.
* `BlockWitness.rows_mem`: the rows lie in `pairedSpace C` for `C` the span of `(1, 1)`.
* `BlockWitness.applies`: for every query `p` there are a pivot rule and a pivot sequence
  for which all hypotheses of `promise_label_test` hold; its conclusion follows from that
  theorem (stated here for the first fact of the label test).
-/

namespace SPLP
namespace BlockWitness

open Finset

/-- The basis: `(1, 1 | 0, 0)` and `(0, 0 | 1, -1)`. -/
def B0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  ![Sum.elim ![1, 1] ![0, 0], Sum.elim ![0, 0] ![1, -1]]

theorem entry_cases (x : Fin 2) (y : Fin 2 ⊕ Fin 2) : B0 x y = 0 ∨ |B0 x y| = 1 := by
  fin_cases x <;> rcases y with y | y <;> fin_cases y <;> simp [B0]

theorem det2_cases (x0 x1 : Fin 2) (y0 y1 : Fin 2 ⊕ Fin 2) :
    B0 x0 y0 * B0 x1 y1 - B0 x0 y1 * B0 x1 y0 = 0 ∨
      |B0 x0 y0 * B0 x1 y1 - B0 x0 y1 * B0 x1 y0| = 1 := by
  fin_cases x0 <;> fin_cases x1 <;> rcases y0 with y0 | y0 <;> rcases y1 with y1 | y1 <;>
    fin_cases y0 <;> fin_cases y1 <;> simp [B0]

/-- Every nonzero minor has absolute value one: the true logarithms are zero. -/
theorem minorLog_eq_zero (u : FullMinorIdx 2 (Fin 2 ⊕ Fin 2)) (v : ℝ)
    (h : IsMinorLog B0 u v) : v = 0 := by
  obtain ⟨n, a, b, hn0, ha, -, -, -, hdet, rfl⟩ := h
  have hn : n ≤ 2 := by simpa using Fintype.card_le_of_injective a ha
  interval_cases n
  · rw [Matrix.det_fin_one] at hdet ⊢
    rcases entry_cases (a 0) (b 0) with h | h
    · exact absurd h hdet
    · show Real.logb 2 |B0 (a 0) (b 0)| = 0
      rw [h, Real.logb_one]
  · rw [Matrix.det_fin_two] at hdet ⊢
    rcases det2_cases (a 0) (a 1) (b 0) (b 1) with h | h
    · exact absurd h hdet
    · show Real.logb 2 |B0 (a 0) (b 0) * B0 (a 1) (b 1) - B0 (a 0) (b 1) * B0 (a 1) (b 0)| = 0
      rw [h, Real.logb_one]

/-- **Witness.** The rows are independent, vanish off the two diagonal blocks (row `0` is the
row of `C`), and have orthogonal sides. -/
theorem block :
    LinearIndependent ℝ (fun a => B0 a) ∧
    (∀ (a : Fin 2) (s : Fin 2 ⊕ Fin 2),
      (a = 0 ∧ ¬ s.isLeft = true) ∨ (¬ a = 0 ∧ s.isLeft = true) → B0 a s = 0) ∧
    (∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h1 := congrFun hc (Sum.inl 0)
    have h2 := congrFun hc (Sum.inr 0)
    simp [B0] at h1 h2
    intro i
    fin_cases i
    · exact h1
    · exact h2
  · intro a s h
    fin_cases a <;> rcases s with s | s <;> fin_cases s <;> simp [B0] at h ⊢
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [B0, Fin.sum_univ_two]

/-- The rows lie in `C × C⊥` for `C` the span of `(1, 1)`. -/
theorem rows_mem (a : Fin 2) :
    B0 a ∈ pairedSpace (Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)}) := by
  have hperp : (![1, -1] : Fin 2 → ℝ) ∈ dotPerp (Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)}) := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [Fin.sum_univ_two]
  fin_cases a
  · refine ⟨?_, ?_⟩
    · have e : (fun i => B0 0 (Sum.inl i)) = (![1, 1] : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> simp [B0]
      show (fun i => B0 0 (Sum.inl i)) ∈ _
      rw [e]; exact Submodule.subset_span rfl
    · have e : (fun i => B0 0 (Sum.inr i)) = (0 : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> simp [B0]
      show (fun i => B0 0 (Sum.inr i)) ∈ _
      rw [e]; exact Submodule.zero_mem _
  · refine ⟨?_, ?_⟩
    · have e : (fun i => B0 1 (Sum.inl i)) = (0 : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> simp [B0]
      show (fun i => B0 1 (Sum.inl i)) ∈ _
      rw [e]; exact Submodule.zero_mem _
    · have e : (fun i => B0 1 (Sum.inr i)) = (![1, -1] : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> simp [B0]
      show (fun i => B0 1 (Sum.inr i)) ∈ _
      rw [e]; exact hperp

/-- **Witness.** The assignment `f = 0` satisfies the promise of Theorem 4 for this matrix,
at `K = calibK 2 2` and `F = 0`. -/
theorem promise :
    CompressionPromise B0 (calibK 2 2) 0 (0 : FullMinorIdx 2 (Fin 2 ⊕ Fin 2) → ℝ) := by
  refine ⟨⟨1, one_pos, fun u _ => ⟨0, by simp, by simp⟩⟩, 0, fun G _ _ => rfl, fun u v h => ?_⟩
  rw [minorLog_eq_zero u v h]
  simp

/-- **Witness.** For every query `p` there are a pivot rule and a pivot sequence for which
all hypotheses of `promise_label_test` hold for this basis and `f = 0`; that theorem then
gives its conclusion, here the first fact of the label test for every computed answer. -/
theorem applies (p : Fin 2 → ℝ) :
    ∃ (piv : (k : Fin 2) → (Fin k → Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2) (t : Fin 2 → Fin 2 ⊕ Fin 2),
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0) ∧
      (∀ k T s, cofactorVec B0 k T s ≠ 0 →
        gap (fun u => (0 : FullMinorIdx 2 (Fin 2 ⊕ Fin 2) → ℝ) (fullIdx u)) p k T s (piv k T)
          ≤ 0) ∧
      (∀ k, t k = piv k (earlierPiv t k)) ∧
      ∀ B : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
        CalibAnswer B0 t (fun u => (0 : FullMinorIdx 2 (Fin 2 ⊕ Fin 2) → ℝ) (fullIdx u)) p
          ((1 / 2 : ℝ) ^ calibE (Fintype.card (Fin 2)) 2) B →
        ∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (2 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
              (1 / 4 : ℝ) ≤ y.1 i) ∧
            (∃ y ∈ testBox B (3 ^ (2 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
              (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨piv, t, hsupp, hmax, ht⟩ := exists_pivotRule_seq B0
    (fun u => (0 : FullMinorIdx 2 (Fin 2 ⊕ Fin 2) → ℝ) (fullIdx u)) p
  obtain ⟨hind, hb, horth⟩ := block
  obtain ⟨_, h⟩ := promise_label_test B0 (fun a => a = 0) hind hb horth (calibK 2 2) 0
    (by simp) 0 promise piv p hsupp hmax t ht
  exact ⟨piv, t, hsupp, hmax, ht, fun B hB => (h B hB).1⟩

end BlockWitness
end SPLP
