import Mathlib
import SPLP.CompressionPromise
import SPLP.CalibrationAnswerWitness

/-!
# A witness for `CompressionPromise` and for the hypotheses of `promise_label_test`

The data of `SPLP/CalibrationWitness.lean`: one row `(1, 1 | 0, 0)` on the paired slots of two
coordinates, query prices `p = (0, 1)`. Every nonzero minor of this matrix is `1` (the two
entries on the positive slots), so the true logarithms are all zero
(`CalibWitness.minorLog_eq_zero`), and the assignment `f = 0` satisfies the promise of
Theorem 4 with `g = 0`, denominator `1` and `F = 0` (`CalibWitness.promise`).

* `CalibWitness.isMinor_entry`: the index `({0}, {(0, +)})` is the index of a nonzero minor,
  so the promise is not about an empty index set.
* `CalibWitness.promise`: `CompressionPromise B0 (calibK 2 1) 0 0`.
* `CalibWitness.promise_applies`: all hypotheses of `promise_label_test` hold for this data;
  its conclusion is obtained from that theorem.
-/

namespace SPLP
namespace CalibWitness

open Finset

theorem minorLog_eq_zero (u : FullMinorIdx 1 (Fin 2 ⊕ Fin 2)) (v : ℝ)
    (h : IsMinorLog B0 u v) : v = 0 := by
  obtain ⟨n, a, b, hn0, ha, -, -, -, hdet, rfl⟩ := h
  have hn : n ≤ 1 := by simpa using Fintype.card_le_of_injective a ha
  obtain rfl : n = 1 := by omega
  · rw [Matrix.det_fin_one] at hdet ⊢
    have hB : (B0.submatrix a b) 0 0 = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) (b 0) := rfl
    rw [hB] at hdet ⊢
    cases hb : b 0 with
    | inl i => simp
    | inr i => rw [hb] at hdet; simp at hdet

/-- The entry at the slot `(0, +)` is a nonzero minor. -/
theorem isMinor_entry : IsMinor B0 (({0}, {Sum.inl 0}) : FullMinorIdx 1 (Fin 2 ⊕ Fin 2)) := by
  refine ⟨0, 1, fun _ => 0, fun _ => Sum.inl 0, one_pos, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, by simp, by simp, ?_, ?_⟩
  · rw [Matrix.det_fin_one]
    show (1 : ℝ) ≠ 0
    exact one_ne_zero
  · rw [Matrix.det_fin_one]
    show (0 : ℝ) = Real.logb 2 |(1 : ℝ)|
    simp

/-- **Witness.** The assignment `f = 0` satisfies the promise of Theorem 4 for this matrix,
at `K = calibK 2 1` and `F = 0`. -/
theorem promise :
    CompressionPromise B0 (calibK 2 1) 0 (0 : FullMinorIdx 1 (Fin 2 ⊕ Fin 2) → ℝ) := by
  refine ⟨⟨1, one_pos, fun u _ => ⟨0, by simp, by simp⟩⟩, 0, fun G _ _ => rfl, fun u v h => ?_⟩
  rw [minorLog_eq_zero u v h]
  simp

/-- **Witness.** All hypotheses of `promise_label_test` hold for this data (`N = 2`, `r = 1`,
`f = 0`), and that theorem gives its conclusion; here the first fact of the label test. -/
theorem promise_applies :
    ∀ B : Fin 1 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      CalibAnswer B0 t
        (fun u => (0 : FullMinorIdx 1 (Fin 2 ⊕ Fin 2) → ℝ) (fullIdx u)) p
        ((1 / 2 : ℝ) ^ calibE (Fintype.card (Fin 2)) 1) B →
      ∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
            (1 / 4 : ℝ) ≤ y.1 i) ∧
          (∃ y ∈ testBox B (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
            (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨_, h⟩ := promise_label_test B0 (fun _ => True) hypotheses_label.1 h0
    hypotheses_label.2 (calibK 2 1) 0 (by simp) 0 promise piv p hsupp
    (fun k T s hc => hmax k T s hc) t (fun _ => rfl)
  exact fun B hB => (h B hB).1

end CalibWitness
end SPLP
