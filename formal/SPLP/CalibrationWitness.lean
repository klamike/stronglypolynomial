import Mathlib
import SPLP.CalibratedLabelTest

/-!
# A witness for the hypotheses about the common lift and the exact rows

One row `(1, 1 | 0, 0)` on the paired slots of two coordinates (the space `C × 0` with `C`
spanned by `(1, 1)`), the query prices `p = (0, 1)`, proxies `f = g = ℓ = 0` (the logarithm of
every nonzero entry is zero), cutoff `E = 1` and `K = 4`. The support of the one cofactor
vector has two slots, and the slot that is not the pivot has `w = -1`, so the system of
Section 4.3 contains the constraint `p̂ 1 - p̂ 0 = 1` (`CalibWitness.nondegenerate`). All
hypotheses of `exists_lift_echelon` hold (`CalibWitness.applies`), and so do the two further
hypotheses of `exists_lift_label_test` (`CalibWitness.hypotheses_label`).
-/

namespace SPLP
namespace CalibWitness

/-- The basis: one row, `1` on the positive slots and `0` on the negative slots. -/
def B0 : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ℝ := fun _ s => Sum.elim (fun _ => 1) (fun _ => 0) s

/-- The pivot rule: the positive slot of coordinate `0`. -/
def piv : (k : Fin 1) → (Fin k → Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 := fun _ _ => Sum.inl 0

/-- The query prices. -/
def p : Fin 2 → ℝ := ![0, 1]

/-- The pivot sequence. -/
def t : Fin 1 → Fin 2 ⊕ Fin 2 := fun _ => Sum.inl 0

theorem cof_eq (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2) :
    cofactorVec B0 k T s = Sum.elim (fun _ => 1) (fun _ => 0) s := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  unfold cofactorVec
  refine (Matrix.det_fin_one _).trans ?_
  show Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0)
    (Fin.lastCases (motive := fun _ => Fin 2 ⊕ Fin 2) s T (Fin.last _)) = _
  rw [Fin.lastCases_last]

theorem gap_eq_neg (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (i : Fin 2) :
    gap (0 : MinorIdx 1 (Fin 2) → ℝ) p k T (Sum.inl i) (piv k T) = -p i := by
  simp [gap, rho, slotSign, slotCoord, piv, p]

/-- The system has a constraint between two different unknowns: the slot `(1, +)` is in the
support of the cofactor vector, is not the pivot, and has `w = -1`. -/
theorem nondegenerate :
    cofactorVec B0 0 (earlierPiv t 0) (Sum.inl 1) ≠ 0 ∧
      gap (0 : MinorIdx 1 (Fin 2) → ℝ) p 0 (earlierPiv t 0) (Sum.inl 1)
        (piv 0 (earlierPiv t 0)) = -1 := by
  refine ⟨by rw [cof_eq]; simp, ?_⟩
  rw [gap_eq_neg]; simp [p]

/-- **Witness.** The hypotheses of `exists_lift_echelon` hold for this data. -/
theorem applies :
    ∃ ph : Fin 2 → ℝ, CommonLift B0 piv 0 p 1 0 ph ∧
      EchelonRows (calibRows B0 t (scaleOf ph) (fun _ => 1)) t := by
  have hsupp : ∀ (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2),
      cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0 := by
    intro k T s _
    rw [cof_eq]; simp [piv]
  refine exists_lift_echelon B0 (fun _ => True) ?_ piv 0 p 1 le_rfl hsupp ?_ 0 0 4 ?_
    (fun G _ h => h) t (fun _ => rfl) ?_ ?_ ?_ (fun _ => 1) (fun _ => by simp)
  · intro a s h
    rcases h with ⟨-, hs⟩ | ⟨hf, -⟩
    · cases s with
      | inl i => simp at hs
      | inr i => rfl
    · exact absurd trivial hf
  · intro k T s hs
    cases s with
    | inl i =>
      rw [gap_eq_neg]
      fin_cases i <;> simp [p]
    | inr i => rw [cof_eq] at hs; simp at hs
  · simp
  · intro k
    rw [cof_eq]; simp [t]
  · intro k s _
    simp
  · intro k s hs
    cases s with
    | inl i => rw [cof_eq]; simp
    | inr i => rw [cof_eq] at hs; simp at hs

/-- **Witness.** The hypotheses of `exists_lift_label_test` hold for this data. -/
theorem hypotheses_label :
    LinearIndependent ℝ (fun a => B0 a) ∧
      (∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0) := by
  refine ⟨?_, fun a b => by simp [B0]⟩
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h (Sum.inl 0)
  simp [B0] at this

end CalibWitness
end SPLP
