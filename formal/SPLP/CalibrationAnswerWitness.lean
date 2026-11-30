import Mathlib
import SPLP.CalibrationAnswerTest
import SPLP.CalibrationWitness

/-!
# A witness for the hypotheses of `calib_answer_label_test`

The data of `SPLP/CalibrationWitness.lean`: one row `(1, 1 | 0, 0)` on the paired slots of two
coordinates, query prices `p = (0, 1)`, proxies `f = g = ℓ = 0`. Here `N = 2`, `r = 1`, so
`calibE 2 1 = 12` and `calibK 2 1 = 17` (`CalibWitness.calibE_val`, `CalibWitness.calibK_val`).

* `CalibWitness.answer_hypotheses`: every hypothesis of `calib_answer_label_test` holds for
  this data.
* `CalibWitness.answer_exists`: there is an answer `B` in the sense of `CalibAnswer` at the
  rounding error `2^-12`, and its entry at the slot `(1, +)`, which is not the pivot, is
  `1/2` (the exponent `w` there is `-1`): the case is not degenerate.
* `CalibWitness.answer_label_test`: the conclusion of `calib_answer_label_test` for this
  data, obtained from that theorem.
-/

namespace SPLP
namespace CalibWitness

theorem calibE_val : calibE 2 1 = 12 := by
  rw [calibE_eq]
  have h1 : Nat.clog 2 2 = 1 := by decide
  have h2 : Nat.clog 2 1 = 0 := by decide
  rw [h1, h2]

theorem calibK_val : calibK 2 1 = 17 := by
  unfold calibK
  rw [calibE_val]
  have h1 : Nat.clog 2 2 = 1 := by decide
  have h2 : Nat.clog 2 14 = 4 := by decide
  rw [h1, h2]

theorem hsupp : ∀ (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2),
    cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0 := by
  intro k T s _
  rw [cof_eq]; simp [piv]

theorem hmax : ∀ (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2),
    cofactorVec B0 k T s ≠ 0 →
      gap (0 : MinorIdx 1 (Fin 2) → ℝ) p k T s (piv k T) ≤ 0 := by
  intro k T s hs
  cases s with
  | inl i =>
    rw [gap_eq_neg]
    fin_cases i <;> simp [p]
  | inr i => rw [cof_eq] at hs; simp at hs

theorem h0 : ∀ (a : Fin 1) (s : Fin 2 ⊕ Fin 2),
    ((fun _ : Fin 1 => True) a ∧ ¬ s.isLeft = true) ∨
      (¬ (fun _ : Fin 1 => True) a ∧ s.isLeft = true) → B0 a s = 0 := by
  intro a s h
  rcases h with ⟨-, hs⟩ | ⟨hf, -⟩
  · cases s with
    | inl i => simp at hs
    | inr i => rfl
  · exact absurd trivial hf

/-- **Witness.** Every hypothesis of `calib_answer_label_test` holds for this data
(`N = 2`, `r = 1`, `f = g = ℓ = 0`). -/
theorem answer_hypotheses :
    LinearIndependent ℝ (fun a => B0 a) ∧
    (∀ (a : Fin 1) (s : Fin 2 ⊕ Fin 2),
      ((fun _ : Fin 1 => True) a ∧ ¬ s.isLeft = true) ∨
        (¬ (fun _ : Fin 1 => True) a ∧ s.isLeft = true) → B0 a s = 0) ∧
    (∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0) ∧
    (∀ (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2),
      cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0) ∧
    (∀ (k : Fin 1) (T : Fin k → Fin 2 ⊕ Fin 2) (s : Fin 2 ⊕ Fin 2),
      cofactorVec B0 k T s ≠ 0 →
        gap (0 : MinorIdx 1 (Fin 2) → ℝ) p k T s (piv k T) ≤ 0) ∧
    (∀ G : Option (MinorIdx 1 (Fin 2)) → ℤ,
      normForm G ≤ 2 ^ calibK (Fintype.card (Fin 2)) 1 →
      0 ≤ evalForm (0 : MinorIdx 1 (Fin 2) → ℝ) G →
      0 ≤ evalForm (0 : MinorIdx 1 (Fin 2) → ℝ) G) ∧
    (∀ k, t k = piv k (earlierPiv t k)) ∧
    (∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |(0 : MinorIdx 1 (Fin 2) → ℝ) (minorIdx k (earlierPiv t k) s)
        - (0 : MinorIdx 1 (Fin 2) → ℝ) (minorIdx k (earlierPiv t k) s)|
        ≤ (1 / 2 : ℝ) ^ calibE (Fintype.card (Fin 2)) 1) ∧
    (∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      (0 : MinorIdx 1 (Fin 2) → ℝ) (minorIdx k (earlierPiv t k) s)
        = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|) := by
  refine ⟨hypotheses_label.1, h0, hypotheses_label.2, hsupp, hmax, fun G _ h => h,
    fun _ => rfl, ?_, ?_⟩
  · intro k s _
    simp
  · intro k s hs
    cases s with
    | inl i => rw [cof_eq]; simp
    | inr i => rw [cof_eq] at hs; simp at hs

/-- **Witness.** An answer in the sense of `CalibAnswer` exists at the rounding error
`2^-(calibE 2 1)`, and its entry at the slot `(1, +)`, which is not the pivot, is `1/2`. -/
theorem answer_exists :
    ∃ B : Fin 1 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      CalibAnswer B0 t (0 : MinorIdx 1 (Fin 2) → ℝ) p
        ((1 / 2 : ℝ) ^ calibE (Fintype.card (Fin 2)) 1) B ∧
      (B 0).1 1 = 1 / 2 := by
  refine ⟨_, calibAnswer_exact B0 t 0 p _ (by positivity), ?_⟩
  show calibTarget B0 t 0 p 0 (Sum.inl 1) = 1 / 2
  unfold calibTarget
  have hg : gap (0 : MinorIdx 1 (Fin 2) → ℝ) p 0 (earlierPiv t 0) (Sum.inl 1) (t 0) = -1 :=
    nondegenerate.2
  have hd : pivotMinor B0 t 0 = 1 := pivotMinor_zero B0 t (by norm_num)
  rw [hg, hd, cof_eq, one_mul]
  simp only [Sum.elim_inl]
  rw [Real.sign_of_pos one_pos, one_mul, Real.rpow_neg (by norm_num), Real.rpow_one]
  norm_num

/-- **Witness.** The conclusion of `calib_answer_label_test` for this data, from that
theorem: lifted prices exist, and for every computed answer the first fact of the label test
holds. -/
theorem answer_label_test :
    ∃ ph : Fin 2 → ℝ,
      CommonLift B0 piv (0 : MinorIdx 1 (Fin 2) → ℝ) p (calibE (Fintype.card (Fin 2)) 1) 0 ph ∧
      ∀ B : Fin 1 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
        CalibAnswer B0 t (0 : MinorIdx 1 (Fin 2) → ℝ) p
          ((1 / 2 : ℝ) ^ calibE (Fintype.card (Fin 2)) 1) B →
        ∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
              (1 / 4 : ℝ) ≤ y.1 i) ∧
            (∃ y ∈ testBox B (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 2) : ℝ))),
              (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨hind, hb, horth, hs, hm, htype, ht, hgℓ, hℓ⟩ := answer_hypotheses
  obtain ⟨ph, hph, h⟩ := calib_answer_label_test B0 (fun _ => True) hind hb horth piv 0 p hs hm
    0 0 htype t ht hgℓ hℓ
  exact ⟨ph, hph, fun B hB => (h B hB).1⟩

end CalibWitness
end SPLP
