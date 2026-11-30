import Mathlib
import SPLP.CalibrationAnswer

/-!
# The label test on the rows that calibration computes, at explicit precisions

`SPLP/CalibrationAnswer.lean` proves that every answer `B` computed as in the preprint's
Section 4.4 (`CalibAnswer`) is within `3 · 2^-E + er` of the exact rows. This file chooses the
precisions and composes that with `exists_lift_label_test`.

* `calibE N r = labelBits N r + 2 = 11 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌊(8 (r - 1) + 4) / 5⌋`: bits of
  the logarithms (`‖g - ℓ‖∞ ≤ 2^-E`) and of the rounding (`er = 2^-E`).
* `calibK N r = E + ⌈log₂ (E + 2)⌉ + ⌈log₂ N⌉` with `E = calibE N r`: the norm `2^K` of the
  sign agreement; `calibK_spec`: `N (E + 2) 2^E ≤ 2^K`.
* `four_mul_calibE_le`: `3 · 2^-E + 2^-E ≤ labelEta N r` for `E = calibE N r`.
* `calib_answer_label_test`: the chain in one theorem, at these precisions. Its hypotheses
  are the basis (block-diagonal, independent rows, orthogonal sides), the pivot rule of
  Section 4.3 and a pivot sequence that follows it, the sign agreement of `f` and `g` at norm
  `2^(calibK N r)` and `g` within `2^-(calibE N r)` of the true logarithms. For every answer
  `B` computed as in Section 4.4 with rounding error `2^-(calibE N r)`, the two facts of the
  label test hold.

The preprint takes `E = P + 6` with `9 · 2^-E ≤ 2^-P` (Section 4.3 and the proof of
Theorem 3); here `E = P + 2` with `4 · 2^-E = 2^-P`, `P = labelBits N r`.

The witness is in `SPLP/CalibrationAnswerWitness.lean`.
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ} [DecidableEq ι]

/-! ### The explicit precisions -/

/-- Bits of the logarithms and of the rounding: `E = labelBits N r + 2`, that is
`11 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌊(8 (r - 1) + 4) / 5⌋`. -/
def calibE (N r : ℕ) : ℕ := labelBits N r + 2

/-- The norm of the sign agreement: `K = E + ⌈log₂ (E + 2)⌉ + ⌈log₂ N⌉` with `E = calibE N r`. -/
def calibK (N r : ℕ) : ℕ := calibE N r + Nat.clog 2 (calibE N r + 2) + Nat.clog 2 N

theorem calibE_eq (N r : ℕ) :
    calibE N r = 11 + Nat.clog 2 N + Nat.clog 2 r + (8 * (r - 1) + 4) / 5 := by
  unfold calibE labelBits; ring

theorem calibK_spec (N r : ℕ) : N * ((calibE N r + 2) * 2 ^ calibE N r) ≤ 2 ^ calibK N r :=
  lift_norm_le_pow N (calibE N r)

/-- `3 · 2^-E + 2^-E ≤ labelEta N r` for `E = calibE N r`. -/
theorem four_mul_calibE_le (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    3 * (1 / 2 : ℝ) ^ calibE N r + (1 / 2 : ℝ) ^ calibE N r ≤ labelEta N r := by
  have h := labelBits_spec N r hN hr
  have e : (1 / 2 : ℝ) ^ calibE N r = (1 / 2 : ℝ) ^ labelBits N r * (1 / 4) := by
    unfold calibE; rw [pow_add]; norm_num
  rw [e]
  linarith

variable [Fintype ι]

/-- **From sign agreement to the label test on the computed rows, at explicit precisions.**
Let `N` be the number of coordinates, `E = calibE N r` and `K = calibK N r`. Let `B0` be a
block-diagonal basis with independent rows and orthogonal sides, `piv` a pivot rule that
picks a maximizer of `ρ(f, p)` on each nonempty support, and `t` a pivot sequence that
follows it. If every integer affine form of 1-norm at most `2^K` that is nonnegative at `f`
is nonnegative at `g`, and `g` is within `2^-E` of the logarithms `ℓ` of the absolute minors,
then there are prices `p̂` solving the system of Section 4.3 at `g` such that for every answer
`B` computed as in Section 4.4 with rounding error `2^-E` (`CalibAnswer`), the two facts of
the label test hold for `B` and the exact rows at `D(p̂)`. -/
theorem calib_answer_label_test (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (R : Fin r → Prop)
    (hind : LinearIndependent ℝ (fun a => B0 a))
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (g ℓ : MinorIdx r ι → ℝ)
    (htype : ∀ G : Option (MinorIdx r ι) → ℤ, normForm G ≤ 2 ^ calibK (Fintype.card ι) r →
      0 ≤ evalForm f G → 0 ≤ evalForm g G)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k))
    (hgℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - g (minorIdx k (earlierPiv t k) s)|
        ≤ (1 / 2 : ℝ) ^ calibE (Fintype.card ι) r)
    (hℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|) :
    ∃ ph : ι → ℝ, CommonLift B0 piv f p (calibE (Fintype.card ι) r) g ph ∧
      ∀ B : Fin r → (ι → ℝ) × (ι → ℝ),
        CalibAnswer B0 t f p ((1 / 2 : ℝ) ^ calibE (Fintype.card ι) r) B →
        (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.1 i) ∧
            (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.2 i))) ∧
        (∀ ξ : Fin r → ℝ,
          (∀ i, (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ≤ 1) ∧
            (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ≤ 1)) →
          ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.1 i) ∧
            ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.2 i)) := by
  have hd := pivotMinor_ne_zero B0 hind piv hsupp t ht
  have hpiv := pivots_ne_zero B0 hind piv hsupp t ht
  have hE2 : 2 ≤ calibE (Fintype.card ι) r := by unfold calibE; omega
  obtain ⟨ph, hph, hlab⟩ := exists_lift_label_test B0 R hind h0 horth piv f p
    (calibE (Fintype.card ι) r) (by omega) hsupp hmax g ℓ (calibK (Fintype.card ι) r)
    (calibK_spec _ _) htype t ht hgℓ hℓ (calibSign B0 t) (fun k => abs_calibSign B0 t k (hd k))
  refine ⟨ph, hph, fun B hB => hlab B fun j i => ?_⟩
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hr : 1 ≤ r := by have := j.isLt; omega
  have hη := four_mul_calibE_le (Fintype.card ι) r hN hr
  have hcl := calibAnswer_close B0 piv f p (calibE (Fintype.card ι) r) hE2 hmax g ℓ ph hph t ht
    hpiv hd hgℓ hℓ _ B hB j
  exact ⟨(hcl (Sum.inl i)).trans hη, (hcl (Sum.inr i)).trans hη⟩

end SPLP
