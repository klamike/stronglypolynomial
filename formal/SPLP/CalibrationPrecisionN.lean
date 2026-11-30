import Mathlib
import SPLP.CalibrationAnswerTest
import SPLP.RangeBoundN

/-!
# The precision parameter `K` of calibration in terms of `N`, and the transcribed range

`calib_answer_label_test` and `promise_label_test` use the precisions
`calibE N r = 11 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌊(8 (r - 1) + 4) / 5⌋` (bits of the logarithms and of
the rounding) and `calibK N r = E + ⌈log₂ (E + 2)⌉ + ⌈log₂ N⌉` (the parameter `K` of the
preprint's Theorem 4). This file bounds them for `r ≤ 2N` rows (there are `2N` slots) and
inserts the bound into `range_new_le_linear` (`SPLP/RangeBoundN.lean`).

* `calibE_le`: `calibE N r ≤ 12 + 2 ⌈log₂ N⌉ + ⌊16 N / 5⌋`.
* `calibK_le`: `calibK N r ≤ 17 + 4 ⌈log₂ N⌉ + ⌊16 N / 5⌋`.
* `calibK_le_linear`: `calibK N r ≤ 20 N`.
* `range_calib_le`: `4 · cF (Dnew (2N)) (calibK N r) ≤ 2^(12230590464 · N⁹ · ⌈log₂ (2N+1)⌉⁴)`.
* `range_calib_ge`: `2^((48 N² ⌈log₂ (2N+1)⌉)⁴ · calibK N r) ≤ cF (Dnew (2N)) (calibK N r)`.

The last two are statements about the function `cF`, the transcription in
`SPLP/RangeBound.lean` of the preprint's formulas for the bound `F` (Lemmas 5.2 and 5.3,
Section 5.4; the range is `R = 4F`), evaluated at `K = calibK N r` and the constant
`Dnew (2N)`. That the preprint's Section 5 goes through with these parameters is not part of
this file.
-/

namespace SPLP

private lemma clog_le_pred (N : ℕ) (hN : 1 ≤ N) : Nat.clog 2 N ≤ N - 1 := by
  apply Nat.clog_le_of_le_pow
  have h : N - 1 < 2 ^ (N - 1) := Nat.lt_two_pow_self
  omega

/-- `calibE N r ≤ 12 + 2 ⌈log₂ N⌉ + ⌊16 N / 5⌋` for `r ≤ 2N`. -/
theorem calibE_le (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ 2 * N) :
    calibE N r ≤ 12 + 2 * Nat.clog 2 N + 16 * N / 5 := by
  rw [calibE_eq]
  have h1 : Nat.clog 2 r ≤ Nat.clog 2 N + 1 := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) N
    rw [pow_succ]
    omega
  have h2 : (8 * (r - 1) + 4) / 5 ≤ 16 * N / 5 := Nat.div_le_div_right (by omega)
  omega

/-- `calibK N r ≤ 17 + 4 ⌈log₂ N⌉ + ⌊16 N / 5⌋` for `r ≤ 2N`. -/
theorem calibK_le (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ 2 * N) :
    calibK N r ≤ 17 + 4 * Nat.clog 2 N + 16 * N / 5 := by
  have hE := calibE_le N r hN hr
  have hc : Nat.clog 2 (calibE N r + 2) ≤ 5 + Nat.clog 2 N := by
    apply Nat.clog_le_of_le_pow
    have hN2 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
    have hc2 : Nat.clog 2 N ≤ 2 ^ Nat.clog 2 N := Nat.lt_two_pow_self.le
    rw [pow_add]
    generalize 2 ^ Nat.clog 2 N = P at hN2 hc2 ⊢
    omega
  unfold calibK
  omega

/-- `calibK N r ≤ 20 N` for `r ≤ 2N`. -/
theorem calibK_le_linear (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ 2 * N) : calibK N r ≤ 20 * N := by
  have h := calibK_le N r hN hr
  have hc := clog_le_pred N hN
  rcases Nat.lt_or_ge N 2 with h1 | h2
  · obtain rfl : N = 1 := by omega
    have : Nat.clog 2 1 = 0 := by decide
    omega
  · omega

/-- **The transcribed range at the precision of the label test.** For `N ≥ 1` coordinates and
`r ≤ 2N` rows, with `K = calibK N r` and the constant `Dnew (2N)`:
`4 · cF (Dnew (2N)) K ≤ 2^(12230590464 · N⁹ · ⌈log₂ (2N+1)⌉⁴)`. -/
theorem range_calib_le (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ 2 * N) :
    4 * cF (Dnew (2 * N)) (calibK N r) ≤
      2 ^ (12230590464 * N ^ 9 * Nat.clog 2 (2 * N + 1) ^ 4) := by
  have h := range_new_le_linear N (calibK N r) 20 hN (calibK_le_linear N r hN hr)
  have e : 339738624 * (20 + 16) = 12230590464 := by norm_num
  rwa [e] at h

/-- The same function from below: `2^((48 N² ⌈log₂ (2N+1)⌉)⁴ · calibK N r) ≤ cF (Dnew (2N)) K`. -/
theorem range_calib_ge (N r : ℕ) (hN : 1 ≤ N) :
    2 ^ ((48 * N ^ 2 * Nat.clog 2 (2 * N + 1)) ^ 4 * calibK N r) ≤
      cF (Dnew (2 * N)) (calibK N r) :=
  range_new_ge N (calibK N r) hN

/-- The hypotheses of `range_calib_le` hold in a non-degenerate case: `N = 2`, `r = 2`. -/
example : 4 * cF (Dnew (2 * 2)) (calibK 2 2) ≤
    2 ^ (12230590464 * 2 ^ 9 * Nat.clog 2 (2 * 2 + 1) ^ 4) :=
  range_calib_le 2 2 (by norm_num) (by norm_num)

end SPLP
