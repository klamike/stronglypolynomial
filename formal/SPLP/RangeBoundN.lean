import SPLP.RangeBound

/-!
# The demand bound of Section 5 in terms of `N`

`RangeBound.lean` transcribes the preprint's formulas for the bound `F` on the compressed
substitutes as a function `cF D K` of the constant `D` and the precision parameter `K`, and
proves `D⁴ K ≤ log₂ (cF D K) ≤ 64 D⁴ (K + ⌈log₂ D⌉ + 3)`. The range of the price search is
`R = 4F`. This file specializes those two bounds to the constant
`Dnew d = 12 d² ⌈log₂ (d+1)⌉` of `minors_dissociated_card_lt` with `d = 2N` columns, and to a
precision `K ≤ a N^j`:

  `(48 N² L)⁴ K ≤ log₂ F`  and  `log₂ R ≤ 339738624 (a + 16) N^(8+j) L⁴`,  `L = ⌈log₂ (2N+1)⌉`.

For `j = 3` this is order `N^11 log⁴ N`, for `j = 1` order `N^9 log⁴ N`.

These are statements about the function `cF`. That `cF` is the bound the preprint's
algorithm needs, that Section 5 goes through with `Dnew` in place of `(d+1)^6`, and the
value of `K` are not part of this file.
-/

namespace SPLP

/-- With `d = 2N` columns the constant is `48 N² ⌈log₂ (2N+1)⌉`. -/
theorem Dnew_two_mul (N : ℕ) : Dnew (2 * N) = 48 * N ^ 2 * Nat.clog 2 (2 * N + 1) := by
  unfold Dnew
  ring

private lemma clog_two_mul_succ_le (N : ℕ) : Nat.clog 2 (2 * N + 1) ≤ N + 1 := by
  apply Nat.clog_le_of_le_pow
  have h : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ (N + 1) = 2 * 2 ^ N := by ring
  omega

private lemma clog_Dnew_le (N : ℕ) :
    Nat.clog 2 (48 * N ^ 2 * Nat.clog 2 (2 * N + 1)) ≤ 6 + 3 * Nat.clog 2 (2 * N + 1) := by
  have hL : 2 * N + 1 ≤ 2 ^ Nat.clog 2 (2 * N + 1) := Nat.le_pow_clog (by norm_num) _
  generalize Nat.clog 2 (2 * N + 1) = L at hL ⊢
  apply Nat.clog_le_of_le_pow
  have hN : N ≤ 2 ^ L := by omega
  have hLL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  calc 48 * N ^ 2 * L ≤ 64 * (2 ^ L) ^ 2 * 2 ^ L :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hN 2)) hLL
    _ = 2 ^ (6 + 3 * L) := by ring

/-- Upper bound for the range `R = 4F` with the constant `Dnew (2N)` and a precision
`K ≤ a N^j`, `j ≥ 1`: `log₂ R ≤ 339738624 (a + 16) N^(8+j) ⌈log₂ (2N+1)⌉⁴`. -/
theorem range_new_le (N K a j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) (hK : K ≤ a * N ^ j) :
    4 * cF (Dnew (2 * N)) K ≤
      2 ^ (339738624 * (a + 16) * N ^ (8 + j) * Nat.clog 2 (2 * N + 1) ^ 4) := by
  have hF := cF_new_le (2 * N) K (by omega)
  rw [Dnew_two_mul] at hF ⊢
  have hc := clog_Dnew_le N
  have hL1 : 1 ≤ Nat.clog 2 (2 * N + 1) := Nat.clog_pos (by norm_num) (by omega)
  have hLN := clog_two_mul_succ_le N
  generalize Nat.clog 2 (48 * N ^ 2 * Nat.clog 2 (2 * N + 1)) = c at hF hc
  generalize Nat.clog 2 (2 * N + 1) = L at hF hc hL1 hLN ⊢
  have hNj : N ≤ N ^ j := Nat.le_self_pow (by omega) N
  have hsum : K + c + 3 ≤ (a + 15) * N ^ j := by nlinarith
  have hpos : 1 ≤ N ^ 8 * L ^ 4 := Nat.mul_pos (pow_pos hN 8) (pow_pos hL1 4)
  have hNj1 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  have hexp : 2 + 64 * (48 * N ^ 2 * L) ^ 4 * (K + c + 3) ≤
      339738624 * (a + 16) * N ^ (8 + j) * L ^ 4 := by
    have e1 : 64 * (48 * N ^ 2 * L) ^ 4 * (K + c + 3) = 339738624 * (N ^ 8 * L ^ 4) * (K + c + 3) := by
      ring
    have e2 : 339738624 * (a + 16) * N ^ (8 + j) * L ^ 4 =
        339738624 * (N ^ 8 * L ^ 4) * ((a + 15) * N ^ j) + 339738624 * (N ^ 8 * L ^ 4) * N ^ j := by
      rw [pow_add]; ring
    rw [e1, e2]
    have h1 := Nat.mul_le_mul_left (339738624 * (N ^ 8 * L ^ 4)) hsum
    have h2 : 2 ≤ 339738624 * (N ^ 8 * L ^ 4) * N ^ j := by
      calc 2 ≤ 339738624 * 1 * 1 := by norm_num
        _ ≤ 339738624 * (N ^ 8 * L ^ 4) * N ^ j :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos) hNj1
    omega
  calc 4 * cF (48 * N ^ 2 * L) K ≤ 2 ^ 2 * 2 ^ (64 * (48 * N ^ 2 * L) ^ 4 * (K + c + 3)) :=
        Nat.mul_le_mul (by norm_num) hF
    _ = 2 ^ (2 + 64 * (48 * N ^ 2 * L) ^ 4 * (K + c + 3)) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp

/-- Lower bound for the same function: `log₂ F ≥ (48 N² ⌈log₂ (2N+1)⌉)⁴ K`. -/
theorem range_new_ge (N K : ℕ) (hN : 1 ≤ N) :
    2 ^ ((48 * N ^ 2 * Nat.clog 2 (2 * N + 1)) ^ 4 * K) ≤ cF (Dnew (2 * N)) K := by
  rw [← Dnew_two_mul]
  refine le_cF _ _ ?_
  rw [Dnew_two_mul]
  have hL1 : 1 ≤ Nat.clog 2 (2 * N + 1) := Nat.clog_pos (by norm_num) (by omega)
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  nlinarith [Nat.mul_le_mul hN2 hL1]

/-- A precision of at most `10⁴ N³` bits: `log₂ R ≤ 339738624 · 10016 · N^11 ⌈log₂ (2N+1)⌉⁴`. -/
theorem range_new_le_cubic (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ 10 ^ 4 * N ^ 3) :
    4 * cF (Dnew (2 * N)) K ≤
      2 ^ (339738624 * 10016 * N ^ 11 * Nat.clog 2 (2 * N + 1) ^ 4) :=
  range_new_le N K (10 ^ 4) 3 hN (by norm_num) hK

/-- A precision of at most `a N` bits: `log₂ R ≤ 339738624 (a + 16) N^9 ⌈log₂ (2N+1)⌉⁴`. -/
theorem range_new_le_linear (N K a : ℕ) (hN : 1 ≤ N) (hK : K ≤ a * N) :
    4 * cF (Dnew (2 * N)) K ≤
      2 ^ (339738624 * (a + 16) * N ^ 9 * Nat.clog 2 (2 * N + 1) ^ 4) :=
  range_new_le N K a 1 hN le_rfl (by simpa using hK)

/-- The hypotheses of `range_new_le_cubic` and `range_new_le_linear` hold in a
non-degenerate case: dimension `N = 2` with `K = 10⁴ · 2³` and with `K = 4 · 2`. -/
example : 4 * cF (Dnew (2 * 2)) (10 ^ 4 * 2 ^ 3) ≤
    2 ^ (339738624 * 10016 * 2 ^ 11 * Nat.clog 2 (2 * 2 + 1) ^ 4) :=
  range_new_le_cubic 2 _ (by norm_num) le_rfl

example : 4 * cF (Dnew (2 * 2)) (4 * 2) ≤
    2 ^ (339738624 * (4 + 16) * 2 ^ 9 * Nat.clog 2 (2 * 2 + 1) ^ 4) :=
  range_new_le_linear 2 _ 4 (by norm_num) le_rfl

end SPLP
