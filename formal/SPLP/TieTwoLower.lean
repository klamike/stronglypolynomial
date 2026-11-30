import Mathlib
import SPLP.TieTwoAdversary
import SPLP.DimLogLower

/-!
# About `(N / 3) log₂ (R / N ^ (3/2))` queries are necessary

`N` coordinates, integer demands in `[-R, R]`, labels judged with the weak convention
`Hyp.ConsistentAtPos` (and, in the statements `…_nonneg`, with the preprint's convention).
`dim_log_lower_sharp_intVal_misses` needs `R ≥ N² (N k + 1) 2 ^ k` and
`dim_log_lower_half_intVal_misses` needs `R ≥ 2 N² 2 ^ k`; the bounds of
`SPLP/SlabLower.lean` lose a factor `log₂ N`. The adversary of `SPLP/TieTwoAdversary.lean`
gives a bound of order `N log₂ (R / N ^ (3/2))`:

* `tie_two_lower_general`: a decision tree of height `h` fails as soon as
  `2 (4 (q + 1)) ^ h (4 (q + 1) N³) ^ (N / 2) ≤ ((2 R) ^ N + 1) q ^ h` (`N / 2` rounded down,
  `q` any natural number);
* `tie_two_lower_intVal_misses` (`q = 1`): if `2 N³ 4 ^ k ≤ R²`, every decision tree of height
  `h` with `3 h + 1 ≤ k N` fails. So with `R ≥ √2 N ^ (3/2) 2 ^ k` more than `(k N - 1) / 3`
  queries are needed;
* `tie_two_lower_log_intVal_misses`: the same with `k = ⌊log₄ ⌊R² / (2 N³)⌋⌋`, that is, every
  decision tree of height `h` with `3 h + 1 ≤ N ⌊log₄ ⌊R² / (2 N³)⌋⌋` fails;
* `tie_two_lower_q_intVal_misses`: if `(q + 1) N³ 4 ^ k ≤ R²`, every decision tree of height
  `h ≤ q j` with `2 h + 2 j + 1 ≤ k N` fails (for large `q` the bound tends to `k N / 2`);
* `tie_two_lower_sharp_intVal_misses` (`q = k`): if `(k + 1) N³ 4 ^ k ≤ R²`, every decision
  tree of height `h` with `2 h + N + 2 ≤ k N` fails;
* `tie_two_lower_fin_256`: an instance (256 coordinates, `R = 2 ^ 21`, height at most 839).

"Fails" means: some hypothesis agrees with all answers of a branch whose result misses one of
its demands.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace TieTwo

open DimLogLower

/-- If `K 4 ^ k ≤ M²` and `2 ^ k ≤ M` then `K ^ (N / 2) 2 ^ (k N) ≤ M ^ N` (`N / 2` rounded
down). -/
theorem half_pow_le (K M k N : ℕ) (h1 : K * 4 ^ k ≤ M ^ 2) (h2 : 2 ^ k ≤ M) :
    K ^ (N / 2) * 2 ^ (k * N) ≤ M ^ N := by
  have hN : 2 * (N / 2) + N % 2 = N := Nat.div_add_mod N 2
  have e1 : 2 ^ (k * N) = (4 ^ k) ^ (N / 2) * (2 ^ k) ^ (N % 2) := by
    have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [h4, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    calc k * N = k * (2 * (N / 2) + N % 2) := by rw [hN]
      _ = 2 * k * (N / 2) + k * (N % 2) := by ring
  have e2 : M ^ N = (M ^ 2) ^ (N / 2) * M ^ (N % 2) := by
    rw [← pow_mul, ← pow_add, hN]
  rw [e1, e2, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)

/-- `2 ^ k ≤ 2 R` when `c N³ 4 ^ k ≤ R²` with `c, N ≥ 1`. -/
theorem two_pow_le (c N R k : ℕ) (hc : 0 < c) (hN : 0 < N) (hR : c * N ^ 3 * 4 ^ k ≤ R ^ 2) :
    2 ^ k ≤ 2 * R := by
  have h1 : (2 ^ k) ^ 2 ≤ R ^ 2 := by
    calc (2 ^ k) ^ 2 = 1 * 4 ^ k := by rw [one_mul, ← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ c * N ^ 3 * 4 ^ k := Nat.mul_le_mul_right _ (Nat.mul_pos hc (by positivity))
      _ ≤ R ^ 2 := hR
  have h2 : 2 ^ k ≤ R := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  omega

/-- The condition of `tie_two_lower_general` for `q = 1`: range `R² ≥ 2 N³ 4 ^ k`, height `h`
with `3 h + 1 ≤ k N`. -/
theorem arith_one (N R k h : ℕ) (hN : 0 < N) (hR : 2 * N ^ 3 * 4 ^ k ≤ R ^ 2)
    (hS : 3 * h + 1 ≤ k * N) :
    2 * (4 * (1 + 1)) ^ h * (4 * (1 + 1) * N ^ 3) ^ (N / 2) ≤ ((2 * R) ^ N + 1) * 1 ^ h := by
  have e3 : 2 * 8 ^ h ≤ 2 ^ (k * N) := by
    have : (8 : ℕ) ^ h = 2 ^ (3 * h) := by rw [pow_mul]; norm_num
    rw [this, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : (8 * N ^ 3) ^ (N / 2) * 2 ^ (k * N) ≤ (2 * R) ^ N :=
    half_pow_le _ _ k N (by nlinarith) (two_pow_le 2 N R k (by norm_num) hN hR)
  calc 2 * (4 * (1 + 1)) ^ h * (4 * (1 + 1) * N ^ 3) ^ (N / 2)
      = (8 * N ^ 3) ^ (N / 2) * (2 * 8 ^ h) := by norm_num; ring
    _ ≤ (8 * N ^ 3) ^ (N / 2) * 2 ^ (k * N) := Nat.mul_le_mul_left _ e3
    _ ≤ (2 * R) ^ N := e4
    _ ≤ ((2 * R) ^ N + 1) * 1 ^ h := by rw [one_pow, mul_one]; omega

/-- `(q + 1) ^ h ≤ 4 ^ j q ^ h` when `h ≤ q j` (since `(1 + 1 / q) ^ q < e < 4`). -/
theorem succ_pow_le_four_pow_mul (q h j : ℕ) (hq : 0 < q) (hh : h ≤ q * j) :
    (q + 1) ^ h ≤ 4 ^ j * q ^ h := by
  have e1 : (q + 1) ^ h * q ^ (q * j - h) ≤ 4 ^ j * q ^ h * q ^ (q * j - h) := by
    calc (q + 1) ^ h * q ^ (q * j - h)
        ≤ (q + 1) ^ h * (q + 1) ^ (q * j - h) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = ((q + 1) ^ q) ^ j := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ (4 * q ^ q) ^ j := Nat.pow_le_pow_left (succ_pow_le_four_mul_pow q) j
      _ = 4 ^ j * q ^ (h + (q * j - h)) := by
          rw [mul_pow, ← pow_mul]; congr 2; omega
      _ = 4 ^ j * q ^ h * q ^ (q * j - h) := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right e1 (by positivity)

/-- The condition of `tie_two_lower_general` for the threshold `q / (q + 1)`: range
`R² ≥ (q + 1) N³ 4 ^ k`, height `h ≤ q j` with `2 h + 2 j + 1 ≤ k N`. -/
theorem arith_q (N R k h q j : ℕ) (hN : 0 < N) (hq : 0 < q)
    (hR : (q + 1) * N ^ 3 * 4 ^ k ≤ R ^ 2) (hh : h ≤ q * j)
    (hS : 2 * h + 2 * j + 1 ≤ k * N) :
    2 * (4 * (q + 1)) ^ h * (4 * (q + 1) * N ^ 3) ^ (N / 2)
      ≤ ((2 * R) ^ N + 1) * q ^ h := by
  have e2 : (q + 1) ^ h ≤ 4 ^ j * q ^ h := succ_pow_le_four_pow_mul q h j hq hh
  have e3 : 2 * 4 ^ h * 4 ^ j ≤ 2 ^ (k * N) := by
    have : ∀ m : ℕ, (4 : ℕ) ^ m = 2 ^ (2 * m) := fun m => by rw [pow_mul]; norm_num
    rw [this h, this j, ← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : (4 * (q + 1) * N ^ 3) ^ (N / 2) * 2 ^ (k * N) ≤ (2 * R) ^ N :=
    half_pow_le _ _ k N (by nlinarith) (two_pow_le (q + 1) N R k (by omega) hN hR)
  calc 2 * (4 * (q + 1)) ^ h * (4 * (q + 1) * N ^ 3) ^ (N / 2)
      = (4 * (q + 1) * N ^ 3) ^ (N / 2) * (2 * 4 ^ h * (q + 1) ^ h) := by rw [mul_pow]; ring
    _ ≤ (4 * (q + 1) * N ^ 3) ^ (N / 2) * (2 * 4 ^ h * (4 ^ j * q ^ h)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
    _ = (4 * (q + 1) * N ^ 3) ^ (N / 2) * (2 * 4 ^ h * 4 ^ j) * q ^ h := by ring
    _ ≤ (4 * (q + 1) * N ^ 3) ^ (N / 2) * 2 ^ (k * N) * q ^ h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e3)
    _ ≤ (2 * R) ^ N * q ^ h := Nat.mul_le_mul_right _ e4
    _ ≤ ((2 * R) ^ N + 1) * q ^ h := Nat.mul_le_mul_right _ (by omega)

/-- The condition of `tie_two_lower_general` forces `R ≥ 1`. -/
theorem one_le_of_cond (N R q h e : ℕ) (hN : 0 < N)
    (hS : 2 * (4 * (q + 1)) ^ h * (4 * (q + 1) * N ^ 3) ^ e ≤ ((2 * R) ^ N + 1) * q ^ h) :
    1 ≤ R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exfalso
    have h0 : (2 * 0) ^ N = 0 := by rw [Nat.mul_zero]; exact Nat.zero_pow hN
    rw [h0] at hS
    have h1 : q ^ h ≤ (4 * (q + 1)) ^ h := Nat.pow_le_pow_left (by omega) h
    have h2 : 0 < (4 * (q + 1)) ^ h := by positivity
    have h3 : 0 < (4 * (q + 1) * N ^ 3) ^ e := by positivity
    have h4 : (4 * (q + 1)) ^ h ≤ (4 * (q + 1)) ^ h * (4 * (q + 1) * N ^ 3) ^ e :=
      Nat.le_mul_of_pos_right _ h3
    nlinarith
  · exact hR

end TieTwo

open TieTwo

/-- **The bound with a free parameter `q`.** `N` coordinates, integer demands in `[-R, R]`. A
decision tree of height `h` with
`2 (4 (q + 1)) ^ h (4 (q + 1) N³) ^ (N / 2) ≤ ((2 R) ^ N + 1) q ^ h` (`N / 2` rounded down)
does not solve the price problem: some hypothesis agrees (weak convention) with all answers of
a branch whose result misses one of its demands. -/
theorem tie_two_lower_general [Fintype ι] [DecidableEq ι] [Nonempty ι] (R q : ℕ)
    (S : Strat ι (ι → ℝ))
    (hS : 2 * (4 * (q + 1)) ^ S.height
        * (4 * (q + 1) * Fintype.card ι ^ 3) ^ (Fintype.card ι / 2)
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hR : 1 ≤ R := one_le_of_cond _ R q _ _ Fintype.card_pos hS
  have h1 : MidLower.BoxSurvives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (Fintype.card ι)
      (2 * R - 1) S.height :=
    boxSurvives_tieTwo _ _ q S.height (2 * R - 1)
      (by rw [show 2 * R - 1 + 1 = 2 * R by omega]; exact hS)
  exact MidLower.misses_of_survives R S.height
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S le_rfl

/-- `tie_two_lower_general` in the preprint's convention (labels constrained also at maximum
surplus zero). -/
theorem tie_two_lower_general_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R q : ℕ)
    (S : Strat ι (ι → ℝ))
    (hS : 2 * (4 * (q + 1)) ^ S.height
        * (4 * (q + 1) * Fintype.card ι ^ 3) ^ (Fintype.card ι / 2)
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hR : 1 ≤ R := one_le_of_cond _ R q _ _ Fintype.card_pos hS
  have h1 : MidLower.BoxSurvives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (Fintype.card ι)
      (2 * R - 1) S.height :=
    boxSurvives_tieTwo _ _ q S.height (2 * R - 1)
      (by rw [show 2 * R - 1 + 1 = 2 * R by omega]; exact hS)
  exact MidLower.misses_of_survives_nonneg R S.height
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S le_rfl

/-- **More than `(k N - 1) / 3` queries for `R² ≥ 2 N³ 4 ^ k`.** `N` coordinates, integer
demands in `[-R, R]` with `2 N³ 4 ^ k ≤ R²` (that is, `R ≥ √2 N ^ (3/2) 2 ^ k`). No decision
tree of height `h` with `3 h + 1 ≤ k N` solves the price problem: some hypothesis agrees (weak
convention) with all answers of a branch whose result misses one of its demands. -/
theorem tie_two_lower_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : 2 * Fintype.card ι ^ 3 * 4 ^ k ≤ R ^ 2) (S : Strat ι (ι → ℝ))
    (hS : 3 * S.height + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_two_lower_general R 1 S (arith_one _ R k _ Fintype.card_pos hR hS)

/-- `tie_two_lower_intVal_misses` in the preprint's convention. -/
theorem tie_two_lower_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : 2 * Fintype.card ι ^ 3 * 4 ^ k ≤ R ^ 2) (S : Strat ι (ι → ℝ))
    (hS : 3 * S.height + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_two_lower_general_nonneg R 1 S (arith_one _ R k _ Fintype.card_pos hR hS)

/-- **Height at most `(N / 3) log₂ (R / (√2 N ^ (3/2)))` fails, in closed form.** `N`
coordinates, integer demands in `[-R, R]`. No decision tree of height `h` with
`3 h + 1 ≤ N ⌊log₄ ⌊R² / (2 N³)⌋⌋` solves the price problem (weak convention). This is
`tie_two_lower_intVal_misses` with the largest admissible `k`; `Nat.log 4 x` is the largest `k`
with `4 ^ k ≤ x` (and `0` for `x = 0`). -/
theorem tie_two_lower_log_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ))
    (hS : 3 * S.height + 1 ≤ Nat.log 4 (R ^ 2 / (2 * Fintype.card ι ^ 3)) * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine tie_two_lower_intVal_misses R (Nat.log 4 (R ^ 2 / (2 * Fintype.card ι ^ 3))) ?_ S hS
  rcases Nat.eq_zero_or_pos (R ^ 2 / (2 * Fintype.card ι ^ 3)) with h0 | hpos
  · rw [h0, Nat.log_zero_right] at hS
    omega
  · calc 2 * Fintype.card ι ^ 3 * 4 ^ Nat.log 4 (R ^ 2 / (2 * Fintype.card ι ^ 3))
        ≤ 2 * Fintype.card ι ^ 3 * (R ^ 2 / (2 * Fintype.card ι ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 hpos.ne')
      _ ≤ R ^ 2 := Nat.mul_div_le _ _

/-- **Height `h ≤ q j` with `2 h + 2 j + 1 ≤ k N` fails for `R² ≥ (q + 1) N³ 4 ^ k`.** `N`
coordinates, integer demands in `[-R, R]` with `(q + 1) N³ 4 ^ k ≤ R²`, `q ≥ 1`. No decision
tree of height `h` with `h ≤ q j` and `2 h + 2 j + 1 ≤ k N` solves the price problem (weak
convention). With `j` about `h / q` the bound on the height is about `k N q / (2 q + 2)`. -/
theorem tie_two_lower_q_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k q j : ℕ)
    (hq : 0 < q) (hR : (q + 1) * Fintype.card ι ^ 3 * 4 ^ k ≤ R ^ 2) (S : Strat ι (ι → ℝ))
    (hh : S.height ≤ q * j) (hS : 2 * S.height + 2 * j + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_two_lower_general R q S (TieTwo.arith_q _ R k _ q j Fintype.card_pos hq hR hh hS)

/-- `tie_two_lower_q_intVal_misses` in the preprint's convention. -/
theorem tie_two_lower_q_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R k q j : ℕ) (hq : 0 < q) (hR : (q + 1) * Fintype.card ι ^ 3 * 4 ^ k ≤ R ^ 2)
    (S : Strat ι (ι → ℝ)) (hh : S.height ≤ q * j)
    (hS : 2 * S.height + 2 * j + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_two_lower_general_nonneg R q S (TieTwo.arith_q _ R k _ q j Fintype.card_pos hq hR hh hS)

/-- **More than `((k - 1) N - 2) / 2` queries for `R² ≥ (k + 1) N³ 4 ^ k`.** `N` coordinates,
integer demands in `[-R, R]` with `(k + 1) N³ 4 ^ k ≤ R²` (that is,
`R ≥ √(k + 1) N ^ (3/2) 2 ^ k`). No decision tree of height `h` with `2 h + N + 2 ≤ k N` solves
the price problem (weak convention). (The case `q = k` of `tie_two_lower_general`.) -/
theorem tie_two_lower_sharp_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : (k + 1) * Fintype.card ι ^ 3 * 4 ^ k ≤ R ^ 2) (S : Strat ι (ι → ℝ))
    (hS : 2 * S.height + Fintype.card ι + 2 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hS
    · exact hk
  have h1 : Fintype.card ι ≤ 2 * ((Fintype.card ι + 1) / 2) := by omega
  have h2 : k * Fintype.card ι ≤ k * (2 * ((Fintype.card ι + 1) / 2)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : k * (2 * ((Fintype.card ι + 1) / 2)) = 2 * (k * ((Fintype.card ι + 1) / 2)) := by
    ring
  exact tie_two_lower_q_intVal_misses R k k ((Fintype.card ι + 1) / 2) hk hR S (by omega)
    (by omega)

/-- An instance of `tie_two_lower_q_intVal_misses`: 256 coordinates, integer demands in
`[-2 ^ 21, 2 ^ 21]` (`q = 15`, `k = 7`, `j = 56`; `16 · 256³ · 4⁷ = 2 ^ 42 = R²`): no decision
tree of height at most 839 solves the price problem. -/
theorem tie_two_lower_fin_256 (S : Strat (Fin 256) (Fin 256 → ℝ)) (hS : S.height ≤ 839) :
    ∃ (H : Hyp (Fin 256) (Fin (2 * 2097152 + 1))) (x : Fin 256 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 2097152) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 2097152 (H.a s) ≤ sp x s :=
  tie_two_lower_q_intVal_misses 2097152 7 15 56 (by norm_num)
    (by simp only [Fintype.card_fin]; norm_num) S (by omega)
    (by simp only [Fintype.card_fin]; omega)

end SPLP
