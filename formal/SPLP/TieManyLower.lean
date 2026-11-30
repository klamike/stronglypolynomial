import Mathlib
import SPLP.TieManyAdversary
import SPLP.TieTwoLower

/-!
# About `(N / (r + 1)) log₂ (R / N ^ (1 + 1/r))` queries are necessary, for every `r ≥ 1`

`N` coordinates, integer demands in `[-R, R]`, labels judged with the weak convention
`Hyp.ConsistentAtPos` (and, in the statements `…_nonneg`, with the preprint's convention). The
adversary of `SPLP/TieManyAdversary.lean` tolerates `r` tied classes of farthest coordinates;
`r = 1` is the scheme of `dim_log_lower_general` (with other constants) and `r = 2` that of
`tie_two_lower_general`. The range condition falls from `N²` to `N ^ (1 + 1/r)` and a query
costs `r` bits instead of one:

* `tie_many_lower_general`: for `r ≥ 1`, `2 (q + 1) N ≤ K` and
  `2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`, a decision tree of height `h` fails as soon as
  `2 (2 ^ r (q + 1)) ^ h K ^ N ≤ ((2 R) ^ N + 1) q ^ h`;
* `tie_many_lower_intVal_misses` (`q = 1`): if `2 N ≤ m`, `8 N ^ (r + 1) ≤ m ^ r` and
  `m 2 ^ k ≤ R`, every decision tree of height `h` with `(r + 1) h + 1 ≤ k N` fails. With `m`
  the least such number (about `8 ^ (1/r) N ^ (1 + 1/r)`): more than `(k N - 1) / (r + 1)`
  queries for `R ≥ m 2 ^ k`;
* `tie_many_lower_log_intVal_misses`: the same with `k = ⌊log₂ ⌊R / m⌋⌋`;
* `tie_many_lower_q_intVal_misses`: if `(q + 1) N ≤ m`, `4 (q + 1) N ^ (r + 1) ≤ m ^ r` and
  `m 2 ^ k ≤ R`, every decision tree of height `h ≤ q j` with `r h + 2 j + 1 ≤ k N` fails (for
  large `q` the bound tends to `k N / r`);
* `tie_many_lower_sharp_intVal_misses` (`q = k`, `j = N`): if `(k + 1) N ≤ m`,
  `4 (k + 1) N ^ (r + 1) ≤ m ^ r` and `m 2 ^ k ≤ R`, every decision tree of height `h` with
  `r h + 2 N + 1 ≤ k N` fails;
* `tie_many_lower_fin_big`: an instance with `r = 3` (`2 ^ 20` coordinates, `R = 2 ^ 33`).

"Fails" means: some hypothesis agrees with all answers of a branch whose result misses one of
its demands.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace TieMany

/-- The condition of `tie_many_lower_general` forces `R ≥ 1`. -/
theorem one_le_of_cond (N R q h A K : ℕ) (hN : 0 < N) (hA : q ≤ A) (hA0 : 0 < A) (hK : 0 < K)
    (hS : 2 * A ^ h * K ^ N ≤ ((2 * R) ^ N + 1) * q ^ h) : 1 ≤ R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exfalso
    have h0 : (2 * 0) ^ N = 0 := by rw [Nat.mul_zero]; exact Nat.zero_pow hN
    rw [h0] at hS
    have h1 : q ^ h ≤ A ^ h := Nat.pow_le_pow_left hA h
    have h2 : 0 < A ^ h := by positivity
    have h3 : 0 < K ^ N := by positivity
    have h4 : A ^ h ≤ A ^ h * K ^ N := Nat.le_mul_of_pos_right _ h3
    nlinarith
  · exact hR

/-- `2 c (2 N) ^ (r + 1) ≤ (2 m) ^ r` when `4 c N ^ (r + 1) ≤ m ^ r`. -/
theorem pow_cond (c N m r : ℕ) (hm : 4 * c * N ^ (r + 1) ≤ m ^ r) :
    2 * c * (2 * N) ^ (r + 1) ≤ (2 * m) ^ r := by
  calc 2 * c * (2 * N) ^ (r + 1) = 2 ^ r * (4 * c * N ^ (r + 1)) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ 2 ^ r * m ^ r := Nat.mul_le_mul_left _ hm
    _ = (2 * m) ^ r := by rw [mul_pow]

/-- `(2 m) ^ N 2 ^ (k N) ≤ (2 R) ^ N` when `m 2 ^ k ≤ R`. -/
theorem range_cond (N R k m : ℕ) (hR : m * 2 ^ k ≤ R) :
    (2 * m) ^ N * 2 ^ (k * N) ≤ (2 * R) ^ N := by
  calc (2 * m) ^ N * 2 ^ (k * N) = (2 * (m * 2 ^ k)) ^ N := by rw [pow_mul, ← mul_pow]; ring
    _ ≤ (2 * R) ^ N := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hR) N

/-- The condition of `tie_many_lower_general` for `q = 1` and `K = 2 m`. -/
theorem arith_one (r N R k m h : ℕ) (hR : m * 2 ^ k ≤ R) (hS : (r + 1) * h + 1 ≤ k * N) :
    2 * (2 ^ r * (1 + 1)) ^ h * (2 * m) ^ N ≤ ((2 * R) ^ N + 1) * 1 ^ h := by
  have e3 : 2 * (2 ^ r * (1 + 1)) ^ h ≤ 2 ^ (k * N) := by
    have : (2 ^ r * (1 + 1)) ^ h = 2 ^ ((r + 1) * h) := by rw [← pow_succ, pow_mul]
    rw [this, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * (2 ^ r * (1 + 1)) ^ h * (2 * m) ^ N
      = (2 * m) ^ N * (2 * (2 ^ r * (1 + 1)) ^ h) := by ring
    _ ≤ (2 * m) ^ N * 2 ^ (k * N) := Nat.mul_le_mul_left _ e3
    _ ≤ (2 * R) ^ N := range_cond N R k m hR
    _ ≤ ((2 * R) ^ N + 1) * 1 ^ h := by rw [one_pow, mul_one]; omega

/-- The condition of `tie_many_lower_general` for the threshold `q / (q + 1)` and `K = 2 m`:
height `h ≤ q j` with `r h + 2 j + 1 ≤ k N`. -/
theorem arith_q (r N R k m h q j : ℕ) (hq : 0 < q) (hR : m * 2 ^ k ≤ R) (hh : h ≤ q * j)
    (hS : r * h + 2 * j + 1 ≤ k * N) :
    2 * (2 ^ r * (q + 1)) ^ h * (2 * m) ^ N ≤ ((2 * R) ^ N + 1) * q ^ h := by
  have e2 : (q + 1) ^ h ≤ 4 ^ j * q ^ h := TieTwo.succ_pow_le_four_pow_mul q h j hq hh
  have e3 : 2 * 2 ^ (r * h) * 4 ^ j ≤ 2 ^ (k * N) := by
    have : (4 : ℕ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    rw [this, ← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * (2 ^ r * (q + 1)) ^ h * (2 * m) ^ N
      = (2 * m) ^ N * (2 * 2 ^ (r * h) * (q + 1) ^ h) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (2 * m) ^ N * (2 * 2 ^ (r * h) * (4 ^ j * q ^ h)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
    _ = (2 * m) ^ N * (2 * 2 ^ (r * h) * 4 ^ j) * q ^ h := by ring
    _ ≤ (2 * m) ^ N * 2 ^ (k * N) * q ^ h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e3)
    _ ≤ (2 * R) ^ N * q ^ h := Nat.mul_le_mul_right _ (range_cond N R k m hR)
    _ ≤ ((2 * R) ^ N + 1) * q ^ h := Nat.mul_le_mul_right _ (by omega)

end TieMany

open TieMany

/-- **The bound with `r` tolerated classes and free parameters `q`, `K`.** `N` coordinates,
integer demands in `[-R, R]`; `r ≥ 1`, `2 (q + 1) N ≤ K` and
`2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`. A decision tree of height `h` with
`2 (2 ^ r (q + 1)) ^ h K ^ N ≤ ((2 R) ^ N + 1) q ^ h` does not solve the price problem: some
hypothesis agrees (weak convention) with all answers of a branch whose result misses one of its
demands. -/
theorem tie_many_lower_general [Fintype ι] [DecidableEq ι] [Nonempty ι] (r R q K : ℕ)
    (hr : 1 ≤ r) (hK1 : 2 * (q + 1) * Fintype.card ι ≤ K)
    (hKr : 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) ≤ K ^ r) (S : Strat ι (ι → ℝ))
    (hS : 2 * (2 ^ r * (q + 1)) ^ S.height * K ^ Fintype.card ι
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hK1
  have hR : 1 ≤ R := one_le_of_cond _ R q _ _ K hN (by nlinarith [Nat.one_le_two_pow (n := r)])
    (by positivity) hK hS
  have h1 : MidLower.BoxSurvives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (Fintype.card ι)
      (2 * R - 1) S.height :=
    boxSurvives_tieMany r hr _ _ q K S.height (2 * R - 1) hK1 hKr
      (by rw [show 2 * R - 1 + 1 = 2 * R by omega]; exact hS)
  exact MidLower.misses_of_survives R S.height
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S le_rfl

/-- `tie_many_lower_general` in the preprint's convention (labels constrained also at maximum
surplus zero). -/
theorem tie_many_lower_general_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (r R q K : ℕ)
    (hr : 1 ≤ r) (hK1 : 2 * (q + 1) * Fintype.card ι ≤ K)
    (hKr : 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) ≤ K ^ r) (S : Strat ι (ι → ℝ))
    (hS : 2 * (2 ^ r * (q + 1)) ^ S.height * K ^ Fintype.card ι
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hK1
  have hR : 1 ≤ R := one_le_of_cond _ R q _ _ K hN (by nlinarith [Nat.one_le_two_pow (n := r)])
    (by positivity) hK hS
  have h1 : MidLower.BoxSurvives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (Fintype.card ι)
      (2 * R - 1) S.height :=
    boxSurvives_tieMany r hr _ _ q K S.height (2 * R - 1) hK1 hKr
      (by rw [show 2 * R - 1 + 1 = 2 * R by omega]; exact hS)
  exact MidLower.misses_of_survives_nonneg R S.height
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S le_rfl

/-- **More than `(k N - 1) / (r + 1)` queries for `R ≥ m 2 ^ k`, `m` of order
`N ^ (1 + 1/r)`.** `N` coordinates, integer demands in `[-R, R]`; `r ≥ 1` and a natural number
`m` with `2 N ≤ m`, `8 N ^ (r + 1) ≤ m ^ r` and `m 2 ^ k ≤ R`. No decision tree of height `h`
with `(r + 1) h + 1 ≤ k N` solves the price problem: some hypothesis agrees (weak convention)
with all answers of a branch whose result misses one of its demands. -/
theorem tie_many_lower_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (r R k m : ℕ)
    (hr : 1 ≤ r) (hm1 : 2 * Fintype.card ι ≤ m)
    (hm : 8 * Fintype.card ι ^ (r + 1) ≤ m ^ r) (hR : m * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : (r + 1) * S.height + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_many_lower_general r R 1 (2 * m) hr (by omega)
    (pow_cond (1 + 1) _ m r (by omega)) S (arith_one r _ R k m _ hR hS)

/-- `tie_many_lower_intVal_misses` in the preprint's convention. -/
theorem tie_many_lower_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r R k m : ℕ) (hr : 1 ≤ r) (hm1 : 2 * Fintype.card ι ≤ m)
    (hm : 8 * Fintype.card ι ^ (r + 1) ≤ m ^ r) (hR : m * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : (r + 1) * S.height + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_many_lower_general_nonneg r R 1 (2 * m) hr (by omega)
    (pow_cond (1 + 1) _ m r (by omega)) S (arith_one r _ R k m _ hR hS)

/-- **Height at most `(N / (r + 1)) log₂ (R / m)` fails, in closed form.** `N` coordinates,
integer demands in `[-R, R]`; `r ≥ 1` and a natural number `m` with `2 N ≤ m` and
`8 N ^ (r + 1) ≤ m ^ r`. No decision tree of height `h` with
`(r + 1) h + 1 ≤ N ⌊log₂ ⌊R / m⌋⌋` solves the price problem (weak convention). This is
`tie_many_lower_intVal_misses` with the largest admissible `k`. -/
theorem tie_many_lower_log_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (r R m : ℕ)
    (hr : 1 ≤ r) (hm1 : 2 * Fintype.card ι ≤ m)
    (hm : 8 * Fintype.card ι ^ (r + 1) ≤ m ^ r) (S : Strat ι (ι → ℝ))
    (hS : (r + 1) * S.height + 1 ≤ Nat.log 2 (R / m) * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine tie_many_lower_intVal_misses r R (Nat.log 2 (R / m)) m hr hm1 hm ?_ S hS
  rcases Nat.eq_zero_or_pos (R / m) with h0 | hpos
  · rw [h0, Nat.log_zero_right] at hS
    omega
  · calc m * 2 ^ Nat.log 2 (R / m) ≤ m * (R / m) :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hpos.ne')
      _ ≤ R := Nat.mul_div_le _ _

/-- **Height `h ≤ q j` with `r h + 2 j + 1 ≤ k N` fails for `R ≥ m 2 ^ k`.** `N` coordinates,
integer demands in `[-R, R]`; `r ≥ 1`, `q ≥ 1` and a natural number `m` with `(q + 1) N ≤ m`,
`4 (q + 1) N ^ (r + 1) ≤ m ^ r` and `m 2 ^ k ≤ R`. No decision tree of height `h` with `h ≤ q j`
and `r h + 2 j + 1 ≤ k N` solves the price problem (weak convention). With `j` about `h / q` the
bound on the height is about `k N / (r + 2 / q)`. -/
theorem tie_many_lower_q_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r R k q j m : ℕ) (hr : 1 ≤ r) (hq : 0 < q) (hm1 : (q + 1) * Fintype.card ι ≤ m)
    (hm : 4 * (q + 1) * Fintype.card ι ^ (r + 1) ≤ m ^ r) (hR : m * 2 ^ k ≤ R)
    (S : Strat ι (ι → ℝ)) (hh : S.height ≤ q * j)
    (hS : r * S.height + 2 * j + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_many_lower_general r R q (2 * m) hr (by nlinarith)
    (pow_cond (q + 1) _ m r hm) S (TieMany.arith_q r _ R k m _ q j hq hR hh hS)

/-- `tie_many_lower_q_intVal_misses` in the preprint's convention. -/
theorem tie_many_lower_q_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r R k q j m : ℕ) (hr : 1 ≤ r) (hq : 0 < q) (hm1 : (q + 1) * Fintype.card ι ≤ m)
    (hm : 4 * (q + 1) * Fintype.card ι ^ (r + 1) ≤ m ^ r) (hR : m * 2 ^ k ≤ R)
    (S : Strat ι (ι → ℝ)) (hh : S.height ≤ q * j)
    (hS : r * S.height + 2 * j + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  tie_many_lower_general_nonneg r R q (2 * m) hr (by nlinarith)
    (pow_cond (q + 1) _ m r hm) S (TieMany.arith_q r _ R k m _ q j hq hR hh hS)

/-- **More than `((k - 2) N - 1) / r` queries for `R ≥ m 2 ^ k`, `m` of order
`(k + 1) ^ (1/r) N ^ (1 + 1/r)`.** `N` coordinates, integer demands in `[-R, R]`; `r ≥ 1` and a
natural number `m` with `(k + 1) N ≤ m`, `4 (k + 1) N ^ (r + 1) ≤ m ^ r` and `m 2 ^ k ≤ R`. No
decision tree of height `h` with `r h + 2 N + 1 ≤ k N` solves the price problem (weak
convention). (The case `q = k`, `j = N` of `tie_many_lower_q_intVal_misses`.) -/
theorem tie_many_lower_sharp_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r R k m : ℕ) (hr : 1 ≤ r) (hm1 : (k + 1) * Fintype.card ι ≤ m)
    (hm : 4 * (k + 1) * Fintype.card ι ^ (r + 1) ≤ m ^ r) (hR : m * 2 ^ k ≤ R)
    (S : Strat ι (ι → ℝ)) (hS : r * S.height + 2 * Fintype.card ι + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hS
    · exact hk
  have h1 : S.height ≤ r * S.height := Nat.le_mul_of_pos_left _ (by omega)
  exact tie_many_lower_q_intVal_misses r R k k (Fintype.card ι) m hr hk hm1 hm hR S (by omega)
    hS

/-- An instance of `tie_many_lower_intVal_misses` with `r = 3`: `2 ^ 20` coordinates, integer
demands in `[-2 ^ 33, 2 ^ 33]` (`m = 2 ^ 28`, `k = 5`; `8 · (2 ^ 20) ^ 4 = 2 ^ 83 ≤ m ^ 3`): no
decision tree of height at most 1310719 solves the price problem. -/
theorem tie_many_lower_fin_big (S : Strat (Fin 1048576) (Fin 1048576 → ℝ))
    (hS : S.height ≤ 1310719) :
    ∃ (H : Hyp (Fin 1048576) (Fin (2 * 8589934592 + 1))) (x : Fin 1048576 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 8589934592) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 8589934592 (H.a s) ≤ sp x s :=
  tie_many_lower_intVal_misses 3 8589934592 5 268435456 (by norm_num)
    (by simp only [Fintype.card_fin]; norm_num) (by simp only [Fintype.card_fin]; norm_num)
    (by norm_num) S (by simp only [Fintype.card_fin]; omega)

end SPLP
