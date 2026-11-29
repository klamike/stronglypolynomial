import Mathlib
import SPLP.TwoDimLower
import SPLP.DimLogAdversary

/-!
# A lower bound in both the number of coordinates and the range: about `N log₂ R` queries

`dim_lower_intVal_misses` needs more than `N` queries on `N` coordinates and
`two_dim_lower_intVal` more than `2k - 2` on two coordinates with `R = 2 ^ k`. Here the two
parameters are combined. With `N` coordinates and integer demands in `[-R, R]`, labels judged
with the weak convention `Hyp.ConsistentAtPos`:

* `dim_log_lower_sharp_intVal_misses`: if `N² (N k + 1) 2 ^ k ≤ R`, every decision tree of
  height at most `N k - 3` fails;
* `dim_log_lower_intVal_misses`: if `N² (N + 1) 2 ^ k ≤ R`, every decision tree of height at
  most `(N - 2) k - 1` fails;
* `dim_log_lower_half_intVal_misses`: if `2 N² 2 ^ k ≤ R`, every decision tree of height `h`
  with `2 h + 1 ≤ k N` fails;
* `dim_log_lower_pow_two_misses`: the second statement for `R = 2 ^ k`;
  `dim_log_lower_fin_three`: an instance (three coordinates, `R = 1872`, height at most 9);
* `dim_log_lower_general`: the common source, with a free parameter `q`: a tree of height `h`
  fails as soon as `2 (2 (q + 1)) ^ h (2 (q + 1) N²) ^ N ≤ ((2 R) ^ N + 1) q ^ h`.
  `dim_log_lower_general_nonneg`, `dim_log_lower_sharp_intVal_misses_nonneg`: the same in the
  preprint's convention `Hyp.ConsistentAt`.

"Fails" means: some hypothesis agrees with all answers of a branch whose result misses one of
its demands. For comparison, `halving_strategy_intVal` has height at most `2 N (k' + 3) + 1`
for `R ≤ 2 ^ k'`, so the number of queries is between `N k - 2` and
`2 N (k + log₂ (N² (N k + 1)) + 4) + 1` when `R` is the least power of two above
`N² (N k + 1) 2 ^ k` (the comparison is not a theorem of this file).

The adversary (`DimLogLower.adversary`, in `SPLP/DimLogAdversary.lean`) uses the `(2 R) ^ N`
pinned hypotheses `x_i ≥ l_i`, `x_i ≤ l_i - 1` with integers `1 - R ≤ l_i ≤ R`
(`DimLogLower.pinHyp`), whose centres are `m_i = l_i - 1/2`. They are infeasible and their
maximum surplus is at least `1/2` everywhere, so the two label conventions agree on them.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

namespace DimLogLower

variable [Fintype ι] [DecidableEq ι]

/-- The pinned hypothesis `x_i ≥ l_i`, `x_i ≤ l_i - 1` with `l_i = v_i + 1 - R`, for integer
demands in `[-R, R]`; `v_i` ranges over `0, …, 2R - 1`, so `1 - R ≤ l_i ≤ R`. -/
def pinHyp [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) : Hyp ι (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => if s.2 then ⟨(v s.1 : ℕ) + 1, by omega⟩ else ⟨2 * R - (v s.1 : ℕ), by omega⟩

/-- The centre of `pinHyp R v`. -/
noncomputable def pinCtr (R : ℕ) (v : ι → Fin (2 * R)) (i : ι) : ℝ := ((v i : ℕ) : ℝ) + 1 / 2 - R

omit [Fintype ι] [DecidableEq ι] in
theorem pinCtr_injective (R : ℕ) : Function.Injective (pinCtr (ι := ι) R) := by
  intro v w h
  funext i
  have := congrFun h i
  simp only [pinCtr] at this
  have h2 : ((v i : ℕ) : ℝ) = ((w i : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h2)

omit [DecidableEq ι] in
theorem pinHyp_true [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) (i : ι) :
    intVal R ((pinHyp R v).a (i, true)) = 1 / 2 + pinCtr R v i := by
  simp only [intVal, pinHyp, pinCtr, ite_true]
  push_cast
  ring

omit [DecidableEq ι] in
theorem pinHyp_false [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) (i : ι) :
    intVal R ((pinHyp R v).a (i, false)) = 1 / 2 - pinCtr R v i := by
  have hv : (v i : ℕ) ≤ 2 * R := (v i).2.le
  simp only [intVal, pinHyp, pinCtr, Bool.false_eq_true, ite_false]
  rw [Nat.cast_sub hv]
  push_cast
  ring

omit [DecidableEq ι] in
theorem pinHyp_infeasible [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) :
    ¬ (pinHyp R v).Feasible (intVal R) := by
  intro hfeas
  have h := hfeas (Classical.arbitrary ι) (Finset.mem_univ _) (Finset.mem_univ _)
  rw [pinHyp_true, pinHyp_false] at h
  linarith

/-- `(N + 1) ^ N ≤ 4 N ^ N` (the left side is less than `e N ^ N`). -/
theorem succ_pow_le_four_mul_pow (N : ℕ) : (N + 1) ^ N ≤ 4 * N ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 / (N : ℝ) + 1) ^ N ≤ Real.exp 1 := by
    have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (N : ℝ))) N
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hN'.ne'] at h
  have h2 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have h3 : ((N : ℝ) + 1) ^ N = (1 / (N : ℝ) + 1) ^ N * (N : ℝ) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have h4 : ((N : ℝ) + 1) ^ N ≤ 4 * (N : ℝ) ^ N := by
    rw [h3]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  exact_mod_cast h4

/-- The condition of `dim_log_lower_general` for the threshold `q / (q + 1)`, range
`R ≥ N² (q + 1) 2 ^ k` and a height `h ≤ q j` with `h + 2 j + 1 ≤ k N`. -/
theorem arith_q (N R k h q j : ℕ) (hq : 0 < q) (hR : N ^ 2 * (q + 1) * 2 ^ k ≤ R)
    (hh : h ≤ q * j) (hS : h + 2 * j + 1 ≤ k * N) :
    2 * (2 * (q + 1)) ^ h * (2 * (q + 1) * N ^ 2) ^ N ≤ ((2 * R) ^ N + 1) * q ^ h := by
  -- `(q + 1) ^ h ≤ 4 ^ j q ^ h`, from `h ≤ q j`
  have e1 : (q + 1) ^ h * q ^ (q * j - h) ≤ 4 ^ j * q ^ h * q ^ (q * j - h) := by
    calc (q + 1) ^ h * q ^ (q * j - h)
        ≤ (q + 1) ^ h * (q + 1) ^ (q * j - h) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = ((q + 1) ^ q) ^ j := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ (4 * q ^ q) ^ j := Nat.pow_le_pow_left (succ_pow_le_four_mul_pow q) j
      _ = 4 ^ j * q ^ (h + (q * j - h)) := by
          rw [mul_pow, ← pow_mul]; congr 2; omega
      _ = 4 ^ j * q ^ h * q ^ (q * j - h) := by rw [pow_add]; ring
  have e2 : (q + 1) ^ h ≤ 4 ^ j * q ^ h :=
    Nat.le_of_mul_le_mul_right e1 (by positivity)
  have e3 : 2 * 2 ^ h * 4 ^ j ≤ 2 ^ (k * N) := by
    have : (4 : ℕ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    rw [this, ← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : (2 * (q + 1) * N ^ 2) ^ N * 2 ^ (k * N) ≤ (2 * R) ^ N := by
    calc (2 * (q + 1) * N ^ 2) ^ N * 2 ^ (k * N)
        = (2 * (N ^ 2 * (q + 1) * 2 ^ k)) ^ N := by rw [pow_mul, ← mul_pow]; ring
      _ ≤ (2 * R) ^ N := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hR) N
  calc 2 * (2 * (q + 1)) ^ h * (2 * (q + 1) * N ^ 2) ^ N
      = (2 * (q + 1) * N ^ 2) ^ N * (2 * 2 ^ h * (q + 1) ^ h) := by rw [mul_pow]; ring
    _ ≤ (2 * (q + 1) * N ^ 2) ^ N * (2 * 2 ^ h * (4 ^ j * q ^ h)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
    _ = (2 * (q + 1) * N ^ 2) ^ N * (2 * 2 ^ h * 4 ^ j) * q ^ h := by ring
    _ ≤ (2 * (q + 1) * N ^ 2) ^ N * 2 ^ (k * N) * q ^ h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e3)
    _ ≤ (2 * R) ^ N * q ^ h := Nat.mul_le_mul_right _ e4
    _ ≤ ((2 * R) ^ N + 1) * q ^ h := Nat.mul_le_mul_right _ (by omega)

/-- The condition of `dim_log_lower_general` for `q = N k`: range `R ≥ N² (N k + 1) 2 ^ k`,
height `h ≤ N k - 3`. -/
theorem arith_sharp (N R k h : ℕ) (hR : N ^ 2 * (N * k + 1) * 2 ^ k ≤ R)
    (hS : h + 3 ≤ k * N) :
    2 * (2 * (N * k + 1)) ^ h * (2 * (N * k + 1) * N ^ 2) ^ N
      ≤ ((2 * R) ^ N + 1) * (N * k) ^ h := by
  have hc : k * N = N * k := Nat.mul_comm k N
  exact arith_q N R k h (N * k) 1 (by omega) hR (by omega) (by omega)

/-- The condition of `dim_log_lower_general` for `q = N`: range `R ≥ N² (N + 1) 2 ^ k`,
height `h ≤ (N - 2) k - 1`. -/
theorem arith_main (N R k h : ℕ) (hR : N ^ 2 * (N + 1) * 2 ^ k ≤ R)
    (hS : h + 2 * k + 1 ≤ k * N) :
    2 * (2 * (N + 1)) ^ h * (2 * (N + 1) * N ^ 2) ^ N ≤ ((2 * R) ^ N + 1) * N ^ h := by
  have hc : k * N = N * k := Nat.mul_comm k N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hS
  · exact arith_q N R k h N k hN hR (by omega) hS

/-- The condition of `dim_log_lower_general` for `q = 1`: range `R ≥ 2 N² 2 ^ k`, height `h`
with `2 h + 1 ≤ k N`. -/
theorem arith_half (N R k h : ℕ) (hR : 2 * N ^ 2 * 2 ^ k ≤ R) (hS : 2 * h + 1 ≤ k * N) :
    2 * (2 * (1 + 1)) ^ h * (2 * (1 + 1) * N ^ 2) ^ N ≤ ((2 * R) ^ N + 1) * 1 ^ h := by
  have e3 : 2 * 4 ^ h ≤ 2 ^ (k * N) := by
    have : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
    rw [this, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : (4 * N ^ 2) ^ N * 2 ^ (k * N) ≤ (2 * R) ^ N := by
    calc (4 * N ^ 2) ^ N * 2 ^ (k * N)
        = (2 * (2 * N ^ 2 * 2 ^ k)) ^ N := by rw [pow_mul, ← mul_pow]; ring
      _ ≤ (2 * R) ^ N := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hR) N
  calc 2 * (2 * (1 + 1)) ^ h * (2 * (1 + 1) * N ^ 2) ^ N
      = (4 * N ^ 2) ^ N * (2 * 4 ^ h) := by norm_num; ring
    _ ≤ (4 * N ^ 2) ^ N * 2 ^ (k * N) := Nat.mul_le_mul_left _ e3
    _ ≤ (2 * R) ^ N := e4
    _ ≤ ((2 * R) ^ N + 1) * 1 ^ h := by rw [one_pow, mul_one]; omega

end DimLogLower

open DimLogLower

/-- **The joint lower bound, with a free parameter `q`, in the preprint's convention.** `N`
coordinates, integer demands in `[-R, R]`. A decision tree of height `h` with
`2 (2 (q + 1)) ^ h (2 (q + 1) N²) ^ N ≤ ((2 R) ^ N + 1) q ^ h`
has a branch all of whose answers agree (convention `Hyp.ConsistentAt`) with an infeasible
hypothesis. -/
theorem dim_log_lower_general_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R q : ℕ)
    {α : Type*} (S : Strat ι α)
    (hS : 2 * (2 * (q + 1)) ^ S.height * (2 * (q + 1) * Fintype.card ι ^ 2) ^ Fintype.card ι
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) a := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (ι → ℝ)).direction = Fintype.card ι := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hcard : (Finset.univ : Finset (ι → Fin (2 * R))).card = (2 * R) ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨v, -, a, ha⟩ := adversary (intVal R) (pinCtr R) (pinCtr_injective R) (1 / 2)
    (pinHyp R) (fun _ _ => Finset.mem_univ _) (pinHyp_true R) (pinHyp_false R) q S S.height
    le_rfl ⊤ Finset.univ (fun _ _ => AffineSubspace.mem_top _ _ _) (by rw [hdim, hcard]; exact hS)
  exact ⟨pinHyp R v, pinHyp_infeasible R v, a, ha⟩

/-- **The joint lower bound, with a free parameter `q`.** `N` coordinates, integer demands in
`[-R, R]`. A decision tree of height `h` with
`2 (2 (q + 1)) ^ h (2 (q + 1) N²) ^ N ≤ ((2 R) ^ N + 1) q ^ h`
has a branch all of whose answers agree (weak convention) with an infeasible hypothesis. -/
theorem dim_log_lower_general [Fintype ι] [DecidableEq ι] [Nonempty ι] (R q : ℕ) {α : Type*}
    (S : Strat ι α)
    (hS : 2 * (2 * (q + 1)) ^ S.height * (2 * (q + 1) * Fintype.card ι ^ 2) ^ Fintype.card ι
      ≤ ((2 * R) ^ Fintype.card ι + 1) * q ^ S.height) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) a := by
  obtain ⟨H, hinf, a, ha⟩ := dim_log_lower_general_nonneg R q S hS
  exact ⟨H, hinf, a, Strat.Reaches.weaken (fun _ _ h => h.pos) ha⟩

/-- **More than `N k - 3` queries for `R ≥ N² (N k + 1) 2 ^ k`.** `N` coordinates, integer
demands in `[-R, R]` with `N² (N k + 1) 2 ^ k ≤ R`. No decision tree of height `h` with
`h + 3 ≤ k N` solves the price problem: some hypothesis agrees (weak convention) with all
answers of a branch whose result misses one of its demands. For comparison,
`halving_strategy_intVal` has height at most `2 N (k' + 3) + 1` when `R ≤ 2 ^ k'`. -/
theorem dim_log_lower_sharp_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height + 3 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general R (Fintype.card ι * k) S
    (arith_sharp _ R k _ hR hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- `dim_log_lower_sharp_intVal_misses` in the preprint's convention (labels constrained also
at maximum surplus zero). -/
theorem dim_log_lower_sharp_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R k : ℕ) (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (S : Strat ι (ι → ℝ)) (hS : S.height + 3 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general_nonneg R (Fintype.card ι * k) S
    (arith_sharp _ R k _ hR hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- **More than `(N - 2) k - 1` queries for `R ≥ N² (N + 1) 2 ^ k`.** `N` coordinates, integer
demands in `[-R, R]` with `N² (N + 1) 2 ^ k ≤ R`. No decision tree of height `h` with
`h + 2 k + 1 ≤ k N` (that is, `h ≤ (N - 2) k - 1`) solves the price problem: some hypothesis
agrees (weak convention) with all answers of a branch whose result misses one of its demands.
(The threshold on `R` does not depend on `k`, unlike `dim_log_lower_sharp_intVal_misses`.) -/
theorem dim_log_lower_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height + 2 * k + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general R (Fintype.card ι) S
    (arith_main _ R k _ hR hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- **More than `(k N - 1) / 2` queries for `R ≥ 2 N² 2 ^ k`.** `N` coordinates, integer
demands in `[-R, R]` with `2 N² 2 ^ k ≤ R`. No decision tree of height `h` with
`2 h + 1 ≤ k N` solves the price problem: some hypothesis agrees (weak convention) with all
answers of a branch whose result misses one of its demands. (The case `q = 1` of
`dim_log_lower_general`; it has the smallest threshold on `R` and half the bound.) -/
theorem dim_log_lower_half_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : 2 * Fintype.card ι ^ 2 * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : 2 * S.height + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general R 1 S (arith_half _ R k _ hR hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- `dim_log_lower_intVal_misses` for `R = 2 ^ k`, the range of `two_dim_lower_intVal`: if
`N² (N + 1) ≤ 2 ^ j` and `j ≤ k`, no decision tree of height `h` with
`h + 2 (k - j) + 1 ≤ (k - j) N` (that is, `h ≤ (N - 2) (k - j) - 1`) solves the price problem
on `N` coordinates with integer demands in `[-2 ^ k, 2 ^ k]`. -/
theorem dim_log_lower_pow_two_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (k j : ℕ)
    (hj : j ≤ k) (hN : Fintype.card ι ^ 2 * (Fintype.card ι + 1) ≤ 2 ^ j)
    (S : Strat ι (ι → ℝ)) (hS : S.height + 2 * (k - j) + 1 ≤ (k - j) * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * 2 ^ k + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s := by
  refine dim_log_lower_intVal_misses (2 ^ k) (k - j) ?_ S hS
  calc Fintype.card ι ^ 2 * (Fintype.card ι + 1) * 2 ^ (k - j)
      ≤ 2 ^ j * 2 ^ (k - j) := Nat.mul_le_mul_right _ hN
    _ = 2 ^ k := by rw [← pow_add]; congr 1; omega

/-- An instance of `dim_log_lower_sharp_intVal_misses`: three coordinates, integer demands in
`[-1872, 1872]` (`1872 = 3² · 13 · 2⁴`): no decision tree of height at most 9 solves the price
problem. -/
theorem dim_log_lower_fin_three (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 9) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 1872 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 1872) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 1872 (H.a s) ≤ sp x s :=
  dim_log_lower_sharp_intVal_misses 1872 4 (by simp) S (by simp only [Fintype.card_fin]; omega)

end SPLP
