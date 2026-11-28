import Mathlib
import SPLP.Reweight

/-!
# Iterative reweighting: explicit constants and corollaries

`SPLP/Reweight.lean` proves, for `T` rounds that are light with parameter `ρ` and hit a set
`B` of size `d`, that `T · (log 2 − d·log(1+ρ)) ≤ Φ`, where
`Φ = ∑_{h ∈ B} log(W₀ / (d · w₀ h))` and `W₀` is the initial total weight. Both hypotheses
are assumed, as in that file. This file evaluates the coefficient for two choices of `ρ`.

* `gap_third`: for `ρ = 1/(3d)`, `d ≥ 1`: `log 2 − 1/3 ≤ log 2 − d·log(1+ρ)`.
  (`log 2 − 1/3 ≈ 0.3598`. The value `0.36` is **not** a lower bound:
  `log_two_sub_third_lt` proves `log 2 − 1/3 < 0.36`.)
* `gap_clarkson`: for Clarkson's `ρ = 2/(9d−1)`, `d ≥ 1`:
  `log (8/5) ≤ log 2 − d·log(1+ρ)`, with equality at `d = 1` (`gap_clarkson_one`).
* `reweight_rounds_third`: for `ρ = 1/(3d)`, `T ≤ 2.78 · Φ`.
* `reweight_rounds_clarkson`: for `ρ = 2/(9d−1)`, `T ≤ 2.13 · Φ`.

Corollaries, each for both choices of `ρ`:

* uniform initial weights on `n` constraints: `Φ = d·log(n/d)` (`sum_log_uniform`), so
  `T ≤ 2.78·d·log(n/d)` resp. `2.13·d·log(n/d)`;
* predictions: if `w₀ h ≥ W₀/(c·d)` for every `h ∈ B`, then `Φ ≤ d·log c`
  (`sum_log_le_of_prediction`), so `T ≤ 2.78·d·log c` resp. `2.13·d·log c`, whatever the
  number of constraints;
* `sum_log_eq_kl`: `Φ = d · ∑_{h ∈ B} (1/d)·log((1/d)/q_h)` with `q_h = w₀ h / W₀`. The sum
  is the Kullback–Leibler divergence of the uniform distribution on `B` from `q`, written
  out; the identity is not stated with Mathlib's measure-theoretic `klDiv`.

Not formalized: that `2.78` and `2.13` cannot be lowered to `2.77` and `2.12` by this
argument (numerically `1/(log 2 − 1/3) ≈ 2.7792`, approached as `d → ∞`, and
`1/log(8/5) ≈ 2.1276`, attained at `d = 1`). These are constants of this potential argument,
not lower bounds for any algorithm.
-/

namespace SPLP.Reweight

open Finset Real

/-! ### Bounds on logarithms -/

/-- `log(1+x) ≤ x − x²/2 + x³/3` for `x ≥ 0`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hmono : MonotoneOn (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · apply ContinuousOn.sub (by fun_prop)
      apply ContinuousOn.log (by fun_prop)
      intro y hy
      simp only [Set.mem_Ici] at hy
      linarith
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub (by fun_prop)
      apply DifferentiableAt.log (by fun_prop) (by linarith)
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      have hy1 : (1 + y) ≠ 0 := by linarith
      have hd : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y))
          (y ^ 3 / (1 + y)) y := by
        have h1 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id' y
        have h2 := ((h1.pow 2).div_const 2)
        have h3 := ((h1.pow 3).div_const 3)
        have h4 := (h1.const_add 1).log hy1
        convert ((h1.sub h2).add h3).sub h4 using 1
        field_simp
        ring
      rw [hd.deriv]
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [add_zero, log_one] at h
  norm_num at h
  linarith

theorem log_five_fourths_ge : (9 / 28 : ℝ) * log 2 ≤ log (5 / 4) := by
  have h : log ((2 : ℝ) ^ 9) ≤ log ((5 / 4 : ℝ) ^ 28) := log_le_log (by positivity) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

theorem log_five_fourths_le : log (5 / 4) ≤ (10 / 31 : ℝ) * log 2 := by
  have h : log ((5 / 4 : ℝ) ^ 31) ≤ log ((2 : ℝ) ^ 10) := log_le_log (by positivity) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

theorem log_eight_fifths : log (8 / 5 : ℝ) = log 2 - log (5 / 4) := by
  rw [← log_div (by norm_num) (by norm_num)]; norm_num

/-! ### The coefficient `log 2 − d·log(1+ρ)` for two choices of `ρ` -/

/-- For `ρ = 1/(3d)` the coefficient is at least `log 2 − 1/3`. -/
theorem gap_third {d : ℕ} (hd : 1 ≤ d) :
    log 2 - 1 / 3 ≤ log 2 - d * log (1 + 1 / (3 * d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := log_le_sub_one_of_pos (x := 1 + 1 / (3 * (d : ℝ))) (by positivity)
  have h2 : (d : ℝ) * (1 + 1 / (3 * d) - 1) = 1 / 3 := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left h hd'.le
  linarith

/-- The value `0.36` is not a lower bound for `log 2 − 1/3`. -/
theorem log_two_sub_third_lt : log 2 - 1 / 3 < 0.36 := by
  have := log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- For Clarkson's `ρ = 2/(9d−1)` the coefficient is at least `log (8/5)`. -/
theorem gap_clarkson {d : ℕ} (hd : 1 ≤ d) :
    log (8 / 5) ≤ log 2 - d * log (1 + 2 / (9 * d - 1)) := by
  rw [log_eight_fifths]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have e : (1 : ℝ) + 2 / (9 * ((1 : ℕ) : ℝ) - 1) = 5 / 4 := by norm_num
    rw [e]; norm_num
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have h9 : (0 : ℝ) < 9 * d - 1 := by linarith
    have hx0 : (0 : ℝ) < 2 / (9 * d - 1) := div_pos two_pos h9
    have hx1 : (2 : ℝ) / (9 * d - 1) ≤ 2 / 17 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hdx : (d : ℝ) * (2 / (9 * d - 1)) = (2 + 2 / (9 * d - 1)) / 9 := by
      rw [eq_div_iff (by norm_num), mul_div_assoc', div_mul_eq_mul_div, add_div' _ _ _ h9.ne',
        div_left_inj' h9.ne']
      ring
    generalize (2 : ℝ) / (9 * d - 1) = x at hx0 hx1 hdx
    have h6 : (d : ℝ) * log (1 + x) ≤ (2 + x) / 9 * (1 - x / 2 + x ^ 2 / 3) := by
      calc (d : ℝ) * log (1 + x) ≤ d * (x - x ^ 2 / 2 + x ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left (log_one_add_le_cubic hx0.le) (by positivity)
        _ = (d * x) * (1 - x / 2 + x ^ 2 / 3) := by ring
        _ = _ := by rw [hdx]
    have hx2 : x ^ 2 ≤ (2 / 17) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
    have hx3 : x ^ 3 ≤ (2 / 17) ^ 3 := pow_le_pow_left₀ hx0.le hx1 3
    have h7 : (2 + x) / 9 * (1 - x / 2 + x ^ 2 / 3) ≤ 0.2226 := by
      have e : (2 + x) / 9 * (1 - x / 2 + x ^ 2 / 3) = (2 + x ^ 2 / 6 + x ^ 3 / 3) / 9 := by
        ring
      rw [e]; norm_num at hx2 hx3 ⊢; linarith
    have h8 := log_five_fourths_ge
    have h9' := log_two_gt_d9
    norm_num at h7 h9'
    linarith

/-- At `d = 1` Clarkson's coefficient equals `log (8/5)`. -/
theorem gap_clarkson_one : log 2 - ((1 : ℕ) : ℝ) * log (1 + 2 / (9 * ((1 : ℕ) : ℝ) - 1))
    = log (8 / 5) := by
  rw [log_eight_fifths]
  have e : (1 : ℝ) + 2 / (9 * ((1 : ℕ) : ℝ) - 1) = 5 / 4 := by norm_num
  rw [e]; norm_num

theorem const_third : 1 ≤ (2.78 : ℝ) * (log 2 - 1 / 3) := by
  have := log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem const_clarkson : 1 ≤ (2.13 : ℝ) * log (8 / 5) := by
  have h1 := log_two_gt_d9
  have h2 := log_five_fourths_le
  rw [log_eight_fifths]
  norm_num at h1 ⊢
  linarith

/-- From `T · gap ≤ Φ`, `γ ≤ gap` and `1 ≤ c · γ`: `T ≤ c · Φ`. -/
theorem le_const_mul {T Φ γ gap c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hcγ : 1 ≤ c * γ)
    (hγ : γ ≤ gap) (h : T * gap ≤ Φ) : T ≤ c * Φ := by
  have h1 : T * γ ≤ T * gap := mul_le_mul_of_nonneg_left hγ hT
  have h2 : 0 ≤ T * (c * γ - 1) := mul_nonneg hT (by linarith)
  have h3 : c * (T * γ) ≤ c * Φ := mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

variable {H : Type*} [Fintype H] [DecidableEq H]

/-! ### Closed forms for the number of rounds -/

/-- **`ρ = 1/(3d)`.** If each of the first `T` rounds doubles a set of weight at most
`1/(3d)` of the current total that contains an element of `B`, where `d = |B|`, then
`T ≤ 2.78 · ∑_{h ∈ B} log (W₀ / (d · w₀ h))`. -/
theorem reweight_rounds_third {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h
      ≤ 1 / (3 * B.card) * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.78 * ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have := potential_nonneg hw B
    unfold potential total at this
    simp only [Nat.cast_zero]; positivity
  have hd : 1 ≤ B.card := by
    obtain ⟨b, hb⟩ := hit 0 hT
    exact card_pos.mpr ⟨b, (mem_inter.mp hb).2⟩
  exact le_const_mul (Nat.cast_nonneg T) (by norm_num) const_third (gap_third hd)
    (reweight_rounds hw V B (by positivity) T light hit)

/-- **Clarkson's `ρ = 2/(9d−1)`.** If each of the first `T` rounds doubles a set of weight
at most `2/(9d−1)` of the current total that contains an element of `B`, where `d = |B|`,
then `T ≤ 2.13 · ∑_{h ∈ B} log (W₀ / (d · w₀ h))`. -/
theorem reweight_rounds_clarkson {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h
      ≤ 2 / (9 * B.card - 1) * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.13 * ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have := potential_nonneg hw B
    unfold potential total at this
    simp only [Nat.cast_zero]; positivity
  have hd : 1 ≤ B.card := by
    obtain ⟨b, hb⟩ := hit 0 hT
    exact card_pos.mpr ⟨b, (mem_inter.mp hb).2⟩
  have hd' : (1 : ℝ) ≤ B.card := by exact_mod_cast hd
  have hρ : (0 : ℝ) ≤ 2 / (9 * B.card - 1) := div_nonneg (by norm_num) (by linarith)
  exact le_const_mul (Nat.cast_nonneg T) (by norm_num) const_clarkson (gap_clarkson hd)
    (reweight_rounds hw V B hρ T light hit)

/-! ### The right-hand side in three special cases -/

omit [DecidableEq H] in
/-- Uniform initial weights: the right-hand side is `d · log (n/d)`. -/
theorem sum_log_uniform (B : Finset H) {c : ℝ} (hc : 0 < c) :
    ∑ _b ∈ B, log ((∑ _h : H, c) / (B.card * c)) = B.card * log (Fintype.card H / B.card) := by
  rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_univ,
    mul_div_mul_right _ _ hc.ne']

omit [DecidableEq H] in
/-- Predictions: if every element of `B` has at least the fraction `1/(c·d)` of the initial
weight, the right-hand side is at most `d · log c`. -/
theorem sum_log_le_of_prediction {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (B : Finset H) {c : ℝ}
    (hc : 0 < c) (hq : ∀ h ∈ B, (∑ h, w₀ h) / (c * B.card) ≤ w₀ h) :
    ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) ≤ B.card * log c := by
  have key : ∀ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) ≤ log c := by
    intro h hh
    have hd : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨h, hh⟩)
    have hW : 0 < ∑ h, w₀ h := total_pos hw h
    have hq' := hq h hh
    rw [div_le_iff₀ (by positivity)] at hq'
    apply log_le_log (div_pos hW (mul_pos hd (hw h)))
    rw [div_le_iff₀ (mul_pos hd (hw h))]
    linarith
  calc ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) ≤ ∑ _h ∈ B, log c := sum_le_sum key
    _ = B.card * log c := by rw [sum_const, nsmul_eq_mul]

omit [DecidableEq H] in
/-- The right-hand side is `d` times the Kullback–Leibler divergence, written as an explicit
sum, of the uniform distribution on `B` from the normalized initial weights `q = w₀ / W₀`. -/
theorem sum_log_eq_kl {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (B : Finset H) :
    ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h))
      = B.card * ∑ h ∈ B, (1 / (B.card : ℝ)) * log ((1 / (B.card : ℝ)) / (w₀ h / ∑ h, w₀ h)) := by
  rw [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hd : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨h, hh⟩).ne'
  have hW : (∑ h, w₀ h) ≠ 0 := (total_pos hw h).ne'
  have e : (1 / (B.card : ℝ)) / (w₀ h / ∑ h, w₀ h) = (∑ h, w₀ h) / (B.card * w₀ h) := by
    have := (hw h).ne'
    field_simp
  rw [e, ← mul_assoc, mul_one_div_cancel hd, one_mul]

/-! ### Corollaries -/

/-- **Uniform weights, `ρ = 1/(3d)`**: at most `2.78 · d · log (n/d)` rounds. -/
theorem uniform_rounds_third (V : ℕ → Finset H) (B : Finset H) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights (fun _ => 1) V t h
      ≤ 1 / (3 * B.card) * ∑ h, weights (fun _ => 1) V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.78 * (B.card * log (Fintype.card H / B.card)) := by
  have h := reweight_rounds_third (w₀ := fun _ : H => (1 : ℝ)) (fun _ => one_pos) V B T light hit
  rwa [sum_log_uniform B one_pos] at h

/-- **Uniform weights, Clarkson's `ρ = 2/(9d−1)`**: at most `2.13 · d · log (n/d)` rounds. -/
theorem uniform_rounds_clarkson (V : ℕ → Finset H) (B : Finset H) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights (fun _ => 1) V t h
      ≤ 2 / (9 * B.card - 1) * ∑ h, weights (fun _ => 1) V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.13 * (B.card * log (Fintype.card H / B.card)) := by
  have h := reweight_rounds_clarkson (w₀ := fun _ : H => (1 : ℝ)) (fun _ => one_pos) V B T
    light hit
  rwa [sum_log_uniform B one_pos] at h

/-- **Predictions, `ρ = 1/(3d)`**: if every element of `B` starts with at least the fraction
`1/(c·d)` of the total weight, there are at most `2.78 · d · log c` rounds, whatever the
number of constraints. -/
theorem prediction_rounds_third {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) (T : ℕ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ h ∈ B, (∑ h, w₀ h) / (c * B.card) ≤ w₀ h)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h
      ≤ 1 / (3 * B.card) * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.78 * (B.card * log c) := by
  have h := reweight_rounds_third hw V B T light hit
  have h2 := sum_log_le_of_prediction hw B hc hq
  linarith

/-- **Predictions, Clarkson's `ρ = 2/(9d−1)`**: if every element of `B` starts with at least
the fraction `1/(c·d)` of the total weight, there are at most `2.13 · d · log c` rounds. -/
theorem prediction_rounds_clarkson {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) (T : ℕ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ h ∈ B, (∑ h, w₀ h) / (c * B.card) ≤ w₀ h)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h
      ≤ 2 / (9 * B.card - 1) * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) ≤ 2.13 * (B.card * log c) := by
  have h := reweight_rounds_clarkson hw V B T light hit
  have h2 := sum_log_le_of_prediction hw B hc hq
  linarith

end SPLP.Reweight
