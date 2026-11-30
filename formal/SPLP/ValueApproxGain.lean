import Mathlib
import SPLP.SingleSlot
import SPLP.GainMarket

/-!
# A near-minimizer of the market potential in value need not satisfy the gain condition

`market_no_profit` says that at an exact minimizer of the potential `Phi` no feedback gives
the market a positive aggregate gain; the correctness proofs use the proposal only through
this inequality (`gainMarket val ζ`, with `ζ = 0` for exact minimizers and `ζ = 2^-25` in
`price_search_k4_gain_const`). `value_approx_keeps_all` (in `SPLP/HalvingRobust.lean`) is the
analogous negative statement for the halving query, whose objective is a sum of maximum
surpluses; it does not mention `Phi` or `gain`. This file is the statement for the market.

The instance is the smallest one: one coordinate, one demand value `0`, the two single
guesses `x ≥ 0` and `x ≤ 0` with wealth `1` each. Then `Phi y = |y|` (`Phi_two`). At
`y = δ > 0` the potential is within `δ` of its minimum `0`, the expert `x ≤ 0` bets, and
the feedback `-` pays it `1`: the aggregate gain is `1`, half of the total wealth `2`,
however small `δ` is.

* `value_approx_violates_gain`: the aggregate gain at such a point.
* `value_approx_not_gainMarket`: for every `δ > 0` and every `ζ < 1/2` there is a point
  whose potential is within `δ` of the value at every other point and which violates
  `gainMarket zeroVal ζ`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-- One demand value, `0`. -/
def zeroVal : Unit → ℝ := fun _ => 0

theorem sum_pool_two (f : Expert Unit Unit 1 0 → ℝ) :
    ∑ e, f e = f (single ((), true) ()) + f (single ((), false) ()) := by
  rw [sum_expert_one f]
  · simp [Fintype.sum_prod_type]
  · rintro ⟨s, a, t⟩ ht
    cases t with
    | none => exact absurd rfl ht
    | some t => exact t.1.elim0

/-- With wealth `1` on each of the two single guesses the potential is `|y|`. -/
theorem Phi_two (hist : ℕ → Unit → ℝ) (y : Unit → ℝ) :
    Phi zeroVal 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y = |y ()| := by
  rw [Phi_arity_one_zero]
  simp only [slotPot, zeroVal, Finset.univ_unique, Finset.sum_singleton, one_mul, zero_sub,
    zero_add]
  rcases abs_cases (y ()) with ⟨h, h'⟩ | ⟨h, h'⟩
  · have e : (default : Unit) = () := rfl
    rw [e, h, max_eq_left (by linarith), max_eq_right h']
    ring
  · have e : (default : Unit) = () := rfl
    rw [e, h, max_eq_right (by linarith), max_eq_left h'.le]
    ring

/-- **A near-minimizer in value with maximal aggregate gain.** For every `δ > 0` the point
`y = δ` has potential within `δ` of the value at every other point, and under the feedback
`-` the aggregate gain of the market is `1`, while the total wealth is `2`. -/
theorem value_approx_violates_gain (hist : ℕ → Unit → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (y : Unit → ℝ) (v : Unit → Bool),
      (∀ y', Phi zeroVal 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y
        ≤ Phi zeroVal 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y' + δ) ∧
      ∑ e : Expert Unit Unit 1 0, (1 : ℝ) * gain zeroVal 0 hist y v e = 1 ∧
      ∑ _e : Expert Unit Unit 1 0, (1 : ℝ) = 2 := by
  refine ⟨fun _ => δ, fun _ => false, ?_, ?_, ?_⟩
  · intro y'
    rw [Phi_two, Phi_two, abs_of_pos hδ]
    have := abs_nonneg (y' ())
    linarith
  · rw [sum_pool_two, gain_single, gain_single]
    have h1 : zeroVal () - sp (fun _ : Unit => δ) ((), true) = -δ := by
      simp [zeroVal, sp, sgn]
    have h2 : zeroVal () - sp (fun _ : Unit => δ) ((), false) = δ := by
      simp [zeroVal, sp, sgn]
    rw [h1, h2, gainOne_of_neg (by linarith), gainOne_of_pos hδ]
    simp
  · rw [sum_pool_two]
    norm_num

/-- **Closeness in value does not give the gain condition.** For every `δ > 0` and every
`ζ < 1/2` some point whose potential is within `δ` of the value at every other point violates
`gainMarket zeroVal ζ`. An exact minimizer satisfies it with `ζ = 0`
(`market_no_profit`). -/
theorem value_approx_not_gainMarket (hist : ℕ → Unit → ℝ) (δ ζ : ℝ) (hδ : 0 < δ)
    (hζ : ζ < 1 / 2) :
    ∃ y : Unit → ℝ,
      (∀ y', Phi zeroVal 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y
        ≤ Phi zeroVal 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y' + δ) ∧
      ¬ gainMarket zeroVal ζ 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) y := by
  obtain ⟨y, v, hy, hg, hw⟩ := value_approx_violates_gain hist δ hδ
  refine ⟨y, hy, fun h => ?_⟩
  have := h v
  rw [hg, hw] at this
  linarith

/-- The exact minimizer `y = 0` of the same market satisfies the gain condition with
`ζ = 0`. -/
theorem exact_min_gainMarket (hist : ℕ → Unit → ℝ) :
    gainMarket zeroVal 0 0 hist (fun _ : Expert Unit Unit 1 0 => (1 : ℝ)) (fun _ => 0) := by
  intro v
  rw [zero_mul]
  refine market_no_profit _ _ _ (fun _ => zero_le_one) (fun _ => 0) ?_ (vreal v) _
    (fun e o h => minPay_le _ _ _ _ _ o h)
  intro y'
  have h1 := Phi_two hist (fun _ => 0)
  have h2 := Phi_two hist y'
  unfold Phi at h1 h2
  rw [h1, h2]
  simp
