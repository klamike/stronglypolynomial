import Mathlib
import SPLP.Experts

/-!
# Approximate weights under multiplicative updates

The market multiplies the wealth of expert `e` by `1 + η * gain e`, a factor in
`[1 - η, 1 + η]`. This file compares two ways in which weights `w'` (for instance a weighted
sample) can approximate the wealth `w`.

* Total distance. `rel_l1_update_le`: if every factor lies in `[a, b]` with `a > 0` and
  `∑ |w' - w| ≤ ζ ∑ w`, then after the update `∑ |f w' - f w| ≤ (b / a) ζ ∑ f w`.
  `gain_update_rel_l1` is the case of the library's update, with the factor
  `(1 + η) / (1 - η)`. The relative distance can grow: `rel_l1_grows` has an update that
  multiplies it by exactly `1 + η`. So closeness in total distance is not preserved, it
  degrades by a bounded factor per update.
* Equal masses on a family of sets. `range_exact_not_stable`: on the four points of
  `Bool × Bool` the weights `w = 1` and the half-size sample `w'` (weight `2` on the two
  diagonal points) have the same total and the same mass on each of the four sets "first
  coordinate is `b`", "second coordinate is `b`". After one update with gain `+1` on the
  points whose first coordinate is `true` and `-1` on the others, their masses on the set
  "second coordinate is `true`" differ by `2 η`, which is `η / 2` of the total `4`. So no
  bound of the form (error after) ≤ C · (error before) holds for errors on a family of sets:
  the error before is `0`.
* Sparsity. `l1_ge_off_support`: weights supported on a set `S` are at total distance at
  least the mass of `w` outside `S`; `card_support_of_l1` : if `w = 1` and the total distance
  is at most `ζ |E|`, then `S` has at least `(1 - ζ) |E|` elements.

The example for sets is abstract: its four points are not experts of the library's pool, and
the family of sets is the one stated. No statement here is about a family of ranges of the
library's experts.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### Total distance -/

/-- **Total distance degrades by at most `b / a` per update.** -/
theorem rel_l1_update_le {E : Type*} [Fintype E] (w w' f : E → ℝ) {a b ζ : ℝ} (ha : 0 < a)
    (hf : ∀ e, a ≤ f e ∧ f e ≤ b) (hw : ∀ e, 0 ≤ w e) (hζ : 0 ≤ ζ)
    (h : ∑ e, |w' e - w e| ≤ ζ * ∑ e, w e) :
    ∑ e, |f e * w' e - f e * w e| ≤ b / a * ζ * ∑ e, f e * w e := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · simp
  have hb : 0 < b := lt_of_lt_of_le ha ((hf e₀).1.trans (hf e₀).2)
  have h1 : ∑ e, |f e * w' e - f e * w e| ≤ b * ∑ e, |w' e - w e| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun e _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (lt_of_lt_of_le ha (hf e).1)]
    exact mul_le_mul_of_nonneg_right (hf e).2 (abs_nonneg _)
  have h2 : a * ∑ e, w e ≤ ∑ e, f e * w e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hf e).1 (hw e))
  have h3 : ∑ e, w e ≤ (∑ e, f e * w e) / a := by
    rw [le_div_iff₀ ha]
    linarith
  calc ∑ e, |f e * w' e - f e * w e| ≤ b * ∑ e, |w' e - w e| := h1
    _ ≤ b * (ζ * ∑ e, w e) := mul_le_mul_of_nonneg_left h hb.le
    _ ≤ b * (ζ * ((∑ e, f e * w e) / a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hζ) hb.le
    _ = b / a * ζ * ∑ e, f e * w e := by field_simp

/-- **The library's update.** If `w'` is within total distance `ζ ∑ w` of the wealth `w`,
then after one market update of both, with the same proposal and feedback, the distance is
at most `(1 + η) / (1 - η) · ζ` times the new total wealth. -/
theorem gain_update_rel_l1 {ι V : Type*} {k D : ℕ} [Fintype ι] [DecidableEq ι] [Fintype V]
    (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ) (y : ι → ℝ) (v : ι → Bool)
    (w w' : Expert ι V k D → ℝ) {η ζ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hw : ∀ e, 0 ≤ w e) (hζ : 0 ≤ ζ) (h : ∑ e, |w' e - w e| ≤ ζ * ∑ e, w e) :
    ∑ e, |w' e * (1 + η * gain val l hist y v e) - w e * (1 + η * gain val l hist y v e)|
      ≤ (1 + η) / (1 - η) * ζ * ∑ e, w e * (1 + η * gain val l hist y v e) := by
  have hf : ∀ e : Expert ι V k D, 1 - η ≤ 1 + η * gain val l hist y v e ∧
      1 + η * gain val l hist y v e ≤ 1 + η := by
    intro e
    obtain ⟨g1, g2⟩ := gain_bounds val l hist e y v
    constructor <;> nlinarith
  have key := rel_l1_update_le w w' (fun e => 1 + η * gain val l hist y v e)
    (by linarith : (0 : ℝ) < 1 - η) hf hw hζ h
  simpa only [mul_comm] using key

/-- **The relative distance can grow.** Two points with wealth `1` each, `w'` larger by `δ`
on the first, and an update with gains `+1` and `-1`: the total distance relative to the
total wealth is multiplied by exactly `1 + η`. -/
theorem rel_l1_grows (η δ : ℝ) (hδ : 0 < δ) (hη : -1 < η) :
    (∑ b : Bool, |(if b then 1 + η else 1 - η) * (if b then 1 + δ else 1)
        - (if b then 1 + η else 1 - η) * 1|) / (∑ b : Bool, (if b then 1 + η else 1 - η) * 1)
      = (1 + η) * ((∑ b : Bool, |(if b then 1 + δ else 1) - (1 : ℝ)|) / ∑ _b : Bool, (1 : ℝ)) := by
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, sub_self,
    abs_zero, add_zero]
  have e1 : (1 + η) * (1 + δ) - (1 + η) = (1 + η) * δ := by ring
  have e2 : (1 : ℝ) + δ - 1 = δ := by ring
  rw [e1, e2, abs_of_pos (mul_pos (by linarith) hδ), abs_of_pos hδ]
  ring

/-! ### Equal masses on a family of sets -/

/-- **Equal masses on a family of sets are destroyed by one update.** On `Bool × Bool`:
`w = 1`, and `w'` puts weight `2` on the two points with equal coordinates. They have the
same total and the same mass on each set "first coordinate is `b`" and "second coordinate is
`b`". After the update by `1 + η g` with `g = +1` when the first coordinate is `true` and
`g = -1` otherwise, the masses of the set "second coordinate is `true`" differ by `2 η`,
while the total wealth is still `4`. The total distance `∑ |w' - w|` is `4` before the
update. -/
theorem range_exact_not_stable (η : ℝ) :
    let w : Bool × Bool → ℝ := fun _ => 1
    let w' : Bool × Bool → ℝ := fun e => if e.1 = e.2 then 2 else 0
    let g : Bool × Bool → ℝ := fun e => if e.1 then 1 else -1
    (∑ e, w' e = ∑ e, w e) ∧
    (∀ b, ∑ e ∈ univ.filter (fun e : Bool × Bool => e.1 = b), w' e
      = ∑ e ∈ univ.filter (fun e : Bool × Bool => e.1 = b), w e) ∧
    (∀ b, ∑ e ∈ univ.filter (fun e : Bool × Bool => e.2 = b), w' e
      = ∑ e ∈ univ.filter (fun e : Bool × Bool => e.2 = b), w e) ∧
    (∑ e ∈ univ.filter (fun e : Bool × Bool => e.2 = true), w' e * (1 + η * g e)
      - ∑ e ∈ univ.filter (fun e : Bool × Bool => e.2 = true), w e * (1 + η * g e) = 2 * η) ∧
    (∑ e, w e * (1 + η * g e) = 4) ∧
    (∑ e, |w' e - w e| = 4) := by
  intro w w' g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w, w', Fintype.sum_prod_type]
    norm_num
  · intro b
    cases b <;> simp only [Finset.sum_filter] <;> simp [w, w', Fintype.sum_prod_type] <;>
      norm_cast
  · intro b
    cases b <;> simp only [Finset.sum_filter] <;> simp [w, w', Fintype.sum_prod_type] <;>
      norm_cast
  · simp [w, w', g, Finset.sum_filter, Fintype.sum_prod_type]
    ring
  · simp [w, g, Fintype.sum_prod_type]
    ring
  · simp [w, w', Fintype.sum_prod_type]
    norm_num

/-! ### Closeness in total distance is not sparse -/

/-- Weights supported on `S` are at total distance at least the mass of `w` outside `S`. -/
theorem l1_ge_off_support {E : Type*} [Fintype E] [DecidableEq E] (w w' : E → ℝ)
    (S : Finset E) (hS : ∀ e, e ∉ S → w' e = 0) (hw : ∀ e, 0 ≤ w e) :
    ∑ e ∈ Sᶜ, w e ≤ ∑ e, |w' e - w e| := by
  have h1 : ∑ e ∈ Sᶜ, w e = ∑ e ∈ Sᶜ, |w' e - w e| := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [hS e (Finset.mem_compl.1 he), zero_sub, abs_neg, abs_of_nonneg (hw e)]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun e _ _ => abs_nonneg _)

/-- For uniform wealth: weights within total distance `ζ |E|` of `w = 1` have at least
`(1 - ζ) |E|` points in their support. -/
theorem card_support_of_l1 {E : Type*} [Fintype E] [DecidableEq E] (w' : E → ℝ)
    (S : Finset E) (hS : ∀ e, e ∉ S → w' e = 0) {ζ : ℝ}
    (h : ∑ e, |w' e - 1| ≤ ζ * Fintype.card E) :
    (1 - ζ) * Fintype.card E ≤ S.card := by
  have h1 := l1_ge_off_support (fun _ => (1 : ℝ)) w' S hS (fun _ => zero_le_one)
  have h2 : ∑ _e ∈ Sᶜ, (1 : ℝ) = (Fintype.card E : ℝ) - S.card := by
    rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Finset.card_le_univ S)]
  rw [h2] at h1
  linarith

end SPLP
