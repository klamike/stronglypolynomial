import Mathlib
import SPLP.ArgmaxFactor

/-!
# The argmax factor is not a sum (or product) of pairwise functions of the values

`argmax_factor_const` (`SPLP/ArgmaxFactor.lean`) treats factors that depend only on the
Boolean outcome of each of the three comparisons. Here the three pairwise terms may be
arbitrary functions of the two values they involve.

* `argmax_pairwise_general`: additive form. If a quantity `L` that depends only on the index
  of the maximum of three values is, at every point without ties, a sum
  `A x0 x1 + B x0 x2 + C x1 x2`, then it is constant.
* `argmax_pairwise_general_pos`: multiplicative form for positive factors, obtained by taking
  logarithms.

Factors that vanish or change sign are not covered here; `argmax_factor_const` allows them for
factors of the comparison bits, as long as the three values of `F` are nonzero.
-/

namespace SPLP

/-- **Pairwise functions of the values, additive form.** Let `L0, L1, L2` be the values of a
quantity when option `0`, `1`, `2` is the strict maximum. If for all reals `x0, x1, x2` the
quantity equals `A x0 x1 + B x0 x2 + C x1 x2` whenever one option is the strict maximum, then
`L0 = L1 = L2`.

What this adds over `argmax_factor_const`: there the three factors are functions
`Bool → ℝ` of the comparison outcomes `x0 < x1`, `x0 < x2`, `x2 < x1`; here `A`, `B`, `C` are
arbitrary functions `ℝ → ℝ → ℝ` of the two compared values. The statement is additive, so it
corresponds to products of positive factors (`argmax_pairwise_general_pos`) and does not
contain `argmax_factor_const`, which also allows factors of either sign. -/
theorem argmax_pairwise_general (L0 L1 L2 : ℝ) (A B C : ℝ → ℝ → ℝ)
    (h : ∀ x0 x1 x2 : ℝ,
      (x1 < x0 → x2 < x0 → L0 = A x0 x1 + B x0 x2 + C x1 x2) ∧
      (x0 < x1 → x2 < x1 → L1 = A x0 x1 + B x0 x2 + C x1 x2) ∧
      (x0 < x2 → x1 < x2 → L2 = A x0 x1 + B x0 x2 + C x1 x2)) :
    L0 = L1 ∧ L1 = L2 := by
  -- the cube `x0 ∈ {1, 5}`, `x1 ∈ {2, 4}`, `x2 ∈ {3, 0}`
  have a1 := (h 1 2 3).2.2 (by norm_num) (by norm_num)
  have a2 := (h 1 2 0).2.1 (by norm_num) (by norm_num)
  have a3 := (h 1 4 3).2.1 (by norm_num) (by norm_num)
  have a4 := (h 1 4 0).2.1 (by norm_num) (by norm_num)
  have a5 := (h 5 2 3).1 (by norm_num) (by norm_num)
  have a6 := (h 5 2 0).1 (by norm_num) (by norm_num)
  have a7 := (h 5 4 3).1 (by norm_num) (by norm_num)
  have a8 := (h 5 4 0).1 (by norm_num) (by norm_num)
  -- the cube `x0 ∈ {2, 4}`, `x1 ∈ {1, 5}`, `x2 ∈ {3, 0}`
  have b1 := (h 2 1 3).2.2 (by norm_num) (by norm_num)
  have b2 := (h 2 1 0).1 (by norm_num) (by norm_num)
  have b3 := (h 4 1 3).1 (by norm_num) (by norm_num)
  have b4 := (h 4 1 0).1 (by norm_num) (by norm_num)
  have b5 := (h 2 5 3).2.1 (by norm_num) (by norm_num)
  have b6 := (h 2 5 0).2.1 (by norm_num) (by norm_num)
  have b7 := (h 4 5 3).2.1 (by norm_num) (by norm_num)
  have b8 := (h 4 5 0).2.1 (by norm_num) (by norm_num)
  constructor <;> linarith

/-- **Pairwise functions of the values, multiplicative form.** Positive factors `F0, F1, F2`
attached to the index of the strict maximum of three values cannot be written as a product
`a x0 x1 * b x0 x2 * c x1 x2` of positive functions of pairs of values unless
`F0 = F1 = F2`. -/
theorem argmax_pairwise_general_pos (F0 F1 F2 : ℝ) (h0 : 0 < F0) (h1 : 0 < F1) (h2 : 0 < F2)
    (a b c : ℝ → ℝ → ℝ) (ha : ∀ x y, 0 < a x y) (hb : ∀ x y, 0 < b x y)
    (hc : ∀ x y, 0 < c x y)
    (h : ∀ x0 x1 x2 : ℝ,
      (x1 < x0 → x2 < x0 → F0 = a x0 x1 * b x0 x2 * c x1 x2) ∧
      (x0 < x1 → x2 < x1 → F1 = a x0 x1 * b x0 x2 * c x1 x2) ∧
      (x0 < x2 → x1 < x2 → F2 = a x0 x1 * b x0 x2 * c x1 x2)) :
    F0 = F1 ∧ F1 = F2 := by
  have hlog : ∀ x0 x1 x2 : ℝ, Real.log (a x0 x1 * b x0 x2 * c x1 x2)
      = Real.log (a x0 x1) + Real.log (b x0 x2) + Real.log (c x1 x2) := by
    intro x0 x1 x2
    rw [Real.log_mul (mul_pos (ha _ _) (hb _ _)).ne' (hc _ _).ne',
      Real.log_mul (ha _ _).ne' (hb _ _).ne']
  have key := argmax_pairwise_general (Real.log F0) (Real.log F1) (Real.log F2)
    (fun x y => Real.log (a x y)) (fun x y => Real.log (b x y)) (fun x y => Real.log (c x y))
    (fun x0 x1 x2 =>
      ⟨fun h10 h20 => by rw [(h x0 x1 x2).1 h10 h20, hlog],
       fun h01 h21 => by rw [(h x0 x1 x2).2.1 h01 h21, hlog],
       fun h02 h12 => by rw [(h x0 x1 x2).2.2 h02 h12, hlog]⟩)
  exact ⟨Real.log_injOn_pos (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 h1) key.1,
    Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) key.2⟩

end SPLP
