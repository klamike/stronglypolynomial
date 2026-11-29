import SPLP.SidesApproxCentre
import SPLP.Compat

/-!
# Starting points for the next centre along the walk

What is proved here about the cost of an approximate centre is limited to starting points;
the convergence of Newton's method is not formalized.

Let `y` be strictly inside the box at prices `p` (scaled entries `y j * 2 ^ (-p j)` in
`(-ε, 1)`), and let `p'` differ from `p` by at most `1/2` in every coordinate (one half-step of
the walk, in any directions). `warmStart y = 2 ^ (-1/2) • y`, and
`slackProd ε p y = ∏ j, (s j + ε) * (1 - s j)` is the product of the `2N` slacks of the scaled
entries `s j` of `y` (the exponential of the logarithmic barrier).

* `warmStart_feasible`: `warmStart y` is strictly inside the box at `p'`, for `0 < ε`.
* `slackProd_le_warmStart`: `slackProd ε p y ≤ 2 ^ N * slackProd ε p' (warmStart y)`, for
  `0 < ε ≤ 1`.
* `IsCentre.slackProd_le`: a centre maximizes the product of the slacks over the vectors of
  `C` with scaled entries in `[-ε, 1]`.
* `warmStart_gap`: if `y` is a centre at `p` and `y'` a centre at `p'`, then
  `slackProd ε p' y' ≤ 4 ^ N * slackProd ε p' (warmStart y)`: the logarithmic barrier at the
  warm start is within `2 N log 2` of its optimum at the new prices.
* `warmStart_isApproxCentre_one`: `warmStart y` is an approximate centre at `p'` with
  accuracy `1`. This is the trivial accuracy (`isApproxCentrePair_one_zero`): it is **not** a
  statement that the warm start is close to the new centre.

## What is not proved, and what the numerics say (not formalized)

The statement "the rescaled old centre is an approximate centre at the next point with an
accuracy `δ' < 1` independent of `N` for which the label theorem applies" is **not** proved
and the experiments in the report indicate that it is false for arbitrary half-steps: with
`ε = 1 / (8 N²)`, the best accuracy over all rescalings `μ • y` and all dual vectors was up to
`0.76` at `N = 24` (the label theorem needs `δ ≤ 1/3` there), and the Newton decrement at
`warmStart y` grew like `√N`. Recalled theory (not a theorem here): a damped Newton step
lowers a self-concordant barrier by at least `λ - log (1 + λ)` when the Newton decrement is
`λ`, so the gap `2 N log 2` of `warmStart_gap` gives `O(N)` damped Newton steps per query from
the warm start, not `O(1)`.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- The warm start: the vector `y` divided by `√2`. -/
noncomputable def warmStart (y : ι → ℝ) : ι → ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) • y

/-- The product of the `2N` slacks of the scaled entries of `y` at prices `p`. -/
noncomputable def slackProd (ε : ℝ) (p y : ι → ℝ) : ℝ :=
  ∏ j, (y j * (2 : ℝ) ^ (-p j) + ε) * (1 - y j * (2 : ℝ) ^ (-p j))

omit [Fintype ι] in
theorem warmStart_mem {C : Submodule ℝ (ι → ℝ)} {y : ι → ℝ} (hy : y ∈ C) : warmStart y ∈ C :=
  C.smul_mem _ hy

omit [Fintype ι] in
/-- The scaled entries of the warm start at the new prices are those of `y` at the old
prices times `2 ^ (-(p' j - p j + 1/2))`. -/
theorem warmStart_scaled (p p' y : ι → ℝ) (j : ι) :
    warmStart y j * (2 : ℝ) ^ (-p' j)
      = (2 : ℝ) ^ (-(p' j - p j + 1 / 2)) * (y j * (2 : ℝ) ^ (-p j)) := by
  have e : (2 : ℝ) ^ (-(p' j - p j + 1 / 2)) * (2 : ℝ) ^ (-p j)
      = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-p' j) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  simp only [warmStart, Pi.smul_apply, smul_eq_mul]
  calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * y j * (2 : ℝ) ^ (-p' j)
      = y j * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-p' j)) := by ring
    _ = (2 : ℝ) ^ (-(p' j - p j + 1 / 2)) * (y j * (2 : ℝ) ^ (-p j)) := by rw [← e]; ring

/-- The factor of `warmStart_scaled` lies in `[1/2, 1]` after a half-step. -/
theorem half_step_factor_bounds {q q' : ℝ} (h : |q' - q| ≤ 1 / 2) :
    1 / 2 ≤ (2 : ℝ) ^ (-(q' - q + 1 / 2)) ∧ (2 : ℝ) ^ (-(q' - q + 1 / 2)) ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have h3 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(q' - q + 1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h3
    calc (1 / 2 : ℝ) = 2⁻¹ := by norm_num
      _ ≤ (2 : ℝ) ^ (-(q' - q + 1 / 2)) := h3
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- One coordinate: shrinking `s ∈ (-ε, 1)` by a factor `κ ∈ [1/2, 1]` keeps it in the box
and at most halves the product of its two slacks. -/
theorem warm_coord {s κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1)
    (hlo : -ε < s) (hhi : s < 1) :
    -ε < κ * s ∧ κ * s < 1 ∧ (s + ε) * (1 - s) ≤ 2 * ((κ * s + ε) * (1 - κ * s)) := by
  rcases le_or_gt 0 s with hs | hs
  · have h1 : 0 ≤ κ * s := mul_nonneg (by linarith) hs
    have h2 : κ * s ≤ s := by nlinarith
    have h3 : s ≤ 2 * (κ * s) := by nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    calc (s + ε) * (1 - s) ≤ (2 * (κ * s + ε)) * (1 - s) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (2 * (κ * s + ε)) * (1 - κ * s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * ((κ * s + ε) * (1 - κ * s)) := by ring
  · have h1 : s ≤ κ * s := by nlinarith
    have h2 : κ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs.le
    refine ⟨by linarith, by linarith, ?_⟩
    calc (s + ε) * (1 - s) ≤ (s + ε) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ (κ * s + ε) * 2 := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ (κ * s + ε) * (2 * (1 - κ * s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * ((κ * s + ε) * (1 - κ * s)) := by ring

variable {C : Submodule ℝ (ι → ℝ)} {ε : ℝ} {p p' y : ι → ℝ}

omit [Fintype ι] in
/-- **The warm start is strictly feasible at the next point.** If the scaled entries of `y`
at `p` are strictly between `-ε` and `1`, `0 < ε`, and `|p' j - p j| ≤ 1/2` for all `j`, then
the scaled entries of `warmStart y` at `p'` are strictly between `-ε` and `1`. -/
theorem warmStart_feasible (hε : 0 < ε) (hstep : ∀ j, |p' j - p j| ≤ 1 / 2)
    (hlo : ∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) (hhi : ∀ j, y j * (2 : ℝ) ^ (-p j) < 1) (j : ι) :
    -ε < warmStart y j * (2 : ℝ) ^ (-p' j) ∧ warmStart y j * (2 : ℝ) ^ (-p' j) < 1 := by
  obtain ⟨hκ, hκ1⟩ := half_step_factor_bounds (hstep j)
  rw [warmStart_scaled p p' y j]
  generalize (2 : ℝ) ^ (-(p' j - p j + 1 / 2)) = κ at *
  have hlo' := hlo j
  have hhi' := hhi j
  generalize y j * (2 : ℝ) ^ (-p j) = s at *
  rcases le_or_gt 0 s with hs | hs
  · have h1 : 0 ≤ κ * s := mul_nonneg (by linarith) hs
    have h2 : κ * s ≤ s := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · have h1 : s ≤ κ * s := by nlinarith
    have h2 : κ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs.le
    exact ⟨by linarith, by linarith⟩

/-- **The warm start loses at most a factor `2 ^ N` of the slack product.** For `0 < ε ≤ 1`
and a half-step from `p` to `p'`: `slackProd ε p y ≤ 2 ^ N * slackProd ε p' (warmStart y)`
for every `y` strictly inside the box at `p`. -/
theorem slackProd_le_warmStart (hε : 0 < ε) (hε1 : ε ≤ 1) (hstep : ∀ j, |p' j - p j| ≤ 1 / 2)
    (hlo : ∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) (hhi : ∀ j, y j * (2 : ℝ) ^ (-p j) < 1) :
    slackProd ε p y ≤ 2 ^ Fintype.card ι * slackProd ε p' (warmStart y) := by
  have hterm : ∀ j, (y j * (2 : ℝ) ^ (-p j) + ε) * (1 - y j * (2 : ℝ) ^ (-p j))
      ≤ 2 * ((warmStart y j * (2 : ℝ) ^ (-p' j) + ε)
        * (1 - warmStart y j * (2 : ℝ) ^ (-p' j))) := by
    intro j
    obtain ⟨hκ, hκ1⟩ := half_step_factor_bounds (hstep j)
    rw [warmStart_scaled p p' y j]
    exact (warm_coord hε hε1 hκ hκ1 (hlo j) (hhi j)).2.2
  have hnn : ∀ j, 0 ≤ (y j * (2 : ℝ) ^ (-p j) + ε) * (1 - y j * (2 : ℝ) ^ (-p j)) := fun j =>
    mul_nonneg (by linarith [hlo j]) (by linarith [hhi j])
  calc slackProd ε p y
      ≤ ∏ j, 2 * ((warmStart y j * (2 : ℝ) ^ (-p' j) + ε)
          * (1 - warmStart y j * (2 : ℝ) ^ (-p' j))) :=
        prod_le_prod_real _ _ _ (fun j _ => hnn j) (fun j _ => hterm j)
    _ = 2 ^ Fintype.card ι * slackProd ε p' (warmStart y) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ]
        rfl

/-- **A centre maximizes the product of the slacks.** If `y` is a centre of `C` at `p` with
tolerance `ε` and `x ∈ C` has all scaled entries in `[-ε, 1]`, then
`slackProd ε p x ≤ slackProd ε p y`. -/
theorem IsCentre.slackProd_le {x : ι → ℝ} (hc : IsCentre C ε p y) (hx : x ∈ C)
    (h0 : ∀ j, -ε ≤ x j * (2 : ℝ) ^ (-p j)) (h1 : ∀ j, x j * (2 : ℝ) ^ (-p j) ≤ 1) :
    slackProd ε p x ≤ slackProd ε p y := by
  obtain ⟨hy, hlo, hhi, hg⟩ := hc
  have hsum := hg (x - y) (C.sub_mem hx hy)
  unfold slackProd
  set s : ι → ℝ := fun j => y j * (2 : ℝ) ^ (-p j) with hs
  set t : ι → ℝ := fun j => x j * (2 : ℝ) ^ (-p j) with ht
  have hspos : ∀ j, 0 < s j + ε := fun j => by have := hlo j; simp only [hs]; linarith
  have hsone : ∀ j, 0 < 1 - s j := fun j => by have := hhi j; simp only [hs]; linarith
  have htpos : ∀ j, 0 ≤ t j + ε := fun j => by have := h0 j; simp only [ht]; linarith
  have htone : ∀ j, 0 ≤ 1 - t j := fun j => by have := h1 j; simp only [ht]; linarith
  have hterm : ∀ j, (x - y) j * ((1 / (s j + ε) - 1 / (1 - s j)) * (2 : ℝ) ^ (-p j))
      = (t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2 := by
    intro j
    have e1 := (hspos j).ne'
    have e2 := (hsone j).ne'
    simp only [Pi.sub_apply, hs, ht] at e1 e2 ⊢
    field_simp
    ring
  have htot : ∑ j, ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl (fun j _ => (hterm j).symm)
  -- each ratio is at most the exponential of itself minus one
  have hfac : ∀ j, (t j + ε) * (1 - t j) ≤ (s j + ε) * (1 - s j) *
      Real.exp ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2) := by
    intro j
    have hr1 : 0 ≤ (t j + ε) / (s j + ε) := div_nonneg (htpos j) (hspos j).le
    have hr2 : 0 ≤ (1 - t j) / (1 - s j) := div_nonneg (htone j) (hsone j).le
    have e1 : (t j + ε) / (s j + ε) ≤ Real.exp ((t j + ε) / (s j + ε) - 1) := by
      have := Real.add_one_le_exp ((t j + ε) / (s j + ε) - 1)
      linarith
    have e2 : (1 - t j) / (1 - s j) ≤ Real.exp ((1 - t j) / (1 - s j) - 1) := by
      have := Real.add_one_le_exp ((1 - t j) / (1 - s j) - 1)
      linarith
    have e3 : Real.exp ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2)
        = Real.exp ((t j + ε) / (s j + ε) - 1) * Real.exp ((1 - t j) / (1 - s j) - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e4 : (t j + ε) * (1 - t j)
        = (s j + ε) * (1 - s j) * ((t j + ε) / (s j + ε) * ((1 - t j) / (1 - s j))) := by
      have := (hspos j).ne'
      have := (hsone j).ne'
      field_simp
    rw [e4, e3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 hr2 (Real.exp_pos _).le)
      (mul_pos (hspos j) (hsone j)).le
  calc ∏ j, (t j + ε) * (1 - t j)
      ≤ ∏ j, (s j + ε) * (1 - s j) *
          Real.exp ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2) :=
        prod_le_prod_real _ _ _ (fun j _ => mul_nonneg (htpos j) (htone j))
          (fun j _ => hfac j)
    _ = ∏ j, (s j + ε) * (1 - s j) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, htot, Real.exp_zero, mul_one]

/-- **The warm start is within a factor `4 ^ N` of the new optimum.** Let `0 < ε ≤ 1` and
`|p' j - p j| ≤ 1/2` for all `j`. If `y` is a centre of `C` at `p` and `y'` a centre at `p'`,
then `slackProd ε p' y' ≤ 4 ^ N * slackProd ε p' (warmStart y)`. In terms of the logarithmic
barrier: its value at the warm start is within `2 N log 2` of its maximum at `p'`. -/
theorem warmStart_gap {y' : ι → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hstep : ∀ j, |p' j - p j| ≤ 1 / 2) (hc : IsCentre C ε p y) (hc' : IsCentre C ε p' y') :
    slackProd ε p' y' ≤ 4 ^ Fintype.card ι * slackProd ε p' (warmStart y) := by
  have hstep' : ∀ j, |p j - p' j| ≤ 1 / 2 := fun j => by rw [abs_sub_comm]; exact hstep j
  -- back: the new centre, divided by `√2`, is feasible at the old prices
  have hb := slackProd_le_warmStart hε hε1 hstep' hc'.2.1 hc'.2.2.1
  have hfeas := warmStart_feasible hε hstep' hc'.2.1 hc'.2.2.1
  have hmax := hc.slackProd_le (warmStart_mem hc'.1) (fun j => (hfeas j).1.le)
    (fun j => (hfeas j).2.le)
  -- forth: the old centre, divided by `√2`, at the new prices
  have hf := slackProd_le_warmStart hε hε1 hstep hc.2.1 hc.2.2.1
  have h2 : (0 : ℝ) ≤ 2 ^ Fintype.card ι := by positivity
  have e : (4 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  calc slackProd ε p' y' ≤ 2 ^ Fintype.card ι * slackProd ε p (warmStart y') := hb
    _ ≤ 2 ^ Fintype.card ι * slackProd ε p y := mul_le_mul_of_nonneg_left hmax h2
    _ ≤ 2 ^ Fintype.card ι * (2 ^ Fintype.card ι * slackProd ε p' (warmStart y)) :=
        mul_le_mul_of_nonneg_left hf h2
    _ = 4 ^ Fintype.card ι * slackProd ε p' (warmStart y) := by rw [e]; ring

/-- **The warm start is an approximate centre only with the trivial accuracy.** After a
half-step, `warmStart y` is an approximate centre at the new prices with accuracy `1`, which
every strictly feasible point is (`isApproxCentrePair_one_zero`). No smaller accuracy is
proved; see the module docstring. -/
theorem warmStart_isApproxCentre_one (hε : 0 < ε) (hstep : ∀ j, |p' j - p j| ≤ 1 / 2)
    (hy : y ∈ C) (hlo : ∀ j, -ε < y j * (2 : ℝ) ^ (-p j))
    (hhi : ∀ j, y j * (2 : ℝ) ^ (-p j) < 1) : IsApproxCentre C ε 1 p' (warmStart y) :=
  ⟨0, isApproxCentrePair_one_zero (warmStart_mem hy)
    (fun j => (warmStart_feasible hε hstep hlo hhi j).1)
    (fun j => (warmStart_feasible hε hstep hlo hhi j).2)⟩

end SPLP
