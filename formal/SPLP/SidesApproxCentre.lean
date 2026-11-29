import SPLP.SidesCentre

/-!
# Ideal labels from an approximate analytic centre, and labels certified by checks

`SPLP/SidesCut.lean` shows that the threshold labels of an **exact** centre (`IsCentre`) are
ideal. An exact centre is not computable. This file proves the same conclusion for an
approximate centre, with an explicit notion of approximation that is checked from the point
and one dual vector, and it states the certificate an implementation would use.

Throughout `s j = y j * 2 ^ (-p j)` are the scaled entries of `y ∈ C`, `h j = g j * 2 ^ (p j)`
those of `g ∈ orth C`, `a j = 1 / (s j + ε)`, `b j = 1 / (1 - s j)`, and `N` is the number of
coordinates. The gradient of the barrier `∑ j, (log (s j + ε) + log (1 - s j))` has entries
`a j - b j`, and its Hessian is diagonal with entries `-(a j ^ 2 + b j ^ 2)`.

## The predicate (coordinatewise, relative)

* `IsApproxCentrePair C ε δ p y g`: `y ∈ C`, `g ∈ orth C`, every `s j` strictly between `-ε`
  and `1`, and `|a j - b j - h j| ≤ δ * (a j + b j)` at every coordinate.
  `IsApproxCentre C ε δ p y`: some `g` works.
* `isApproxCentrePair_iff_residual`: the last condition without divisions is
  `|1 - ε - 2 * s j - h j * (s j + ε) * (1 - s j)| ≤ δ * (1 + ε)`.
* `isApproxCentrePair_of_localNorm`: it is implied by the proximity measure of path-following
  methods, the Hessian-scaled norm `∑ j, (a j - b j - h j) ^ 2 / (a j ^ 2 + b j ^ 2) ≤ δ ^ 2`
  of the residual. (That the least value of this norm over `g ∈ orth C` is the Newton
  decrement is recalled theory, not proved here.) So the coordinatewise predicate is the
  weaker hypothesis, and it is the one used.
* `isCentre_iff_isApproxCentre_zero`: for `δ = 0` it is `IsCentre`. `IsApproxCentrePair.mono`.
* `isApproxCentrePair_one_zero`: for `δ = 1` it holds at **every** strictly feasible point
  (with `g = 0`), so it has content only for `δ < 1`.

## Results

* `approx_sum_negParts_le`: the negative parts of `h` sum to at most `N * (1 + δ)`
  (for `0 ≤ ε` and `δ ≤ 1`).
* `IsApproxCentrePair.checks`: if `0 < ε`, `0 ≤ δ` and `4 (1 + δ) N² ε ≤ 1 - δ`, then at every
  coordinate with `s i > 2 (N - 1) ε` the cut inequality holds for `y` (`PlusCheck`), and at
  every other coordinate it holds for `g` (`MinusCheck`).
* `approxCentreLabel_ideal`: under the same assumptions the threshold labels
  `s i > 2 (N - 1) ε` of an approximate centre (`centreLabel`, the rule of the exact theorem)
  are ideal. `approxCentreLabel_ideal_third`: the case `δ = 1/3`, `8 N² ε ≤ 1`.
  `centreLabel_ideal_four`: the case `δ = 0`, an exact centre with `4 N² ε ≤ 1`
  (`centreLabel_ideal` assumes `8 N² ε ≤ 1`).
* `idealLabel_of_checks`: for **any** `y ∈ C` and `g ∈ orth C`, however obtained, a label
  vector in which every `true` passes `PlusCheck p y` and every `false` passes
  `MinusCheck p g` is ideal. `pairLabel_ideal_of_checks`: if every coordinate passes one of
  the two checks, the labels "`PlusCheck p y i` holds" are ideal.
  `not_isApproxCentrePair_of_check_fails`: if some coordinate passes neither check, the pair
  is not an approximate centre pair (for `δ` in the range above), so centring must continue.
* `exists_isApproxCentre`: an approximate centre exists for every `δ ≥ 0` (from
  `exists_isCentre`). `isApproxCentrePair_example`, `not_isCentre_example`,
  `approxCentre_example_ideal`: a concrete approximate centre pair that is not an exact
  centre and satisfies the hypotheses of `approxCentreLabel_ideal`.

Nothing here computes an approximate centre or bounds the number of Newton steps.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### One coordinate -/

/-- The residual condition at one coordinate bounds `h` on both sides. -/
theorem approx_bounds {s h ε δ : ℝ}
    (hres : |1 / (s + ε) - 1 / (1 - s) - h| ≤ δ * (1 / (s + ε) + 1 / (1 - s))) :
    (1 - δ) * (1 / (s + ε)) - (1 + δ) * (1 / (1 - s)) ≤ h ∧
      h ≤ (1 + δ) * (1 / (s + ε)) - (1 - δ) * (1 / (1 - s)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hres
  constructor <;> linarith

/-- The residual condition at one coordinate, without divisions. -/
theorem approx_residual_iff {s h ε δ : ℝ} (hlo : -ε < s) (hhi : s < 1) :
    |1 / (s + ε) - 1 / (1 - s) - h| ≤ δ * (1 / (s + ε) + 1 / (1 - s)) ↔
      |1 - ε - 2 * s - h * (s + ε) * (1 - s)| ≤ δ * (1 + ε) := by
  have he : 0 < s + ε := by linarith
  have hq : 0 < 1 - s := by linarith
  have hP : 0 < (s + ε) * (1 - s) := mul_pos he hq
  have e1 : 1 / (s + ε) - 1 / (1 - s) - h
      = (1 - ε - 2 * s - h * (s + ε) * (1 - s)) / ((s + ε) * (1 - s)) := by
    field_simp
    ring
  have e2 : δ * (1 / (s + ε) + 1 / (1 - s)) = δ * (1 + ε) / ((s + ε) * (1 - s)) := by
    field_simp
    ring
  rw [e1, e2, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP]

/-- At one coordinate the negative part of `h` is at most `(1 + δ) - s * h`. -/
theorem approx_negPart_le {s h ε δ : ℝ} (hε : 0 ≤ ε) (hδ1 : δ ≤ 1) (hlo : -ε < s)
    (hhi : s < 1)
    (hres : |1 / (s + ε) - 1 / (1 - s) - h| ≤ δ * (1 / (s + ε) + 1 / (1 - s))) :
    max (-h) 0 ≤ (1 + δ) - s * h := by
  obtain ⟨h1, h2⟩ := approx_bounds hres
  have he : 0 < s + ε := by linarith
  have hq : 0 < 1 - s := by linarith
  have hapos : 0 < 1 / (s + ε) := one_div_pos.2 he
  have hbpos : 0 < 1 / (1 - s) := one_div_pos.2 hq
  have hae : 1 / (s + ε) * (s + ε) = 1 := one_div_mul_cancel he.ne'
  have hbq : 1 / (1 - s) * (1 - s) = 1 := one_div_mul_cancel hq.ne'
  generalize 1 / (s + ε) = a at *
  generalize 1 / (1 - s) = b at *
  have hu : 0 ≤ 1 - δ := by linarith
  -- `-h ≤ (1 + δ) - s * h`, i.e. `-h * (1 - s) ≤ 1 + δ`
  have hi : -h ≤ (1 + δ) - s * h := by
    have t1 := mul_le_mul_of_nonneg_right h1 hq.le
    have t2 : (1 + δ) * b * (1 - s) = 1 + δ := by rw [mul_assoc, hbq, mul_one]
    have t3 : 0 ≤ (1 - δ) * a * (1 - s) := mul_nonneg (mul_nonneg hu hapos.le) hq.le
    linarith
  rcases le_or_gt h 0 with hneg | hpos
  · exact max_le hi (by linarith)
  · refine max_le hi ?_
    rcases le_or_gt s 0 with hs | hs
    · have := mul_nonneg (neg_nonneg.2 hs) hpos.le
      have hδ : 0 ≤ 1 + δ := by
        -- `0 < h ≤ (1 + δ) a - (1 - δ) b` forces `1 + δ > 0`
        by_contra hcon
        have := mul_nonneg hu hbpos.le
        have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hcon).le hapos.le
        linarith
      linarith
    · have t1 := mul_le_mul_of_nonneg_left h2 hs.le
      have t2 : a * s ≤ 1 := by
        have := mul_nonneg hapos.le hε
        linarith
      have hδ : 0 ≤ 1 + δ := by
        by_contra hcon
        have := mul_nonneg hu hbpos.le
        have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hcon).le hapos.le
        linarith
      have t3 : (1 + δ) * (a * s) ≤ (1 + δ) * 1 := mul_le_mul_of_nonneg_left t2 hδ
      have t4 : 0 ≤ s * ((1 - δ) * b) := mul_nonneg hs.le (mul_nonneg hu hbpos.le)
      linarith

/-! ### Two inequalities between vectors -/

/-- **The negative parts of the dual vector sum to at most `N (1 + δ)`.** Let `s` have all
entries strictly between `-ε` and `1`, let `h` be orthogonal to `s`, and let
`|1 / (s j + ε) - 1 / (1 - s j) - h j| ≤ δ * (1 / (s j + ε) + 1 / (1 - s j))` for all `j`,
with `0 ≤ ε` and `δ ≤ 1`. Then `∑ j, max (-(h j)) 0 ≤ N * (1 + δ)`. -/
theorem approx_sum_negParts_le {s h : ι → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ1 : δ ≤ 1)
    (hlo : ∀ j, -ε < s j) (hhi : ∀ j, s j < 1)
    (hres : ∀ j, |1 / (s j + ε) - 1 / (1 - s j) - h j|
      ≤ δ * (1 / (s j + ε) + 1 / (1 - s j)))
    (horth : ∑ j, s j * h j = 0) :
    ∑ j, max (-(h j)) 0 ≤ (Fintype.card ι : ℝ) * (1 + δ) := by
  calc ∑ j, max (-(h j)) 0 ≤ ∑ j, ((1 + δ) - s j * h j) :=
        Finset.sum_le_sum (fun j _ => approx_negPart_le hε hδ1 (hlo j) (hhi j) (hres j))
    _ = (Fintype.card ι : ℝ) * (1 + δ) := by
        rw [Finset.sum_sub_distrib, horth, sub_zero, Finset.sum_const, card_univ, nsmul_eq_mul]

/-- **The dual vector cuts at every coordinate where the point is small.** In the situation
of `approx_sum_negParts_le`, with `0 < ε`, `0 ≤ δ` and `4 (1 + δ) N² ε ≤ 1 - δ`: at every `i`
with `s i ≤ 2 (N - 1) ε`, the entry `h i` exceeds twice the sum of the negative parts of
`h`. -/
theorem approx_cut_minus {s h : ι → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    (hlo : ∀ j, -ε < s j) (hhi : ∀ j, s j < 1)
    (hres : ∀ j, |1 / (s j + ε) - 1 / (1 - s j) - h j|
      ≤ δ * (1 / (s j + ε) + 1 / (1 - s j)))
    (horth : ∑ j, s j * h j = 0) {i : ι}
    (hi : s i ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε) :
    2 * ∑ j, max (-(h j)) 0 < h i := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  rw [hcast] at hi
  have hv : 0 < 1 + δ := by linarith
  have hN2ε : 0 < (Fintype.card ι : ℝ) ^ 2 * ε := mul_pos (by nlinarith) hε
  have hδ1 : δ < 1 := by nlinarith [mul_pos hv hN2ε]
  have hM := approx_sum_negParts_le hε.le hδ1.le hlo hhi hres horth
  generalize (Fintype.card ι : ℝ) = N at *
  have hNε : 0 < N * ε := mul_pos (by linarith) hε
  obtain ⟨h1, -⟩ := approx_bounds (hres i)
  have he : 0 < s i + ε := by linarith [hlo i]
  have hq : 0 < 1 - s i := by linarith [hhi i]
  have hapos : 0 < 1 / (s i + ε) := one_div_pos.2 he
  have hbpos : 0 < 1 / (1 - s i) := one_div_pos.2 hq
  have hae : 1 / (s i + ε) * (s i + ε) = 1 := one_div_mul_cancel he.ne'
  have hbq : 1 / (1 - s i) * (1 - s i) = 1 := one_div_mul_cancel hq.ne'
  generalize 1 / (s i + ε) = a at *
  generalize 1 / (1 - s i) = b at *
  have hpos : 0 < 2 * N - 1 := by linarith
  -- `(2N - 1) (1 - δ) a ≥ 4 (1 + δ) N²`, from `s i + ε ≤ (2N - 1) ε`
  have hA : 4 * (1 + δ) * N ^ 2 ≤ (2 * N - 1) * ((1 - δ) * a) := by
    have h3 : (1 - δ) * a * (s i + ε) ≤ (1 - δ) * a * ((2 * N - 1) * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hapos.le)
    have h4 : (1 - δ) * a * (s i + ε) = 1 - δ := by rw [mul_assoc, hae, mul_one]
    have h5 : 4 * (1 + δ) * N ^ 2 * ε ≤ (2 * N - 1) * ((1 - δ) * a) * ε := by linarith
    exact le_of_mul_le_mul_right h5 hε
  -- `(2N - 1) b < 2N`, from `2 N s i < 1`
  have hB : (2 * N - 1) * b < 2 * N := by
    have h6 : 4 * N ^ 2 * ε ≤ 1 := by nlinarith [mul_nonneg hδ0 hN2ε.le]
    have h7 : 2 * N - 1 < 2 * N * (1 - s i) := by
      have := mul_le_mul_of_nonneg_left hi (by linarith : (0 : ℝ) ≤ 2 * N)
      nlinarith
    calc (2 * N - 1) * b < 2 * N * (1 - s i) * b := mul_lt_mul_of_pos_right h7 hbpos
      _ = 2 * N := by rw [mul_assoc, mul_comm (1 - s i) b, hbq, mul_one]
  have h8 : (2 * N - 1) * (2 * ∑ j, max (-(h j)) 0) < (2 * N - 1) * h i := by
    have t1 := mul_le_mul_of_nonneg_left hM hpos.le
    have t2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have t3 := mul_lt_mul_of_pos_left hB hv
    linarith
  exact lt_of_mul_lt_mul_left h8 hpos.le

/-! ### The predicate -/

/-- `(y, g)` is an approximate centre pair of `C` at prices `p` with tolerance `ε` and
accuracy `δ`: `y ∈ C`, `g ∈ orth C`, the scaled entries `s j = y j * 2 ^ (-p j)` lie strictly
between `-ε` and `1`, and at every coordinate the scaled entry `g j * 2 ^ (p j)` differs from
the barrier gradient `1 / (s j + ε) - 1 / (1 - s j)` by at most
`δ * (1 / (s j + ε) + 1 / (1 - s j))`. Every clause is an explicit formula in the entries of
`y` and `g`; for `δ = 0` the vector `y` is a centre (`isCentre_iff_isApproxCentre_zero`). -/
def IsApproxCentrePair (C : Submodule ℝ (ι → ℝ)) (ε δ : ℝ) (p y g : ι → ℝ) : Prop :=
  y ∈ C ∧ g ∈ orth C ∧ (∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) ∧
    (∀ j, y j * (2 : ℝ) ^ (-p j) < 1) ∧
    ∀ j, |1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))
        - g j * (2 : ℝ) ^ (p j)|
      ≤ δ * (1 / (y j * (2 : ℝ) ^ (-p j) + ε) + 1 / (1 - y j * (2 : ℝ) ^ (-p j)))

/-- `y` is an approximate centre of `C` at prices `p` with tolerance `ε` and accuracy `δ`:
some `g` makes `(y, g)` an approximate centre pair. -/
def IsApproxCentre (C : Submodule ℝ (ι → ℝ)) (ε δ : ℝ) (p y : ι → ℝ) : Prop :=
  ∃ g, IsApproxCentrePair C ε δ p y g

variable {C : Submodule ℝ (ι → ℝ)} {ε δ : ℝ} {p y g : ι → ℝ}

/-- The same predicate with the last clause written without divisions. -/
theorem isApproxCentrePair_iff_residual :
    IsApproxCentrePair C ε δ p y g ↔
      y ∈ C ∧ g ∈ orth C ∧ (∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) ∧
        (∀ j, y j * (2 : ℝ) ^ (-p j) < 1) ∧
        ∀ j, |1 - ε - 2 * (y j * (2 : ℝ) ^ (-p j))
            - g j * (2 : ℝ) ^ (p j) * (y j * (2 : ℝ) ^ (-p j) + ε)
              * (1 - y j * (2 : ℝ) ^ (-p j))| ≤ δ * (1 + ε) := by
  constructor
  · rintro ⟨hy, hg, hlo, hhi, hres⟩
    exact ⟨hy, hg, hlo, hhi, fun j => (approx_residual_iff (hlo j) (hhi j)).1 (hres j)⟩
  · rintro ⟨hy, hg, hlo, hhi, hres⟩
    exact ⟨hy, hg, hlo, hhi, fun j => (approx_residual_iff (hlo j) (hhi j)).2 (hres j)⟩

omit [Fintype ι] in
/-- A larger accuracy parameter is a weaker condition. -/
theorem IsApproxCentrePair.mono [Fintype ι] {δ' : ℝ} (hc : IsApproxCentrePair C ε δ p y g)
    (hδ : δ ≤ δ') : IsApproxCentrePair C ε δ' p y g := by
  obtain ⟨hy, hg, hlo, hhi, hres⟩ := hc
  refine ⟨hy, hg, hlo, hhi, fun j => (hres j).trans (mul_le_mul_of_nonneg_right hδ ?_)⟩
  have h1 : 0 < y j * (2 : ℝ) ^ (-p j) + ε := by linarith [hlo j]
  have h2 : 0 < 1 - y j * (2 : ℝ) ^ (-p j) := by linarith [hhi j]
  exact (add_pos (one_div_pos.2 h1) (one_div_pos.2 h2)).le

theorem IsApproxCentre.mono {δ' : ℝ} (hc : IsApproxCentre C ε δ p y) (hδ : δ ≤ δ') :
    IsApproxCentre C ε δ' p y := by
  obtain ⟨g, hg⟩ := hc
  exact ⟨g, hg.mono hδ⟩

/-- **The Hessian-scaled proximity measure implies the coordinatewise one.** If `y ∈ C` is
strictly inside the box, `g ∈ orth C`, and the residual `r j = a j - b j - g j * 2 ^ (p j)`
has `∑ j, r j ^ 2 / (a j ^ 2 + b j ^ 2) ≤ δ ^ 2` with `δ ≥ 0`, then `(y, g)` is an approximate
centre pair with accuracy `δ`. -/
theorem isApproxCentrePair_of_localNorm (hδ : 0 ≤ δ) (hy : y ∈ C) (hg : g ∈ orth C)
    (hlo : ∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) (hhi : ∀ j, y j * (2 : ℝ) ^ (-p j) < 1)
    (hnorm : ∑ j, (1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))
        - g j * (2 : ℝ) ^ (p j)) ^ 2 /
        ((1 / (y j * (2 : ℝ) ^ (-p j) + ε)) ^ 2 + (1 / (1 - y j * (2 : ℝ) ^ (-p j))) ^ 2)
      ≤ δ ^ 2) :
    IsApproxCentrePair C ε δ p y g := by
  refine ⟨hy, hg, hlo, hhi, fun j => ?_⟩
  have h1 : 0 < y j * (2 : ℝ) ^ (-p j) + ε := by linarith [hlo j]
  have h2 : 0 < 1 - y j * (2 : ℝ) ^ (-p j) := by linarith [hhi j]
  have hapos := one_div_pos.2 h1
  have hbpos := one_div_pos.2 h2
  have hterm := (Finset.single_le_sum (f := fun j =>
      (1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))
        - g j * (2 : ℝ) ^ (p j)) ^ 2 /
        ((1 / (y j * (2 : ℝ) ^ (-p j) + ε)) ^ 2 + (1 / (1 - y j * (2 : ℝ) ^ (-p j))) ^ 2))
      (fun k _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mem_univ j)).trans hnorm
  generalize 1 / (y j * (2 : ℝ) ^ (-p j) + ε) = a at *
  generalize 1 / (1 - y j * (2 : ℝ) ^ (-p j)) = b at *
  have hH : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_le_iff₀ hH] at hterm
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hδ (add_pos hapos hbpos).le)
  have h3 : 0 ≤ δ ^ 2 * (a * b) := mul_nonneg (sq_nonneg δ) (mul_nonneg hapos.le hbpos.le)
  calc (a - b - g j * (2 : ℝ) ^ (p j)) ^ 2 ≤ δ ^ 2 * (a ^ 2 + b ^ 2) := hterm
    _ ≤ (δ * (a + b)) ^ 2 := by nlinarith

/-- **Accuracy `1` says nothing.** Every `y ∈ C` whose scaled entries are strictly between
`-ε` and `1` forms an approximate centre pair with accuracy `1` together with the dual
vector `0`. The predicate has content only for `δ < 1`; the results below assume
`4 (1 + δ) N² ε ≤ 1 - δ`. -/
theorem isApproxCentrePair_one_zero (hy : y ∈ C)
    (hlo : ∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) (hhi : ∀ j, y j * (2 : ℝ) ^ (-p j) < 1) :
    IsApproxCentrePair C ε 1 p y 0 := by
  refine isApproxCentrePair_iff_residual.2 ⟨hy, (orth C).zero_mem, hlo, hhi, fun j => ?_⟩
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  rw [abs_le]
  constructor <;> linarith [hlo j, hhi j]

/-- The scaled entries of the two vectors of a pair are orthogonal. -/
theorem IsApproxCentrePair.orth_scaled (hc : IsApproxCentrePair C ε δ p y g) :
    ∑ j, y j * (2 : ℝ) ^ (-p j) * (g j * (2 : ℝ) ^ (p j)) = 0 := by
  rw [← hc.2.1 y hc.1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comm (y j * _) _, scaled_mul_scaled, mul_comm]

/-- An exact centre, with its gradient as dual vector, is an approximate centre pair with
accuracy `0`. -/
theorem IsCentre.isApproxCentrePair (hc : IsCentre C ε p y) :
    IsApproxCentrePair C ε 0 p y (fun j =>
      (1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))) *
        (2 : ℝ) ^ (-p j)) := by
  obtain ⟨hy, hlo, hhi, hg⟩ := hc
  refine ⟨hy, hg, hlo, hhi, fun j => ?_⟩
  have e : (2 : ℝ) ^ (-p j) * (2 : ℝ) ^ (p j) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  rw [mul_assoc, e, mul_one, sub_self, abs_zero, zero_mul]

/-- **Accuracy `0` is an exact centre.** -/
theorem isCentre_iff_isApproxCentre_zero : IsCentre C ε p y ↔ IsApproxCentre C ε 0 p y := by
  constructor
  · exact fun hc => ⟨_, hc.isApproxCentrePair⟩
  · rintro ⟨g, hy, hg, hlo, hhi, hres⟩
    refine ⟨hy, hlo, hhi, ?_⟩
    have e : (fun j => (1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))) *
        (2 : ℝ) ^ (-p j)) = g := by
      funext j
      have h0 := hres j
      rw [zero_mul] at h0
      have h1 := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      have e : (2 : ℝ) ^ (p j) * (2 : ℝ) ^ (-p j) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      rw [h1, mul_assoc, e, mul_one]
    rw [e]
    exact hg

/-! ### The two checks -/

/-- The `+` check of `y` at `i` at prices `p`: the scaled entry `y i * 2 ^ (-p i)` exceeds
twice the sum of the negative parts of the scaled entries `y j * 2 ^ (-p j)`. -/
def PlusCheck (p y : ι → ℝ) (i : ι) : Prop :=
  2 * ∑ j, max (-(y j * (2 : ℝ) ^ (-p j))) 0 < y i * (2 : ℝ) ^ (-p i)

/-- The `-` check of `g` at `i` at prices `p`: the scaled entry `g i * 2 ^ (p i)` exceeds
twice the sum of the negative parts of the scaled entries `g j * 2 ^ (p j)`. -/
def MinusCheck (p g : ι → ℝ) (i : ι) : Prop :=
  2 * ∑ j, max (-(g j * (2 : ℝ) ^ (p j))) 0 < g i * (2 : ℝ) ^ (p i)

/-- **Labels that pass the checks are ideal, whatever the vectors.** Let `y ∈ C` and
`g ∈ orth C` be arbitrary. If every label `true` of `z` passes the `+` check of `y` and every
label `false` passes the `-` check of `g`, then `z` is ideal at `p`. -/
theorem idealLabel_of_checks (hy : y ∈ C) (hg : g ∈ orth C) (z : ι → Bool)
    (h : ∀ i, (z i = true → PlusCheck p y i) ∧ (z i = false → MinusCheck p g i)) :
    IdealLabel C p z :=
  idealLabel_of_cuts C p z
    (fun i => ⟨fun hz => ⟨y, hy, (h i).1 hz⟩, fun hz => ⟨g, hg, (h i).2 hz⟩⟩)

/-- **`2N` inequalities certify a label vector.** Let `y ∈ C` and `g ∈ orth C` be arbitrary.
If every coordinate passes the `+` check of `y` or the `-` check of `g`, the labels
"the `+` check of `y` holds at `i`" (`pairLabel p y`) are ideal at `p`. -/
theorem pairLabel_ideal_of_checks (hy : y ∈ C) (hg : g ∈ orth C)
    (h : ∀ i, PlusCheck p y i ∨ MinusCheck p g i) : IdealLabel C p (pairLabel p y) :=
  pairLabel_ideal hy hg h

/-- **An approximate centre pair passes the checks.** Let `0 < ε`, `0 ≤ δ` and
`4 (1 + δ) N² ε ≤ 1 - δ`, `N` the number of coordinates. For an approximate centre pair
`(y, g)`: at every coordinate labelled `true` by the threshold rule `s i > 2 (N - 1) ε` the
`+` check of `y` holds, and at every coordinate labelled `false` the `-` check of `g`
holds. -/
theorem IsApproxCentrePair.checks (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    (hc : IsApproxCentrePair C ε δ p y g) (i : ι) :
    (centreLabel ε p y i = true → PlusCheck p y i) ∧
      (centreLabel ε p y i = false → MinusCheck p g i) := by
  have horth := hc.orth_scaled
  obtain ⟨-, -, hlo, hhi, hres⟩ := hc
  constructor
  · intro hz
    have hlt : 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε < y i * (2 : ℝ) ^ (-p i) := by
      simpa [centreLabel] using hz
    exact cut_of_tol hε.le (fun j => (hlo j).le) le_rfl (by linarith)
  · intro hz
    have hle : y i * (2 : ℝ) ^ (-p i) ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε := by
      simpa [centreLabel] using hz
    exact approx_cut_minus hε hδ0 hcond hlo hhi hres horth hle

/-- Every coordinate of an approximate centre pair passes one of the two checks. -/
theorem IsApproxCentrePair.check_cover (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    (hc : IsApproxCentrePair C ε δ p y g) (i : ι) : PlusCheck p y i ∨ MinusCheck p g i := by
  obtain ⟨h1, h2⟩ := hc.checks hε hδ0 hcond i
  cases hz : centreLabel ε p y i
  · exact Or.inr (h2 hz)
  · exact Or.inl (h1 hz)

/-- **A failed check shows that centring is not finished.** If some coordinate passes neither
check, then `(y, g)` is not an approximate centre pair with accuracy `δ`, for any `δ ≥ 0`
with `4 (1 + δ) N² ε ≤ 1 - δ`. -/
theorem not_isApproxCentrePair_of_check_fails (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ) {i : ι}
    (hp : ¬ PlusCheck p y i) (hm : ¬ MinusCheck p g i) : ¬ IsApproxCentrePair C ε δ p y g :=
  fun hc => (hc.check_cover hε hδ0 hcond i).elim hp hm

/-! ### Ideal labels from an approximate centre -/

/-- **An approximate centre gives an ideal label vector.** Let `N` be the number of
coordinates, `0 < ε`, `0 ≤ δ` and `4 (1 + δ) N² ε ≤ 1 - δ`. If `y` is an approximate centre
of `C` at prices `p` with tolerance `ε` and accuracy `δ`, then the labels "scaled entry of
`y` larger than `2 (N - 1) ε`" are ideal at `p`. -/
theorem approxCentreLabel_ideal (C : Submodule ℝ (ι → ℝ)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    {p y : ι → ℝ} (hc : IsApproxCentre C ε δ p y) : IdealLabel C p (centreLabel ε p y) := by
  obtain ⟨g, hg⟩ := hc
  exact idealLabel_of_checks hg.1 hg.2.1 _ (hg.checks hε hδ0 hcond)

/-- The same for the labels "the `+` check of `y` holds" (`pairLabel p y`). -/
theorem approxCentre_pairLabel_ideal (C : Submodule ℝ (ι → ℝ)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    {p y : ι → ℝ} (hc : IsApproxCentre C ε δ p y) : IdealLabel C p (pairLabel p y) := by
  obtain ⟨g, hg⟩ := hc
  exact pairLabel_ideal_of_checks hg.1 hg.2.1 (hg.check_cover hε hδ0 hcond)

/-- **Accuracy `1/3` at the tolerance of the exact theorem.** If `0 < ε`, `8 N² ε ≤ 1` and
`y` is an approximate centre with accuracy `1/3`, its threshold labels are ideal. -/
theorem approxCentreLabel_ideal_third (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) {p y : ι → ℝ}
    (hc : IsApproxCentre C ε (1 / 3) p y) : IdealLabel C p (centreLabel ε p y) :=
  approxCentreLabel_ideal C hε (by norm_num) (by linarith) hc

/-- **The exact centre with `4 N² ε ≤ 1`.** The threshold labels of an exact centre are
ideal as soon as `0 < ε` and `4 N² ε ≤ 1` (`centreLabel_ideal` assumes `8 N² ε ≤ 1`). -/
theorem centreLabel_ideal_four (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 4 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) {p y : ι → ℝ} (hc : IsCentre C ε p y) :
    IdealLabel C p (centreLabel ε p y) :=
  approxCentreLabel_ideal C hε le_rfl (by linarith)
    (isCentre_iff_isApproxCentre_zero.1 hc)

/-- **An approximate centre exists** for every subspace, every price vector, every `ε > 0`
and every accuracy `δ ≥ 0`: an exact centre is one. -/
theorem exists_isApproxCentre (C : Submodule ℝ (ι → ℝ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (p : ι → ℝ) : ∃ y, IsApproxCentre C ε δ p y := by
  obtain ⟨y, hy⟩ := exists_isCentre C hε p
  exact ⟨y, (isCentre_iff_isApproxCentre_zero.1 hy).mono hδ⟩

/-! ### A witness: an approximate centre that is not exact -/

/-- **The predicate can hold at a point that is not a centre.** For `C = span {(1, 1, 0)}` at
prices `0` and `0 < ε < 1`, the pair `y = (1/2, 1/2, 0)`, `g = (0, 0, 1 / ε - 1)` is an
approximate centre pair with accuracy `ε`. -/
theorem isApproxCentrePair_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsApproxCentrePair (Submodule.span ℝ {e110}) ε ε (fun _ => 0) ((1 / 2 : ℝ) • e110)
      ![0, 0, 1 / ε - 1] := by
  refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    simp [Fin.sum_univ_three, e110]
  · intro j; fin_cases j <;> simp [e110] <;> linarith
  · intro j; fin_cases j <;> simp [e110] <;> linarith
  · intro j
    have hεε : 0 ≤ ε * ε := mul_nonneg hε.le hε.le
    fin_cases j
    · refine (approx_residual_iff ?_ ?_).2 ?_
      · simp [e110]; linarith
      · simp [e110]; norm_num
      · simp [e110]
        rw [abs_le]; constructor <;> nlinarith
    · refine (approx_residual_iff ?_ ?_).2 ?_
      · simp [e110]; linarith
      · simp [e110]; norm_num
      · simp [e110]
        rw [abs_le]; constructor <;> nlinarith
    · refine (approx_residual_iff ?_ ?_).2 ?_
      · simp [e110]; linarith
      · simp [e110]
      · simp [e110]
        have e : 1 - ε - (ε⁻¹ - 1) * ε = 0 := by field_simp; ring
        rw [e]; simp; nlinarith

/-- That point is not an exact centre (the exact centre is `((1 - ε) / 2) • (1, 1, 0)`,
`isCentre_example`). -/
theorem not_isCentre_example {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCentre (Submodule.span ℝ {e110}) ε (fun _ => 0) ((1 / 2 : ℝ) • e110) := by
  rintro ⟨-, -, -, hg⟩
  have h := hg e110 (Submodule.subset_span rfl)
  simp [Fin.sum_univ_three, e110] at h
  have h2 := inv_injective (sub_eq_zero.1 h)
  norm_num at h2
  linarith

/-- In that example the threshold labels are `(+, +, -)` as soon as `8 ε < 1`. -/
theorem approxCentreLabel_example {ε : ℝ} (hε : 0 < ε) (hε1 : 8 * ε < 1) :
    centreLabel ε (fun _ => 0) ((1 / 2 : ℝ) • e110) = ![true, true, false] := by
  funext j
  fin_cases j <;> simp [centreLabel, e110] <;> linarith

/-- **The hypotheses of `approxCentreLabel_ideal` hold together at a point that is not a
centre.** For `0 < ε ≤ 1/40`, the approximate centre `(1/2, 1/2, 0)` of
`isApproxCentrePair_example` (accuracy `ε`, three coordinates) satisfies
`4 (1 + δ) N² ε ≤ 1 - δ`, so its threshold labels `(+, +, -)` are ideal at prices `0`. -/
theorem approxCentre_example_ideal {ε : ℝ} (hε : 0 < ε) (hε1 : 40 * ε ≤ 1) :
    IdealLabel (Submodule.span ℝ {e110}) (fun _ => 0) ![true, true, false] := by
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hcond : 4 * (1 + ε) * (Fintype.card (Fin 3) : ℝ) ^ 2 * ε ≤ 1 - ε := by
    rw [hcard]
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 hε1)]
  have h := approxCentreLabel_ideal (Submodule.span ℝ {e110}) hε hε.le hcond
    ⟨_, isApproxCentrePair_example hε (by linarith)⟩
  rwa [approxCentreLabel_example hε (by linarith)] at h

end SPLP
