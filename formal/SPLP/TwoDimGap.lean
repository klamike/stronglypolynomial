import Mathlib
import SPLP.TwoDim

/-!
# Two coordinates: what the recorded answers say at a unit gap

Preparation for `SPLP/TwoDimFast.lean` (the strategy with `2k + 3` queries). Notation:
`l₀ = d (0, +)`, `b₀ = d (0, -)`, `l₁ = d (1, +)`, `b₁ = d (1, -)` for a full hypothesis on two
coordinates with integer demands.

The strategy of `SPLP/TwoDimFast.lean` bisects a rectangle `(s₁, s₂) × (d₁, d₂)` of sums
`x₀ + x₁` and differences `x₀ - x₁` and remembers, for each side, the other coordinate of the
query that produced it: `δ₁, δ₂` for the sides `s₁, s₂` and `σ₁, σ₂` for the sides `d₁, d₂`.

* `SideLo`, `SideHi`, `DiffLo`, `DiffHi`: what the four kinds of answer say
  (`TwoDim.rot_step_strong`), as propositions about `d`.
* `Corners`: of two adjacent sides, the later one was produced strictly inside the earlier.
* `Last`: the last query was asked at the centre of the rectangle.
* `gapS_first`, `gapS_second`: when `s₂ = s₁ + 1`, the recorded answers leave one of two cases,
  decided by `δ₁ ≤ δ₂`. In the first, `l₁ - b₀ ≤ s₁ < l₀ - b₁` and `l₀ - b₀` lies in an open
  interval of length `h`, half the length `2h` of `(d₁, d₂)`; the second is the mirror image
  with `l₁ - b₁`. `gapD_first`, `gapD_second`: the same when `d₂ = d₁ + 1`.
* `gapS_first_no_reach` and its three companions: in each case one bisection along the gap, on
  the label of the tight coordinate, lets no branch through.

All four `gap` lemmas are linear integer arithmetic.
-/

namespace SPLP

open Finset

namespace TwoDim

/-! ### The recorded answers -/

/-- What the answer `(+, +)` at the point with sum `s` and difference `δ` says
(`rot_step_strong`). -/
def SideLo (d : Slot (Fin 2) → ℤ) (s δ : ℤ) : Prop :=
  (s < d (0, true) - d (1, false) ∧ s + δ < d (0, true) - d (0, false)) ∨
    (s < d (1, true) - d (0, false) ∧ s - δ < d (1, true) - d (1, false))

/-- What the answer `(-, -)` at the point with sum `s` and difference `δ` says. -/
def SideHi (d : Slot (Fin 2) → ℤ) (s δ : ℤ) : Prop :=
  (d (1, true) - d (0, false) < s ∧ d (0, true) - d (0, false) < s + δ) ∨
    (d (0, true) - d (1, false) < s ∧ d (1, true) - d (1, false) < s - δ)

/-- What the answer `(+, -)` at the point with difference `t` and sum `σ` says. -/
def DiffLo (d : Slot (Fin 2) → ℤ) (t σ : ℤ) : Prop :=
  (t < d (0, true) - d (1, true) ∧ σ + t < d (0, true) - d (0, false)) ∨
    (t < d (1, false) - d (0, false) ∧ d (1, true) - d (1, false) < σ - t)

/-- What the answer `(-, +)` at the point with difference `t` and sum `σ` says. -/
def DiffHi (d : Slot (Fin 2) → ℤ) (t σ : ℤ) : Prop :=
  (d (1, false) - d (0, false) < t ∧ d (0, true) - d (0, false) < σ + t) ∨
    (d (0, true) - d (1, true) < t ∧ σ - t < d (1, true) - d (1, false))

/-- Of two adjacent sides of the rectangle `(s₁, s₂) × (d₁, d₂)`, one was produced by a query
strictly inside the half-plane of the other: `δ₁, δ₂` are the differences of the queries that
produced the sides `s₁, s₂`, and `σ₁, σ₂` the sums of the queries that produced `d₁, d₂`. -/
def Corners (s₁ s₂ d₁ d₂ δ₁ δ₂ σ₁ σ₂ : ℤ) : Prop :=
  (d₁ < δ₁ ∨ s₁ < σ₁) ∧ (δ₁ < d₂ ∨ s₁ < σ₂) ∧ (d₁ < δ₂ ∨ σ₁ < s₂) ∧ (δ₂ < d₂ ∨ σ₂ < s₂)

/-- The last query was asked at the centre of the rectangle: if it produced a side of the sum,
its difference `δ₁` or `δ₂` is the centre of `(lv, lv + 2 ^ nv)`; if it produced a side of the
difference, its sum `σ₁` or `σ₂` is the centre of `(lu, lu + 2 ^ nu)`. -/
def Last (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ) : Prop :=
  (∃ n, nv = n + 1 ∧ (δ₁ = lv + 2 ^ n ∨ δ₂ = lv + 2 ^ n)) ∨
    (∃ n, nu = n + 1 ∧ (σ₁ = lu + 2 ^ n ∨ σ₂ = lu + 2 ^ n))

/-! ### The end of phase 1: one case, a short interval -/

/-- Unit gap `(s, s + 1)` in the sum, differences in `(d₁, d₂) = (c - h, c + h)`, one of the
two sides of the gap produced at the centre `c`, and `δ₁ ≤ δ₂`: the hypothesis crosses the gap
with coordinate 0 tight, and `l₀ - b₀` lies strictly between `lo = s + max δ₁ (d₁ + 1)` and
`lo + h`. -/
theorem gapS_first (d : Slot (Fin 2) → ℤ) (s d₁ d₂ c h δ₁ δ₂ σ₁ σ₂ : ℤ)
    (e1 : d₁ = c - h) (e2 : d₂ = c + h)
    (h1 : SideLo d s δ₁) (h2 : SideHi d (s + 1) δ₂) (h3 : DiffLo d d₁ σ₁) (h4 : DiffHi d d₂ σ₂)
    (hc : Corners s (s + 1) d₁ d₂ δ₁ δ₂ σ₁ σ₂) (hl : δ₁ = c ∨ δ₂ = c) (hle : δ₁ ≤ δ₂) :
    d (1, true) - d (0, false) ≤ s ∧ s + 1 ≤ d (0, true) - d (1, false) ∧
      s + max δ₁ (d₁ + 1) < d (0, true) - d (0, false) ∧
      d (0, true) - d (0, false) < s + max δ₁ (d₁ + 1) + h := by
  unfold SideLo at h1
  unfold SideHi at h2
  unfold DiffLo at h3
  unfold DiffHi at h4
  unfold Corners at hc
  omega

/-- Unit gap `(s, s + 1)` in the sum, `δ₂ < δ₁`: the hypothesis crosses the gap with
coordinate 1 tight, and `l₁ - b₁` lies strictly between `lo = s - min δ₁ (d₂ - 1)` and
`lo + h`. -/
theorem gapS_second (d : Slot (Fin 2) → ℤ) (s d₁ d₂ c h δ₁ δ₂ σ₁ σ₂ : ℤ)
    (e1 : d₁ = c - h) (e2 : d₂ = c + h)
    (h1 : SideLo d s δ₁) (h2 : SideHi d (s + 1) δ₂) (h3 : DiffLo d d₁ σ₁) (h4 : DiffHi d d₂ σ₂)
    (hc : Corners s (s + 1) d₁ d₂ δ₁ δ₂ σ₁ σ₂) (hl : δ₁ = c ∨ δ₂ = c) (hlt : δ₂ < δ₁) :
    d (0, true) - d (1, false) ≤ s ∧ s + 1 ≤ d (1, true) - d (0, false) ∧
      s - min δ₁ (d₂ - 1) < d (1, true) - d (1, false) ∧
      d (1, true) - d (1, false) < s - min δ₁ (d₂ - 1) + h := by
  unfold SideLo at h1
  unfold SideHi at h2
  unfold DiffLo at h3
  unfold DiffHi at h4
  unfold Corners at hc
  omega

/-- Unit gap `(t, t + 1)` in the difference, sums in `(s₁, s₂) = (c - h, c + h)`, one of the
two sides of the gap produced at the centre `c`, and `σ₁ ≤ σ₂`: coordinate 0 is tight, and
`l₀ - b₀` lies strictly between `lo = max σ₁ (s₁ + 1) + t` and `lo + h`. -/
theorem gapD_first (d : Slot (Fin 2) → ℤ) (t s₁ s₂ c h δ₁ δ₂ σ₁ σ₂ : ℤ)
    (e1 : s₁ = c - h) (e2 : s₂ = c + h)
    (h1 : SideLo d s₁ δ₁) (h2 : SideHi d s₂ δ₂) (h3 : DiffLo d t σ₁) (h4 : DiffHi d (t + 1) σ₂)
    (hc : Corners s₁ s₂ t (t + 1) δ₁ δ₂ σ₁ σ₂) (hl : σ₁ = c ∨ σ₂ = c) (hle : σ₁ ≤ σ₂) :
    d (1, false) - d (0, false) ≤ t ∧ t + 1 ≤ d (0, true) - d (1, true) ∧
      max σ₁ (s₁ + 1) + t < d (0, true) - d (0, false) ∧
      d (0, true) - d (0, false) < max σ₁ (s₁ + 1) + t + h := by
  unfold SideLo at h1
  unfold SideHi at h2
  unfold DiffLo at h3
  unfold DiffHi at h4
  unfold Corners at hc
  omega

/-- Unit gap `(t, t + 1)` in the difference, `σ₂ < σ₁`: coordinate 1 is tight, and `l₁ - b₁`
lies strictly between `lo = max σ₂ (s₁ + 1) - (t + 1)` and `lo + h`. -/
theorem gapD_second (d : Slot (Fin 2) → ℤ) (t s₁ s₂ c h δ₁ δ₂ σ₁ σ₂ : ℤ)
    (e1 : s₁ = c - h) (e2 : s₂ = c + h)
    (h1 : SideLo d s₁ δ₁) (h2 : SideHi d s₂ δ₂) (h3 : DiffLo d t σ₁) (h4 : DiffHi d (t + 1) σ₂)
    (hc : Corners s₁ s₂ t (t + 1) δ₁ δ₂ σ₁ σ₂) (hl : σ₁ = c ∨ σ₂ = c) (hlt : σ₂ < σ₁) :
    d (0, true) - d (1, true) ≤ t ∧ t + 1 ≤ d (1, false) - d (0, false) ∧
      max σ₂ (s₁ + 1) - (t + 1) < d (1, true) - d (1, false) ∧
      d (1, true) - d (1, false) < max σ₂ (s₁ + 1) - (t + 1) + h := by
  unfold SideLo at h1
  unfold SideHi at h2
  unfold DiffLo at h3
  unfold DiffHi at h4
  unfold Corners at hc
  omega

/-! ### Phase 2: one bisection along the gap -/

/-- Unit gap `(s, s + 1)` in the sum, coordinate 0 tight: the bisection on the label of
coordinate 0 along the antidiagonal lets no branch through. -/
theorem gapS_first_no_reach (d : Slot (Fin 2) → ℤ) (s lo : ℤ) (n : ℕ)
    (hB : d (1, true) - d (0, false) ≤ s) (hA : s + 1 ≤ d (0, true) - d (1, false))
    (hinf : 0 < d (0, true) + d (0, false))
    (h1 : lo < d (0, true) - d (0, false)) (h2 : d (0, true) - d (0, false) < lo + 2 ^ n)
    (a : Unit) : ¬ (bis1 (qUb s) 0 (.done ()) n lo).Reaches (Cons d) a := by
  have hB' : ((d (1, true) - d (0, false) : ℤ) : ℝ) ≤ s := by exact_mod_cast hB
  have hA' : ((s + 1 : ℤ) : ℝ) ≤ ((d (0, true) - d (1, false) : ℤ) : ℝ) := by exact_mod_cast hA
  push_cast at hA' hB'
  refine bis1_no_reach (qUb s) 0 _ (d (0, true) - d (0, false)) (fun c z hc => ?_) n lo a h1 h2
  refine coord0_step d c (by simp [qUb]) (Or.inr ?_) (Or.inl ?_) hinf hc
  · simp only [qUb, pt_zero, pt_one]; linarith
  · simp only [qUb, pt_zero, pt_one]; linarith

/-- Unit gap `(s, s + 1)` in the sum, coordinate 1 tight. -/
theorem gapS_second_no_reach (d : Slot (Fin 2) → ℤ) (s lo : ℤ) (n : ℕ)
    (hA : d (0, true) - d (1, false) ≤ s) (hB : s + 1 ≤ d (1, true) - d (0, false))
    (hinf : 0 < d (1, true) + d (1, false))
    (h1 : lo < d (1, true) - d (1, false)) (h2 : d (1, true) - d (1, false) < lo + 2 ^ n)
    (a : Unit) : ¬ (bis1 (qUa s) 1 (.done ()) n lo).Reaches (Cons d) a := by
  have hA' : ((d (0, true) - d (1, false) : ℤ) : ℝ) ≤ s := by exact_mod_cast hA
  have hB' : ((s + 1 : ℤ) : ℝ) ≤ ((d (1, true) - d (0, false) : ℤ) : ℝ) := by exact_mod_cast hB
  push_cast at hA' hB'
  refine bis1_no_reach (qUa s) 1 _ (d (1, true) - d (1, false)) (fun c z hc => ?_) n lo a h1 h2
  refine coord1_step d c (by simp [qUa]) (Or.inr ?_) (Or.inl ?_) hinf hc
  · simp only [qUa, pt_zero, pt_one]; linarith
  · simp only [qUa, pt_zero, pt_one]; linarith

/-- Unit gap `(t, t + 1)` in the difference, coordinate 0 tight. -/
theorem gapD_first_no_reach (d : Slot (Fin 2) → ℤ) (t lo : ℤ) (n : ℕ)
    (hD : d (1, false) - d (0, false) ≤ t) (hC : t + 1 ≤ d (0, true) - d (1, true))
    (hinf : 0 < d (0, true) + d (0, false))
    (h1 : lo < d (0, true) - d (0, false)) (h2 : d (0, true) - d (0, false) < lo + 2 ^ n)
    (a : Unit) : ¬ (bis1 (qVb t) 0 (.done ()) n lo).Reaches (Cons d) a := by
  have hD' : ((d (1, false) - d (0, false) : ℤ) : ℝ) ≤ t := by exact_mod_cast hD
  have hC' : ((t + 1 : ℤ) : ℝ) ≤ ((d (0, true) - d (1, true) : ℤ) : ℝ) := by exact_mod_cast hC
  push_cast at hC' hD'
  refine bis1_no_reach (qVb t) 0 _ (d (0, true) - d (0, false)) (fun c z hc => ?_) n lo a h1 h2
  refine coord0_step d c (by simp [qVb]) (Or.inl ?_) (Or.inr ?_) hinf hc
  · simp only [qVb, pt_zero, pt_one]; linarith
  · simp only [qVb, pt_zero, pt_one]; linarith

/-- Unit gap `(t, t + 1)` in the difference, coordinate 1 tight. -/
theorem gapD_second_no_reach (d : Slot (Fin 2) → ℤ) (t lo : ℤ) (n : ℕ)
    (hC : d (0, true) - d (1, true) ≤ t) (hD : t + 1 ≤ d (1, false) - d (0, false))
    (hinf : 0 < d (1, true) + d (1, false))
    (h1 : lo < d (1, true) - d (1, false)) (h2 : d (1, true) - d (1, false) < lo + 2 ^ n)
    (a : Unit) : ¬ (bis1 (qVa t) 1 (.done ()) n lo).Reaches (Cons d) a := by
  have hC' : ((d (0, true) - d (1, true) : ℤ) : ℝ) ≤ t := by exact_mod_cast hC
  have hD' : ((t + 1 : ℤ) : ℝ) ≤ ((d (1, false) - d (0, false) : ℤ) : ℝ) := by exact_mod_cast hD
  push_cast at hC' hD'
  refine bis1_no_reach (qVa t) 1 _ (d (1, true) - d (1, false)) (fun c z hc => ?_) n lo a h1 h2
  refine coord1_step d c (by simp [qVa]) (Or.inl ?_) (Or.inr ?_) hinf hc
  · simp only [qVa, pt_zero, pt_one]; linarith
  · simp only [qVa, pt_zero, pt_one]; linarith

end TwoDim

end SPLP
