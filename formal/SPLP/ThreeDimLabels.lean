import Mathlib
import SPLP.ThreeDimNested

/-!
# Three coordinates: what one answer says, and what it does not say

For two coordinates an answer with equal labels compares the sum `p 0 + p 1` of the query with
the hypothesis, and an answer with different labels compares the difference
(`TwoDim.rot_step`); this is what the bisection of `SPLP/TwoDimFast.lean` uses. For three
coordinates `Full.step_strong` gives, for the coordinate `i` on top, one inequality for every
coordinate `j`. Read pair by pair:

* `ThreeDim.PairClaim D p z a b`: the inequality
  `s a * p a + s b * p b < D (a, z a) - D (b, ! z b)` for the ordered pair `(a, b)`, with
  `s = ±1` the labels. For the answer `(+, +, +)` it compares the sum `p a + p b` with
  `l a - b b`.
* `ThreeDim.two_of_three`: if an infeasible full hypothesis agrees with the answer, the claim
  holds, in one of its two orientations, for at least two of the three pairs of coordinates:
  those that contain the coordinate on top.
* `ThreeDim.third_claim_fails`: the third can fail. The hypothesis with demands
  `x₀ ≥ 11, x₀ ≤ 9, x₁ ≥ -8, x₁ ≤ -10, x₂ ≥ -8, x₂ ≤ -10` agrees with the answer `(+, +, +)`
  at the origin, and neither orientation of the claim for the pair `(1, 2)` holds: its sums
  `l₁ - b₂ = l₂ - b₁ = -18` lie below the sum `0` of the query. So an answer cannot be used to
  cut all three sums (or two sums and a difference) at once, and which one to leave out is
  not known to the strategy.
* `ThreeDim.cons_of_int`: agreement at a point with coordinates in `(1/4)ℤ` from integer
  comparisons (the converse of `ThreeDim.cons_int`).
-/

namespace SPLP

namespace ThreeDim

/-- The inequality that the answer `z` at `p` gives for the ordered pair `(a, b)` when the
slot `(a, z a)` is on top. -/
def PairClaim (D : Slot (Fin 3) → ℤ) (p : Fin 3 → ℝ) (z : Fin 3 → Bool) (a b : Fin 3) : Prop :=
  sgn (z a) * p a + sgn (z b) * p b < (D (a, z a) : ℝ) - D (b, !z b)

/-- **Two of three.** If an infeasible full hypothesis on three coordinates agrees with the
answer `z` at `p`, then for at least two of the three pairs of coordinates the pair claim
holds in one of its two orientations. -/
theorem two_of_three (D : Slot (Fin 3) → ℤ) (hinf : ∃ i, 0 < D (i, true) + D (i, false))
    {p : Fin 3 → ℝ} {z : Fin 3 → Bool} (h : Full.Cons D p z) :
    ((PairClaim D p z 0 1 ∨ PairClaim D p z 1 0) ∧ (PairClaim D p z 0 2 ∨ PairClaim D p z 2 0)) ∨
    ((PairClaim D p z 0 1 ∨ PairClaim D p z 1 0) ∧ (PairClaim D p z 1 2 ∨ PairClaim D p z 2 1)) ∨
    ((PairClaim D p z 0 2 ∨ PairClaim D p z 2 0) ∧
      (PairClaim D p z 1 2 ∨ PairClaim D p z 2 1)) := by
  obtain ⟨i, hi⟩ := Full.step_strong D hinf h
  have hcases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hcases i with rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl (hi 1), Or.inl (hi 2)⟩
  · exact Or.inr (Or.inl ⟨Or.inr (hi 0), Or.inl (hi 2)⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (hi 0), Or.inr (hi 1)⟩)

/-- Agreement at a point with coordinates in `(1/4)ℤ` follows from the integer comparisons. -/
theorem cons_of_int {D : Slot (Fin 3) → ℤ} {p : Fin 3 → ℝ} {z : Fin 3 → Bool} (P : Fin 3 → ℤ)
    (hP : ∀ m, 4 * p m = P m)
    (h : ∀ s : Slot (Fin 3), (∀ u, sig D P u ≤ sig D P s) → 0 < sig D P s → z s.1 = s.2) :
    Full.Cons D p z := by
  have key : ∀ u : Slot (Fin 3),
      (Full.hyp D).surplus TwoDim.icast p u = (sig D P u : ℝ) / 4 := by
    rintro ⟨m, b⟩
    rw [Full.surplus_hyp]
    have := hP m
    cases b <;> simp only [sig, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> linarith
  intro s _ hmax hpos
  refine h s (fun u => ?_) ?_
  · have := hmax u (Finset.mem_univ _)
    rw [key, key] at this
    have : (sig D P u : ℝ) ≤ sig D P s := by linarith
    exact_mod_cast this
  · rw [key] at hpos
    have : (0 : ℝ) < sig D P s := by linarith
    exact_mod_cast this

/-- The demands `x₀ ≥ 11, x₀ ≤ 9, x₁ ≥ -8, x₁ ≤ -10, x₂ ≥ -8, x₂ ≤ -10`. -/
def exD : Slot (Fin 3) → ℤ := fun s =>
  if s.1 = 0 then (if s.2 then 11 else -9) else (if s.2 then -8 else 10)

/-- **The third claim can fail.** The hypothesis `exD` is infeasible and agrees with the answer
`(+, +, +)` at the origin, and the pair claim fails for the pair `(1, 2)` in both
orientations. -/
theorem third_claim_fails :
    (∃ i, 0 < exD (i, true) + exD (i, false)) ∧
      Full.Cons exD (fun _ => 0) (fun _ => true) ∧
      ¬ PairClaim exD (fun _ => 0) (fun _ => true) 1 2 ∧
      ¬ PairClaim exD (fun _ => 0) (fun _ => true) 2 1 := by
  refine ⟨⟨0, by decide⟩, ?_, ?_, ?_⟩
  · refine cons_of_int (fun _ => 0) (fun m => by simp) ?_
    decide
  · norm_num [PairClaim, exD, sgn]
  · norm_num [PairClaim, exD, sgn]

end ThreeDim

end SPLP
