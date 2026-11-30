import Mathlib
import SPLP.Transport

/-!
# Agreement with an answer is a local property of the maximum surplus

Tools for arguments that replace a hypothesis by a simpler one near the query point. Labels
are judged with the weak convention `Hyp.ConsistentAtPos`. Any number of coordinates.

* `Hyp.consistentAtPos_iff_step`: at a point where the maximum surplus `Hyp.top` is positive,
  a hypothesis agrees with the answer `z` if and only if every sufficiently small step along
  the labels lowers its maximum surplus by the length of the step.
* `Hyp.consistentAtPos_congr`: so two hypotheses, possibly over different demand types, whose
  maximum surpluses differ by a constant along the segment of small steps from `p` in the
  direction of `z`, and are positive at `p`, agree with `z` at `p` or both disagree.
* `Hyp.top_le_of_behind`: if `H` agrees with `z` at `p` and its maximum surplus there is
  positive, then at every point `x` with no coordinate on the side of `p` that its label
  points to, the maximum surplus is at least that at `p`.
* `Hyp.not_min_of_behind`: so for an infeasible `H` no point of that closed orthant is a
  minimizer of the maximum surplus: an answer removes a closed orthant with corner `p` from
  the set of minimizers of every hypothesis that agrees with it.

Nothing here bounds a number of queries.
-/

namespace SPLP

open Finset

variable {ι V V' : Type*}

/-- **Agreement read off the maximum surplus.** At a point with positive maximum surplus,
`H` agrees with the answer `z` if and only if there is `e > 0` such that every step of length
`ε ∈ [0, e]` along the labels lowers the maximum surplus by `ε`. -/
theorem Hyp.consistentAtPos_iff_step (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (z : ι → Bool)
    (hpos : 0 < H.top val p) :
    H.ConsistentAtPos val p z ↔
      ∃ e > 0, ∀ ε, 0 ≤ ε → ε ≤ e → H.top val (descentStep ε p z) ≤ H.top val p - ε := by
  constructor
  · exact fun hc => H.exists_step_decrease val p z hpos hc
  · rintro ⟨e, he0, he⟩ s hs hmax _
    by_contra hz
    have htop : H.top val p ≤ H.surplus val p s := Hyp.top_le hmax
    have h1 := H.surplus_le_top val (descentStep e p z) hs
    rw [surplus_descentStep] at h1
    simp only [hz, ↓reduceIte] at h1
    have h2 := he e he0.le le_rfl
    linarith

/-- **Agreement depends only on the maximum surplus near the query point.** Let `H` and `H'`
(possibly over different demand types) have positive maximum surplus at `p`, and let their
maximum surpluses differ by the constant `c` at all points `descentStep ε p z` with
`0 ≤ ε ≤ e₀`. Then `H` agrees with the answer `z` at `p` if and only if `H'` does. -/
theorem Hyp.consistentAtPos_congr (val : V → ℝ) (val' : V' → ℝ) (H : Hyp ι V)
    (H' : Hyp ι V') (p : ι → ℝ) (z : ι → Bool) (hpos : 0 < H.top val p)
    (hpos' : 0 < H'.top val' p) (c e₀ : ℝ) (he₀ : 0 < e₀)
    (h : ∀ ε, 0 ≤ ε → ε ≤ e₀ →
      H'.top val' (descentStep ε p z) = H.top val (descentStep ε p z) + c) :
    H.ConsistentAtPos val p z ↔ H'.ConsistentAtPos val' p z := by
  have h0 : descentStep 0 p z = p := by
    funext i
    simp [descentStep]
  have hp : H'.top val' p = H.top val p + c := by
    have := h 0 le_rfl he₀.le
    rwa [h0] at this
  rw [H.consistentAtPos_iff_step val p z hpos, H'.consistentAtPos_iff_step val' p z hpos']
  constructor
  · rintro ⟨e, he0, he⟩
    refine ⟨min e e₀, lt_min he0 he₀, fun ε h1 h2 => ?_⟩
    rw [h ε h1 (h2.trans (min_le_right _ _)), hp]
    linarith [he ε h1 (h2.trans (min_le_left _ _))]
  · rintro ⟨e, he0, he⟩
    refine ⟨min e e₀, lt_min he0 he₀, fun ε h1 h2 => ?_⟩
    have h3 := he ε h1 (h2.trans (min_le_left _ _))
    rw [h ε h1 (h2.trans (min_le_right _ _)), hp] at h3
    linarith

/-- **The orthant behind the query.** If `H` agrees with the answer `z` at `p` and its
maximum surplus there is positive, then at every point `x` none of whose coordinates lies
strictly on the side of `p` that its label points to, the maximum surplus of `H` is at least
that at `p`. -/
theorem Hyp.top_le_of_behind (val : V → ℝ) (H : Hyp ι V) (p x : ι → ℝ) (z : ι → Bool)
    (hpos : 0 < H.top val p) (hc : H.ConsistentAtPos val p z)
    (hx : ∀ i, sgn (z i) * (x i - p i) ≤ 0) : H.top val p ≤ H.top val x := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image H.S (fun s => H.surplus val p s) H.ne
  have htop : H.top val p ≤ H.surplus val p s := Hyp.top_le hmax
  have hz : z s.1 = s.2 := hc s hs hmax (lt_of_lt_of_le hpos htop)
  have h1 := H.surplus_le_top val x hs
  have h2 : H.surplus val p s ≤ H.surplus val x s := by
    have := hx s.1
    rw [hz] at this
    simp only [Hyp.surplus, sp]
    nlinarith
  linarith

/-- **An answer removes a closed orthant from the minimizers.** If the infeasible hypothesis
`H` agrees with the answer `z` at `p`, no point `x` with all coordinates on or behind `p`
(seen along the labels) minimizes its maximum surplus. A query at a minimizer refutes `H`
(`Hyp.not_consistentAtPos_of_min`), so after the answer the points still worth asking, for
this `H`, lie outside that orthant. -/
theorem Hyp.not_min_of_behind (val : V → ℝ) (H : Hyp ι V) (hinf : ¬ H.Feasible val)
    (p x : ι → ℝ) (z : ι → Bool) (hc : H.ConsistentAtPos val p z)
    (hx : ∀ i, sgn (z i) * (x i - p i) ≤ 0) : ¬ ∀ q, H.top val x ≤ H.top val q := by
  intro hmin
  have hpos := H.top_pos_of_infeasible val hinf p
  have h1 := H.top_le_of_behind val p x z hpos hc hx
  obtain ⟨e, he0, he⟩ := H.exists_step_decrease val p z hpos hc
  have h2 := he e he0.le le_rfl
  have h3 := hmin (descentStep e p z)
  linarith

end SPLP
