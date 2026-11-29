import Mathlib
import SPLP.Halving

/-!
# Hitting the minimizers of the maximum surplus, and how an answer moves them

For an infeasible hypothesis `H` the maximum surplus `Hyp.top val H` is positive everywhere.
The points where it is smallest form a box with at least one side of length zero. Labels are
judged with the weak convention `Hyp.ConsistentAtPos`.

* `Hyp.not_consistentAtPos_of_min`: at a point where the maximum surplus of an infeasible
  hypothesis is smallest, the hypothesis disagrees with every answer. So a query at such a
  point refutes it whatever the answer is.
* `transport p z r x`: every coordinate of `x` that lies on the side of `p` opposite to the
  label, farther than `r`, is moved to distance `r` from `p`; the other coordinates stay.
* `Hyp.top_transport_le`: if `H` agrees with the answer `z` at `p`, has positive maximum
  surplus there, and no coordinate of `x` lies farther than `r` from `p` on the side of its
  label, then the maximum surplus of `H` at `transport p z r x` is at most that at `x`.
* `Hyp.transport_min`: so a point where the maximum surplus is smallest is moved to another
  such point. Every hypothesis that agrees with the answer and has `x` among its minimizers
  also has `transport p z r x` among them, a point that depends only on `x`, `p`, `z`.
* `transport_ge`: no coordinate of the moved point lies farther than `r` on the wrong side.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-- **A query at a minimizer refutes.** At a point where the maximum surplus of an infeasible
hypothesis is smallest, the hypothesis disagrees with every answer. -/
theorem Hyp.not_consistentAtPos_of_min (val : V → ℝ) (H : Hyp ι V) (hinf : ¬ H.Feasible val)
    (p : ι → ℝ) (hmin : ∀ q, H.top val p ≤ H.top val q) (z : ι → Bool) :
    ¬ H.ConsistentAtPos val p z := by
  intro hc
  obtain ⟨e, he0, he⟩ :=
    H.exists_step_decrease val p z (H.top_pos_of_infeasible val hinf p) hc
  have h1 := he e he0.le le_rfl
  have h2 := hmin (descentStep e p z)
  linarith

/-- Move every coordinate of `x` that lies on the side of `p` opposite to the label `z`,
farther than `r`, to distance `r` from `p` on that side. -/
noncomputable def transport (p : ι → ℝ) (z : ι → Bool) (r : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => if sgn (z i) * (x i - p i) < -r then p i - sgn (z i) * r else x i

/-- No coordinate of the moved point lies farther than `r` on the wrong side of `p`. -/
theorem transport_ge (p : ι → ℝ) (z : ι → Bool) (r : ℝ) (x : ι → ℝ) (i : ι) :
    -r ≤ sgn (z i) * (transport p z r x i - p i) := by
  unfold transport
  split_ifs with h
  · have h1 := sgn_mul_self (z i)
    have : sgn (z i) * (p i - sgn (z i) * r - p i) = -(sgn (z i) * sgn (z i)) * r := by ring
    rw [this, h1]
    linarith
  · exact not_lt.1 h

/-- **An answer moves minimizers to minimizers.** Let `H` agree with the answer `z` at `p`
and have positive maximum surplus there, and let `r` bound the distance of every coordinate
of `x` from `p` on the side of its label. Then the maximum surplus of `H` at
`transport p z r x` is at most its maximum surplus at `x`. -/
theorem Hyp.top_transport_le (val : V → ℝ) (H : Hyp ι V) (p x : ι → ℝ) (z : ι → Bool)
    (r : ℝ) (hr : ∀ i, sgn (z i) * (x i - p i) ≤ r) (hpos : 0 < H.top val p)
    (hc : H.ConsistentAtPos val p z) :
    H.top val (transport p z r x) ≤ H.top val x := by
  -- the maximum surplus at `p` exceeds that at `x` by at most `r`
  have htop : H.top val p ≤ H.top val x + r := by
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' H.ne (fun s => H.surplus val p s)
    have hsup' : H.top val p = H.surplus val p s := hsup
    have hmax : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s := fun u hu => by
      rw [← hsup']
      exact H.surplus_le_top val p hu
    have hz : z s.1 = s.2 := hc s hs hmax (by rw [← hsup']; exact hpos)
    have h1 := H.surplus_le_top val x hs
    have h2 := hr s.1
    rw [hz] at h2
    rw [hsup']
    simp only [Hyp.surplus, sp] at h1 ⊢
    nlinarith
  refine Hyp.top_le ?_
  rintro ⟨i, b⟩ hs
  have hx := H.surplus_le_top val x hs
  have hp := H.surplus_le_top val p hs
  simp only [Hyp.surplus, sp, transport] at hx hp ⊢
  split_ifs with hcl
  · by_cases hb : b = z i
    · subst hb
      have h1 := sgn_mul_self (z i)
      have : sgn (z i) * (p i - sgn (z i) * r) = sgn (z i) * p i - (sgn (z i) * sgn (z i)) * r := by
        ring
      rw [this, h1]
      nlinarith
    · have hneg : sgn b * sgn (z i) = -1 := by
        cases b <;> cases hzi : z i <;> simp_all [sgn]
      have : sgn b * (p i - sgn (z i) * r) = sgn b * p i - (sgn b * sgn (z i)) * r := by ring
      rw [this, hneg]
      linarith
  · exact hx

/-- A point where the maximum surplus of `H` is smallest is moved to another such point by
every answer `H` agrees with. -/
theorem Hyp.transport_min (val : V → ℝ) (H : Hyp ι V) (hinf : ¬ H.Feasible val)
    (p x : ι → ℝ) (z : ι → Bool) (r : ℝ) (hr : ∀ i, sgn (z i) * (x i - p i) ≤ r)
    (hc : H.ConsistentAtPos val p z) (hx : ∀ q, H.top val x ≤ H.top val q) :
    ∀ q, H.top val (transport p z r x) ≤ H.top val q := fun q =>
  (H.top_transport_le val p x z r hr (H.top_pos_of_infeasible val hinf p) hc).trans (hx q)

end SPLP
