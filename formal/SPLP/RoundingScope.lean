import SPLP.Margin
import SPLP.Strict

/-!
# The rounding example rests on the convention at surplus zero

`RoundingExample.no_common_label` (`SPLP/Margin.lean`) shows that the two rounded hypotheses
`hypFloor true`, `hypFloor false` have no common consistent label vector at the origin. This
file records what that conflict consists of.

* `RoundingExample.origin_meets_hypFloor`: the origin already meets every demand of both
  rounded hypotheses. The conflict of `no_common_label` is the tie at maximum surplus zero,
  where `Hyp.ConsistentAt` still constrains the label.
* `RoundingExample.oracle_consistentAtPos_floor`: with labels constrained only at positive
  maximum surplus (`Hyp.ConsistentAtPos`), the rule `RoundingExample.oracle` is consistent with
  both rounded hypotheses at every integer point.

So the example does not show that rounding fails for the strict convention. Whether an example
with a conflict at positive surplus exists is not decided here.
-/

namespace SPLP

namespace RoundingExample

/-- The origin meets every demand of both rounded hypotheses. -/
theorem origin_meets_hypFloor (b : Bool) :
    ∀ s ∈ (hypFloor b).S, (hypFloor b).surplus id (fun _ => (0 : ℝ)) s ≤ 0 := by
  intro s hs
  have hs' : s = (0, b) ∨ s = (1, true) ∨ s = (1, false) := by
    simpa [hypFloor] using hs
  rcases hs' with rfl | rfl | rfl <;> simp [Hyp.surplus, hypFloor, sp, sgn]

/-- With labels constrained only when the maximum surplus is positive, the rule `oracle` is
consistent with both rounded hypotheses at every integer point. -/
theorem oracle_consistentAtPos_floor (b : Bool) (p : Fin 2 → ℤ) :
    (hypFloor b).ConsistentAtPos id (fun i => (p i : ℝ)) (oracle p) := by
  intro s hs _ h0
  have hs' : s = (0, b) ∨ s = (1, true) ∨ s = (1, false) := by
    simpa [hypFloor] using hs
  rcases hs' with rfl | rfl | rfl
  · cases b with
    | true =>
      simp only [Hyp.surplus, hypFloor, sp, sgn, id] at h0
      norm_num at h0
      have h2 : p 0 < 0 := by exact_mod_cast h0
      simp [oracle, h2]
    | false =>
      simp only [Hyp.surplus, hypFloor, sp, sgn, id] at h0
      norm_num at h0
      have h2 : ¬ p 0 < 0 := by
        have : (0 : ℤ) < p 0 := by exact_mod_cast h0
        omega
      simp [oracle, h2]
  · simp only [Hyp.surplus, hypFloor, sp, sgn, id] at h0
    norm_num at h0
    have h2 : p 1 ≤ 0 := by
      have : p 1 < 0 := by exact_mod_cast h0
      omega
    simp [oracle, h2]
  · simp only [Hyp.surplus, hypFloor, sp, sgn, id] at h0
    norm_num at h0
    have h2 : ¬ p 1 ≤ 0 := by
      have : (1 : ℤ) < p 1 := by exact_mod_cast h0
      omega
    simp [oracle, h2]

end RoundingExample

end SPLP
