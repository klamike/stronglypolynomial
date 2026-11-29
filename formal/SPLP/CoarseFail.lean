import Mathlib
import SPLP.Refute
import SPLP.RoundingGrid

/-!
# A lockstep walk with coarse steps first fails already for `R = 2`

The half-step walk of `SPLP/Descent.lean` meets all demands after `2R` queries. Here the first
two steps have size `1` and the last two size `1/2` (a schedule that halves the step, as a
bisection would). For two coordinates and demands of absolute value at most `2` there are a
feasible hypothesis and labels that agree with it at the four query points, in the
preprint's convention, such that the point reached misses a demand
(`coarse_lockstep_fails`). The hypothesis is `x₀ ≤ -2`, `x₁ ≥ 1`: its two slots have
surpluses `2` and `1` at the origin, in different classes modulo the step `2 · 1`, and the
walk ends at `(-1, 0)`.
-/

namespace SPLP

namespace CoarseFail

open Finset

/-- The hypothesis `x₀ ≤ -2`, `x₁ ≥ 1`. -/
def H : Hyp (Fin 2) ℤ where
  S := {((0 : Fin 2), false), ((1 : Fin 2), true)}
  ne := ⟨((0 : Fin 2), false), by simp⟩
  a := fun s => if s.2 then 1 else 2

/-- The four label vectors. -/
def z : Fin 4 → Fin 2 → Bool := ![![false, false], ![true, true], ![false, false], ![false, true]]

/-- The step sizes. -/
noncomputable def e : Fin 4 → ℝ := ![1, 1, 1 / 2, 1 / 2]

/-- The points of the walk: `x 0` is the origin and `x (n + 1)` is one step from `x n`. -/
noncomputable def x : ℕ → Fin 2 → ℝ
  | 0 => fun _ => 0
  | n + 1 => if h : n < 4 then descentStep (e ⟨n, h⟩) (x n) (z ⟨n, h⟩) else x n

theorem x1 : x 1 = ![-1, -1] := by
  funext i
  fin_cases i <;> simp [x, descentStep, e, z, sgn]

theorem x2 : x 2 = ![0, 0] := by
  funext i
  have h : x 2 = descentStep (e ⟨1, by norm_num⟩) (x 1) (z ⟨1, by norm_num⟩) := by
    simp [x]
  rw [h, x1]
  fin_cases i <;> simp [descentStep, e, z, sgn]

theorem x3 : x 3 = ![-1 / 2, -1 / 2] := by
  funext i
  have h : x 3 = descentStep (e ⟨2, by norm_num⟩) (x 2) (z ⟨2, by norm_num⟩) := by
    simp [x]
  rw [h, x2]
  fin_cases i <;> simp [descentStep, e, z, sgn] <;> norm_num

theorem x4 : x 4 = ![-1, 0] := by
  funext i
  have h : x 4 = descentStep (e ⟨3, by norm_num⟩) (x 3) (z ⟨3, by norm_num⟩) := by
    simp [x]
  rw [h, x3]
  fin_cases i <;> simp [descentStep, e, z, sgn] <;> norm_num

theorem surplus_a (p : Fin 2 → ℝ) : H.surplus ival p ((0 : Fin 2), false) = 2 + p 0 := by
  simp [Hyp.surplus, H, ival, sp, sgn]

theorem surplus_b (p : Fin 2 → ℝ) : H.surplus ival p ((1 : Fin 2), true) = 1 - p 1 := by
  simp [Hyp.surplus, H, ival, sp, sgn]

/-- Agreement of `H` with a label at a point, from the two surpluses. -/
theorem cons_of (p : Fin 2 → ℝ) (w : Fin 2 → Bool)
    (h0 : 1 - p 1 ≤ 2 + p 0 → w 0 = false) (h1 : 2 + p 0 ≤ 1 - p 1 → w 1 = true) :
    H.ConsistentAt ival p w := by
  intro s hs hmax _
  have hmem : s = ((0 : Fin 2), false) ∨ s = ((1 : Fin 2), true) := by
    simpa [H] using hs
  rcases hmem with rfl | rfl
  · have := hmax ((1 : Fin 2), true) (by simp [H])
    rw [surplus_a, surplus_b] at this
    exact h0 this
  · have := hmax ((0 : Fin 2), false) (by simp [H])
    rw [surplus_a, surplus_b] at this
    exact h1 this

end CoarseFail

open CoarseFail in
/-- **Coarse steps first fail.** Two coordinates, demands of absolute value at most `2`. The
walk from the origin with steps `1, 1, 1/2, 1/2` in the direction of the labels: there are a
feasible hypothesis and labels agreeing with it at the four query points (preprint's
convention, hence also the weak one) such that the point reached misses a demand. -/
theorem coarse_lockstep_fails :
    H.Feasible ival ∧ (∀ s ∈ H.S, |H.a s| ≤ 2) ∧
      (∀ n : Fin 4, H.ConsistentAt ival (x n) (z n)) ∧
      ∃ s ∈ H.S, sp (x 4) s < ival (H.a s) := by
  refine ⟨?_, ?_, ?_, ⟨((1 : Fin 2), true), by simp [H], ?_⟩⟩
  · intro i hp hm
    exfalso
    fin_cases i <;> simp [H] at hp hm
  · intro s hs
    simp only [H]
    split_ifs <;> norm_num
  · intro n
    fin_cases n
    · refine cons_of _ _ (fun _ => by simp [z]) (fun h => ?_)
      simp [x] at h
    · show H.ConsistentAt ival (x 1) (z 1)
      rw [x1]
      refine cons_of _ _ (fun h => ?_) (fun _ => by simp [z])
      simp at h
      norm_num at h
    · show H.ConsistentAt ival (x 2) (z 2)
      rw [x2]
      refine cons_of _ _ (fun _ => by simp [z]) (fun h => ?_)
      simp at h
    · show H.ConsistentAt ival (x 3) (z 3)
      rw [x3]
      exact cons_of _ _ (fun _ => by simp [z]) (fun _ => by simp [z])
  · rw [x4]
    simp [sp, sgn, H, ival]

end SPLP
