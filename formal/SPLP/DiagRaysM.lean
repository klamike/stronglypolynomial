import Mathlib
import SPLP.DiagRays

/-!
# Two hypotheses that no query on the 13 lines through a proposal separates: the rays, part 3

The directions with first coordinate `-1`. See `SPLP/DiagRays.lean` for the two hypotheses `diagPlus`,
`diagMinus` and the proposal `diagY`, and `SPLP/DiagChild.lean` for the statement. The
case analyses were produced by a script from exact arithmetic (`notes/fc/gen_rays.py`); only
what Lean checks here counts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SPLP

open Finset

section Diag

variable {V : Type*} {val : V → ℝ} {vm2 vm1 v0 v1 v2 : V}

/-- The ray from `diagY` in the direction `(-1, 0, 0)`. -/
theorem diag_joint_mzz (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2, -2] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2, -2] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, 0, 1)`. -/
theorem diag_joint_mzp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2, -2 + τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, 0, -1)`. -/
theorem diag_joint_mzm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2, -2 - τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, 1, 0)`. -/
theorem diag_joint_mpz (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, 1, 1)`. -/
theorem diag_joint_mpp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2 + τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, 1, -1)`. -/
theorem diag_joint_mpm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 + τ, -2 - τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, -1, 0)`. -/
theorem diag_joint_mmz (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, -1, 1)`. -/
theorem diag_joint_mmp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2 + τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(-1, -1, -1)`. -/
theorem diag_joint_mmm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1 - τ, -2 - τ, -2 - τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

end Diag

end SPLP
