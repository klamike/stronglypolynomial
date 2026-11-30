import Mathlib
import SPLP.LineChild

/-!
# Two hypotheses that no query on the 13 lines through a proposal separates: the rays, part 1

Three coordinates. `diagY = (-1, -2, -2)` is the proposal. `diagPlus` and `diagMinus` are two
infeasible hypotheses with all six slots and demands in `{-2, …, 2}`:

* `diagPlus`: `x₀ ≥ 0, x₀ ≤ 2, x₁ ≥ -1, x₁ ≤ 0, x₂ ≥ 2, x₂ ≤ 1`. Its surpluses at `diagY` are
  `1, -3 | 1, -2 | 4, -3` (slots `(0,+), (0,-) | (1,+), (1,-) | (2,+), (2,-)`), so `(0,+)` is
  among its two largest.
* `diagMinus`: `x₀ ≥ -1, x₀ ≤ -2, x₁ ≥ 0, x₁ ≤ -1, x₂ ≥ -2, x₂ ≤ 2`. Its surpluses at `diagY`
  are `0, 1 | 2, -1 | 0, -4`, so `(0,-)` is among its two largest.

This file and the next two prove, for each of the 26 directions `d ∈ {-1, 0, 1}³ \ {0}` and
every `τ ≥ 0`, that some label vector agrees with both hypotheses at `diagY + τ d`
(`diag_joint_xyz`, where `x, y, z ∈ {z, p, m}` name the coordinates `0, +1, -1` of `d`). The
case analyses were produced by a script from exact arithmetic (`notes/fc/gen_rays.py`); only
what Lean checks here counts. The statement that uses them is in `SPLP/DiagChild.lean`.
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

variable {V : Type*} (val : V → ℝ) (vm2 vm1 v0 v1 v2 : V)

/-- Demands `x₀ ≥ 0, x₀ ≤ 2, x₁ ≥ -1, x₁ ≤ 0, x₂ ≥ 2, x₂ ≤ 1`
(`vm2, …, v2` stand for the demand values `-2, …, 2`). -/
def diagPlus : Hyp (Fin 3) V where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.2 then ![v0, vm1, v2] s.1 else ![vm2, v0, vm1] s.1

/-- Demands `x₀ ≥ -1, x₀ ≤ -2, x₁ ≥ 0, x₁ ≤ -1, x₂ ≥ -2, x₂ ≤ 2`. -/
def diagMinus : Hyp (Fin 3) V where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.2 then ![vm1, v0, vm2] s.1 else ![v2, v1, vm2] s.1

/-- The proposal `(-1, -2, -2)`. -/
def diagY : Fin 3 → ℝ := ![-1, -2, -2]

variable {val vm2 vm1 v0 v1 v2}

/-- The ray from `diagY` in the direction `(0, 0, 1)`. -/
theorem diag_joint_zzp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2, -2 + τ] z := by
  by_cases c0 : τ < 4
  · refine ⟨![true, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
  · have c0' : 4 ≤ τ := not_lt.1 c0
    refine ⟨![true, true, false], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, 0, -1)`. -/
theorem diag_joint_zzm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2, -2 - τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, 1, 0)`. -/
theorem diag_joint_zpz (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 + τ, -2] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 + τ, -2] z := by
  by_cases c0 : τ < 2
  · refine ⟨![false, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(0, false), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
  · have c0' : 2 ≤ τ := not_lt.1 c0
    refine ⟨![false, false, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(1, false), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(0, false), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, 1, 1)`. -/
theorem diag_joint_zpp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 + τ, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 + τ, -2 + τ] z := by
  by_cases c0 : τ < 2
  · refine ⟨![false, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
        | (refine ⟨(0, false), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
  · have c0' : 2 ≤ τ := not_lt.1 c0
    by_cases c1 : τ < 3
    · refine ⟨![false, false, true], ?_, ?_⟩ <;>
      · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
        rintro ⟨i, b⟩ - hne
        fin_cases i <;> cases b <;> simp at hne <;>
          first
          | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
          | (refine ⟨(1, false), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
          | (refine ⟨(0, false), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
    · have c1' : 3 ≤ τ := not_lt.1 c1
      refine ⟨![true, false, true], ?_, ?_⟩ <;>
      · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
        rintro ⟨i, b⟩ - hne
        fin_cases i <;> cases b <;> simp at hne <;>
          first
          | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
          | (refine ⟨(1, false), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, 1, -1)`. -/
theorem diag_joint_zpm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 + τ, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 + τ, -2 - τ] z := by
  refine ⟨![false, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(0, false), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, -1, 0)`. -/
theorem diag_joint_zmz (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 - τ, -2] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 - τ, -2] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, -1, 1)`. -/
theorem diag_joint_zmp (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 - τ, -2 + τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 - τ, -2 + τ] z := by
  refine ⟨![true, true, true], ?_, ?_⟩ <;>
  · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, b⟩ - hne
    fin_cases i <;> cases b <;> simp at hne <;>
      first
      | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)
      | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
         simp [Hyp.surplus, sp, sgn, diagPlus, diagMinus, hm2, hm1, h0, h1, h2] <;> linarith)

/-- The ray from `diagY` in the direction `(0, -1, -1)`. -/
theorem diag_joint_zmm (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ z : Fin 3 → Bool,
      (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val ![-1, -2 - τ, -2 - τ] z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val ![-1, -2 - τ, -2 - τ] z := by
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
