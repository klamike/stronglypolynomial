import Mathlib
import SPLP.SteepCrossing

/-!
# Two coordinates of positive length: steep crossings occur, the argument of
`SPLP/SteepCrossing.lean` does not apply

`Full.noSteep_of_alive` assumes that at most one coordinate of the hypothesis is not pinned.
This file gives an instance on three coordinates in which two coordinates are not pinned,
every query agrees with the earlier answers, the hypothesis agrees with all answers, and
**both** coordinates that are not pinned have a steep crossing. So `Full.NoSteep` fails. In
the same instance a point of the box does agree with all answers.

The hypothesis is `exW`: `x₀ ≥ -3, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 3, x₂ ≥ 1, x₂ ≤ -1`; in normal form
the rectangle `[-4, 0] × [1, 4] × {0}`. The answers are `(+, +, +)` at `(0, 0, 0)`,
`(-, -, -)` at `(3, -1, -2)` and `(-, +, -)` at `(-2, 3, 1)`.

* `Full.two_wide_instance`: the statements above, and the point `(-5/2, 3, 0)` of the box
  agrees with the three answers.
* `Full.two_wide_not_noSteep`: `¬ Full.NoSteep exW wideList`.

`Full.exists_point_of_alive` without the assumption on pinned coordinates is
`Full.exists_point_of_alive_all` in `SPLP/AliveSubBox.lean`; its proof does not use
`Full.NoSteep`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

namespace WideEx

/-- The hypothesis `x₀ ≥ -3, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 3, x₂ ≥ 1, x₂ ≤ -1`: in normal form the
rectangle `[-4, 0] × [1, 4] × {0}`. -/
def exW : Slot (Fin 3) → ℤ := fun s =>
  if s.1 = 0 then (if s.2 then -3 else 1)
  else if s.1 = 1 then (if s.2 then 2 else -3) else 1

/-- The three queries `(0, 0, 0)`, `(3, -1, -2)`, `(-2, 3, 1)`. -/
noncomputable def w₁ : Fin 3 → ℝ := ![0, 0, 0]

@[inherit_doc w₁] noncomputable def w₂ : Fin 3 → ℝ := ![3, -1, -2]

@[inherit_doc w₁] noncomputable def w₃ : Fin 3 → ℝ := ![-2, 3, 1]

/-- The point `(-5/2, 3, 0)` of the box. -/
noncomputable def wy : Fin 3 → ℝ := ![-5 / 2, 3, 0]

/-- The answers `(+, +, +)`, `(-, -, -)`, `(-, +, -)` at the three queries. -/
noncomputable def wideList : List ((Fin 3 → ℝ) × (Fin 3 → Bool)) :=
  [(w₁, fun _ => true), (w₂, fun _ => false), (w₃, ![false, true, false])]

theorem slot_cases (s : Slot (Fin 3)) :
    s = (0, true) ∨ s = (0, false) ∨ s = (1, true) ∨ s = (1, false) ∨ s = (2, true) ∨
      s = (2, false) := by
  obtain ⟨j, b⟩ := s
  fin_cases j <;> cases b <;> simp

theorem exW_infeasible : ∃ i, 0 < exW (i, true) + exW (i, false) := ⟨2, by decide⟩

theorem half_exW : Full.half exW = 1 := by
  have h1 : (Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin 3 => ((exW (i, true) : ℝ) + (exW (i, false) : ℝ))) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_)) ?_
    · fin_cases i <;> norm_num [exW]
    · have h := Finset.le_sup' (fun i : Fin 3 => ((exW (i, true) : ℝ) + (exW (i, false) : ℝ)))
        (Finset.mem_univ (2 : Fin 3))
      refine le_trans ?_ h
      norm_num [exW]
  unfold Full.half
  rw [h1]
  norm_num

theorem cons_w₁ : Full.Cons exW w₁ (fun _ => true) := by
  intro s _ hmax _
  have h1 := hmax (1, true) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (rw [Full.surplus_hyp, Full.surplus_hyp] at h1
       norm_num [exW, w₁] at h1)

theorem cons_w₂ : Full.Cons exW w₂ (fun _ => false) := by
  intro s _ hmax _
  have h1 := hmax (0, false) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (rw [Full.surplus_hyp, Full.surplus_hyp] at h1
       norm_num [exW, w₂] at h1)

theorem cons_w₃ : Full.Cons exW w₃ ![false, true, false] := by
  intro s _ hmax _
  have h1 := hmax (2, false) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (rw [Full.surplus_hyp, Full.surplus_hyp] at h1
       norm_num [exW, w₃] at h1)

/-- A pinned hypothesis agrees with `z` at `p` if one of its slots carries its label and has
a surplus strictly above every slot that does not. -/
theorem pin_cons_of_slot (y p : Fin 3 → ℝ) (z : Fin 3 → Bool) (s₀ : Slot (Fin 3))
    (h : ∀ s : Slot (Fin 3), z s.1 ≠ s.2 →
      (pinAt y).surplus id p s < (pinAt y).surplus id p s₀) :
    (pinAt y).ConsistentAtPos id p z := by
  intro s _ hmax _
  by_contra hne
  have := h s hne
  have := hmax s₀ (Finset.mem_univ _)
  linarith

theorem boxDist_w₁ : Full.boxDist exW w₁ ≤ 1 := by
  unfold Full.boxDist
  rw [half_exW]
  have : (Full.hyp exW).top TwoDim.icast w₁ ≤ 2 := by
    refine Hyp.top_le (fun s _ => ?_)
    rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Full.surplus_hyp] <;>
      norm_num [exW, w₁]
  linarith

theorem boxDist_w₂ : Full.boxDist exW w₂ ≤ 3 := by
  unfold Full.boxDist
  rw [half_exW]
  have : (Full.hyp exW).top TwoDim.icast w₂ ≤ 4 := by
    refine Hyp.top_le (fun s _ => ?_)
    rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Full.surplus_hyp] <;>
      norm_num [exW, w₂]
  linarith

theorem boxDist_w₃ : Full.boxDist exW w₃ ≤ 1 := by
  unfold Full.boxDist
  rw [half_exW]
  have : (Full.hyp exW).top TwoDim.icast w₃ ≤ 2 := by
    refine Hyp.top_le (fun s _ => ?_)
    rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Full.surplus_hyp] <;>
      norm_num [exW, w₃]
  linarith

end WideEx

open WideEx in
/-- **Two coordinates that are not pinned: both have a steep crossing.** For the hypothesis
`exW` (the rectangle `[-4, 0] × [1, 4] × {0}`) and the answers `(+, +, +)` at `(0, 0, 0)`,
`(-, -, -)` at `(3, -1, -2)`, `(-, +, -)` at `(-2, 3, 1)`:

1. the coordinates `0` and `1` are not pinned;
2. the hypothesis agrees with the three answers;
3. every query, as a pinned hypothesis, agrees with the earlier answers;
4. the coordinate `0` is labelled `+` at the first query and `-` at the third, and the first
   query lies above the third by at least the sum of their distances to the box;
5. the coordinate `1` is labelled `+` at the third query and `-` at the second, and the third
   query lies above the second by at least the sum of their distances to the box;
6. the point `(-5/2, 3, 0)` has least maximum surplus and agrees, as a pinned hypothesis,
   with the three answers. -/
theorem Full.two_wide_instance :
    ((exW (0, true) : ℝ) + exW (0, false) < 2 * Full.half exW ∧
      (exW (1, true) : ℝ) + exW (1, false) < 2 * Full.half exW) ∧
    (∀ a ∈ wideList, Full.Cons exW a.1 a.2) ∧
    wideList.Pairwise
      (fun a b : (Fin 3 → ℝ) × (Fin 3 → Bool) => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
    Full.boxDist exW w₁ + Full.boxDist exW w₃ ≤ w₁ 0 - w₃ 0 ∧
    Full.boxDist exW w₃ + Full.boxDist exW w₂ ≤ w₃ 1 - w₂ 1 ∧
    (Full.hyp exW).top TwoDim.icast wy ≤ Full.half exW ∧
    ∀ a ∈ wideList, (pinAt wy).ConsistentAtPos id a.1 a.2 := by
  have hpin : ∀ (y p : Fin 3 → ℝ) (z : Fin 3 → Bool) (s₀ : Slot (Fin 3)),
      (∀ s : Slot (Fin 3), z s.1 ≠ s.2 →
        (pinAt y).surplus id p s < (pinAt y).surplus id p s₀) →
      (pinAt y).ConsistentAtPos id p z := pin_cons_of_slot
  refine ⟨⟨by rw [half_exW]; norm_num [exW], by rw [half_exW]; norm_num [exW]⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a ha
    simp only [wideList, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact cons_w₁
    · exact cons_w₂
    · exact cons_w₃
  · simp only [wideList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine hpin w₂ w₁ _ (0, true) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₁, w₂, sgn]
    · refine hpin w₃ w₁ _ (1, true) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₁, w₃, sgn]
    · refine hpin w₃ w₂ _ (0, false) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₂, w₃, sgn]
  · have h1 := boxDist_w₁
    have h3 := boxDist_w₃
    have e1 : w₁ 0 = 0 := by simp [w₁]
    have e3 : w₃ 0 = -2 := by simp [w₃]
    rw [e1, e3]
    linarith
  · have h2 := boxDist_w₂
    have h3 := boxDist_w₃
    have e2 : w₂ 1 = -1 := by simp [w₂]
    have e3 : w₃ 1 = 3 := by simp [w₃]
    rw [e2, e3]
    linarith
  · rw [half_exW]
    refine Hyp.top_le (fun s _ => ?_)
    rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Full.surplus_hyp] <;>
      norm_num [exW, wy]
  · intro a ha
    simp only [wideList, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine hpin wy w₁ _ (1, true) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₁, wy, sgn]
    · refine hpin wy w₂ _ (0, false) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₂, wy, sgn]
    · refine hpin wy w₃ _ (2, false) (fun s hs => ?_)
      rw [surplus_pinAt, surplus_pinAt]
      rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; simp at hs; done)
        | norm_num [w₃, wy, sgn]

open WideEx in
/-- **The list of the instance has a steep crossing**, although every query agrees with the
earlier answers: `Full.noSteep_of_alive` does not extend to two coordinates that are not
pinned. -/
theorem Full.two_wide_not_noSteep : ¬ Full.NoSteep exW wideList := by
  intro h
  have h1 := h (w₁, fun _ => true) (by simp [wideList]) (w₃, ![false, true, false])
    (by simp [wideList]) 0 rfl rfl
  have h2 := Full.two_wide_instance.2.2.2.1
  simp only at h1
  linarith

end SPLP
