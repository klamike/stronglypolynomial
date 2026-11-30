import Mathlib
import SPLP.TwoDimExact

/-!
# Two coordinates: `8` queries for integer demands in `[-6, 6]`

`two_dim_fast_strategy_intVal` needs `2k + 3` queries for demands in `[-2^k, 2^k]`, so `9` for
`R = 5, 6`. Here a strategy with `8` queries is given for `R ≤ 6`. With the lower bound
`two_dim_lower_seven_queries` of `SPLP/TwoDimExact.lean` the number of queries for `R = 6` is
exactly `8` (`two_dim_exact_six`). (`SPLP/TwoDimFive.lean` has `7` queries for `R ≤ 5`.)

The strategy asks two or three queries at points of the plane of the sum `x₀ + x₁` and the
difference `x₀ - x₁` (first the origin, then a point at distance `4` on an axis, then a point
`(±4, ±4)`) and continues with the strategy `TwoDim.fast` of `SPLP/TwoDimFast.lean` on a
rectangle that the answers and the range of the demands leave: the centres of the hypotheses
fill a diamond, and after the first answers the part that is left fits into a rectangle of
`2^nu × 2^nv` with `nu + nv` smaller than for the bounding square.

* `TwoDim.qnode`, `TwoDim.qnode_no_reach`: one query at a point with integer sum and
  difference, with one subtree for each of the four answers; a subtree may assume the fact of
  `SPLP/TwoDimGap.lean` that its answer gives (`rot_step_strong`).
* `TwoDim.sixRefuter`, `TwoDim.sixRefuter_height`, `TwoDim.sixRefuter_no_reach`: the tree, its
  height `≤ 8`, and: no branch agrees with an infeasible full hypothesis with demands at most
  `6`. At each of the `40` leaves the invariant of `fast_no_reach` is linear integer arithmetic
  (`omega`) from the facts on the path and the range.
* `two_dim_strategy_of_refuter`: a refuting tree for demands at most `R` gives a strategy of the
  same height (the argument of `two_dim_fast_strategy`, for any tree).
* `two_dim_six_strategy`, `two_dim_six_strategy_intVal`: the strategy with `8` queries for
  integer demand values of absolute value at most `6`, and for the values `-R, …, R`, `R ≤ 6`.
* `two_dim_exact_six`: for `R = 6` the number of queries is exactly `8` (`_nonneg`: the
  preprint's convention).

The tree was found by a search over such prefixes on a finite model of the hypotheses (not
part of the proof).
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

open Finset

namespace TwoDim

/-- One query at the point with sum `σ` and difference `δ`, and a subtree for each answer:
`pp` for `(+, +)`, `mm` for `(-, -)`, `pm` for `(+, -)`, `mp` for `(-, +)`. -/
noncomputable def qnode (σ δ : ℤ) (pp mm pm mp : Strat (Fin 2) Unit) : Strat (Fin 2) Unit :=
  .ask (pt (((σ : ℝ) + δ) / 2) (((σ : ℝ) - δ) / 2))
    (fun z => if z 0 then (if z 1 then pp else pm) else (if z 1 then mp else mm))

theorem qnode_height (σ δ : ℤ) (pp mm pm mp : Strat (Fin 2) Unit) (h : ℕ) (h1 : pp.height ≤ h)
    (h2 : mm.height ≤ h) (h3 : pm.height ≤ h) (h4 : mp.height ≤ h) :
    (qnode σ δ pp mm pm mp).height ≤ h + 1 := by
  unfold qnode
  refine Strat.height_ask_le fun z => ?_
  split_ifs <;> assumption

/-- **One query.** If each subtree refutes the hypothesis under the fact that its answer gives,
the node refutes it. -/
theorem qnode_no_reach (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (σ δ : ℤ)
    (pp mm pm mp : Strat (Fin 2) Unit)
    (hpp : SideLo d σ δ → ∀ a, ¬ pp.Reaches (Cons d) a)
    (hmm : SideHi d σ δ → ∀ a, ¬ mm.Reaches (Cons d) a)
    (hpm : DiffLo d δ σ → ∀ a, ¬ pm.Reaches (Cons d) a)
    (hmp : DiffHi d δ σ → ∀ a, ¬ mp.Reaches (Cons d) a) (a : Unit) :
    ¬ (qnode σ δ pp mm pm mp).Reaches (Cons d) a := by
  intro h
  unfold qnode at h
  cases h with
  | @ask x next z a hok rest =>
    obtain ⟨k1, k2, k3, k4⟩ := rot_step_strong d hinf σ δ
      (by simp only [pt_zero, pt_one]; ring) (by simp only [pt_zero, pt_one]; ring) hok
    cases hz0 : z 0 <;> cases hz1 : z 1 <;>
      simp only [hz0, hz1, Bool.false_eq_true, ↓reduceIte] at rest
    · exact hmm (k2 hz0 hz1) a rest
    · exact hmp (k4 hz0 hz1) a rest
    · exact hpm (k3 hz0 hz1) a rest
    · exact hpp (k1 hz0 hz1) a rest

/-- `fast_no_reach` with the six parts of its invariant as hypotheses. -/
theorem fast_leaf (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ) (h1 : SideLo d lu δ₁) (h2 : SideHi d (lu + 2 ^ nu) δ₂)
    (h3 : DiffLo d lv σ₁) (h4 : DiffHi d (lv + 2 ^ nv) σ₂)
    (hc : Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂)
    (hl : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂) (a : Unit) :
    ¬ (fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).Reaches (Cons d) a :=
  fast_no_reach d hinf _ _ _ _ _ _ _ _ _ a rfl h1 h2 h3 h4 hc hl

theorem fast_height_le {nu nv : ℕ} {lu lv δ₁ δ₂ σ₁ σ₂ : ℤ} (b : ℕ) (h : nu + nv ≤ b + 1) :
    (fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).height ≤ b :=
  (fast_height _ _ _ _ _ _ _ _ _ rfl).trans (by omega)

/-- The refuting tree for demands at most `6`. -/
noncomputable def sixRefuter : Strat (Fin 2) Unit :=
  qnode 0 0
    (qnode 4 0
      (fast 3 4 4 (-8) 0 0 4 4)
      (fast 2 5 0 (-16) 0 0 0 0)
      (qnode 4 4
        (fast 3 3 3 (-1) 3 1 3 5)
        (fast 2 4 0 (-5) 0 4 2 1)
        (fast 3 3 (-1) 3 0 5 3 1)
        (fast 4 2 (-5) 0 2 1 4 4))
      (qnode 4 (-4)
        (fast 3 3 3 (-7) (-3) (-1) 5 3)
        (fast 2 4 0 (-11) 0 (-4) 1 2)
        (fast 4 2 (-5) (-4) (-2) (-1) 4 4)
        (fast 3 3 (-1) (-11) 0 (-5) 1 3)))
    (qnode (-4) 0
      (fast 2 5 (-4) (-16) 0 0 0 0)
      (fast 3 4 (-12) (-8) 0 0 (-4) (-4))
      (qnode (-4) 4
        (fast 2 4 (-4) (-5) 4 0 (-2) (-1))
        (fast 3 3 (-11) (-1) 1 3 (-3) (-5))
        (fast 3 3 (-7) 3 5 0 (-3) (-1))
        (fast 4 2 (-11) 0 1 2 (-4) (-4)))
      (qnode (-4) (-4)
        (fast 2 4 (-4) (-11) (-4) 0 (-1) (-2))
        (fast 3 3 (-11) (-7) (-1) (-3) (-5) (-3))
        (fast 4 2 (-11) (-4) (-1) (-2) (-4) (-4))
        (fast 3 3 (-7) (-11) (-5) 0 (-1) (-3))))
    (qnode 0 4
      (qnode 4 4
        (fast 3 3 3 (-1) 3 1 0 5)
        (fast 2 4 0 (-5) 4 4 2 1)
        (fast 3 3 (-1) 3 3 5 3 1)
        (fast 4 2 (-5) 0 2 1 0 4))
      (qnode (-4) 4
        (fast 2 4 (-4) (-5) 4 4 (-2) (-1))
        (fast 3 3 (-11) (-1) 1 3 0 (-5))
        (fast 3 3 (-7) 3 5 3 (-3) (-1))
        (fast 4 2 (-11) 0 1 2 0 (-4)))
      (fast 4 3 (-8) 4 4 4 0 0)
      (fast 5 2 (-16) 0 0 0 0 0))
    (qnode 0 (-4)
      (qnode 4 (-4)
        (fast 3 3 3 (-7) (-3) (-1) 5 0)
        (fast 2 4 0 (-11) (-4) (-4) 1 2)
        (fast 4 2 (-5) (-4) (-2) (-1) 4 0)
        (fast 3 3 (-1) (-11) (-3) (-5) 1 3))
      (qnode (-4) (-4)
        (fast 2 4 (-4) (-11) (-4) (-4) (-1) (-2))
        (fast 3 3 (-11) (-7) (-1) (-3) (-5) 0)
        (fast 4 2 (-11) (-4) (-1) (-2) (-4) 0)
        (fast 3 3 (-7) (-11) (-5) (-3) (-1) (-3)))
      (fast 5 2 (-16) (-4) 0 0 0 0)
      (fast 4 3 (-8) (-12) (-4) (-4) 0 0))

/-- The tree asks at most `8` queries on every branch. -/
theorem sixRefuter_height : sixRefuter.height ≤ 8 := by
  unfold sixRefuter
  exact
    qnode_height _ _ _ _ _ _ 7
      (qnode_height _ _ _ _ _ _ 6
        (fast_height_le 6 (by norm_num))
        (fast_height_le 6 (by norm_num))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))))
      (qnode_height _ _ _ _ _ _ 6
        (fast_height_le 6 (by norm_num))
        (fast_height_le 6 (by norm_num))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))))
      (qnode_height _ _ _ _ _ _ 6
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (fast_height_le 6 (by norm_num))
        (fast_height_le 6 (by norm_num)))
      (qnode_height _ _ _ _ _ _ 6
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (qnode_height _ _ _ _ _ _ 5
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num))
          (fast_height_le 5 (by norm_num)))
        (fast_height_le 6 (by norm_num))
        (fast_height_le 6 (by norm_num)))

/-- **Every infeasible full hypothesis with demands at most `6` is refuted on every branch.** -/
theorem sixRefuter_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 6)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ sixRefuter.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sixRefuter
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
    (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf d hinf 3 4 4 (-8) 0 0 4 4 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 2 5 0 (-16) 0 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 3 3 3 (-1) 3 1 3 5 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 2 4 0 (-5) 0 4 2 1 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-1) 3 0 5 3 1 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-5) 0 2 1 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 3 3 3 (-7) (-3) (-1) 5 3 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 2 4 0 (-11) 0 (-4) 1 2 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-5) (-4) (-2) (-1) 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-1) (-11) 0 (-5) 1 3 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf d hinf 2 5 (-4) (-16) 0 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 3 4 (-12) (-8) 0 0 (-4) (-4) ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 2 4 (-4) (-5) 4 0 (-2) (-1) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-11) (-1) 1 3 (-3) (-5) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-7) 3 5 0 (-3) (-1) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-11) 0 1 2 (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 2 4 (-4) (-11) (-4) 0 (-1) (-2) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-11) (-7) (-1) (-3) (-5) (-3) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-11) (-4) (-1) (-2) (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-7) (-11) (-5) 0 (-1) (-3) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 3 3 3 (-1) 3 1 0 5 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 2 4 0 (-5) 4 4 2 1 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-1) 3 3 5 3 1 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-5) 0 2 1 0 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 2 4 (-4) (-5) 4 4 (-2) (-1) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-11) (-1) 1 3 0 (-5) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-7) 3 5 3 (-3) (-1) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-11) 0 1 2 0 (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 4 3 (-8) 4 4 4 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 5 2 (-16) 0 0 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 3 3 3 (-7) (-3) (-1) 5 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 2 4 0 (-11) (-4) (-4) 1 2 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-5) (-4) (-2) (-1) 4 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-1) (-11) (-3) (-5) 1 3 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf 2 4 (-4) (-11) (-4) (-4) (-1) (-2) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-11) (-7) (-1) (-3) (-5) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 4 2 (-11) (-4) (-1) (-2) (-4) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf 3 3 (-7) (-11) (-5) (-3) (-1) (-3) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 5 2 (-16) (-4) 0 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf d hinf 4 3 (-8) (-12) (-4) (-4) 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

end TwoDim

open TwoDim in
/-- **From a refuting tree to a strategy, two coordinates.** Integer demand values of absolute
value at most `R`. If no branch of the tree `T` agrees with an infeasible full hypothesis with
integer demands at most `R`, there is a decision tree of the height of `T` whose result meets
every demand of every hypothesis that agrees (weak convention) with all answers on its branch.
(The argument of `two_dim_fast_strategy`, for any tree.) -/
theorem two_dim_strategy_of_refuter {V : Type*} (R : ℕ) (T : Strat (Fin 2) Unit)
    (hT : ∀ d : Slot (Fin 2) → ℤ, (∀ s, d s ≤ R) →
      (0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) →
      ∀ a, ¬ T.Reaches (Cons d) a)
    (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ T.height ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  have hK : ∀ H : Hyp (Fin 2) V, ¬ H.Feasible val →
      ∀ a, ¬ T.Reaches (fun p z => H.ConsistentAtPos val p z) a := by
    intro H hH a hreach
    obtain ⟨Q, hQ0, hQ⟩ := Strat.exists_query_bound T
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (R : ℝ) + 2 * Q < M :=
      ⟨⌈(R : ℝ) + 2 * Q⌉ + 1, by push_cast; linarith [Int.le_ceil ((R : ℝ) + 2 * Q)]⟩
    have hM0 : (0 : ℤ) < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    refine hT (fill val H M) ?_ ?_ a
      (Strat.Reaches.mono_of_forall hQ
        (fun p z hp hc => fill_cons val hint R (fun v => (abs_le.1 (hrange v)).1) H M hp hM hc)
        hreach)
    · intro s
      by_cases hs : s ∈ H.S
      · have h1 := fill_mem val hint H M hs
        have h2 := (abs_le.1 (hrange (H.a s))).2
        have : (fill val H M s : ℝ) ≤ (R : ℤ) := by rw [h1]; simpa using h2
        exact_mod_cast this
      · have : fill val H M s = -M := by simp [fill, hs]
        omega
    · unfold Hyp.Feasible at hH
      obtain ⟨i, hH⟩ := not_forall.1 hH
      obtain ⟨hp, hH⟩ := Classical.not_imp.1 hH
      obtain ⟨hm, hlt⟩ := Classical.not_imp.1 hH
      have hlt := not_le.1 hlt
      rw [← fill_mem val hint H M hp, ← fill_mem val hint H M hm] at hlt
      have hlt' : 0 < fill val H M (i, true) + fill val H M (i, false) := by exact_mod_cast hlt
      rcases fin2_cases i with rfl | rfl
      · exact Or.inl hlt'
      · exact Or.inr hlt'
  obtain ⟨S, hS, hcorr⟩ := Strat.exists_of_refuter val R
    (fun v => (le_abs_self _).trans (hrange v)) T hK
  exact ⟨S, hS.le, hcorr⟩

open TwoDim in
/-- **Two coordinates, demands of absolute value at most `6`: `8` queries.** Integer demand
values of absolute value at most `6` on two coordinates. There is a decision tree that asks at
most `8` label vectors on every branch and whose result meets every demand of every hypothesis
that agrees (weak convention) with all answers on the branch. -/
theorem two_dim_six_strategy {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (hrange : ∀ v, |val v| ≤ 6) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := two_dim_strategy_of_refuter 6 sixRefuter
    (fun d hd hinf a => sixRefuter_no_reach d (by exact_mod_cast hd) hinf a) val hint
    (by exact_mod_cast hrange)
  exact ⟨S, hS.trans sixRefuter_height, hc⟩

/-- `two_dim_six_strategy` for the demand values `-R, …, R` of the library, `R ≤ 6`. -/
theorem two_dim_six_strategy_intVal (R : ℕ) (hR : R ≤ 6) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_six_strategy (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  have h3 : (R : ℝ) ≤ 6 := by exact_mod_cast hR
  rw [intVal, abs_le]
  constructor <;> linarith

/-- The same strategy under the preprint's convention (labels constrained also at maximum
surplus zero). -/
theorem two_dim_six_strategy_intVal_nonneg (R : ℕ) (hR : R ≤ 6) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_six_strategy_intVal R hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

/-- **Two coordinates, `R = 6`: exactly `8` queries** (weak convention). Integer demands in
`[-6, 6]`. Some decision tree of height at most `8` returns a point that meets every demand of
every hypothesis that agrees with all answers on its branch, and for every decision tree of
height at most `7` some hypothesis agrees with all answers of a branch whose result misses one
of its demands. -/
theorem two_dim_exact_six :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 6 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 6) p z) x →
        ∀ s ∈ H.S, intVal 6 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 6 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 6) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 6 (H.a s) ≤ sp x s :=
  ⟨two_dim_six_strategy_intVal 6 le_rfl,
    fun S hS => two_dim_lower_seven_queries 6 le_rfl S hS⟩

/-- `two_dim_exact_six` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_six_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 6 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 6) p z) x →
        ∀ s ∈ H.S, intVal 6 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 6 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 6) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 6 (H.a s) ≤ sp x s :=
  ⟨two_dim_six_strategy_intVal_nonneg 6 le_rfl,
    fun S hS => two_dim_lower_seven_queries_nonneg 6 le_rfl S hS⟩

end SPLP
