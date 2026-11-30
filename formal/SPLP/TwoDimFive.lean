import Mathlib
import SPLP.TwoDimSix

/-!
# Two coordinates: exactly `7` queries for integer demands in `[-5, 5]`

`SPLP/TwoDimSix.lean` has a strategy with `8` queries for `R ≤ 6`, and `SPLP/TwoDimExact.lean`
shows that `6` queries are not enough for `R ≥ 4`. Here a strategy with `7` queries is given
for `R ≤ 5`, so the number of queries for `R = 5` is exactly `7` (`two_dim_exact_five`).

The strategy is a tree of queries at points with integer sum and difference
(`TwoDim.qnode`), each branch of which ends with the strategy `TwoDim.fast` of
`SPLP/TwoDimFast.lean` on a rectangle, or with no hypothesis left: 121 queries, 312 calls of
`fast`, 52 branches on which the facts given by the answers contradict the range of the
demands. The proof is the same step at every node (`qnode_no_reach`) and, at every leaf, linear
integer arithmetic (`omega`) for the invariant of `fast_no_reach` or for the contradiction.

* `TwoDim.fiveRefuter`, `TwoDim.fiveRefuter_height`, `TwoDim.fiveRefuter_no_reach`: the tree,
  its height `≤ 7`, and: no branch agrees with an infeasible full hypothesis with demands at
  most `5`.
* `two_dim_five_strategy`, `two_dim_five_strategy_intVal`: the strategy with `7` queries for
  integer demand values of absolute value at most `5`, and for the values `-R, …, R`, `R ≤ 5`.
* `two_dim_exact_five`: for `R = 5` the number of queries is exactly `7` (`_nonneg`: the
  preprint's convention).

The tree was found by a greedy search on a finite model of the hypotheses (at each node the
query whose answers leave the fewest hypotheses with equal gaps; not part of the proof).
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

open Finset

namespace TwoDim

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart00 : Strat (Fin 2) Unit :=
  qnode 5 0 (qnode 7 0 (fast 2 2 6 (-2) 0 0 8 8) (fast 1 3 5 (-4) 0 0 6 6) (fast 2 2 5 0 0 1 7 6)
  (fast 2 2 5 (-4) 0 (-1) 6 7)) (fast 1 4 3 (-8) 0 0 2 2) (qnode 5 2 (fast 2 2 5 0 2 1 5 6) (fast
  1 3 3 (-2) 0 2 0 4) (fast 2 2 3 2 0 3 5 4) (fast 3 1 1 0 0 1 5 5)) (qnode 5 (-2) (fast 2 2 5
  (-4) (-2) (-1) 6 5) (fast 1 3 3 (-6) 0 (-2) 4 0) (fast 3 1 1 (-2) 0 (-1) 5 5) (fast 2 2 3 (-6)
  0 (-3) 4 5))

theorem fivePart00_height : fivePart00.height ≤ 5 := by
  unfold fivePart00
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by norm_num)

theorem fivePart00_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 3 0)
    (a : Unit) :
    ¬ fivePart00.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart00
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart01 : Strat (Fin 2) Unit :=
  qnode 1 0 (fast 1 4 1 (-8) 0 0 2 2) (.done ()) (qnode 1 4 (fast 1 3 1 0 4 0 0 2) (fast 0 3 0
  (-3) 1 4 0 0) (qnode 1 6 (fast 1 2 1 4 6 0 0 2) (fast 0 2 0 3 5 6 0 0) (qnode 1 7 (fast 1 1 1 6
  0 0 2 2) (.done ()) (fast 1 1 0 7 0 8 1 1) (.done ())) (fast 2 1 (-1) 4 0 0 0 1)) (fast 2 2
  (-1) 0 0 0 0 1)) (qnode 1 (-4) (fast 1 3 1 (-8) (-4) 0 2 0) (fast 0 3 0 (-5) (-1) (-4) 0 0)
  (fast 2 2 (-1) (-4) 0 0 1 0) (qnode 1 (-6) (fast 1 2 1 (-8) (-6) 0 2 0) (fast 0 2 0 (-7) (-5)
  (-6) 0 0) (fast 2 1 (-1) (-6) 0 0 1 0) (qnode 1 (-7) (fast 1 1 1 (-8) 0 0 2 2) (.done ())
  (.done ()) (fast 1 1 0 (-9) 0 (-8) 1 1))))

theorem fivePart01_height : fivePart01.height ≤ 5 := by
  unfold fivePart01
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart01_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideHi d 3 0)
    (a : Unit) :
    ¬ fivePart01.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart01
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart02 : Strat (Fin 2) Unit :=
  qnode 3 3 (qnode 5 2 (fast 2 2 5 0 2 1 0 6) (fast 1 3 3 (-2) 3 2 1 4) (fast 2 2 3 2 3 3 5 4)
  (fast 3 1 1 0 0 1 2 5)) (qnode 1 4 (fast 1 3 1 0 4 3 2 2) (fast 0 3 0 (-3) 1 4 0 0) (qnode 1 6
  (fast 1 2 1 4 6 0 0 2) (fast 0 2 0 3 5 6 0 0) (qnode 1 7 (fast 1 1 1 6 0 0 2 2) (.done ())
  (fast 1 1 0 7 0 8 1 1) (.done ())) (fast 2 1 (-1) 4 0 0 0 1)) (fast 2 2 (-1) 0 0 3 2 1)) (qnode
  2 5 (fast 2 2 2 3 5 4 3 3) (fast 1 3 0 1 0 5 1 1) (fast 2 2 0 5 0 6 2 1) (fast 3 1 (-2) 3 0 4 3
  2)) (qnode 4 1 (qnode 6 1 (qnode 7 1 (fast 1 1 7 0 0 1 8 8) (.done ()) (fast 1 1 6 1 0 2 7 0)
  (.done ())) (fast 1 2 4 (-1) 0 1 0 0) (fast 2 1 4 1 0 2 6 0) (fast 0 2 5 (-2) 0 1 0 5)) (fast 2
  2 0 (-1) 0 1 2 3) (fast 3 1 0 1 0 2 4 3) (fast 0 2 3 (-2) 0 1 0 3))

theorem fivePart02_height : fivePart02.height ≤ 5 := by
  unfold fivePart02
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart02_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 3)
    (a : Unit) :
    ¬ fivePart02.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart02
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart03 : Strat (Fin 2) Unit :=
  qnode 3 (-3) (qnode 5 (-2) (fast 2 2 5 (-4) (-2) (-1) 6 0) (fast 1 3 3 (-6) (-3) (-2) 4 1)
  (fast 3 1 1 (-2) 0 (-1) 5 2) (fast 2 2 3 (-6) (-3) (-3) 4 5)) (qnode 1 (-4) (fast 1 3 1 (-8)
  (-4) (-3) 2 2) (fast 0 3 0 (-5) (-1) (-4) 0 0) (fast 2 2 (-1) (-4) 0 (-3) 1 2) (qnode 1 (-6)
  (fast 1 2 1 (-8) (-6) 0 2 0) (fast 0 2 0 (-7) (-5) (-6) 0 0) (fast 2 1 (-1) (-6) 0 0 1 0)
  (qnode 1 (-7) (fast 1 1 1 (-8) 0 0 2 2) (.done ()) (.done ()) (fast 1 1 0 (-9) 0 (-8) 1 1))))
  (qnode 4 (-1) (qnode 6 (-1) (qnode 7 (-1) (fast 1 1 7 (-2) 0 (-1) 8 8) (.done ()) (.done ())
  (fast 1 1 6 (-3) 0 (-2) 0 7)) (fast 1 2 4 (-3) 0 (-1) 0 0) (fast 0 2 5 (-2) 0 (-1) 5 0) (fast 2
  1 4 (-3) 0 (-2) 0 6)) (fast 2 2 0 (-3) 0 (-1) 3 2) (fast 0 2 3 (-2) 0 (-1) 3 0) (fast 3 1 0
  (-3) 0 (-2) 3 4)) (qnode 2 (-5) (fast 2 2 2 (-7) (-5) (-4) 3 3) (fast 1 3 0 (-9) 0 (-5) 1 1)
  (fast 3 1 (-2) (-5) 0 (-4) 2 3) (fast 2 2 0 (-9) 0 (-6) 1 2))

theorem fivePart03_height : fivePart03.height ≤ 5 := by
  unfold fivePart03
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart03_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 3)
    (a : Unit) :
    ¬ fivePart03.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart03
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart10 : Strat (Fin 2) Unit :=
  qnode (-1) 0 (.done ()) (fast 1 4 (-3) (-8) 0 0 (-2) (-2)) (qnode (-1) 4 (fast 0 3 (-1) (-3) 4
  1 0 0) (fast 1 3 (-3) 0 0 4 0 (-2)) (qnode (-1) 6 (fast 0 2 (-1) 3 6 5 0 0) (fast 1 2 (-3) 4 0
  6 0 (-2)) (qnode (-1) 7 (.done ()) (fast 1 1 (-3) 6 0 0 (-2) (-2)) (fast 1 1 (-2) 7 8 0 (-1)
  (-1)) (.done ())) (fast 2 1 (-3) 4 0 0 0 (-1))) (fast 2 2 (-3) 0 0 0 0 (-1))) (qnode (-1) (-4)
  (fast 0 3 (-1) (-5) (-4) (-1) 0 0) (fast 1 3 (-3) (-8) 0 (-4) (-2) 0) (fast 2 2 (-3) (-4) 0 0
  (-1) 0) (qnode (-1) (-6) (fast 0 2 (-1) (-7) (-6) (-5) 0 0) (fast 1 2 (-3) (-8) 0 (-6) (-2) 0)
  (fast 2 1 (-3) (-6) 0 0 (-1) 0) (qnode (-1) (-7) (.done ()) (fast 1 1 (-3) (-8) 0 0 (-2) (-2))
  (.done ()) (fast 1 1 (-2) (-9) (-8) 0 (-1) (-1)))))

theorem fivePart10_height : fivePart10.height ≤ 5 := by
  unfold fivePart10
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart10_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideLo d (-3) 0)
    (a : Unit) :
    ¬ fivePart10.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart10
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart11 : Strat (Fin 2) Unit :=
  qnode (-5) 0 (fast 1 4 (-5) (-8) 0 0 (-2) (-2)) (qnode (-7) 0 (fast 1 3 (-7) (-4) 0 0 (-6)
  (-6)) (fast 2 2 (-10) (-2) 0 0 (-8) (-8)) (fast 2 2 (-9) 0 1 0 (-7) (-6)) (fast 2 2 (-9) (-4)
  (-1) 0 (-6) (-7))) (qnode (-5) 2 (fast 1 3 (-5) (-2) 2 0 0 (-4)) (fast 2 2 (-9) 0 1 2 (-5)
  (-6)) (fast 2 2 (-7) 2 3 0 (-5) (-4)) (fast 3 1 (-9) 0 1 0 (-5) (-5))) (qnode (-5) (-2) (fast 1
  3 (-5) (-6) (-2) 0 (-4) 0) (fast 2 2 (-9) (-4) (-1) (-2) (-6) (-5)) (fast 3 1 (-9) (-2) (-1) 0
  (-5) (-5)) (fast 2 2 (-7) (-6) (-3) 0 (-4) (-5)))

theorem fivePart11_height : fivePart11.height ≤ 5 := by
  unfold fivePart11
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by norm_num)

theorem fivePart11_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-3) 0)
    (a : Unit) :
    ¬ fivePart11.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart11
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart12 : Strat (Fin 2) Unit :=
  qnode (-3) 3 (qnode (-1) 4 (fast 0 3 (-1) (-3) 4 1 0 0) (fast 1 3 (-3) 0 3 4 (-2) (-2)) (qnode
  (-1) 6 (fast 0 2 (-1) 3 6 5 0 0) (fast 1 2 (-3) 4 0 6 0 (-2)) (qnode (-1) 7 (.done ()) (fast 1
  1 (-3) 6 0 0 (-2) (-2)) (fast 1 1 (-2) 7 8 0 (-1) (-1)) (.done ())) (fast 2 1 (-3) 4 0 0 0
  (-1))) (fast 2 2 (-3) 0 3 0 (-2) (-1))) (qnode (-5) 2 (fast 1 3 (-5) (-2) 2 3 (-1) (-4)) (fast
  2 2 (-9) 0 1 2 0 (-6)) (fast 2 2 (-7) 2 3 3 (-5) (-4)) (fast 3 1 (-9) 0 1 0 (-2) (-5))) (qnode
  (-2) 5 (fast 1 3 (-2) 1 5 0 (-1) (-1)) (fast 2 2 (-6) 3 4 5 (-3) (-3)) (fast 2 2 (-4) 5 6 0
  (-2) (-1)) (fast 3 1 (-6) 3 4 0 (-3) (-2))) (qnode (-4) 1 (fast 2 2 (-4) (-1) 1 0 (-2) (-3))
  (qnode (-6) 1 (fast 1 2 (-6) (-1) 1 0 0 0) (qnode (-7) 1 (.done ()) (fast 1 1 (-9) 0 1 0 (-8)
  (-8)) (fast 1 1 (-8) 1 2 0 (-7) 0) (.done ())) (fast 2 1 (-8) 1 2 0 (-6) 0) (fast 0 2 (-6) (-2)
  1 0 0 (-5))) (fast 3 1 (-8) 1 2 0 (-4) (-3)) (fast 0 2 (-4) (-2) 1 0 0 (-3)))

theorem fivePart12_height : fivePart12.height ≤ 5 := by
  unfold fivePart12
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart12_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-3))
    (a : Unit) :
    ¬ fivePart12.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart12
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart13 : Strat (Fin 2) Unit :=
  qnode (-3) (-3) (qnode (-1) (-4) (fast 0 3 (-1) (-5) (-4) (-1) 0 0) (fast 1 3 (-3) (-8) (-3)
  (-4) (-2) (-2)) (fast 2 2 (-3) (-4) (-3) 0 (-1) (-2)) (qnode (-1) (-6) (fast 0 2 (-1) (-7) (-6)
  (-5) 0 0) (fast 1 2 (-3) (-8) 0 (-6) (-2) 0) (fast 2 1 (-3) (-6) 0 0 (-1) 0) (qnode (-1) (-7)
  (.done ()) (fast 1 1 (-3) (-8) 0 0 (-2) (-2)) (.done ()) (fast 1 1 (-2) (-9) (-8) 0 (-1)
  (-1))))) (qnode (-5) (-2) (fast 1 3 (-5) (-6) (-2) (-3) (-4) (-1)) (fast 2 2 (-9) (-4) (-1)
  (-2) (-6) 0) (fast 3 1 (-9) (-2) (-1) 0 (-5) (-2)) (fast 2 2 (-7) (-6) (-3) (-3) (-4) (-5)))
  (qnode (-4) (-1) (fast 2 2 (-4) (-3) (-1) 0 (-3) (-2)) (qnode (-6) (-1) (fast 1 2 (-6) (-3)
  (-1) 0 0 0) (qnode (-7) (-1) (.done ()) (fast 1 1 (-9) (-2) (-1) 0 (-8) (-8)) (.done ()) (fast
  1 1 (-8) (-3) (-2) 0 0 (-7))) (fast 0 2 (-6) (-2) (-1) 0 (-5) 0) (fast 2 1 (-8) (-3) (-2) 0 0
  (-6))) (fast 0 2 (-4) (-2) (-1) 0 (-3) 0) (fast 3 1 (-8) (-3) (-2) 0 (-3) (-4))) (qnode (-2)
  (-5) (fast 1 3 (-2) (-9) (-5) 0 (-1) (-1)) (fast 2 2 (-6) (-7) (-4) (-5) (-3) (-3)) (fast 3 1
  (-6) (-5) (-4) 0 (-2) (-3)) (fast 2 2 (-4) (-9) (-6) 0 (-1) (-2)))

theorem fivePart13_height : fivePart13.height ≤ 5 := by
  unfold fivePart13
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart13_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-3))
    (a : Unit) :
    ¬ fivePart13.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart13
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart20 : Strat (Fin 2) Unit :=
  qnode 3 3 (qnode 5 2 (fast 2 2 5 0 2 1 0 6) (fast 1 3 3 (-2) 3 2 0 4) (fast 2 2 3 2 3 3 5 4)
  (fast 3 1 1 0 0 1 2 5)) (qnode 1 4 (fast 1 3 1 0 4 3 0 2) (fast 0 2 0 1 3 4 0 0) (qnode 1 6
  (fast 1 2 1 4 6 0 0 2) (fast 0 2 0 3 5 6 0 0) (qnode 1 7 (fast 1 1 1 6 0 0 2 2) (.done ())
  (fast 1 1 0 7 0 8 1 1) (.done ())) (fast 2 1 (-1) 4 0 0 0 1)) (fast 2 2 (-1) 0 2 3 0 1)) (qnode
  2 5 (fast 2 2 2 3 5 4 3 3) (fast 1 3 0 1 0 5 1 1) (fast 2 2 0 5 0 6 2 1) (fast 3 1 (-2) 3 1 4 3
  2)) (qnode 4 1 (qnode 6 1 (qnode 7 1 (fast 1 1 7 0 0 1 8 8) (.done ()) (fast 1 1 6 1 0 2 7 0)
  (.done ())) (fast 1 2 4 (-1) 0 1 0 0) (fast 2 1 4 1 0 2 6 0) (fast 0 2 5 (-2) 0 1 0 5)) (fast 2
  2 0 (-1) 2 1 0 3) (fast 3 1 0 1 2 2 4 3) (fast 2 1 0 0 0 1 1 3))

theorem fivePart20_height : fivePart20.height ≤ 5 := by
  unfold fivePart20
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart20_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 3)
    (a : Unit) :
    ¬ fivePart20.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart20
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart21 : Strat (Fin 2) Unit :=
  qnode (-3) 3 (qnode (-1) 4 (fast 0 2 (-1) 1 4 3 0 0) (fast 1 3 (-3) 0 3 4 0 (-2)) (qnode (-1) 6
  (fast 0 2 (-1) 3 6 5 0 0) (fast 1 2 (-3) 4 0 6 0 (-2)) (qnode (-1) 7 (.done ()) (fast 1 1 (-3)
  6 0 0 (-2) (-2)) (fast 1 1 (-2) 7 8 0 (-1) (-1)) (.done ())) (fast 2 1 (-3) 4 0 0 0 (-1)))
  (fast 2 2 (-3) 0 3 2 0 (-1))) (qnode (-5) 2 (fast 1 3 (-5) (-2) 2 3 0 (-4)) (fast 2 2 (-9) 0 1
  2 0 (-6)) (fast 2 2 (-7) 2 3 3 (-5) (-4)) (fast 3 1 (-9) 0 1 0 (-2) (-5))) (qnode (-2) 5 (fast
  1 3 (-2) 1 5 0 (-1) (-1)) (fast 2 2 (-6) 3 4 5 (-3) (-3)) (fast 2 2 (-4) 5 6 0 (-2) (-1)) (fast
  3 1 (-6) 3 4 1 (-3) (-2))) (qnode (-4) 1 (fast 2 2 (-4) (-1) 1 2 0 (-3)) (qnode (-6) 1 (fast 1
  2 (-6) (-1) 1 0 0 0) (qnode (-7) 1 (.done ()) (fast 1 1 (-9) 0 1 0 (-8) (-8)) (fast 1 1 (-8) 1
  2 0 (-7) 0) (.done ())) (fast 2 1 (-8) 1 2 0 (-6) 0) (fast 0 2 (-6) (-2) 1 0 0 (-5))) (fast 3 1
  (-8) 1 2 2 (-4) (-3)) (fast 2 1 (-4) 0 1 0 (-1) (-3)))

theorem fivePart21_height : fivePart21.height ≤ 5 := by
  unfold fivePart21
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart21_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 3)
    (a : Unit) :
    ¬ fivePart21.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart21
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart22 : Strat (Fin 2) Unit :=
  qnode 0 5 (qnode 2 5 (fast 2 2 2 3 5 4 0 3) (fast 1 3 0 1 5 5 0 1) (fast 2 2 0 5 5 6 2 1) (fast
  3 1 (-2) 3 0 4 0 2)) (qnode (-2) 5 (fast 1 3 (-2) 1 5 5 0 (-1)) (fast 2 2 (-6) 3 4 5 0 (-3))
  (fast 2 2 (-4) 5 6 5 (-2) (-1)) (fast 3 1 (-6) 3 4 0 0 (-2))) (qnode 0 7 (fast 2 2 0 5 7 6 0 1)
  (fast 2 2 (-4) 5 6 7 0 (-1)) (fast 2 2 (-2) 6 8 8 0 0) (fast 3 1 (-4) 5 6 6 0 0)) (fast 4 1
  (-8) 3 2 2 0 0)

theorem fivePart22_height : fivePart22.height ≤ 5 := by
  unfold fivePart22
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by norm_num)

theorem fivePart22_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 3 0)
    (a : Unit) :
    ¬ fivePart22.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart22
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart23 : Strat (Fin 2) Unit :=
  qnode 0 1 (qnode 4 1 (qnode 6 1 (qnode 7 1 (fast 1 1 7 0 0 1 8 8) (.done ()) (fast 1 1 6 1 0 2
  7 0) (.done ())) (fast 1 2 4 (-1) 0 1 0 0) (fast 2 1 4 1 0 2 6 0) (fast 0 2 5 (-2) 0 1 0 5))
  (fast 2 2 0 (-1) 0 1 0 0) (fast 3 1 0 1 0 2 4 0) (fast 2 1 0 0 0 1 1 3)) (qnode (-4) 1 (fast 2
  2 (-4) (-1) 1 0 0 0) (qnode (-6) 1 (fast 1 2 (-6) (-1) 1 0 0 0) (qnode (-7) 1 (.done ()) (fast
  1 1 (-9) 0 1 0 (-8) (-8)) (fast 1 1 (-8) 1 2 0 (-7) 0) (.done ())) (fast 2 1 (-8) 1 2 0 (-6) 0)
  (fast 0 2 (-6) (-2) 1 0 0 (-5))) (fast 3 1 (-8) 1 2 0 (-4) 0) (fast 2 1 (-4) 0 1 0 (-1) (-3)))
  (fast 4 1 (-8) 1 2 2 0 0) (.done ())

theorem fivePart23_height : fivePart23.height ≤ 5 := by
  unfold fivePart23
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart23_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffHi d 3 0)
    (a : Unit) :
    ¬ fivePart23.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart23
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart30 : Strat (Fin 2) Unit :=
  qnode 3 (-3) (qnode 5 (-2) (fast 2 2 5 (-4) (-2) (-1) 6 0) (fast 1 3 3 (-6) (-3) (-2) 4 0)
  (fast 3 1 1 (-2) 0 (-1) 5 2) (fast 2 2 3 (-6) (-3) (-3) 4 5)) (qnode 1 (-4) (fast 1 3 1 (-8)
  (-4) (-3) 2 0) (fast 0 2 0 (-5) (-3) (-4) 0 0) (fast 2 2 (-1) (-4) (-2) (-3) 1 0) (qnode 1 (-6)
  (fast 1 2 1 (-8) (-6) 0 2 0) (fast 0 2 0 (-7) (-5) (-6) 0 0) (fast 2 1 (-1) (-6) 0 0 1 0)
  (qnode 1 (-7) (fast 1 1 1 (-8) 0 0 2 2) (.done ()) (.done ()) (fast 1 1 0 (-9) 0 (-8) 1 1))))
  (qnode 4 (-1) (qnode 6 (-1) (qnode 7 (-1) (fast 1 1 7 (-2) 0 (-1) 8 8) (.done ()) (.done ())
  (fast 1 1 6 (-3) 0 (-2) 0 7)) (fast 1 2 4 (-3) 0 (-1) 0 0) (fast 0 2 5 (-2) 0 (-1) 5 0) (fast 2
  1 4 (-3) 0 (-2) 0 6)) (fast 2 2 0 (-3) (-2) (-1) 3 0) (fast 2 1 0 (-2) 0 (-1) 3 1) (fast 3 1 0
  (-3) (-2) (-2) 3 4)) (qnode 2 (-5) (fast 2 2 2 (-7) (-5) (-4) 3 3) (fast 1 3 0 (-9) 0 (-5) 1 1)
  (fast 3 1 (-2) (-5) (-1) (-4) 2 3) (fast 2 2 0 (-9) 0 (-6) 1 2))

theorem fivePart30_height : fivePart30.height ≤ 5 := by
  unfold fivePart30
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart30_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-3))
    (a : Unit) :
    ¬ fivePart30.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart30
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart31 : Strat (Fin 2) Unit :=
  qnode (-3) (-3) (qnode (-1) (-4) (fast 0 2 (-1) (-5) (-4) (-3) 0 0) (fast 1 3 (-3) (-8) (-3)
  (-4) (-2) 0) (fast 2 2 (-3) (-4) (-3) (-2) (-1) 0) (qnode (-1) (-6) (fast 0 2 (-1) (-7) (-6)
  (-5) 0 0) (fast 1 2 (-3) (-8) 0 (-6) (-2) 0) (fast 2 1 (-3) (-6) 0 0 (-1) 0) (qnode (-1) (-7)
  (.done ()) (fast 1 1 (-3) (-8) 0 0 (-2) (-2)) (.done ()) (fast 1 1 (-2) (-9) (-8) 0 (-1)
  (-1))))) (qnode (-5) (-2) (fast 1 3 (-5) (-6) (-2) (-3) (-4) 0) (fast 2 2 (-9) (-4) (-1) (-2)
  (-6) 0) (fast 3 1 (-9) (-2) (-1) 0 (-5) (-2)) (fast 2 2 (-7) (-6) (-3) (-3) (-4) (-5))) (qnode
  (-4) (-1) (fast 2 2 (-4) (-3) (-1) (-2) (-3) 0) (qnode (-6) (-1) (fast 1 2 (-6) (-3) (-1) 0 0
  0) (qnode (-7) (-1) (.done ()) (fast 1 1 (-9) (-2) (-1) 0 (-8) (-8)) (.done ()) (fast 1 1 (-8)
  (-3) (-2) 0 0 (-7))) (fast 0 2 (-6) (-2) (-1) 0 (-5) 0) (fast 2 1 (-8) (-3) (-2) 0 0 (-6)))
  (fast 2 1 (-4) (-2) (-1) 0 (-3) (-1)) (fast 3 1 (-8) (-3) (-2) (-2) (-3) (-4))) (qnode (-2)
  (-5) (fast 1 3 (-2) (-9) (-5) 0 (-1) (-1)) (fast 2 2 (-6) (-7) (-4) (-5) (-3) (-3)) (fast 3 1
  (-6) (-5) (-4) (-1) (-2) (-3)) (fast 2 2 (-4) (-9) (-6) 0 (-1) (-2)))

theorem fivePart31_height : fivePart31.height ≤ 5 := by
  unfold fivePart31
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart31_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-3))
    (a : Unit) :
    ¬ fivePart31.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart31
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart32 : Strat (Fin 2) Unit :=
  qnode 0 (-1) (qnode 4 (-1) (qnode 6 (-1) (qnode 7 (-1) (fast 1 1 7 (-2) 0 (-1) 8 8) (.done ())
  (.done ()) (fast 1 1 6 (-3) 0 (-2) 0 7)) (fast 1 2 4 (-3) 0 (-1) 0 0) (fast 0 2 5 (-2) 0 (-1) 5
  0) (fast 2 1 4 (-3) 0 (-2) 0 6)) (fast 2 2 0 (-3) 0 (-1) 0 0) (fast 2 1 0 (-2) 0 (-1) 3 1)
  (fast 3 1 0 (-3) 0 (-2) 0 4)) (qnode (-4) (-1) (fast 2 2 (-4) (-3) (-1) 0 0 0) (qnode (-6) (-1)
  (fast 1 2 (-6) (-3) (-1) 0 0 0) (qnode (-7) (-1) (.done ()) (fast 1 1 (-9) (-2) (-1) 0 (-8)
  (-8)) (.done ()) (fast 1 1 (-8) (-3) (-2) 0 0 (-7))) (fast 0 2 (-6) (-2) (-1) 0 (-5) 0) (fast 2
  1 (-8) (-3) (-2) 0 0 (-6))) (fast 2 1 (-4) (-2) (-1) 0 (-3) (-1)) (fast 3 1 (-8) (-3) (-2) 0 0
  (-4))) (.done ()) (fast 4 1 (-8) (-3) (-2) (-2) 0 0)

theorem fivePart32_height : fivePart32.height ≤ 5 := by
  unfold fivePart32
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first
    | exact fast_height_le _ (by norm_num)
    | simp [Strat.height]

theorem fivePart32_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffLo d (-3) 0)
    (a : Unit) :
    ¬ fivePart32.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart32
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `fiveRefuter`. -/
noncomputable def fivePart33 : Strat (Fin 2) Unit :=
  qnode 0 (-5) (qnode 2 (-5) (fast 2 2 2 (-7) (-5) (-4) 3 0) (fast 1 3 0 (-9) (-5) (-5) 1 0)
  (fast 3 1 (-2) (-5) 0 (-4) 2 0) (fast 2 2 0 (-9) (-5) (-6) 1 2)) (qnode (-2) (-5) (fast 1 3
  (-2) (-9) (-5) (-5) (-1) 0) (fast 2 2 (-6) (-7) (-4) (-5) (-3) 0) (fast 3 1 (-6) (-5) (-4) 0
  (-2) 0) (fast 2 2 (-4) (-9) (-6) (-5) (-1) (-2))) (fast 4 1 (-8) (-5) (-2) (-2) 0 0) (qnode 0
  (-7) (fast 2 2 0 (-9) (-7) (-6) 1 0) (fast 2 2 (-4) (-9) (-6) (-7) (-1) 0) (fast 3 1 (-4) (-7)
  (-6) (-6) 0 0) (fast 2 2 (-2) (-10) (-8) (-8) 0 0))

theorem fivePart33_height : fivePart33.height ≤ 5 := by
  unfold fivePart33
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by norm_num)

theorem fivePart33_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-3) 0)
    (a : Unit) :
    ¬ fivePart33.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fivePart33
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (by unfold Corners; norm_num)
                (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- The refuting tree for demands at most `5`. -/
noncomputable def fiveRefuter : Strat (Fin 2) Unit :=
  qnode 0 0 (qnode 3 0 fivePart00 fivePart01 fivePart02 fivePart03) (qnode (-3) 0 fivePart10
  fivePart11 fivePart12 fivePart13) (qnode 0 3 fivePart20 fivePart21 fivePart22 fivePart23)
  (qnode 0 (-3) fivePart30 fivePart31 fivePart32 fivePart33)

/-- The tree asks at most `7` queries on every branch. -/
theorem fiveRefuter_height : fiveRefuter.height ≤ 7 := by
  unfold fiveRefuter
  refine qnode_height _ _ _ _ _ _ 6 ?_ ?_ ?_ ?_
  · refine qnode_height _ _ _ _ _ _ 5 ?_ ?_ ?_ ?_
    · exact fivePart00_height
    · exact fivePart01_height
    · exact fivePart02_height
    · exact fivePart03_height
  · refine qnode_height _ _ _ _ _ _ 5 ?_ ?_ ?_ ?_
    · exact fivePart10_height
    · exact fivePart11_height
    · exact fivePart12_height
    · exact fivePart13_height
  · refine qnode_height _ _ _ _ _ _ 5 ?_ ?_ ?_ ?_
    · exact fivePart20_height
    · exact fivePart21_height
    · exact fivePart22_height
    · exact fivePart23_height
  · refine qnode_height _ _ _ _ _ _ 5 ?_ ?_ ?_ ?_
    · exact fivePart30_height
    · exact fivePart31_height
    · exact fivePart32_height
    · exact fivePart33_height

/-- **Every infeasible full hypothesis with demands at most `5` is refuted on every branch.** -/
theorem fiveRefuter_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 5)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ fiveRefuter.Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold fiveRefuter
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
      (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · exact fivePart00_no_reach d hd hinf f1 f2 a
    · exact fivePart01_no_reach d hd hinf f1 f2 a
    · exact fivePart02_no_reach d hd hinf f1 f2 a
    · exact fivePart03_no_reach d hd hinf f1 f2 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · exact fivePart10_no_reach d hd hinf f1 f2 a
    · exact fivePart11_no_reach d hd hinf f1 f2 a
    · exact fivePart12_no_reach d hd hinf f1 f2 a
    · exact fivePart13_no_reach d hd hinf f1 f2 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · exact fivePart20_no_reach d hd hinf f1 f2 a
    · exact fivePart21_no_reach d hd hinf f1 f2 a
    · exact fivePart22_no_reach d hd hinf f1 f2 a
    · exact fivePart23_no_reach d hd hinf f1 f2 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · exact fivePart30_no_reach d hd hinf f1 f2 a
    · exact fivePart31_no_reach d hd hinf f1 f2 a
    · exact fivePart32_no_reach d hd hinf f1 f2 a
    · exact fivePart33_no_reach d hd hinf f1 f2 a

end TwoDim

open TwoDim in
/-- **Two coordinates, demands of absolute value at most `5`: `7` queries.** Integer demand
values of absolute value at most `5` on two coordinates. There is a decision tree that asks at
most `7` label vectors on every branch and whose result meets every demand of every hypothesis
that agrees (weak convention) with all answers on the branch. -/
theorem two_dim_five_strategy {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (hrange : ∀ v, |val v| ≤ 5) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := two_dim_strategy_of_refuter 5 fiveRefuter
    (fun d hd hinf a => fiveRefuter_no_reach d (by exact_mod_cast hd) hinf a) val hint
    (by exact_mod_cast hrange)
  exact ⟨S, hS.trans fiveRefuter_height, hc⟩

/-- `two_dim_five_strategy` for the demand values `-R, …, R` of the library, `R ≤ 5`. -/
theorem two_dim_five_strategy_intVal (R : ℕ) (hR : R ≤ 5) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_five_strategy (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  have h3 : (R : ℝ) ≤ 5 := by exact_mod_cast hR
  rw [intVal, abs_le]
  constructor <;> linarith

/-- The same strategy under the preprint's convention (labels constrained also at maximum
surplus zero). -/
theorem two_dim_five_strategy_intVal_nonneg (R : ℕ) (hR : R ≤ 5) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_five_strategy_intVal R hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

/-- **Two coordinates, `R = 5`: exactly `7` queries** (weak convention). Integer demands in
`[-5, 5]`. Some decision tree of height at most `7` returns a point that meets every demand of
every hypothesis that agrees with all answers on its branch, and for every decision tree of
height at most `6` some hypothesis agrees with all answers of a branch whose result misses one
of its demands. -/
theorem two_dim_exact_five :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 5 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 5) p z) x →
        ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 5 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 5) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s :=
  ⟨two_dim_five_strategy_intVal 5 le_rfl,
    fun S hS => two_dim_lower_six_queries 5 (by norm_num) S hS⟩

/-- `two_dim_exact_five` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_five_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 5 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 5) p z) x →
        ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 5 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 5) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s :=
  ⟨two_dim_five_strategy_intVal_nonneg 5 le_rfl,
    fun S hS => two_dim_lower_six_queries_nonneg 5 (by norm_num) S hS⟩

end SPLP
