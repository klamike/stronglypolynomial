import Mathlib
import SPLP.TwoDimSix
import SPLP.TwoDimSevenD

/-!
# Two coordinates, demands at most `7`: parts of the tree (5 of 5)

Subtrees of the refuting tree `TwoDim.sevenRefuter` of `SPLP/TwoDimSeven.lean`, each with its
height bound and the proof that no branch agrees with an infeasible hypothesis that satisfies
the facts on the path to the subtree. The file is generated (the tree was found by a search,
which is not part of the proof); the statements to read are in `SPLP/TwoDimSeven.lean`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdadc : Strat (Fin 2) Unit :=
  qnode 4 (-5) (qnode 6 (-5) (qnode 7 (-5) (fast 1 1 7 (-6) 0 (-5) 8 8) (.done ()) (.done ())
  (fast 1 1 6 (-7) 0 (-6) 0 7)) (fast 1 2 4 (-7) 0 (-5) 0 5) (fast 0 2 5 (-6) (-4) (-5) 5 0)
  (fast 2 1 4 (-7) 0 (-6) 0 6)) (fast 2 2 0 (-7) (-4) 0 3 2) (.done ()) (fast 3 1 0 (-7) (-4)
  (-6) 3 4)

theorem sevenRefuterPartdadc_height : (sevenRefuterPartdadc).height ≤ 4 := by
  unfold sevenRefuterPartdadc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdadc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : DiffHi d (-4) 4) (f4 : DiffLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartdadc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdadc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdadd : Strat (Fin 2) Unit :=
  qnode 2 (-9) (fast 2 2 2 (-11) (-9) (-8) 3 3) (fast 1 3 0 (-13) 0 (-9) 1 1) (fast 3 1 (-2) (-9)
  0 (-8) 2 3) (fast 2 2 0 (-13) 0 (-10) 1 2)

theorem sevenRefuterPartdadd_height : (sevenRefuterPartdadd).height ≤ 4 := by
  unfold sevenRefuterPartdadd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdadd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : DiffHi d (-4) 4) (f4 : DiffHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartdadd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdadd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdbba : Strat (Fin 2) Unit :=
  qnode (-5) (-4) (.done ()) (fast 1 3 (-7) (-8) (-3) (-4) (-6) 0) (fast 2 2 (-7) (-4) (-3) (-2)
  0 0) (qnode (-5) (-6) (fast 0 2 (-5) (-7) (-6) (-5) (-4) 0) (fast 1 2 (-7) (-8) 0 (-6) (-6) 0)
  (fast 2 1 (-7) (-6) 0 0 (-5) (-4)) (qnode (-5) (-7) (.done ()) (fast 1 1 (-7) (-8) 0 0 (-6)
  (-6)) (.done ()) (fast 1 1 (-6) (-9) (-8) 0 (-5) (-5))))

theorem sevenRefuterPartdbba_height : (sevenRefuterPartdbba).height ≤ 4 := by
  unfold sevenRefuterPartdbba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdbba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : SideLo d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartdbba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdbbb : Strat (Fin 2) Unit :=
  qnode (-9) (-2) (fast 1 3 (-9) (-6) (-2) (-3) (-8) 0) (fast 2 2 (-13) (-4) (-1) (-2) (-10) 0)
  (fast 3 1 (-13) (-2) (-1) 0 (-9) (-6)) (fast 2 2 (-11) (-6) (-3) (-3) (-8) (-9))

theorem sevenRefuterPartdbbb_height : (sevenRefuterPartdbbb).height ≤ 4 := by
  unfold sevenRefuterPartdbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdbbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : SideHi d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartdbbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdbbc : Strat (Fin 2) Unit :=
  qnode (-8) (-1) (fast 2 2 (-8) (-3) (-1) (-2) (-7) 0) (qnode (-10) (-1) (fast 1 2 (-10) (-3)
  (-1) 0 0 0) (qnode (-11) (-1) (.done ()) (fast 1 1 (-13) (-2) (-1) 0 (-12) (-12)) (.done ())
  (fast 1 1 (-12) (-3) (-2) 0 0 (-11))) (fast 0 2 (-10) (-2) (-1) 0 (-9) 0) (fast 2 1 (-12) (-3)
  (-2) 0 0 (-10))) (fast 2 1 (-8) (-2) (-1) 0 (-7) (-5)) (fast 3 1 (-12) (-3) (-2) (-2) (-7)
  (-8))

theorem sevenRefuterPartdbbc_height : (sevenRefuterPartdbbc).height ≤ 4 := by
  unfold sevenRefuterPartdbbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdbbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : DiffLo d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartdbbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdbbd : Strat (Fin 2) Unit :=
  qnode (-6) (-5) (fast 1 3 (-6) (-9) (-5) (-4) (-5) (-3)) (fast 2 2 (-10) (-7) (-4) (-5) (-7)
  (-7)) (fast 3 1 (-10) (-5) (-4) (-2) (-6) (-7)) (fast 2 2 (-8) (-9) (-6) 0 (-5) (-6))

theorem sevenRefuterPartdbbd_height : (sevenRefuterPartdbbd).height ≤ 4 := by
  unfold sevenRefuterPartdbbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdbbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : DiffHi d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartdbbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdbda : Strat (Fin 2) Unit :=
  qnode (-1) (-8) (fast 0 3 (-1) (-9) (-8) (-5) 0 0) (fast 1 3 (-3) (-12) (-7) (-8) (-2) (-2))
  (fast 2 2 (-3) (-8) (-7) (-3) (-1) (-2)) (qnode (-1) (-10) (fast 0 2 (-1) (-11) (-10) (-9) 0 0)
  (fast 1 2 (-3) (-12) 0 (-10) (-2) 0) (fast 2 1 (-3) (-10) 0 0 (-1) 0) (qnode (-1) (-11) (.done
  ()) (fast 1 1 (-3) (-12) 0 0 (-2) (-2)) (.done ()) (fast 1 1 (-2) (-13) (-12) 0 (-1) (-1))))

theorem sevenRefuterPartdbda_height : (sevenRefuterPartdbda).height ≤ 4 := by
  unfold sevenRefuterPartdbda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdbda_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : SideLo d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartdbda).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdbdb : Strat (Fin 2) Unit :=
  qnode (-5) (-6) (fast 1 3 (-5) (-10) (-6) (-7) (-4) (-2)) (fast 2 2 (-9) (-8) (-5) (-6) (-6) 0)
  (fast 3 1 (-9) (-6) (-5) (-3) (-5) (-4)) (fast 2 2 (-7) (-10) (-7) (-7) (-4) (-5))

theorem sevenRefuterPartdbdb_height : (sevenRefuterPartdbdb).height ≤ 4 := by
  unfold sevenRefuterPartdbdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdbdb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : SideHi d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartdbdb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdbdc : Strat (Fin 2) Unit :=
  qnode (-4) (-5) (fast 2 2 (-4) (-7) 0 (-4) (-3) (-2)) (qnode (-6) (-5) (fast 1 2 (-6) (-7) (-5)
  0 0 (-5)) (qnode (-7) (-5) (.done ()) (fast 1 1 (-9) (-6) (-5) 0 (-8) (-8)) (.done ()) (fast 1
  1 (-8) (-7) (-6) 0 0 (-7))) (fast 0 2 (-6) (-6) (-5) (-4) (-5) 0) (fast 2 1 (-8) (-7) (-6) 0 0
  (-6))) (.done ()) (fast 3 1 (-8) (-7) (-6) (-4) (-3) (-4))

theorem sevenRefuterPartdbdc_height : (sevenRefuterPartdbdc).height ≤ 4 := by
  unfold sevenRefuterPartdbdc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdbdc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : DiffLo d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartdbdc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbdc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdbdd : Strat (Fin 2) Unit :=
  qnode (-2) (-9) (fast 1 3 (-2) (-13) (-9) 0 (-1) (-1)) (fast 2 2 (-6) (-11) (-8) (-9) (-3)
  (-3)) (fast 3 1 (-6) (-9) (-8) 0 (-2) (-3)) (fast 2 2 (-4) (-13) (-10) 0 (-1) (-2))

theorem sevenRefuterPartdbdd_height : (sevenRefuterPartdbdd).height ≤ 4 := by
  unfold sevenRefuterPartdbdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdbdd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : DiffHi d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartdbdd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdbdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartddaa : Strat (Fin 2) Unit :=
  qnode 5 (-6) (fast 2 2 5 (-8) (-6) (-5) 6 0) (fast 1 3 3 (-10) (-7) (-6) 4 0) (fast 3 1 1 (-6)
  0 (-5) 5 2) (fast 2 2 3 (-10) (-7) (-7) 4 5)

theorem sevenRefuterPartddaa_height : (sevenRefuterPartddaa).height ≤ 4 := by
  unfold sevenRefuterPartddaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartddaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideLo d 0 (-7)) (f4 : SideLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartddaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartddab : Strat (Fin 2) Unit :=
  qnode 1 (-8) (fast 1 3 1 (-12) (-8) (-7) 2 0) (fast 0 2 0 (-9) (-7) (-8) 0 0) (fast 2 2 (-1)
  (-8) (-6) (-7) 1 0) (qnode 1 (-10) (fast 1 2 1 (-12) (-10) 0 2 0) (fast 0 2 0 (-11) (-9) (-10)
  0 0) (fast 2 1 (-1) (-10) 0 0 1 0) (qnode 1 (-11) (fast 1 1 1 (-12) 0 0 2 2) (.done ()) (.done
  ()) (fast 1 1 0 (-13) 0 (-12) 1 1)))

theorem sevenRefuterPartddab_height : (sevenRefuterPartddab).height ≤ 4 := by
  unfold sevenRefuterPartddab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartddab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideLo d 0 (-7)) (f4 : SideHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartddab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartddac : Strat (Fin 2) Unit :=
  qnode 4 (-5) (qnode 6 (-5) (qnode 7 (-5) (fast 1 1 7 (-6) 0 (-5) 8 8) (.done ()) (.done ())
  (fast 1 1 6 (-7) 0 (-6) 0 7)) (fast 1 2 4 (-7) 0 (-5) 0 5) (fast 0 2 5 (-6) (-4) (-5) 5 0)
  (fast 2 1 4 (-7) 0 (-6) 0 6)) (fast 2 2 0 (-7) (-6) (-5) 3 0) (fast 2 1 0 (-6) 0 (-5) 3 1)
  (fast 3 1 0 (-7) (-6) (-6) 3 4)

theorem sevenRefuterPartddac_height : (sevenRefuterPartddac).height ≤ 4 := by
  unfold sevenRefuterPartddac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartddac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideLo d 0 (-7)) (f4 : DiffLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartddac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartddad : Strat (Fin 2) Unit :=
  qnode 2 (-9) (fast 2 2 2 (-11) (-9) (-8) 3 3) (fast 1 3 0 (-13) 0 (-9) 1 1) (fast 3 1 (-2) (-9)
  (-5) (-8) 2 3) (fast 2 2 0 (-13) 0 (-10) 1 2)

theorem sevenRefuterPartddad_height : (sevenRefuterPartddad).height ≤ 4 := by
  unfold sevenRefuterPartddad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartddad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideLo d 0 (-7)) (f4 : DiffHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartddad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartddba : Strat (Fin 2) Unit :=
  qnode (-1) (-8) (fast 0 2 (-1) (-9) (-8) (-7) 0 0) (fast 1 3 (-3) (-12) (-7) (-8) (-2) 0) (fast
  2 2 (-3) (-8) (-7) (-6) (-1) 0) (qnode (-1) (-10) (fast 0 2 (-1) (-11) (-10) (-9) 0 0) (fast 1
  2 (-3) (-12) 0 (-10) (-2) 0) (fast 2 1 (-3) (-10) 0 0 (-1) 0) (qnode (-1) (-11) (.done ())
  (fast 1 1 (-3) (-12) 0 0 (-2) (-2)) (.done ()) (fast 1 1 (-2) (-13) (-12) 0 (-1) (-1))))

theorem sevenRefuterPartddba_height : (sevenRefuterPartddba).height ≤ 4 := by
  unfold sevenRefuterPartddba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartddba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideHi d 0 (-7)) (f4 : SideLo d (-3) (-7))
    (a : Unit) : ¬ (sevenRefuterPartddba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartddbb : Strat (Fin 2) Unit :=
  qnode (-5) (-6) (fast 1 3 (-5) (-10) (-6) (-7) (-4) 0) (fast 2 2 (-9) (-8) (-5) (-6) (-6) 0)
  (fast 3 1 (-9) (-6) (-5) 0 (-5) (-2)) (fast 2 2 (-7) (-10) (-7) (-7) (-4) (-5))

theorem sevenRefuterPartddbb_height : (sevenRefuterPartddbb).height ≤ 4 := by
  unfold sevenRefuterPartddbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartddbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideHi d 0 (-7)) (f4 : SideHi d (-3) (-7))
    (a : Unit) : ¬ (sevenRefuterPartddbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartddbc : Strat (Fin 2) Unit :=
  qnode (-4) (-5) (fast 2 2 (-4) (-7) (-5) (-6) (-3) 0) (qnode (-6) (-5) (fast 1 2 (-6) (-7) (-5)
  0 0 (-5)) (qnode (-7) (-5) (.done ()) (fast 1 1 (-9) (-6) (-5) 0 (-8) (-8)) (.done ()) (fast 1
  1 (-8) (-7) (-6) 0 0 (-7))) (fast 0 2 (-6) (-6) (-5) (-4) (-5) 0) (fast 2 1 (-8) (-7) (-6) 0 0
  (-6))) (fast 2 1 (-4) (-6) (-5) 0 (-3) (-1)) (fast 3 1 (-8) (-7) (-6) (-6) (-3) (-4))

theorem sevenRefuterPartddbc_height : (sevenRefuterPartddbc).height ≤ 4 := by
  unfold sevenRefuterPartddbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartddbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideHi d 0 (-7)) (f4 : DiffLo d (-7) (-3))
    (a : Unit) : ¬ (sevenRefuterPartddbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartddbd : Strat (Fin 2) Unit :=
  qnode (-2) (-9) (fast 1 3 (-2) (-13) (-9) 0 (-1) (-1)) (fast 2 2 (-6) (-11) (-8) (-9) (-3)
  (-3)) (fast 3 1 (-6) (-9) (-8) (-5) (-2) (-3)) (fast 2 2 (-4) (-13) (-10) 0 (-1) (-2))

theorem sevenRefuterPartddbd_height : (sevenRefuterPartddbd).height ≤ 4 := by
  unfold sevenRefuterPartddbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartddbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : SideHi d 0 (-7)) (f4 : DiffHi d (-7) (-3))
    (a : Unit) : ¬ (sevenRefuterPartddbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (22 leaves). -/
noncomputable def sevenRefuterPartddc : Strat (Fin 2) Unit :=
  qnode 0 (-5) (qnode 4 (-5) (qnode 6 (-5) (qnode 7 (-5) (fast 1 1 7 (-6) 0 (-5) 8 8) (.done ())
  (.done ()) (fast 1 1 6 (-7) 0 (-6) 0 7)) (fast 1 2 4 (-7) 0 (-5) 0 5) (fast 0 2 5 (-6) (-4)
  (-5) 5 0) (fast 2 1 4 (-7) 0 (-6) 0 6)) (fast 2 2 0 (-7) 0 (-5) 0 1) (fast 2 1 0 (-6) 0 (-5) 3
  1) (fast 3 1 0 (-7) 0 (-6) 0 4)) (qnode (-4) (-5) (fast 2 2 (-4) (-7) (-5) 0 0 (-1)) (qnode
  (-6) (-5) (fast 1 2 (-6) (-7) (-5) 0 0 (-5)) (qnode (-7) (-5) (.done ()) (fast 1 1 (-9) (-6)
  (-5) 0 (-8) (-8)) (.done ()) (fast 1 1 (-8) (-7) (-6) 0 0 (-7))) (fast 0 2 (-6) (-6) (-5) (-4)
  (-5) 0) (fast 2 1 (-8) (-7) (-6) 0 0 (-6))) (fast 2 1 (-4) (-6) (-5) 0 (-3) (-1)) (fast 3 1
  (-8) (-7) (-6) 0 0 (-4))) (.done ()) (fast 4 1 (-8) (-7) (-6) (-6) 0 0)

theorem sevenRefuterPartddc_height : (sevenRefuterPartddc).height ≤ 5 := by
  unfold sevenRefuterPartddc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartddc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : DiffLo d (-7) 0)
    (a : Unit) : ¬ (sevenRefuterPartddc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (13 leaves). -/
noncomputable def sevenRefuterPartddd : Strat (Fin 2) Unit :=
  qnode 0 (-9) (qnode 2 (-9) (fast 2 2 2 (-11) (-9) (-8) 3 0) (fast 1 3 0 (-13) (-9) (-9) 1 0)
  (fast 3 1 (-2) (-9) 0 (-8) 2 0) (fast 2 2 0 (-13) (-9) (-10) 1 2)) (qnode (-2) (-9) (fast 1 3
  (-2) (-13) (-9) (-9) (-1) 0) (fast 2 2 (-6) (-11) (-8) (-9) (-3) 0) (fast 3 1 (-6) (-9) (-8) 0
  (-2) 0) (fast 2 2 (-4) (-13) (-10) (-9) (-1) (-2))) (fast 4 1 (-8) (-9) (-6) (-6) 0 0) (qnode 0
  (-11) (fast 2 2 0 (-13) (-11) (-10) 1 0) (fast 2 2 (-4) (-13) (-10) (-11) (-1) 0) (fast 3 1
  (-4) (-11) (-10) (-10) 0 0) (fast 2 2 (-2) (-14) (-12) (-12) 0 0))

theorem sevenRefuterPartddd_height : (sevenRefuterPartddd).height ≤ 5 := by
  unfold sevenRefuterPartddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartddd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : DiffHi d (-4) 0) (f3 : DiffHi d (-7) 0)
    (a : Unit) : ¬ (sevenRefuterPartddd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
