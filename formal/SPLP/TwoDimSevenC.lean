import Mathlib
import SPLP.TwoDimSix
import SPLP.TwoDimSevenB

/-!
# Two coordinates, demands at most `7`: parts of the tree (3 of 5)

Subtrees of the refuting tree `TwoDim.sevenRefuter` of `SPLP/TwoDimSeven.lean`, each with its
height bound and the proof that no branch agrees with an infeasible hypothesis that satisfies
the facts on the path to the subtree. The file is generated (the tree was found by a search,
which is not part of the proof); the statements to read are in `SPLP/TwoDimSeven.lean`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbccc : Strat (Fin 2) Unit :=
  qnode (-2) 9 (fast 1 3 (-2) 5 9 0 (-1) (-1)) (fast 2 2 (-6) 7 8 9 (-3) (-3)) (fast 2 2 (-4) 9
  10 0 (-2) (-1)) (fast 3 1 (-6) 7 8 0 (-3) (-2))

theorem sevenRefuterPartbccc_height : (sevenRefuterPartbccc).height ≤ 4 := by
  unfold sevenRefuterPartbccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbccc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : DiffLo d 4 (-4)) (f4 : DiffLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartbccc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbccd : Strat (Fin 2) Unit :=
  qnode (-4) 5 (fast 2 2 (-4) 3 0 0 (-2) (-3)) (qnode (-6) 5 (fast 1 2 (-6) 3 5 0 (-5) 0) (qnode
  (-7) 5 (.done ()) (fast 1 1 (-9) 4 5 0 (-8) (-8)) (fast 1 1 (-8) 5 6 0 (-7) 0) (.done ()))
  (fast 2 1 (-8) 5 6 0 (-6) 0) (fast 0 2 (-6) 2 5 4 0 (-5))) (fast 3 1 (-8) 5 6 0 (-4) (-3))
  (.done ())

theorem sevenRefuterPartbccd_height : (sevenRefuterPartbccd).height ≤ 4 := by
  unfold sevenRefuterPartbccd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbccd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : DiffLo d 4 (-4)) (f4 : DiffHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartbccd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbccd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbdba : Strat (Fin 2) Unit :=
  qnode (-5) (-4) (.done ()) (fast 1 3 (-7) (-8) (-3) (-4) (-6) (-4)) (fast 2 2 (-7) (-4) (-3)
  (-2) 0 (-4)) (qnode (-5) (-6) (fast 0 2 (-5) (-7) (-6) (-5) (-4) 0) (fast 1 2 (-7) (-8) 0 (-6)
  (-6) 0) (fast 2 1 (-7) (-6) 0 0 (-5) (-4)) (qnode (-5) (-7) (.done ()) (fast 1 1 (-7) (-8) 0 0
  (-6) (-6)) (.done ()) (fast 1 1 (-6) (-9) (-8) 0 (-5) (-5))))

theorem sevenRefuterPartbdba_height : (sevenRefuterPartbdba).height ≤ 4 := by
  unfold sevenRefuterPartbdba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbdba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : SideLo d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartbdba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbdba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbdbb : Strat (Fin 2) Unit :=
  qnode (-9) (-2) (fast 1 3 (-9) (-6) (-2) (-3) (-8) 0) (fast 2 2 (-13) (-4) (-1) (-2) (-10) 0)
  (fast 3 1 (-13) (-2) (-1) 0 (-9) (-6)) (fast 2 2 (-11) (-6) (-3) (-3) (-8) (-9))

theorem sevenRefuterPartbdbb_height : (sevenRefuterPartbdbb).height ≤ 4 := by
  unfold sevenRefuterPartbdbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbdbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : SideHi d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartbdbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbdbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbdbc : Strat (Fin 2) Unit :=
  qnode (-8) (-1) (fast 2 2 (-8) (-3) (-1) (-2) (-7) (-3)) (qnode (-10) (-1) (fast 1 2 (-10) (-3)
  (-1) 0 0 0) (qnode (-11) (-1) (.done ()) (fast 1 1 (-13) (-2) (-1) 0 (-12) (-12)) (.done ())
  (fast 1 1 (-12) (-3) (-2) 0 0 (-11))) (fast 0 2 (-10) (-2) (-1) 0 (-9) 0) (fast 2 1 (-12) (-3)
  (-2) 0 0 (-10))) (fast 2 1 (-8) (-2) (-1) 0 (-7) (-5)) (fast 3 1 (-12) (-3) (-2) (-2) (-7)
  (-8))

theorem sevenRefuterPartbdbc_height : (sevenRefuterPartbdbc).height ≤ 4 := by
  unfold sevenRefuterPartbdbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbdbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : DiffLo d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartbdbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbdbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbdbd : Strat (Fin 2) Unit :=
  qnode (-6) (-5) (fast 1 3 (-6) (-9) (-5) (-4) (-5) (-3)) (fast 2 2 (-10) (-7) (-4) (-5) (-7)
  (-7)) (fast 3 1 (-10) (-5) (-4) (-2) (-6) (-7)) (fast 2 2 (-8) (-9) (-6) 0 (-5) (-6))

theorem sevenRefuterPartbdbd_height : (sevenRefuterPartbdbd).height ≤ 4 := by
  unfold sevenRefuterPartbdbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbdbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : SideHi d (-4) (-4)) (f4 : DiffHi d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartbdbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbdbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbdda : Strat (Fin 2) Unit :=
  qnode (-1) (-8) (fast 0 3 (-1) (-9) (-8) (-5) 0 0) (fast 1 3 (-3) (-12) (-7) (-8) (-2) (-2))
  (fast 2 2 (-3) (-8) (-7) 0 (-1) (-2)) (qnode (-1) (-10) (fast 0 2 (-1) (-11) (-10) (-9) 0 0)
  (fast 1 2 (-3) (-12) 0 (-10) (-2) 0) (fast 2 1 (-3) (-10) 0 0 (-1) 0) (qnode (-1) (-11) (.done
  ()) (fast 1 1 (-3) (-12) 0 0 (-2) (-2)) (.done ()) (fast 1 1 (-2) (-13) (-12) 0 (-1) (-1))))

theorem sevenRefuterPartbdda_height : (sevenRefuterPartbdda).height ≤ 4 := by
  unfold sevenRefuterPartbdda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbdda_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : SideLo d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartbdda).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbdda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbddb : Strat (Fin 2) Unit :=
  qnode (-5) (-6) (fast 1 3 (-5) (-10) (-6) (-7) (-4) (-2)) (fast 2 2 (-9) (-8) (-5) (-6) (-6) 0)
  (fast 3 1 (-9) (-6) (-5) (-3) (-5) (-4)) (fast 2 2 (-7) (-10) (-7) (-7) (-4) (-5))

theorem sevenRefuterPartbddb_height : (sevenRefuterPartbddb).height ≤ 4 := by
  unfold sevenRefuterPartbddb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbddb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : SideHi d (-3)
    (-7))
    (a : Unit) : ¬ (sevenRefuterPartbddb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbddb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbddc : Strat (Fin 2) Unit :=
  qnode (-4) (-5) (fast 2 2 (-4) (-7) 0 0 (-3) (-2)) (qnode (-6) (-5) (fast 1 2 (-6) (-7) (-5) 0
  0 (-5)) (qnode (-7) (-5) (.done ()) (fast 1 1 (-9) (-6) (-5) 0 (-8) (-8)) (.done ()) (fast 1 1
  (-8) (-7) (-6) 0 0 (-7))) (fast 0 2 (-6) (-6) (-5) (-4) (-5) 0) (fast 2 1 (-8) (-7) (-6) 0 0
  (-6))) (.done ()) (fast 3 1 (-8) (-7) (-6) 0 (-3) (-4))

theorem sevenRefuterPartbddc_height : (sevenRefuterPartbddc).height ≤ 4 := by
  unfold sevenRefuterPartbddc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbddc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : DiffLo d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartbddc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbddc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbddd : Strat (Fin 2) Unit :=
  qnode (-2) (-9) (fast 1 3 (-2) (-13) (-9) 0 (-1) (-1)) (fast 2 2 (-6) (-11) (-8) (-9) (-3)
  (-3)) (fast 3 1 (-6) (-9) (-8) 0 (-2) (-3)) (fast 2 2 (-4) (-13) (-10) 0 (-1) (-2))

theorem sevenRefuterPartbddd_height : (sevenRefuterPartbddd).height ≤ 4 := by
  unfold sevenRefuterPartbddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbddd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffHi d 0 (-4)) (f3 : DiffHi d (-4) (-4)) (f4 : DiffHi d (-7)
    (-3))
    (a : Unit) : ¬ (sevenRefuterPartbddd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcaaa : Strat (Fin 2) Unit :=
  qnode 9 2 (fast 2 2 9 0 2 1 0 10) (fast 1 3 7 (-2) 3 2 0 8) (fast 2 2 7 2 3 3 9 8) (fast 3 1 5
  0 0 1 6 9)

theorem sevenRefuterPartcaaa_height : (sevenRefuterPartcaaa).height ≤ 4 := by
  unfold sevenRefuterPartcaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcaaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : SideLo d 4 4) (f4 : SideLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartcaaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcaab : Strat (Fin 2) Unit :=
  qnode 5 4 (fast 1 3 5 0 4 3 0 6) (.done ()) (qnode 5 6 (fast 1 2 5 4 6 0 0 6) (fast 0 2 4 3 5 6
  0 4) (qnode 5 7 (fast 1 1 5 6 0 0 6 6) (.done ()) (fast 1 1 4 7 0 8 5 5) (.done ())) (fast 2 1
  3 4 0 0 4 5)) (fast 2 2 3 0 2 3 0 0)

theorem sevenRefuterPartcaab_height : (sevenRefuterPartcaab).height ≤ 4 := by
  unfold sevenRefuterPartcaab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcaab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : SideLo d 4 4) (f4 : SideHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartcaab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcaab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcaac : Strat (Fin 2) Unit :=
  qnode 6 5 (fast 2 2 6 3 5 4 7 7) (fast 1 3 4 1 4 5 3 5) (fast 2 2 4 5 0 6 6 5) (fast 3 1 2 3 2
  4 7 6)

theorem sevenRefuterPartcaac_height : (sevenRefuterPartcaac).height ≤ 4 := by
  unfold sevenRefuterPartcaac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcaac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : SideLo d 4 4) (f4 : DiffLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartcaac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcaac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcaad : Strat (Fin 2) Unit :=
  qnode 8 1 (qnode 10 1 (qnode 11 1 (fast 1 1 11 0 0 1 12 12) (.done ()) (fast 1 1 10 1 0 2 11 0)
  (.done ())) (fast 1 2 8 (-1) 0 1 0 0) (fast 2 1 8 1 0 2 10 0) (fast 0 2 9 (-2) 0 1 0 9)) (fast
  2 2 4 (-1) 2 1 0 7) (fast 3 1 4 1 2 2 8 7) (fast 2 1 4 0 0 1 5 7)

theorem sevenRefuterPartcaad_height : (sevenRefuterPartcaad).height ≤ 4 := by
  unfold sevenRefuterPartcaad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcaad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : SideLo d 4 4) (f4 : DiffHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartcaad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcaad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcaca : Strat (Fin 2) Unit :=
  qnode 5 6 (fast 2 2 5 4 6 5 0 6) (fast 1 3 3 2 7 6 2 4) (fast 2 2 3 6 7 7 5 4) (fast 3 1 1 4 3
  5 4 5)

theorem sevenRefuterPartcaca_height : (sevenRefuterPartcaca).height ≤ 4 := by
  unfold sevenRefuterPartcaca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcaca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : DiffLo d 4 4) (f4 : SideLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartcaca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcaca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcacb : Strat (Fin 2) Unit :=
  qnode 1 8 (fast 1 3 1 4 8 7 2 2) (fast 0 3 0 1 5 8 0 0) (qnode 1 10 (fast 1 2 1 8 10 0 0 2)
  (fast 0 2 0 7 9 10 0 0) (qnode 1 11 (fast 1 1 1 10 0 0 2 2) (.done ()) (fast 1 1 0 11 0 12 1 1)
  (.done ())) (fast 2 1 (-1) 8 0 0 0 1)) (fast 2 2 (-1) 4 3 7 2 1)

theorem sevenRefuterPartcacb_height : (sevenRefuterPartcacb).height ≤ 4 := by
  unfold sevenRefuterPartcacb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcacb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : DiffLo d 4 4) (f4 : SideHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartcacb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcacb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcacc : Strat (Fin 2) Unit :=
  qnode 2 9 (fast 2 2 2 7 9 8 3 3) (fast 1 3 0 5 0 9 1 1) (fast 2 2 0 9 0 10 2 1) (fast 3 1 (-2)
  7 0 8 3 2)

theorem sevenRefuterPartcacc_height : (sevenRefuterPartcacc).height ≤ 4 := by
  unfold sevenRefuterPartcacc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcacc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : DiffLo d 4 4) (f4 : DiffLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartcacc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcacc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcacd : Strat (Fin 2) Unit :=
  qnode 4 5 (qnode 6 5 (qnode 7 5 (fast 1 1 7 4 0 5 8 8) (.done ()) (fast 1 1 6 5 0 6 7 0) (.done
  ())) (fast 1 2 4 3 0 5 5 0) (fast 2 1 4 5 0 6 6 0) (fast 0 2 5 2 4 5 0 5)) (fast 2 2 0 3 4 0 2
  3) (fast 3 1 0 5 4 6 4 3) (.done ())

theorem sevenRefuterPartcacd_height : (sevenRefuterPartcacd).height ≤ 4 := by
  unfold sevenRefuterPartcacd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcacd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideLo d 0 4) (f3 : DiffLo d 4 4) (f4 : DiffHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartcacd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcacd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcbba : Strat (Fin 2) Unit :=
  qnode (-5) 4 (.done ()) (fast 1 3 (-7) 0 3 4 0 (-6)) (qnode (-5) 6 (fast 0 2 (-5) 3 6 5 0 (-4))
  (fast 1 2 (-7) 4 0 6 0 (-6)) (qnode (-5) 7 (.done ()) (fast 1 1 (-7) 6 0 0 (-6) (-6)) (fast 1 1
  (-6) 7 8 0 (-5) (-5)) (.done ())) (fast 2 1 (-7) 4 0 0 (-4) (-5))) (fast 2 2 (-7) 0 3 2 0 0)

theorem sevenRefuterPartcbba_height : (sevenRefuterPartcbba).height ≤ 4 := by
  unfold sevenRefuterPartcbba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcbba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : SideHi d (-4) 4) (f4 : SideLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartcbba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcbbb : Strat (Fin 2) Unit :=
  qnode (-9) 2 (fast 1 3 (-9) (-2) 2 3 0 (-8)) (fast 2 2 (-13) 0 1 2 0 (-10)) (fast 2 2 (-11) 2 3
  3 (-9) (-8)) (fast 3 1 (-13) 0 1 0 (-6) (-9))

theorem sevenRefuterPartcbbb_height : (sevenRefuterPartcbbb).height ≤ 4 := by
  unfold sevenRefuterPartcbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcbbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : SideHi d (-4) 4) (f4 : SideHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartcbbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcbbc : Strat (Fin 2) Unit :=
  qnode (-6) 5 (fast 1 3 (-6) 1 5 4 (-3) (-5)) (fast 2 2 (-10) 3 4 5 (-7) (-7)) (fast 2 2 (-8) 5
  6 0 (-6) (-5)) (fast 3 1 (-10) 3 4 2 (-7) (-6))

theorem sevenRefuterPartcbbc_height : (sevenRefuterPartcbbc).height ≤ 4 := by
  unfold sevenRefuterPartcbbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcbbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : SideHi d (-4) 4) (f4 : DiffLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartcbbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
