import Mathlib
import SPLP.TwoDimSix
import SPLP.TwoDimSevenC

/-!
# Two coordinates, demands at most `7`: parts of the tree (4 of 5)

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
noncomputable def sevenRefuterPartcbbd : Strat (Fin 2) Unit :=
  qnode (-8) 1 (fast 2 2 (-8) (-1) 1 2 0 (-7)) (qnode (-10) 1 (fast 1 2 (-10) (-1) 1 0 0 0)
  (qnode (-11) 1 (.done ()) (fast 1 1 (-13) 0 1 0 (-12) (-12)) (fast 1 1 (-12) 1 2 0 (-11) 0)
  (.done ())) (fast 2 1 (-12) 1 2 0 (-10) 0) (fast 0 2 (-10) (-2) 1 0 0 (-9))) (fast 3 1 (-12) 1
  2 2 (-8) (-7)) (fast 2 1 (-8) 0 1 0 (-5) (-7))

theorem sevenRefuterPartcbbd_height : (sevenRefuterPartcbbd).height ≤ 4 := by
  unfold sevenRefuterPartcbbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcbbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : SideHi d (-4) 4) (f4 : DiffHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartcbbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcbca : Strat (Fin 2) Unit :=
  qnode (-1) 8 (fast 0 3 (-1) 1 8 5 0 0) (fast 1 3 (-3) 4 7 8 (-2) (-2)) (qnode (-1) 10 (fast 0 2
  (-1) 7 10 9 0 0) (fast 1 2 (-3) 8 0 10 0 (-2)) (qnode (-1) 11 (.done ()) (fast 1 1 (-3) 10 0 0
  (-2) (-2)) (fast 1 1 (-2) 11 12 0 (-1) (-1)) (.done ())) (fast 2 1 (-3) 8 0 0 0 (-1))) (fast 2
  2 (-3) 4 7 3 (-2) (-1))

theorem sevenRefuterPartcbca_height : (sevenRefuterPartcbca).height ≤ 4 := by
  unfold sevenRefuterPartcbca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcbca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : DiffLo d 4 (-4)) (f4 : SideLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartcbca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcbcb : Strat (Fin 2) Unit :=
  qnode (-5) 6 (fast 1 3 (-5) 2 6 7 (-2) (-4)) (fast 2 2 (-9) 4 5 6 0 (-6)) (fast 2 2 (-7) 6 7 7
  (-5) (-4)) (fast 3 1 (-9) 4 5 3 (-4) (-5))

theorem sevenRefuterPartcbcb_height : (sevenRefuterPartcbcb).height ≤ 4 := by
  unfold sevenRefuterPartcbcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcbcb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : DiffLo d 4 (-4)) (f4 : SideHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartcbcb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartcbcc : Strat (Fin 2) Unit :=
  qnode (-2) 9 (fast 1 3 (-2) 5 9 0 (-1) (-1)) (fast 2 2 (-6) 7 8 9 (-3) (-3)) (fast 2 2 (-4) 9
  10 0 (-2) (-1)) (fast 3 1 (-6) 7 8 0 (-3) (-2))

theorem sevenRefuterPartcbcc_height : (sevenRefuterPartcbcc).height ≤ 4 := by
  unfold sevenRefuterPartcbcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartcbcc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : DiffLo d 4 (-4)) (f4 : DiffLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartcbcc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartcbcd : Strat (Fin 2) Unit :=
  qnode (-4) 5 (fast 2 2 (-4) 3 0 4 (-2) (-3)) (qnode (-6) 5 (fast 1 2 (-6) 3 5 0 (-5) 0) (qnode
  (-7) 5 (.done ()) (fast 1 1 (-9) 4 5 0 (-8) (-8)) (fast 1 1 (-8) 5 6 0 (-7) 0) (.done ()))
  (fast 2 1 (-8) 5 6 0 (-6) 0) (fast 0 2 (-6) 2 5 4 0 (-5))) (fast 3 1 (-8) 5 6 4 (-4) (-3))
  (.done ())

theorem sevenRefuterPartcbcd_height : (sevenRefuterPartcbcd).height ≤ 4 := by
  unfold sevenRefuterPartcbcd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartcbcd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : SideHi d 0 4) (f3 : DiffLo d 4 (-4)) (f4 : DiffHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartcbcd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartcbcd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartccaa : Strat (Fin 2) Unit :=
  qnode 5 6 (fast 2 2 5 4 6 5 0 6) (fast 1 3 3 2 7 6 0 4) (fast 2 2 3 6 7 7 5 4) (fast 3 1 1 4 0
  5 2 5)

theorem sevenRefuterPartccaa_height : (sevenRefuterPartccaa).height ≤ 4 := by
  unfold sevenRefuterPartccaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartccaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideLo d 0 7) (f4 : SideLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartccaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartccab : Strat (Fin 2) Unit :=
  qnode 1 8 (fast 1 3 1 4 8 7 0 2) (fast 0 2 0 5 7 8 0 0) (qnode 1 10 (fast 1 2 1 8 10 0 0 2)
  (fast 0 2 0 7 9 10 0 0) (qnode 1 11 (fast 1 1 1 10 0 0 2 2) (.done ()) (fast 1 1 0 11 0 12 1 1)
  (.done ())) (fast 2 1 (-1) 8 0 0 0 1)) (fast 2 2 (-1) 4 6 7 0 1)

theorem sevenRefuterPartccab_height : (sevenRefuterPartccab).height ≤ 4 := by
  unfold sevenRefuterPartccab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartccab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideLo d 0 7) (f4 : SideHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartccab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartccac : Strat (Fin 2) Unit :=
  qnode 2 9 (fast 2 2 2 7 9 8 3 3) (fast 1 3 0 5 0 9 1 1) (fast 2 2 0 9 0 10 2 1) (fast 3 1 (-2)
  7 5 8 3 2)

theorem sevenRefuterPartccac_height : (sevenRefuterPartccac).height ≤ 4 := by
  unfold sevenRefuterPartccac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartccac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideLo d 0 7) (f4 : DiffLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartccac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartccad : Strat (Fin 2) Unit :=
  qnode 4 5 (qnode 6 5 (qnode 7 5 (fast 1 1 7 4 0 5 8 8) (.done ()) (fast 1 1 6 5 0 6 7 0) (.done
  ())) (fast 1 2 4 3 0 5 5 0) (fast 2 1 4 5 0 6 6 0) (fast 0 2 5 2 4 5 0 5)) (fast 2 2 0 3 6 5 0
  3) (fast 3 1 0 5 6 6 4 3) (fast 2 1 0 4 0 5 1 3)

theorem sevenRefuterPartccad_height : (sevenRefuterPartccad).height ≤ 4 := by
  unfold sevenRefuterPartccad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartccad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideLo d 0 7) (f4 : DiffHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartccad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartccba : Strat (Fin 2) Unit :=
  qnode (-1) 8 (fast 0 2 (-1) 5 8 7 0 0) (fast 1 3 (-3) 4 7 8 0 (-2)) (qnode (-1) 10 (fast 0 2
  (-1) 7 10 9 0 0) (fast 1 2 (-3) 8 0 10 0 (-2)) (qnode (-1) 11 (.done ()) (fast 1 1 (-3) 10 0 0
  (-2) (-2)) (fast 1 1 (-2) 11 12 0 (-1) (-1)) (.done ())) (fast 2 1 (-3) 8 0 0 0 (-1))) (fast 2
  2 (-3) 4 7 6 0 (-1))

theorem sevenRefuterPartccba_height : (sevenRefuterPartccba).height ≤ 4 := by
  unfold sevenRefuterPartccba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartccba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideHi d 0 7) (f4 : SideLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartccba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartccbb : Strat (Fin 2) Unit :=
  qnode (-5) 6 (fast 1 3 (-5) 2 6 7 0 (-4)) (fast 2 2 (-9) 4 5 6 0 (-6)) (fast 2 2 (-7) 6 7 7
  (-5) (-4)) (fast 3 1 (-9) 4 5 0 (-2) (-5))

theorem sevenRefuterPartccbb_height : (sevenRefuterPartccbb).height ≤ 4 := by
  unfold sevenRefuterPartccbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartccbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideHi d 0 7) (f4 : SideHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartccbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartccbc : Strat (Fin 2) Unit :=
  qnode (-2) 9 (fast 1 3 (-2) 5 9 0 (-1) (-1)) (fast 2 2 (-6) 7 8 9 (-3) (-3)) (fast 2 2 (-4) 9
  10 0 (-2) (-1)) (fast 3 1 (-6) 7 8 5 (-3) (-2))

theorem sevenRefuterPartccbc_height : (sevenRefuterPartccbc).height ≤ 4 := by
  unfold sevenRefuterPartccbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartccbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideHi d 0 7) (f4 : DiffLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartccbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartccbd : Strat (Fin 2) Unit :=
  qnode (-4) 5 (fast 2 2 (-4) 3 5 6 0 (-3)) (qnode (-6) 5 (fast 1 2 (-6) 3 5 0 (-5) 0) (qnode
  (-7) 5 (.done ()) (fast 1 1 (-9) 4 5 0 (-8) (-8)) (fast 1 1 (-8) 5 6 0 (-7) 0) (.done ()))
  (fast 2 1 (-8) 5 6 0 (-6) 0) (fast 0 2 (-6) 2 5 4 0 (-5))) (fast 3 1 (-8) 5 6 6 (-4) (-3))
  (fast 2 1 (-4) 4 5 0 (-1) (-3))

theorem sevenRefuterPartccbd_height : (sevenRefuterPartccbd).height ≤ 4 := by
  unfold sevenRefuterPartccbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartccbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : SideHi d 0 7) (f4 : DiffHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartccbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (13 leaves). -/
noncomputable def sevenRefuterPartccc : Strat (Fin 2) Unit :=
  qnode 0 9 (qnode 2 9 (fast 2 2 2 7 9 8 0 3) (fast 1 3 0 5 9 9 0 1) (fast 2 2 0 9 9 10 2 1)
  (fast 3 1 (-2) 7 0 8 0 2)) (qnode (-2) 9 (fast 1 3 (-2) 5 9 9 0 (-1)) (fast 2 2 (-6) 7 8 9 0
  (-3)) (fast 2 2 (-4) 9 10 9 (-2) (-1)) (fast 3 1 (-6) 7 8 0 0 (-2))) (qnode 0 11 (fast 2 2 0 9
  11 10 0 1) (fast 2 2 (-4) 9 10 11 0 (-1)) (fast 2 2 (-2) 10 12 12 0 0) (fast 3 1 (-4) 9 10 10 0
  0)) (fast 4 1 (-8) 7 6 6 0 0)

theorem sevenRefuterPartccc_height : (sevenRefuterPartccc).height ≤ 5 := by
  unfold sevenRefuterPartccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartccc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : DiffLo d 7 0)
    (a : Unit) : ¬ (sevenRefuterPartccc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (22 leaves). -/
noncomputable def sevenRefuterPartccd : Strat (Fin 2) Unit :=
  qnode 0 5 (qnode 4 5 (qnode 6 5 (qnode 7 5 (fast 1 1 7 4 0 5 8 8) (.done ()) (fast 1 1 6 5 0 6
  7 0) (.done ())) (fast 1 2 4 3 0 5 5 0) (fast 2 1 4 5 0 6 6 0) (fast 0 2 5 2 4 5 0 5)) (fast 2
  2 0 3 0 5 1 0) (fast 3 1 0 5 0 6 4 0) (fast 2 1 0 4 0 5 1 3)) (qnode (-4) 5 (fast 2 2 (-4) 3 5
  0 (-1) 0) (qnode (-6) 5 (fast 1 2 (-6) 3 5 0 (-5) 0) (qnode (-7) 5 (.done ()) (fast 1 1 (-9) 4
  5 0 (-8) (-8)) (fast 1 1 (-8) 5 6 0 (-7) 0) (.done ())) (fast 2 1 (-8) 5 6 0 (-6) 0) (fast 0 2
  (-6) 2 5 4 0 (-5))) (fast 3 1 (-8) 5 6 0 (-4) 0) (fast 2 1 (-4) 4 5 0 (-1) (-3))) (fast 4 1
  (-8) 5 6 6 0 0) (.done ())

theorem sevenRefuterPartccd_height : (sevenRefuterPartccd).height ≤ 5 := by
  unfold sevenRefuterPartccd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartccd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d 0 0) (f2 : DiffLo d 4 0) (f3 : DiffHi d 7 0)
    (a : Unit) : ¬ (sevenRefuterPartccd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartccd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdaaa : Strat (Fin 2) Unit :=
  qnode 9 (-2) (fast 2 2 9 (-4) (-2) (-1) 10 0) (fast 1 3 7 (-6) (-3) (-2) 8 0) (fast 3 1 5 (-2)
  0 (-1) 9 6) (fast 2 2 7 (-6) (-3) (-3) 8 9)

theorem sevenRefuterPartdaaa_height : (sevenRefuterPartdaaa).height ≤ 4 := by
  unfold sevenRefuterPartdaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdaaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : SideLo d 4 (-4)) (f4 : SideLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartdaaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdaab : Strat (Fin 2) Unit :=
  qnode 5 (-4) (fast 1 3 5 (-8) (-4) (-3) 6 0) (.done ()) (fast 2 2 3 (-4) (-2) (-3) 0 0) (qnode
  5 (-6) (fast 1 2 5 (-8) (-6) 0 6 0) (fast 0 2 4 (-7) (-5) (-6) 4 0) (fast 2 1 3 (-6) 0 0 5 4)
  (qnode 5 (-7) (fast 1 1 5 (-8) 0 0 6 6) (.done ()) (.done ()) (fast 1 1 4 (-9) 0 (-8) 5 5)))

theorem sevenRefuterPartdaab_height : (sevenRefuterPartdaab).height ≤ 4 := by
  unfold sevenRefuterPartdaab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdaab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : SideLo d 4 (-4)) (f4 : SideHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartdaab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdaab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdaac : Strat (Fin 2) Unit :=
  qnode 8 (-1) (qnode 10 (-1) (qnode 11 (-1) (fast 1 1 11 (-2) 0 (-1) 12 12) (.done ()) (.done
  ()) (fast 1 1 10 (-3) 0 (-2) 0 11)) (fast 1 2 8 (-3) 0 (-1) 0 0) (fast 0 2 9 (-2) 0 (-1) 9 0)
  (fast 2 1 8 (-3) 0 (-2) 0 10)) (fast 2 2 4 (-3) (-2) (-1) 7 0) (fast 2 1 4 (-2) 0 (-1) 7 5)
  (fast 3 1 4 (-3) (-2) (-2) 7 8)

theorem sevenRefuterPartdaac_height : (sevenRefuterPartdaac).height ≤ 4 := by
  unfold sevenRefuterPartdaac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdaac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : SideLo d 4 (-4)) (f4 : DiffLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartdaac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdaac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdaad : Strat (Fin 2) Unit :=
  qnode 6 (-5) (fast 2 2 6 (-7) (-5) (-4) 7 7) (fast 1 3 4 (-9) (-4) (-5) 5 3) (fast 3 1 2 (-5)
  (-2) (-4) 6 7) (fast 2 2 4 (-9) 0 (-6) 5 6)

theorem sevenRefuterPartdaad_height : (sevenRefuterPartdaad).height ≤ 4 := by
  unfold sevenRefuterPartdaad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdaad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : SideLo d 4 (-4)) (f4 : DiffHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartdaad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdaad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartdada : Strat (Fin 2) Unit :=
  qnode 5 (-6) (fast 2 2 5 (-8) (-6) (-5) 6 0) (fast 1 3 3 (-10) (-7) (-6) 4 2) (fast 3 1 1 (-6)
  (-3) (-5) 5 4) (fast 2 2 3 (-10) (-7) (-7) 4 5)

theorem sevenRefuterPartdada_height : (sevenRefuterPartdada).height ≤ 4 := by
  unfold sevenRefuterPartdada
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartdada_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : DiffHi d (-4) 4) (f4 : SideLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartdada).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdada
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartdadb : Strat (Fin 2) Unit :=
  qnode 1 (-8) (fast 1 3 1 (-12) (-8) (-7) 2 2) (fast 0 3 0 (-9) (-5) (-8) 0 0) (fast 2 2 (-1)
  (-8) (-3) (-7) 1 2) (qnode 1 (-10) (fast 1 2 1 (-12) (-10) 0 2 0) (fast 0 2 0 (-11) (-9) (-10)
  0 0) (fast 2 1 (-1) (-10) 0 0 1 0) (qnode 1 (-11) (fast 1 1 1 (-12) 0 0 2 2) (.done ()) (.done
  ()) (fast 1 1 0 (-13) 0 (-12) 1 1)))

theorem sevenRefuterPartdadb_height : (sevenRefuterPartdadb).height ≤ 4 := by
  unfold sevenRefuterPartdadb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartdadb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d 0 0) (f2 : SideLo d 0 (-4)) (f3 : DiffHi d (-4) 4) (f4 : SideHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartdadb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartdadb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

end TwoDim

end SPLP
