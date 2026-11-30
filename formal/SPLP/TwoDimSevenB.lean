import Mathlib
import SPLP.TwoDimSix
import SPLP.TwoDimSevenA

/-!
# Two coordinates, demands at most `7`: parts of the tree (2 of 5)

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
noncomputable def sevenRefuterPartadad : Strat (Fin 2) Unit :=
  qnode 6 (-5) (fast 2 2 6 (-7) (-5) (-4) 7 7) (fast 1 3 4 (-9) (-4) (-5) 5 3) (fast 3 1 2 (-5)
  (-2) (-4) 6 7) (fast 2 2 4 (-9) 0 (-6) 5 6)

theorem sevenRefuterPartadad_height : (sevenRefuterPartadad).height ≤ 4 := by
  unfold sevenRefuterPartadad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartadad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : SideLo d 4 (-4)) (f4 : DiffHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartadad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartadad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartadda : Strat (Fin 2) Unit :=
  qnode 5 (-6) (fast 2 2 5 (-8) (-6) (-5) 6 0) (fast 1 3 3 (-10) (-7) (-6) 4 2) (fast 3 1 1 (-6)
  (-3) (-5) 5 4) (fast 2 2 3 (-10) (-7) (-7) 4 5)

theorem sevenRefuterPartadda_height : (sevenRefuterPartadda).height ≤ 4 := by
  unfold sevenRefuterPartadda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartadda_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : DiffHi d (-4) 4) (f4 : SideLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartadda).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartadda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaddb : Strat (Fin 2) Unit :=
  qnode 1 (-8) (fast 1 3 1 (-12) (-8) (-7) 2 2) (fast 0 3 0 (-9) (-5) (-8) 0 0) (fast 2 2 (-1)
  (-8) 0 (-7) 1 2) (qnode 1 (-10) (fast 1 2 1 (-12) (-10) 0 2 0) (fast 0 2 0 (-11) (-9) (-10) 0
  0) (fast 2 1 (-1) (-10) 0 0 1 0) (qnode 1 (-11) (fast 1 1 1 (-12) 0 0 2 2) (.done ()) (.done
  ()) (fast 1 1 0 (-13) 0 (-12) 1 1)))

theorem sevenRefuterPartaddb_height : (sevenRefuterPartaddb).height ≤ 4 := by
  unfold sevenRefuterPartaddb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaddb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : DiffHi d (-4) 4) (f4 : SideHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartaddb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaddb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaddc : Strat (Fin 2) Unit :=
  qnode 4 (-5) (qnode 6 (-5) (qnode 7 (-5) (fast 1 1 7 (-6) 0 (-5) 8 8) (.done ()) (.done ())
  (fast 1 1 6 (-7) 0 (-6) 0 7)) (fast 1 2 4 (-7) 0 (-5) 0 5) (fast 0 2 5 (-6) (-4) (-5) 5 0)
  (fast 2 1 4 (-7) 0 (-6) 0 6)) (fast 2 2 0 (-7) 0 0 3 2) (.done ()) (fast 3 1 0 (-7) 0 (-6) 3 4)

theorem sevenRefuterPartaddc_height : (sevenRefuterPartaddc).height ≤ 4 := by
  unfold sevenRefuterPartaddc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaddc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : DiffHi d (-4) 4) (f4 : DiffLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartaddc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaddc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaddd : Strat (Fin 2) Unit :=
  qnode 2 (-9) (fast 2 2 2 (-11) (-9) (-8) 3 3) (fast 1 3 0 (-13) 0 (-9) 1 1) (fast 3 1 (-2) (-9)
  0 (-8) 2 3) (fast 2 2 0 (-13) 0 (-10) 1 2)

theorem sevenRefuterPartaddd_height : (sevenRefuterPartaddd).height ≤ 4 := by
  unfold sevenRefuterPartaddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaddd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : DiffHi d (-4) 4) (f4 : DiffHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartaddd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (22 leaves). -/
noncomputable def sevenRefuterPartbba : Strat (Fin 2) Unit :=
  qnode (-5) 0 (.done ()) (fast 1 4 (-7) (-8) 0 0 (-6) (-6)) (qnode (-5) 4 (fast 0 3 (-5) (-3) 4
  1 0 (-4)) (fast 1 3 (-7) 0 0 4 0 (-6)) (qnode (-5) 6 (fast 0 2 (-5) 3 6 5 0 (-4)) (fast 1 2
  (-7) 4 0 6 0 (-6)) (qnode (-5) 7 (.done ()) (fast 1 1 (-7) 6 0 0 (-6) (-6)) (fast 1 1 (-6) 7 8
  0 (-5) (-5)) (.done ())) (fast 2 1 (-7) 4 0 0 (-4) (-5))) (fast 2 2 (-7) 0 0 0 (-4) (-5)))
  (qnode (-5) (-4) (fast 0 3 (-5) (-5) (-4) (-1) (-4) 0) (fast 1 3 (-7) (-8) 0 (-4) (-6) 0) (fast
  2 2 (-7) (-4) 0 0 (-5) (-4)) (qnode (-5) (-6) (fast 0 2 (-5) (-7) (-6) (-5) (-4) 0) (fast 1 2
  (-7) (-8) 0 (-6) (-6) 0) (fast 2 1 (-7) (-6) 0 0 (-5) (-4)) (qnode (-5) (-7) (.done ()) (fast 1
  1 (-7) (-8) 0 0 (-6) (-6)) (.done ()) (fast 1 1 (-6) (-9) (-8) 0 (-5) (-5)))))

theorem sevenRefuterPartbba_height : (sevenRefuterPartbba).height ≤ 5 := by
  unfold sevenRefuterPartbba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : SideLo d (-7) 0)
    (a : Unit) : ¬ (sevenRefuterPartbba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (13 leaves). -/
noncomputable def sevenRefuterPartbbb : Strat (Fin 2) Unit :=
  qnode (-9) 0 (fast 1 4 (-9) (-8) 0 0 (-6) (-6)) (qnode (-11) 0 (fast 1 3 (-11) (-4) 0 0 (-10)
  (-10)) (fast 2 2 (-14) (-2) 0 0 (-12) (-12)) (fast 2 2 (-13) 0 1 0 (-11) (-10)) (fast 2 2 (-13)
  (-4) (-1) 0 (-10) (-11))) (qnode (-9) 2 (fast 1 3 (-9) (-2) 2 0 0 (-8)) (fast 2 2 (-13) 0 1 2
  (-9) (-10)) (fast 2 2 (-11) 2 3 0 (-9) (-8)) (fast 3 1 (-13) 0 1 0 (-9) (-9))) (qnode (-9) (-2)
  (fast 1 3 (-9) (-6) (-2) 0 (-8) 0) (fast 2 2 (-13) (-4) (-1) (-2) (-10) (-9)) (fast 3 1 (-13)
  (-2) (-1) 0 (-9) (-9)) (fast 2 2 (-11) (-6) (-3) 0 (-8) (-9)))

theorem sevenRefuterPartbbb_height : (sevenRefuterPartbbb).height ≤ 5 := by
  unfold sevenRefuterPartbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : SideHi d (-7) 0)
    (a : Unit) : ¬ (sevenRefuterPartbbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbbca : Strat (Fin 2) Unit :=
  qnode (-5) 4 (fast 0 3 (-5) (-3) 4 1 0 (-4)) (fast 1 3 (-7) 0 3 4 (-6) (-6)) (qnode (-5) 6
  (fast 0 2 (-5) 3 6 5 0 (-4)) (fast 1 2 (-7) 4 0 6 0 (-6)) (qnode (-5) 7 (.done ()) (fast 1 1
  (-7) 6 0 0 (-6) (-6)) (fast 1 1 (-6) 7 8 0 (-5) (-5)) (.done ())) (fast 2 1 (-7) 4 0 0 (-4)
  (-5))) (fast 2 2 (-7) 0 3 0 (-6) (-5))

theorem sevenRefuterPartbbca_height : (sevenRefuterPartbbca).height ≤ 4 := by
  unfold sevenRefuterPartbbca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbbca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffLo d 0 (-7)) (f4 : SideLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartbbca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbbcb : Strat (Fin 2) Unit :=
  qnode (-9) 2 (fast 1 3 (-9) (-2) 2 3 (-5) (-8)) (fast 2 2 (-13) 0 1 2 0 (-10)) (fast 2 2 (-11)
  2 3 3 (-9) (-8)) (fast 3 1 (-13) 0 1 0 (-6) (-9))

theorem sevenRefuterPartbbcb_height : (sevenRefuterPartbbcb).height ≤ 4 := by
  unfold sevenRefuterPartbbcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbbcb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffLo d 0 (-7)) (f4 : SideHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartbbcb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbbcc : Strat (Fin 2) Unit :=
  qnode (-6) 5 (fast 1 3 (-6) 1 5 0 (-5) (-5)) (fast 2 2 (-10) 3 4 5 (-7) (-7)) (fast 2 2 (-8) 5
  6 0 (-6) (-5)) (fast 3 1 (-10) 3 4 0 (-7) (-6))

theorem sevenRefuterPartbbcc_height : (sevenRefuterPartbbcc).height ≤ 4 := by
  unfold sevenRefuterPartbbcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbbcc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffLo d 0 (-7)) (f4 : DiffLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartbbcc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbbcd : Strat (Fin 2) Unit :=
  qnode (-8) 1 (fast 2 2 (-8) (-1) 1 0 (-6) (-7)) (qnode (-10) 1 (fast 1 2 (-10) (-1) 1 0 0 0)
  (qnode (-11) 1 (.done ()) (fast 1 1 (-13) 0 1 0 (-12) (-12)) (fast 1 1 (-12) 1 2 0 (-11) 0)
  (.done ())) (fast 2 1 (-12) 1 2 0 (-10) 0) (fast 0 2 (-10) (-2) 1 0 0 (-9))) (fast 3 1 (-12) 1
  2 0 (-8) (-7)) (fast 0 2 (-8) (-2) 1 0 0 (-7))

theorem sevenRefuterPartbbcd_height : (sevenRefuterPartbbcd).height ≤ 4 := by
  unfold sevenRefuterPartbbcd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbbcd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffLo d 0 (-7)) (f4 : DiffHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartbbcd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbcd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbbda : Strat (Fin 2) Unit :=
  qnode (-5) (-4) (fast 0 3 (-5) (-5) (-4) (-1) (-4) 0) (fast 1 3 (-7) (-8) (-3) (-4) (-6) (-6))
  (fast 2 2 (-7) (-4) (-3) 0 (-5) (-6)) (qnode (-5) (-6) (fast 0 2 (-5) (-7) (-6) (-5) (-4) 0)
  (fast 1 2 (-7) (-8) 0 (-6) (-6) 0) (fast 2 1 (-7) (-6) 0 0 (-5) (-4)) (qnode (-5) (-7) (.done
  ()) (fast 1 1 (-7) (-8) 0 0 (-6) (-6)) (.done ()) (fast 1 1 (-6) (-9) (-8) 0 (-5) (-5))))

theorem sevenRefuterPartbbda_height : (sevenRefuterPartbbda).height ≤ 4 := by
  unfold sevenRefuterPartbbda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbbda_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffHi d 0 (-7)) (f4 : SideLo d (-7) (-3))
    (a : Unit) : ¬ (sevenRefuterPartbbda).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbbdb : Strat (Fin 2) Unit :=
  qnode (-9) (-2) (fast 1 3 (-9) (-6) (-2) (-3) (-8) (-5)) (fast 2 2 (-13) (-4) (-1) (-2) (-10)
  0) (fast 3 1 (-13) (-2) (-1) 0 (-9) (-6)) (fast 2 2 (-11) (-6) (-3) (-3) (-8) (-9))

theorem sevenRefuterPartbbdb_height : (sevenRefuterPartbbdb).height ≤ 4 := by
  unfold sevenRefuterPartbbdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbbdb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffHi d 0 (-7)) (f4 : SideHi d (-7) (-3))
    (a : Unit) : ¬ (sevenRefuterPartbbdb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbbdc : Strat (Fin 2) Unit :=
  qnode (-8) (-1) (fast 2 2 (-8) (-3) (-1) 0 (-7) (-6)) (qnode (-10) (-1) (fast 1 2 (-10) (-3)
  (-1) 0 0 0) (qnode (-11) (-1) (.done ()) (fast 1 1 (-13) (-2) (-1) 0 (-12) (-12)) (.done ())
  (fast 1 1 (-12) (-3) (-2) 0 0 (-11))) (fast 0 2 (-10) (-2) (-1) 0 (-9) 0) (fast 2 1 (-12) (-3)
  (-2) 0 0 (-10))) (fast 0 2 (-8) (-2) (-1) 0 (-7) 0) (fast 3 1 (-12) (-3) (-2) 0 (-7) (-8))

theorem sevenRefuterPartbbdc_height : (sevenRefuterPartbbdc).height ≤ 4 := by
  unfold sevenRefuterPartbbdc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbbdc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffHi d 0 (-7)) (f4 : DiffLo d (-3) (-7))
    (a : Unit) : ¬ (sevenRefuterPartbbdc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbdc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbbdd : Strat (Fin 2) Unit :=
  qnode (-6) (-5) (fast 1 3 (-6) (-9) (-5) 0 (-5) (-5)) (fast 2 2 (-10) (-7) (-4) (-5) (-7) (-7))
  (fast 3 1 (-10) (-5) (-4) 0 (-6) (-7)) (fast 2 2 (-8) (-9) (-6) 0 (-5) (-6))

theorem sevenRefuterPartbbdd_height : (sevenRefuterPartbbdd).height ≤ 4 := by
  unfold sevenRefuterPartbbdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbbdd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : SideHi d (-4) 0) (f3 : DiffHi d 0 (-7)) (f4 : DiffHi d (-3) (-7))
    (a : Unit) : ¬ (sevenRefuterPartbbdd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbbdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbcba : Strat (Fin 2) Unit :=
  qnode (-5) 4 (.done ()) (fast 1 3 (-7) 0 3 4 (-4) (-6)) (qnode (-5) 6 (fast 0 2 (-5) 3 6 5 0
  (-4)) (fast 1 2 (-7) 4 0 6 0 (-6)) (qnode (-5) 7 (.done ()) (fast 1 1 (-7) 6 0 0 (-6) (-6))
  (fast 1 1 (-6) 7 8 0 (-5) (-5)) (.done ())) (fast 2 1 (-7) 4 0 0 (-4) (-5))) (fast 2 2 (-7) 0 3
  2 (-4) 0)

theorem sevenRefuterPartbcba_height : (sevenRefuterPartbcba).height ≤ 4 := by
  unfold sevenRefuterPartbcba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbcba_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : SideHi d (-4) 4) (f4 : SideLo d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartbcba).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbcba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbcbb : Strat (Fin 2) Unit :=
  qnode (-9) 2 (fast 1 3 (-9) (-2) 2 3 0 (-8)) (fast 2 2 (-13) 0 1 2 0 (-10)) (fast 2 2 (-11) 2 3
  3 (-9) (-8)) (fast 3 1 (-13) 0 1 0 (-6) (-9))

theorem sevenRefuterPartbcbb_height : (sevenRefuterPartbcbb).height ≤ 4 := by
  unfold sevenRefuterPartbcbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbcbb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : SideHi d (-4) 4) (f4 : SideHi d (-7) 3)
    (a : Unit) : ¬ (sevenRefuterPartbcbb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbcbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbcbc : Strat (Fin 2) Unit :=
  qnode (-6) 5 (fast 1 3 (-6) 1 5 4 (-3) (-5)) (fast 2 2 (-10) 3 4 5 (-7) (-7)) (fast 2 2 (-8) 5
  6 0 (-6) (-5)) (fast 3 1 (-10) 3 4 2 (-7) (-6))

theorem sevenRefuterPartbcbc_height : (sevenRefuterPartbcbc).height ≤ 4 := by
  unfold sevenRefuterPartbcbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbcbc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : SideHi d (-4) 4) (f4 : DiffLo d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartbcbc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbcbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbcbd : Strat (Fin 2) Unit :=
  qnode (-8) 1 (fast 2 2 (-8) (-1) 1 2 (-3) (-7)) (qnode (-10) 1 (fast 1 2 (-10) (-1) 1 0 0 0)
  (qnode (-11) 1 (.done ()) (fast 1 1 (-13) 0 1 0 (-12) (-12)) (fast 1 1 (-12) 1 2 0 (-11) 0)
  (.done ())) (fast 2 1 (-12) 1 2 0 (-10) 0) (fast 0 2 (-10) (-2) 1 0 0 (-9))) (fast 3 1 (-12) 1
  2 2 (-8) (-7)) (fast 2 1 (-8) 0 1 0 (-5) (-7))

theorem sevenRefuterPartbcbd_height : (sevenRefuterPartbcbd).height ≤ 4 := by
  unfold sevenRefuterPartbcbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbcbd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : SideHi d (-4) 4) (f4 : DiffHi d 3 (-7))
    (a : Unit) : ¬ (sevenRefuterPartbcbd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbcbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartbcca : Strat (Fin 2) Unit :=
  qnode (-1) 8 (fast 0 3 (-1) 1 8 5 0 0) (fast 1 3 (-3) 4 7 8 (-2) (-2)) (qnode (-1) 10 (fast 0 2
  (-1) 7 10 9 0 0) (fast 1 2 (-3) 8 0 10 0 (-2)) (qnode (-1) 11 (.done ()) (fast 1 1 (-3) 10 0 0
  (-2) (-2)) (fast 1 1 (-2) 11 12 0 (-1) (-1)) (.done ())) (fast 2 1 (-3) 8 0 0 0 (-1))) (fast 2
  2 (-3) 4 7 0 (-2) (-1))

theorem sevenRefuterPartbcca_height : (sevenRefuterPartbcca).height ≤ 4 := by
  unfold sevenRefuterPartbcca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartbcca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : DiffLo d 4 (-4)) (f4 : SideLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartbcca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbcca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartbccb : Strat (Fin 2) Unit :=
  qnode (-5) 6 (fast 1 3 (-5) 2 6 7 (-2) (-4)) (fast 2 2 (-9) 4 5 6 0 (-6)) (fast 2 2 (-7) 6 7 7
  (-5) (-4)) (fast 3 1 (-9) 4 5 3 (-4) (-5))

theorem sevenRefuterPartbccb_height : (sevenRefuterPartbccb).height ≤ 4 := by
  unfold sevenRefuterPartbccb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartbccb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d 0 0) (f2 : DiffLo d 0 (-4)) (f3 : DiffLo d 4 (-4)) (f4 : SideHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartbccb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartbccb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
