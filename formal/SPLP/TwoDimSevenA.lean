import Mathlib
import SPLP.TwoDimSix

/-!
# Two coordinates, demands at most `7`: parts of the tree (1 of 5)

Subtrees of the refuting tree `TwoDim.sevenRefuter` of `SPLP/TwoDimSeven.lean`, each with its
height bound and the proof that no branch agrees with an infeasible hypothesis that satisfies
the facts on the path to the subtree. The file is generated (the tree was found by a search,
which is not part of the proof); the statements to read are in `SPLP/TwoDimSeven.lean`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- A subtree of `sevenRefuter` (13 leaves). -/
noncomputable def sevenRefuterPartaaa : Strat (Fin 2) Unit :=
  qnode 9 0 (qnode 11 0 (fast 2 2 10 (-2) 0 0 12 12) (fast 1 3 9 (-4) 0 0 10 10) (fast 2 2 9 0 0
  1 11 10) (fast 2 2 9 (-4) 0 (-1) 10 11)) (fast 1 4 7 (-8) 0 0 6 6) (qnode 9 2 (fast 2 2 9 0 2 1
  9 10) (fast 1 3 7 (-2) 0 2 0 8) (fast 2 2 7 2 0 3 9 8) (fast 3 1 5 0 0 1 9 9)) (qnode 9 (-2)
  (fast 2 2 9 (-4) (-2) (-1) 10 9) (fast 1 3 7 (-6) 0 (-2) 8 0) (fast 3 1 5 (-2) 0 (-1) 9 9)
  (fast 2 2 7 (-6) 0 (-3) 8 9))

theorem sevenRefuterPartaaa_height : (sevenRefuterPartaaa).height ≤ 5 := by
  unfold sevenRefuterPartaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : SideLo d 7 0)
    (a : Unit) : ¬ (sevenRefuterPartaaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (22 leaves). -/
noncomputable def sevenRefuterPartaab : Strat (Fin 2) Unit :=
  qnode 5 0 (fast 1 4 5 (-8) 0 0 6 6) (.done ()) (qnode 5 4 (fast 1 3 5 0 4 0 0 6) (fast 0 3 4
  (-3) 1 4 0 4) (qnode 5 6 (fast 1 2 5 4 6 0 0 6) (fast 0 2 4 3 5 6 0 4) (qnode 5 7 (fast 1 1 5 6
  0 0 6 6) (.done ()) (fast 1 1 4 7 0 8 5 5) (.done ())) (fast 2 1 3 4 0 0 4 5)) (fast 2 2 3 0 0
  0 4 5)) (qnode 5 (-4) (fast 1 3 5 (-8) (-4) 0 6 0) (fast 0 3 4 (-5) (-1) (-4) 4 0) (fast 2 2 3
  (-4) 0 0 5 4) (qnode 5 (-6) (fast 1 2 5 (-8) (-6) 0 6 0) (fast 0 2 4 (-7) (-5) (-6) 4 0) (fast
  2 1 3 (-6) 0 0 5 4) (qnode 5 (-7) (fast 1 1 5 (-8) 0 0 6 6) (.done ()) (.done ()) (fast 1 1 4
  (-9) 0 (-8) 5 5))))

theorem sevenRefuterPartaab_height : (sevenRefuterPartaab).height ≤ 5 := by
  unfold sevenRefuterPartaab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : SideHi d 7 0)
    (a : Unit) : ¬ (sevenRefuterPartaab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaaca : Strat (Fin 2) Unit :=
  qnode 9 2 (fast 2 2 9 0 2 1 0 10) (fast 1 3 7 (-2) 3 2 5 8) (fast 2 2 7 2 3 3 9 8) (fast 3 1 5
  0 0 1 6 9)

theorem sevenRefuterPartaaca_height : (sevenRefuterPartaaca).height ≤ 4 := by
  unfold sevenRefuterPartaaca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaaca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffLo d 0 7) (f4 : SideLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartaaca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaaca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaacb : Strat (Fin 2) Unit :=
  qnode 5 4 (fast 1 3 5 0 4 3 6 6) (fast 0 3 4 (-3) 1 4 0 4) (qnode 5 6 (fast 1 2 5 4 6 0 0 6)
  (fast 0 2 4 3 5 6 0 4) (qnode 5 7 (fast 1 1 5 6 0 0 6 6) (.done ()) (fast 1 1 4 7 0 8 5 5)
  (.done ())) (fast 2 1 3 4 0 0 4 5)) (fast 2 2 3 0 0 3 6 5)

theorem sevenRefuterPartaacb_height : (sevenRefuterPartaacb).height ≤ 4 := by
  unfold sevenRefuterPartaacb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaacb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffLo d 0 7) (f4 : SideHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartaacb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaacb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaacc : Strat (Fin 2) Unit :=
  qnode 6 5 (fast 2 2 6 3 5 4 7 7) (fast 1 3 4 1 0 5 5 5) (fast 2 2 4 5 0 6 6 5) (fast 3 1 2 3 0
  4 7 6)

theorem sevenRefuterPartaacc_height : (sevenRefuterPartaacc).height ≤ 4 := by
  unfold sevenRefuterPartaacc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaacc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffLo d 0 7) (f4 : DiffLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartaacc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaacc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaacd : Strat (Fin 2) Unit :=
  qnode 8 1 (qnode 10 1 (qnode 11 1 (fast 1 1 11 0 0 1 12 12) (.done ()) (fast 1 1 10 1 0 2 11 0)
  (.done ())) (fast 1 2 8 (-1) 0 1 0 0) (fast 2 1 8 1 0 2 10 0) (fast 0 2 9 (-2) 0 1 0 9)) (fast
  2 2 4 (-1) 0 1 6 7) (fast 3 1 4 1 0 2 8 7) (fast 0 2 7 (-2) 0 1 0 7)

theorem sevenRefuterPartaacd_height : (sevenRefuterPartaacd).height ≤ 4 := by
  unfold sevenRefuterPartaacd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaacd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffLo d 0 7) (f4 : DiffHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartaacd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaacd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaada : Strat (Fin 2) Unit :=
  qnode 9 (-2) (fast 2 2 9 (-4) (-2) (-1) 10 0) (fast 1 3 7 (-6) (-3) (-2) 8 5) (fast 3 1 5 (-2)
  0 (-1) 9 6) (fast 2 2 7 (-6) (-3) (-3) 8 9)

theorem sevenRefuterPartaada_height : (sevenRefuterPartaada).height ≤ 4 := by
  unfold sevenRefuterPartaada
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaada_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffHi d 0 7) (f4 : SideLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartaada).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaada
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaadb : Strat (Fin 2) Unit :=
  qnode 5 (-4) (fast 1 3 5 (-8) (-4) (-3) 6 6) (fast 0 3 4 (-5) (-1) (-4) 4 0) (fast 2 2 3 (-4) 0
  (-3) 5 6) (qnode 5 (-6) (fast 1 2 5 (-8) (-6) 0 6 0) (fast 0 2 4 (-7) (-5) (-6) 4 0) (fast 2 1
  3 (-6) 0 0 5 4) (qnode 5 (-7) (fast 1 1 5 (-8) 0 0 6 6) (.done ()) (.done ()) (fast 1 1 4 (-9)
  0 (-8) 5 5)))

theorem sevenRefuterPartaadb_height : (sevenRefuterPartaadb).height ≤ 4 := by
  unfold sevenRefuterPartaadb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaadb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffHi d 0 7) (f4 : SideHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartaadb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaadb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaadc : Strat (Fin 2) Unit :=
  qnode 8 (-1) (qnode 10 (-1) (qnode 11 (-1) (fast 1 1 11 (-2) 0 (-1) 12 12) (.done ()) (.done
  ()) (fast 1 1 10 (-3) 0 (-2) 0 11)) (fast 1 2 8 (-3) 0 (-1) 0 0) (fast 0 2 9 (-2) 0 (-1) 9 0)
  (fast 2 1 8 (-3) 0 (-2) 0 10)) (fast 2 2 4 (-3) 0 (-1) 7 6) (fast 0 2 7 (-2) 0 (-1) 7 0) (fast
  3 1 4 (-3) 0 (-2) 7 8)

theorem sevenRefuterPartaadc_height : (sevenRefuterPartaadc).height ≤ 4 := by
  unfold sevenRefuterPartaadc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaadc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffHi d 0 7) (f4 : DiffLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartaadc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaadc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaadd : Strat (Fin 2) Unit :=
  qnode 6 (-5) (fast 2 2 6 (-7) (-5) (-4) 7 7) (fast 1 3 4 (-9) 0 (-5) 5 5) (fast 3 1 2 (-5) 0
  (-4) 6 7) (fast 2 2 4 (-9) 0 (-6) 5 6)

theorem sevenRefuterPartaadd_height : (sevenRefuterPartaadd).height ≤ 4 := by
  unfold sevenRefuterPartaadd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaadd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : SideLo d 4 0) (f3 : DiffHi d 0 7) (f4 : DiffHi d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartaadd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaadd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartacaa : Strat (Fin 2) Unit :=
  qnode 9 2 (fast 2 2 9 0 2 1 0 10) (fast 1 3 7 (-2) 3 2 0 8) (fast 2 2 7 2 3 3 9 8) (fast 3 1 5
  0 0 1 6 9)

theorem sevenRefuterPartacaa_height : (sevenRefuterPartacaa).height ≤ 4 := by
  unfold sevenRefuterPartacaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartacaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : SideLo d 4 4) (f4 : SideLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartacaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartacaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartacab : Strat (Fin 2) Unit :=
  qnode 5 4 (fast 1 3 5 0 4 3 4 6) (.done ()) (qnode 5 6 (fast 1 2 5 4 6 0 0 6) (fast 0 2 4 3 5 6
  0 4) (qnode 5 7 (fast 1 1 5 6 0 0 6 6) (.done ()) (fast 1 1 4 7 0 8 5 5) (.done ())) (fast 2 1
  3 4 0 0 4 5)) (fast 2 2 3 0 2 3 4 0)

theorem sevenRefuterPartacab_height : (sevenRefuterPartacab).height ≤ 4 := by
  unfold sevenRefuterPartacab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartacab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : SideLo d 4 4) (f4 : SideHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartacab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartacab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartacac : Strat (Fin 2) Unit :=
  qnode 6 5 (fast 2 2 6 3 5 4 7 7) (fast 1 3 4 1 4 5 3 5) (fast 2 2 4 5 0 6 6 5) (fast 3 1 2 3 2
  4 7 6)

theorem sevenRefuterPartacac_height : (sevenRefuterPartacac).height ≤ 4 := by
  unfold sevenRefuterPartacac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartacac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : SideLo d 4 4) (f4 : DiffLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartacac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartacac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartacad : Strat (Fin 2) Unit :=
  qnode 8 1 (qnode 10 1 (qnode 11 1 (fast 1 1 11 0 0 1 12 12) (.done ()) (fast 1 1 10 1 0 2 11 0)
  (.done ())) (fast 1 2 8 (-1) 0 1 0 0) (fast 2 1 8 1 0 2 10 0) (fast 0 2 9 (-2) 0 1 0 9)) (fast
  2 2 4 (-1) 2 1 3 7) (fast 3 1 4 1 2 2 8 7) (fast 2 1 4 0 0 1 5 7)

theorem sevenRefuterPartacad_height : (sevenRefuterPartacad).height ≤ 4 := by
  unfold sevenRefuterPartacad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartacad_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : SideLo d 4 4) (f4 : DiffHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartacad).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartacad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartacca : Strat (Fin 2) Unit :=
  qnode 5 6 (fast 2 2 5 4 6 5 0 6) (fast 1 3 3 2 7 6 2 4) (fast 2 2 3 6 7 7 5 4) (fast 3 1 1 4 3
  5 4 5)

theorem sevenRefuterPartacca_height : (sevenRefuterPartacca).height ≤ 4 := by
  unfold sevenRefuterPartacca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartacca_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : DiffLo d 4 4) (f4 : SideLo d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartacca).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartacca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaccb : Strat (Fin 2) Unit :=
  qnode 1 8 (fast 1 3 1 4 8 7 2 2) (fast 0 3 0 1 5 8 0 0) (qnode 1 10 (fast 1 2 1 8 10 0 0 2)
  (fast 0 2 0 7 9 10 0 0) (qnode 1 11 (fast 1 1 1 10 0 0 2 2) (.done ()) (fast 1 1 0 11 0 12 1 1)
  (.done ())) (fast 2 1 (-1) 8 0 0 0 1)) (fast 2 2 (-1) 4 0 7 2 1)

theorem sevenRefuterPartaccb_height : (sevenRefuterPartaccb).height ≤ 4 := by
  unfold sevenRefuterPartaccb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaccb_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : DiffLo d 4 4) (f4 : SideHi d 3 7)
    (a : Unit) : ¬ (sevenRefuterPartaccb).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaccb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartaccc : Strat (Fin 2) Unit :=
  qnode 2 9 (fast 2 2 2 7 9 8 3 3) (fast 1 3 0 5 0 9 1 1) (fast 2 2 0 9 0 10 2 1) (fast 3 1 (-2)
  7 0 8 3 2)

theorem sevenRefuterPartaccc_height : (sevenRefuterPartaccc).height ≤ 4 := by
  unfold sevenRefuterPartaccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartaccc_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : DiffLo d 4 4) (f4 : DiffLo d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartaccc).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartaccd : Strat (Fin 2) Unit :=
  qnode 4 5 (qnode 6 5 (qnode 7 5 (fast 1 1 7 4 0 5 8 8) (.done ()) (fast 1 1 6 5 0 6 7 0) (.done
  ())) (fast 1 2 4 3 0 5 5 0) (fast 2 1 4 5 0 6 6 0) (fast 0 2 5 2 4 5 0 5)) (fast 2 2 0 3 0 0 2
  3) (fast 3 1 0 5 0 6 4 3) (.done ())

theorem sevenRefuterPartaccd_height : (sevenRefuterPartaccd).height ≤ 4 := by
  unfold sevenRefuterPartaccd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartaccd_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffLo d 0 4) (f3 : DiffLo d 4 4) (f4 : DiffHi d 7 3)
    (a : Unit) : ¬ (sevenRefuterPartaccd).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartaccd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (4 leaves). -/
noncomputable def sevenRefuterPartadaa : Strat (Fin 2) Unit :=
  qnode 9 (-2) (fast 2 2 9 (-4) (-2) (-1) 10 0) (fast 1 3 7 (-6) (-3) (-2) 8 0) (fast 3 1 5 (-2)
  0 (-1) 9 6) (fast 2 2 7 (-6) (-3) (-3) 8 9)

theorem sevenRefuterPartadaa_height : (sevenRefuterPartadaa).height ≤ 4 := by
  unfold sevenRefuterPartadaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem sevenRefuterPartadaa_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : SideLo d 4 (-4)) (f4 : SideLo d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartadaa).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartadaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartadab : Strat (Fin 2) Unit :=
  qnode 5 (-4) (fast 1 3 5 (-8) (-4) (-3) 6 4) (.done ()) (fast 2 2 3 (-4) (-2) (-3) 0 4) (qnode
  5 (-6) (fast 1 2 5 (-8) (-6) 0 6 0) (fast 0 2 4 (-7) (-5) (-6) 4 0) (fast 2 1 3 (-6) 0 0 5 4)
  (qnode 5 (-7) (fast 1 1 5 (-8) 0 0 6 6) (.done ()) (.done ()) (fast 1 1 4 (-9) 0 (-8) 5 5)))

theorem sevenRefuterPartadab_height : (sevenRefuterPartadab).height ≤ 4 := by
  unfold sevenRefuterPartadab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartadab_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : SideLo d 4 (-4)) (f4 : SideHi d 7 (-3))
    (a : Unit) : ¬ (sevenRefuterPartadab).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartadab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

/-- A subtree of `sevenRefuter` (10 leaves). -/
noncomputable def sevenRefuterPartadac : Strat (Fin 2) Unit :=
  qnode 8 (-1) (qnode 10 (-1) (qnode 11 (-1) (fast 1 1 11 (-2) 0 (-1) 12 12) (.done ()) (.done
  ()) (fast 1 1 10 (-3) 0 (-2) 0 11)) (fast 1 2 8 (-3) 0 (-1) 0 0) (fast 0 2 9 (-2) 0 (-1) 9 0)
  (fast 2 1 8 (-3) 0 (-2) 0 10)) (fast 2 2 4 (-3) (-2) (-1) 7 3) (fast 2 1 4 (-2) 0 (-1) 7 5)
  (fast 3 1 4 (-3) (-2) (-2) 7 8)

theorem sevenRefuterPartadac_height : (sevenRefuterPartadac).height ≤ 4 := by
  unfold sevenRefuterPartadac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | exact fast_height_le _ (by omega) | simp [Strat.height]

theorem sevenRefuterPartadac_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d 0 0) (f2 : DiffHi d 0 4) (f3 : SideLo d 4 (-4)) (f4 : DiffLo d (-3) 7)
    (a : Unit) : ¬ (sevenRefuterPartadac).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuterPartadac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals first
    | (refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))
    | (exfalso; simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

end TwoDim

end SPLP
