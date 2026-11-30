import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenD

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (5 of 6)

Subtrees of the refuting tree `TwoDim.thirteenScaled` of
`SPLP/TwoDimScaledThirteen.lean`, each with its height bound and the proof that no branch agrees
with an infeasible hypothesis that satisfies the facts on the path to the subtree. The file is
generated (the tree was found by a search, which is not part of the proof); the statements to
read are in `SPLP/TwoDimScaledThirteen.lean`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartccac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) (18 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j) (14
  * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)
  (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^
  j) (18 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (14 * 2 ^ j) (10
  * 2 ^ j) (14 * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartccac_height (j : ℕ) : (thirteenScaledPartccac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (10 * 2 ^ j) (qnode (12 * 2 ^ j) (10 * 2 ^ j) (qnode (14 * 2 ^ j) (10 * 2 ^
  j) (fast (2 + j) (2 + j) (14 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)
  (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (11 * 2 ^
  j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 *
  2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)
  (12 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)
  (0 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) (6 * 2 ^ j) (14 * 2 ^ j) (10 * 2 ^
  j) (0 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j) (10 * 2
  ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8
  * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartccad_height (j : ℕ) : (thirteenScaledPartccad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (16 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) (16 * 2 ^
  j) (14 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (8 * 2 ^ j)
  (14 * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (20 * 2 ^ j) (fast
  (1 + j) (4 + j) ((-2) * 2 ^ j) (10 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^
  j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j) ((-2) * 2 ^ j)
  ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (22 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (18 * 2
  ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j)
  (20 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-4) * 2 ^ j) (22 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j)
  (1 + j) ((-8) * 2 ^ j) (20 * 2 ^ j) (21 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (2 + j) ((-8) * 2 ^ j) (16 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j))) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^
  j) ((-2) * 2 ^ j))

theorem thirteenScaledPartccba_height (j : ℕ) : (thirteenScaledPartccba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartccbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) (4 * 2 ^ j) (12 * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (8 * 2 ^ j)
  (8 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) (12
  * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j) ((-22)
  * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartccbb_height (j : ℕ) : (thirteenScaledPartccbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartccbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) (18 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (10 * 2 ^ j) (18 * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14
  * 2 ^ j) (18 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (18 *
  2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^
  j) (14 * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j))

theorem thirteenScaledPartccbc_height (j : ℕ) : (thirteenScaledPartccbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)
  (14 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (3 +
  j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (qnode
  ((-14) * 2 ^ j) (10 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j)
  (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) (8
  * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) *
  2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (1
  + j) ((-24) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast
  (4 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2
  ^ j)) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)
  ((-8) * 2 ^ j))

theorem thirteenScaledPartccbd_height (j : ℕ) : (thirteenScaledPartccbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) (18 * 2 ^ j) (qnode (4 * 2 ^ j) (18 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^
  j) (14 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2
  ^ j) (10 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 *
  2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-4) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))) (qnode ((-4) *
  2 ^ j) (18 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (10 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j)
  (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (18 *
  2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^
  j) (18 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (14 * 2 ^ j)
  (16 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))) (fast (4 + j) (3 + j) ((-8) * 2 ^ j) (18
  * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (2 + j) ((-20) * 2 ^
  j) (14 * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))

theorem thirteenScaledPartccc_height (j : ℕ) : (thirteenScaledPartccc j).height ≤ 2 * j + 7 := by
  unfold thirteenScaledPartccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (14 * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (10 * 2 ^ j) (qnode (12 * 2 ^ j) (10 * 2 ^ j) (qnode (14 * 2 ^ j) (10 * 2 ^
  j) (fast (2 + j) (2 + j) (14 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)
  (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (11 * 2 ^
  j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)
  (12 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)
  (0 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^
  j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2
  ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8
  * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartccda_height (j : ℕ) : (thirteenScaledPartccda j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (14 * 2 ^ j) (0 * 2 ^ j)) (f4 : SideLo d (0 * 2 ^ j) (10 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccdb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)
  (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (3 + j)
  ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode ((-14) *
  2 ^ j) (10 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)
  (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j) (10 * 2
  ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) (8 * 2 ^ j)
  (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j)
  ((-24) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (4 +
  j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j))
  (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-8) *
  2 ^ j))

theorem thirteenScaledPartccdb_height (j : ℕ) : (thirteenScaledPartccdb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccdb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (14 * 2 ^ j) (0 * 2 ^ j)) (f4 : SideHi d (0 * 2 ^ j) (10 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccdb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdaaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^
  j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-4) * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j)
  ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (11 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2
  ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartdaaa_height (j : ℕ) : (thirteenScaledPartdaaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdaaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdaaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdaab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2
  ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) ((-8) * 2 ^ j) (9 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) ((-8)
  * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-12) * 2
  ^ j) (fast (2 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) (10 * 2
  ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j) (8 * 2 ^ j) ((-24) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2
  ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (2 + j) (6 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)
  ((-6) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2
  + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast
  (1 + j) (3 + j) (8 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^
  j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10
  * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (10 * 2 ^ j))))

theorem thirteenScaledPartdaab_height (j : ℕ) : (thirteenScaledPartdaab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdaab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdaab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdaab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdaab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdaac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) ((-2) * 2 ^ j) (qnode (20 * 2 ^ j) ((-2) * 2 ^ j) (qnode (22 * 2 ^ j) ((-2)
  * 2 ^ j) (fast (2 + j) (2 + j) (22 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (21 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (22 * 2 ^ j) (19 * 2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j)
  ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (16 *
  2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j)
  (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j))
  (fast (5 + j) (1 + j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (16 * 2 ^ j) (0
  * 2 ^ j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (14 *
  2 ^ j) (16 * 2 ^ j))

theorem thirteenScaledPartdaac_height (j : ℕ) : (thirteenScaledPartdaac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdaac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdaac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdaac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdaac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdaad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) ((-14) * 2 ^ j) ((-10) *
  2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) ((-22) * 2 ^
  j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j)
  ((-10) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j)
  (8 * 2 ^ j) ((-18) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartdaad_height (j : ℕ) : (thirteenScaledPartdaad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdaad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdaad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdaad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdaad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdada (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-12) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) *
  2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-24) * 2 ^
  j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j)
  ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j)
  (6 * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartdada_height (j : ℕ) : (thirteenScaledPartdada j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdada
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdada_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdada j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdada
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdadb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-16) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-16) * 2
  ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-34) * 2 ^ j)
  ((-8) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j)
  ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (qnode (2 * 2 ^ j)
  ((-20) * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^
  j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0 * 2 ^ j)
  ((-20) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j)
  (0 * 2 ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-22) * 2 ^ j) (fast
  (2 + j) (2 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^
  j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) ((-28) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) (1 * 2 ^ j)
  (2 * 2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^
  j) (0 * 2 ^ j) (2 * 2 ^ j))))

theorem thirteenScaledPartdadb_height (j : ℕ) : (thirteenScaledPartdadb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdadb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdadb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdadb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdadb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdadc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-10) * 2 ^ j) (qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (qnode (14 * 2 ^ j)
  ((-10) * 2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-14) *
  2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2
  ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (1
  + j) (2 * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j)) (fast
  (3 + j) (2 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (6 * 2 ^ j) (12 * 2
  ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (4 * 2
  ^ j) (8 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) *
  2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-8) * 2 ^
  j) ((-10) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartdadc_height (j : ℕ) : (thirteenScaledPartdadc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdadc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdadc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdadc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdadc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdadd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) ((-18) * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-22) * 2 ^ j) ((-18) * 2
  ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-30) * 2 ^ j)
  (0 * 2 ^ j) ((-18) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j)
  ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (0 *
  2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartdadd_height (j : ℕ) : (thirteenScaledPartdadd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdadd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdadd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdadd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdadd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdbba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-9) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^ j)
  ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 +
  j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j))
  (qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^ j)
  ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2
  ^ j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 +
  j) (2 + j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  ((-20) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (2 +
  j) ((-14) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))
  (fast (3 + j) (1 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^
  j) ((-10) * 2 ^ j)) (fast (2 + j) (2 + j) ((-12) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 *
  2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j))))

theorem thirteenScaledPartdbba_height (j : ℕ) : (thirteenScaledPartdbba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
