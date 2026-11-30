import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenB

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (3 of 6)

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

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbdc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-2)
  * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j)) (qnode ((-20) * 2 ^ j) ((-2) * 2 ^ j)
  (fast (2 + j) (3 + j) ((-20) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-18) * 2 ^
  j) (0 * 2 ^ j)) (qnode ((-22) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j)
  ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-21) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-26) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3
  + j) (1 + j) ((-28) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 *
  2 ^ j) ((-22) * 2 ^ j))) (fast (4 + j) (1 + j) ((-32) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j)
  ((-2) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^
  j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) ((-20) * 2 ^ j))) (fast (5 + j) (1 + j) ((-34)
  * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-16) * 2
  ^ j))

theorem thirteenScaledPartbbdc_height (j : ℕ) : (thirteenScaledPartbbdc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbdc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbdc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbdc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbdc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbbdd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) ((-22) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) * 2 ^
  j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-24) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) ((-14) *
  2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-8)
  * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartbbdd_height (j : ℕ) : (thirteenScaledPartbbdd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbdd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbdd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbcba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (8 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^ j) (0 * 2 ^
  j) (6 * 2 ^ j) (8 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (12 * 2 ^ j)
  (fast (1 + j) (4 + j) ((-10) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j) ((-9) * 2 ^ j) ((-8)
  * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j) ((-10) * 2
  ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  (10 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-14) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2
  + j) (2 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j)) (fast (3 + j) (1 + j) ((-16) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j))) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)
  (8 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartbcba_height (j : ℕ) : (thirteenScaledPartbcba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbcba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbcba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbcba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbcba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbcbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) (4 * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^
  j) (6 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-22) * 2 ^ j) (4 *
  2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (2 + j) ((-30) *
  2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j))

theorem thirteenScaledPartbcbb_height (j : ℕ) : (thirteenScaledPartbcbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbcbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbcbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbcbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbcbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbcbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^
  j) (8 * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) * 2 ^ j) (6 * 2 ^ j)
  (6 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-24) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartbcbc_height (j : ℕ) : (thirteenScaledPartbcbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbcbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbcbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbcbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbcbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbcbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (6 * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j)) (qnode ((-20) * 2 ^ j) (2 * 2 ^ j) (fast (2 + j)
  (3 + j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))
  (qnode ((-22) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-26) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-28) * 2 ^ j)
  (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j))) (fast (3 + j) (2 + j) ((-24)
  * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (1
  + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-20) * 2 ^ j))) (fast (4
  + j) (2 + j) ((-24) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^
  j)) (fast (5 + j) (1 + j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) ((-8) * 2 ^ j)
  ((-16) * 2 ^ j))

theorem thirteenScaledPartbcbd_height (j : ℕ) : (thirteenScaledPartbcbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbcbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbcbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbcbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbcbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbcca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (16 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) (16 * 2 ^
  j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (8 * 2 ^ j) (14
  * 2 ^ j) (16 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (20 * 2 ^ j) (fast
  (1 + j) (4 + j) ((-2) * 2 ^ j) (10 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^
  j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j) ((-2) * 2 ^ j)
  ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (22 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (18 * 2
  ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j)
  (20 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-4) * 2 ^ j) (22 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j)
  (1 + j) ((-8) * 2 ^ j) (20 * 2 ^ j) (21 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (2 + j) ((-8) * 2 ^ j) (16 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j))) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2
  ^ j) ((-2) * 2 ^ j))

theorem thirteenScaledPartbcca_height (j : ℕ) : (thirteenScaledPartbcca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbcca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbcca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbcca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbcca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbccb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) (4 * 2 ^ j) (12 * 2 ^
  j) (14 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (8 * 2 ^
  j) (8 * 2 ^ j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^
  j) (12 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-22) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartbccb_height (j : ℕ) : (thirteenScaledPartbccb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbccb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbccb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbccb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbccb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbccc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) (18 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (10 * 2 ^ j) (18 * 2 ^
  j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (14 * 2 ^ j)
  (14 * 2 ^ j) (18 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j)
  (18 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16)
  * 2 ^ j) (14 * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j))

theorem thirteenScaledPartbccc_height (j : ℕ) : (thirteenScaledPartbccc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbccc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbccc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbccd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)
  (0 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (3
  + j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j))
  (qnode ((-14) * 2 ^ j) (10 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (8 * 2 ^ j) (8 *
  2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2
  ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^
  j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j)
  ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4
  + j) (1 + j) ((-24) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^
  j))) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j)
  ((-6) * 2 ^ j)) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (0 * 2 ^ j) ((-8)
  * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartbccd_height (j : ℕ) : (thirteenScaledPartbccd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbccd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbccd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffLo d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbccd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbccd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbdba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j)
  (3 + j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2
  ^ j)) (qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^
  j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (3 + j) ((-14)
  * 2 ^ j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast
  (3 + j) (2 + j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  ((-20) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (2 +
  j) ((-14) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))
  (fast (3 + j) (1 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^
  j) ((-10) * 2 ^ j)) (fast (2 + j) (2 + j) ((-12) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 *
  2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j))))

theorem thirteenScaledPartbdba_height (j : ℕ) : (thirteenScaledPartbdba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbdba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbdba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbdba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbdba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbdbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) ((-4) * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-16) * 2 ^ j)
  ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^
  j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-30) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j)) (fast
  (3 + j) (3 + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j)
  ((-18) * 2 ^ j))

theorem thirteenScaledPartbdbb_height (j : ℕ) : (thirteenScaledPartbdbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbdbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbdbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbdbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbdbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbdbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-2)
  * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-20) * 2 ^ j) ((-2) * 2 ^ j)
  (fast (2 + j) (3 + j) ((-20) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-18) * 2 ^
  j) (0 * 2 ^ j)) (qnode ((-22) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j)
  ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-21) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-26) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3
  + j) (1 + j) ((-28) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 *
  2 ^ j) ((-22) * 2 ^ j))) (fast (4 + j) (1 + j) ((-32) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j)
  ((-2) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^
  j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) ((-20) * 2 ^ j))) (fast (5 + j) (1 + j) ((-34)
  * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j) ((-16)
  * 2 ^ j))

theorem thirteenScaledPartbdbc_height (j : ℕ) : (thirteenScaledPartbdbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbdbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbdbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbdbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbdbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbdbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) ((-22) * 2 ^ j)
  ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) *
  2 ^ j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4
  + j) (2 + j) ((-24) * 2 ^ j) ((-10) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j)
  ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) ((-8) *
  2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartbdbd_height (j : ℕ) : (thirteenScaledPartbdbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbdbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbdbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbdbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbdbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbdda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-16) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-34) * 2 ^ j)
  ((-16) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) ((-14) * 2 ^ j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3
  + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j))
  (qnode ((-2) * 2 ^ j) ((-20) * 2 ^ j) (fast (1 + j) (4 + j) ((-2) * 2 ^ j) ((-32) * 2 ^ j)
  ((-20) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) ((-14) * 2 ^ j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (2
  + j) ((-8) * 2 ^ j) ((-20) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))
  (qnode ((-2) * 2 ^ j) ((-22) * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) ((-28) * 2 ^ j)
  ((-22) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (1 +
  j) ((-8) * 2 ^ j) ((-22) * 2 ^ j) ((-21) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))
  (fast (2 + j) (2 + j) ((-4) * 2 ^ j) ((-26) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  ((-2) * 2 ^ j))))

theorem thirteenScaledPartbdda_height (j : ℕ) : (thirteenScaledPartbdda j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbdda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbdda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbdda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbdda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbddb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^ j)
  ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2
  ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j)
  ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) ((-20) * 2 ^ j) ((-12) * 2 ^ j) ((-14) *
  2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartbddb_height (j : ℕ) : (thirteenScaledPartbddb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbddb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbddb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbddb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbddb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbddc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-10) * 2 ^
  j) (fast (2 + j) (3 + j) ((-12) * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-10)
  * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-10) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) *
  2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 +
  j) (2 + j) ((-18) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (0 *
  2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)
  ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^
  j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-10) *
  2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (2 + j)
  ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^
  j))) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2
  ^ j) ((-8) * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) (0 *
  2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartbddc_height (j : ℕ) : (thirteenScaledPartbddc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbddc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbddc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbddc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbddc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbddd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) ((-18) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-30) * 2 ^ j)
  ((-18) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^
  j) ((-22) * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j)
  (2 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^
  j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^
  j) ((-4) * 2 ^ j))

theorem thirteenScaledPartbddd_height (j : ℕ) : (thirteenScaledPartbddd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbddd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbddd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
