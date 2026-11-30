import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenE

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (6 of 6)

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
noncomputable def thirteenScaledPartdbbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) ((-4) * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-16) * 2 ^ j)
  ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^
  j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-30) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j)) (fast
  (3 + j) (3 + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j)
  ((-18) * 2 ^ j))

theorem thirteenScaledPartdbbb_height (j : ℕ) : (thirteenScaledPartdbbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdbbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-2)
  * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-20) * 2 ^ j) ((-2) * 2 ^ j)
  (fast (2 + j) (3 + j) ((-20) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-18) * 2 ^
  j) (0 * 2 ^ j)) (qnode ((-22) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j)
  ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-21) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-26) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3
  + j) (1 + j) ((-28) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 *
  2 ^ j) ((-22) * 2 ^ j))) (fast (4 + j) (1 + j) ((-32) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j)
  ((-2) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^
  j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) ((-20) * 2 ^ j))) (fast (5 + j) (1 + j) ((-34)
  * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j)
  (2 + j) ((-24) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) ((-14) * 2 ^ j) ((-16) * 2
  ^ j))

theorem thirteenScaledPartdbbc_height (j : ℕ) : (thirteenScaledPartdbbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdbbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) ((-22) * 2 ^ j)
  ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) *
  2 ^ j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4
  + j) (2 + j) ((-24) * 2 ^ j) ((-10) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j)
  ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) ((-8) *
  2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartdbbd_height (j : ℕ) : (thirteenScaledPartdbbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    SideHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdbda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-16) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-34) * 2 ^ j)
  ((-16) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) ((-14) * 2 ^ j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3
  + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^
  j)) (qnode ((-2) * 2 ^ j) ((-20) * 2 ^ j) (fast (1 + j) (4 + j) ((-2) * 2 ^ j) ((-32) * 2 ^ j)
  ((-20) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) ((-14) * 2 ^ j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (2
  + j) ((-8) * 2 ^ j) ((-20) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))
  (qnode ((-2) * 2 ^ j) ((-22) * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) ((-28) * 2 ^ j)
  ((-22) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j)
  ((-24) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (1 +
  j) ((-8) * 2 ^ j) ((-22) * 2 ^ j) ((-21) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))
  (fast (2 + j) (2 + j) ((-4) * 2 ^ j) ((-26) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  ((-2) * 2 ^ j))))

theorem thirteenScaledPartdbda_height (j : ℕ) : (thirteenScaledPartdbda j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdbdb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^ j)
  ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2
  ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j)
  ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) ((-20) * 2 ^ j) ((-12) * 2 ^ j) ((-14) *
  2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartdbdb_height (j : ℕ) : (thirteenScaledPartdbdb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbdb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbdb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartdbdc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j)
  ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-10) * 2
  ^ j) (fast (2 + j) (3 + j) ((-12) * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-10) * 2 ^ j) (fast (1 + j) (3 + j)
  ((-14) * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (2 + j) ((-18) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2
  ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) *
  2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2
  ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 +
  j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)
  ((-12) * 2 ^ j))) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) *
  2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)
  ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartdbdc_height (j : ℕ) : (thirteenScaledPartdbdc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbdc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbdc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbdc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbdc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartdbdd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) ((-18) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-30) * 2 ^ j)
  ((-18) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^
  j) ((-22) * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j)
  (2 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^
  j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^
  j) ((-4) * 2 ^ j))

theorem thirteenScaledPartdbdd_height (j : ℕ) : (thirteenScaledPartdbdd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartdbdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartdbdd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-8) * 2 ^ j)) (f3 :
    DiffHi d ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartdbdd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartdbdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartddaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-12) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) *
  2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-24) * 2 ^
  j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j)
  ((-12) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (3 * 2 ^ j)) (fast (3 + j) (3 + j) (6 *
  2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartddaa_height (j : ℕ) : (thirteenScaledPartddaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-16) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-16) * 2
  ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-34) * 2 ^ j)
  ((-14) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j)
  ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j)
  ((-20) * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^
  j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0 * 2 ^ j)
  ((-20) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j)
  (0 * 2 ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-22) * 2 ^ j) (fast
  (2 + j) (2 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^
  j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) ((-28) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) (1 * 2 ^ j)
  (2 * 2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^
  j) (0 * 2 ^ j) (2 * 2 ^ j))))

theorem thirteenScaledPartddab_height (j : ℕ) : (thirteenScaledPartddab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-10) * 2 ^ j) (qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (qnode (14 * 2 ^ j)
  ((-10) * 2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-14) *
  2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2
  ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1
  + j) (2 * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j)) (fast
  (3 + j) (2 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (6 * 2 ^ j) (12 * 2
  ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) (4 * 2
  ^ j) (0 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) *
  2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-14) * 2 ^
  j) ((-10) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartddac_height (j : ℕ) : (thirteenScaledPartddac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartddad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) ((-18) * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-22) * 2 ^ j) ((-18) * 2
  ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-30) * 2 ^ j)
  ((-14) * 2 ^ j) ((-18) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j)
  ((-18) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j)
  (0 * 2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartddad_height (j : ℕ) : (thirteenScaledPartddad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-16) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-34) * 2 ^ j)
  ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^
  j) ((-24) * 2 ^ j) ((-14) * 2 ^ j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3
  + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j))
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

theorem thirteenScaledPartddba_height (j : ℕ) : (thirteenScaledPartddba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartddbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^ j)
  ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^
  j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2
  + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^
  j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) ((-20) * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-6)
  * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartddbb_height (j : ℕ) : (thirteenScaledPartddbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-16) * 2 ^ j)
  ((-10) * 2 ^ j) ((-14) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-10) * 2 ^
  j) (fast (2 + j) (3 + j) ((-12) * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-10)
  * 2 ^ j) (0 * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-10) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j)
  (2 + j) ((-18) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^
  j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-14)
  * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-10) * 2
  ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-16) *
  2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j))) (fast
  (5 + j) (1 + j) ((-32) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j)
  (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^
  j) ((-6) * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartddbc_height (j : ℕ) : (thirteenScaledPartddbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartddbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) ((-18) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-30) * 2 ^ j)
  ((-18) * 2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2
  ^ j) ((-22) * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-4) * 2 ^ j) ((-6)
  * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j) ((-4) * 2 ^ j))

theorem thirteenScaledPartddbd_height (j : ℕ) : (thirteenScaledPartddbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-10) * 2 ^ j) (qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (qnode (14 * 2 ^ j)
  ((-10) * 2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-14) *
  2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2
  ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1
  + j) (2 * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j)) (fast
  (3 + j) (2 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (12 * 2
  ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) *
  2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^
  j) ((-10) * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartddca_height (j : ℕ) : (thirteenScaledPartddca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d ((-14) * 2 ^ j) (0 * 2 ^ j)) (f4 : SideLo d (0 * 2 ^ j) ((-10) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddcb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-14) * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-10) * 2 ^ j)
  (fast (2 + j) (3 + j) ((-12) * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-10) *
  2 ^ j) (0 * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-10) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j)
  (2 + j) ((-18) * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^
  j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-14)
  * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-10) * 2
  ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-16) *
  2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (5 +
  j) (1 + j) ((-32) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2
  ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartddcb_height (j : ℕ) : (thirteenScaledPartddcb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartddcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddcb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d ((-14) * 2 ^ j) (0 * 2 ^ j)) (f4 : SideHi d (0 * 2 ^ j) ((-10) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddcb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartddd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) ((-18) * 2 ^ j) (qnode (4 * 2 ^ j) ((-18) * 2 ^ j) (fast (3 + j) (3 + j) (4 *
  2 ^ j) ((-22) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j)
  (4 + j) (0 * 2 ^ j) ((-30) * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j))
  (fast (4 + j) (2 + j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) ((-14) * 2 ^ j) (4 * 2 ^
  j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^
  j) (0 * 2 ^ j) (4 * 2 ^ j))) (qnode ((-4) * 2 ^ j) ((-18) * 2 ^ j) (fast (2 + j) (4 + j) ((-4)
  * 2 ^ j) ((-30) * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 +
  j) (3 + j) ((-12) * 2 ^ j) ((-22) * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) (0 *
  2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-18) * 2 ^ j) ((-16) * 2 ^ j) ((-18) * 2 ^ j)
  ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^
  j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))) (fast (5 + j) (2 + j) ((-20) * 2 ^ j) ((-18) *
  2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (3 + j) ((-8) * 2
  ^ j) ((-26) * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))

theorem thirteenScaledPartddd_height (j : ℕ) : (thirteenScaledPartddd j).height ≤ 2 * j + 7 := by
  unfold thirteenScaledPartddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartddd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d ((-14) * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartddd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
