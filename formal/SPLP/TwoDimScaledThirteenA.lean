import Mathlib
import SPLP.TwoDimScale

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (1 of 6)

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
noncomputable def thirteenScaledPartaaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) (0 * 2 ^ j) (fast (3 + j) (4 + j) (18 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (5 + j) (14 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^
  j) (0 * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j)) (qnode (18 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j)
  (18 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (4 +
  j) (14 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j)
  (3 + j) (14 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j)) (fast (4 +
  j) (2 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j))) (qnode
  (18 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) (0
  * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^
  j) ((-4) * 2 ^ j) (16 * 2 ^ j) (18 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j) ((-4) * 2 ^ j)
  (0 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (18 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2 ^ j) ((-12) *
  2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j)))

theorem thirteenScaledPartaaa_height (j : ℕ) : (thirteenScaledPartaaa j).height ≤ 2 * j + 7 := by
  unfold thirteenScaledPartaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (14 * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaabc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (0 *
  2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)
  (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (10
  * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j)
  (8 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j)
  (14 * 2 ^ j) (fast (2 + j) (2 + j) (10 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j)) (fast (1 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (9 * 2
  ^ j) (8 * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (10 *
  2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (2 + j) (6 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (3 + j) (6 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^
  j) (10 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartaabc_height (j : ℕ) : (thirteenScaledPartaabc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaabc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaabc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (14 * 2 ^ j) (0 * 2 ^ j)) (f4 : DiffLo d (0 * 2 ^ j) (10 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaabc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaabc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaabd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2
  ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-32) * 2 ^ j)
  (0 * 2 ^ j) ((-8) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) ((-8) *
  2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-12) * 2 ^ j)
  (fast (2 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10
  * 2 ^ j)) (fast (1 + j) (4 + j) (8 * 2 ^ j) ((-24) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) (9 * 2
  ^ j) (10 * 2 ^ j)) (fast (3 + j) (2 + j) (6 * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2 + j) (10 * 2 ^
  j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (3 + j)
  (8 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j)
  (1 + j) (6 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (2
  + j) (2 + j) (8 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^
  j))))

theorem thirteenScaledPartaabd_height (j : ℕ) : (thirteenScaledPartaabd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaabd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaabd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (14 * 2 ^ j) (0 * 2 ^ j)) (f4 : DiffHi d (0 * 2 ^ j) (10 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaabd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaabd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaaca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^
  j) (4 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartaaca_height (j : ℕ) : (thirteenScaledPartaaca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaaca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaaca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaaca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaaca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaacb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 *
  2 ^ j) (14 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)
  (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (10
  * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j)
  (8 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j)
  (14 * 2 ^ j) (fast (2 + j) (2 + j) (10 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j)) (fast (1 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (9 * 2
  ^ j) (8 * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (10 *
  2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (2 + j) (6 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (3 + j) (6 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^
  j) (14 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartaacb_height (j : ℕ) : (thirteenScaledPartaacb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaacb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaacb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaacb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaacb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaacc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (6
  * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)
  (10 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^
  j) (10 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j) (6 * 2 ^ j) (0 * 2
  ^ j) (6 * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartaacc_height (j : ℕ) : (thirteenScaledPartaacc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaacc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaacc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaacc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaacc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaacd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) (2 * 2 ^ j) (qnode (20 * 2 ^ j) (2 * 2 ^ j) (qnode (22 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (22 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (19 * 2 ^ j)
  (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j)) (fast (3 + j) (2 + j) (16 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (20 *
  2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (2 * 2
  ^ j) (16 * 2 ^ j) (14 * 2 ^ j)) (fast (5 + j) (1 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0
  * 2 ^ j) (14 * 2 ^ j) (16 * 2 ^ j))

theorem thirteenScaledPartaacd_height (j : ℕ) : (thirteenScaledPartaacd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaacd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaacd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaacd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaacd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaada (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^
  j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-4) * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j)
  ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2
  ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartaada_height (j : ℕ) : (thirteenScaledPartaada j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaada
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaada_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaada j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaada
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaadb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2
  ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-32) * 2 ^
  j) (0 * 2 ^ j) ((-8) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) ((-8)
  * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-12) * 2 ^
  j) (fast (2 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j)) (fast (1 + j) (4 + j) (8 * 2 ^ j) ((-24) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j)
  (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (2 + j) (6 * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) ((-6) *
  2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2 + j) (10
  * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j)
  (3 + j) (8 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast
  (3 + j) (1 + j) (6 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j))
  (fast (2 + j) (2 + j) (8 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^ j) (10 *
  2 ^ j))))

theorem thirteenScaledPartaadb_height (j : ℕ) : (thirteenScaledPartaadb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaadb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaadb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaadb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaadb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaadc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) ((-2) * 2 ^ j) (qnode (20 * 2 ^ j) ((-2) * 2 ^ j) (qnode (22 * 2 ^ j) ((-2)
  * 2 ^ j) (fast (2 + j) (2 + j) (22 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (21 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (22 * 2 ^ j) (19 * 2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j)
  ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (16 *
  2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j)
  (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast
  (5 + j) (1 + j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^
  j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) ((-6) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (14 * 2 ^ j)
  (16 * 2 ^ j))

theorem thirteenScaledPartaadc_height (j : ℕ) : (thirteenScaledPartaadc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaadc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaadc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaadc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaadc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaadd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) ((-14) * 2 ^ j) ((-10) *
  2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) ((-22) * 2 ^
  j) (0 * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j) (8
  * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartaadd_height (j : ℕ) : (thirteenScaledPartaadd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaadd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaadd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaadd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaadd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartacaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^
  j) (4 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) (11 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartacaa_height (j : ℕ) : (thirteenScaledPartacaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartacaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartacaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartacaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartacaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartacab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 *
  2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^ j)
  (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (10
  * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j)
  (8 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j)
  (14 * 2 ^ j) (fast (2 + j) (2 + j) (10 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j)) (fast (1 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (9 * 2
  ^ j) (8 * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (10 *
  2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (2 + j) (6 * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (3 + j) (6 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^
  j) (8 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartacab_height (j : ℕ) : (thirteenScaledPartacab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartacab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartacab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartacab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartacab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartacac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (6
  * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j)
  (10 * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^
  j) (10 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j) (6 * 2 ^ j) (4 * 2
  ^ j) (6 * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartacac_height (j : ℕ) : (thirteenScaledPartacac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartacac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartacac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartacac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartacac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartacad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) (2 * 2 ^ j) (qnode (20 * 2 ^ j) (2 * 2 ^ j) (qnode (22 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (22 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (19 * 2 ^ j)
  (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j)) (fast (3 + j) (2 + j) (16 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (20 *
  2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (6 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (16 * 2 ^ j) (14 * 2 ^ j)) (fast (5 + j) (1 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 *
  2 ^ j) (8 * 2 ^ j) (16 * 2 ^ j))

theorem thirteenScaledPartacad_height (j : ℕ) : (thirteenScaledPartacad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartacad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartacad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartacad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartacad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartacca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (8
  * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) (4 * 2 ^ j) (14 * 2 ^ j)
  (12 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^
  j) (12 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) (8 * 2 ^ j) (8 * 2
  ^ j) (8 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartacca_height (j : ℕ) : (thirteenScaledPartacca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartacca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartacca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartacca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartacca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaccb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (16 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (8 * 2 ^ j) (16 * 2 ^ j) (14 *
  2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) (0 * 2 ^ j)
  (16 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (20 * 2 ^ j) (fast (2 + j) (3 + j) (2
  * 2 ^ j) (16 * 2 ^ j) (20 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j)
  (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j)
  (22 * 2 ^ j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (20 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (1 * 2
  ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (2 *
  2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (14
  * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j))

theorem thirteenScaledPartaccb_height (j : ℕ) : (thirteenScaledPartaccb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaccb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaccb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaccb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaccb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaccc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) (18 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j) (14
  * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)
  (18 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^
  j) (18 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (14 * 2 ^ j) (0 *
  2 ^ j) (14 * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartaccc_height (j : ℕ) : (thirteenScaledPartaccc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaccc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaccc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaccc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaccc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
