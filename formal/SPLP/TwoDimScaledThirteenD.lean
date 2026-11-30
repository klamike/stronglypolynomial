import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenC

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (4 of 6)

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
noncomputable def thirteenScaledPartcaaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^
  j) (4 * 2 ^ j) (18 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) (11 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartcaaa_height (j : ℕ) : (thirteenScaledPartcaaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcaaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcaaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcaaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcaaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcaab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 *
  2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^ j)
  (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (10
  * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j)
  (8 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j)
  (14 * 2 ^ j) (fast (2 + j) (2 + j) (10 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j)) (fast (1 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (9 * 2
  ^ j) (8 * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (10 *
  2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (2 + j) (6 * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j))) (fast (3 + j) (3 + j) (6 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^
  j) (0 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartcaab_height (j : ℕ) : (thirteenScaledPartcaab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcaab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcaab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcaab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcaab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcaac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (6
  * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j)
  (10 * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^
  j) (10 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j) (6 * 2 ^ j) (4 * 2
  ^ j) (6 * 2 ^ j) (14 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartcaac_height (j : ℕ) : (thirteenScaledPartcaac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcaac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcaac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcaac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcaac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcaad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) (2 * 2 ^ j) (qnode (20 * 2 ^ j) (2 * 2 ^ j) (qnode (22 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (22 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (19 * 2 ^ j)
  (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j)) (fast (3 + j) (2 + j) (16 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (20 *
  2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (0 * 2 ^ j) (14 * 2 ^ j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (16 * 2 ^ j) (14 * 2 ^ j)) (fast (5 + j) (1 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (16 * 2 ^ j))

theorem thirteenScaledPartcaad_height (j : ℕ) : (thirteenScaledPartcaad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcaad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcaad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcaad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcaad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcaca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (8
  * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) (4 * 2 ^ j) (14 * 2 ^ j)
  (12 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^
  j) (12 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) (8 * 2 ^ j) (8 * 2
  ^ j) (8 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartcaca_height (j : ℕ) : (thirteenScaledPartcaca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcaca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcaca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcaca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcaca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcacb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (16 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (8 * 2 ^ j) (16 * 2 ^ j) (14 *
  2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) (8 * 2 ^ j)
  (16 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (20 * 2 ^ j) (fast (2 + j) (3 + j) (2
  * 2 ^ j) (16 * 2 ^ j) (20 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j)
  (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j)
  (22 * 2 ^ j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (20 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (1 * 2
  ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (2 *
  2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (14
  * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j))

theorem thirteenScaledPartcacb_height (j : ℕ) : (thirteenScaledPartcacb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcacb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcacb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcacb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcacb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcacc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) (18 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j) (14
  * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)
  (18 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^
  j) (18 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (14 * 2 ^ j) (0 *
  2 ^ j) (14 * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartcacc_height (j : ℕ) : (thirteenScaledPartcacc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcacc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcacc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcacc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcacc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcacd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (10 * 2 ^ j) (qnode (12 * 2 ^ j) (10 * 2 ^ j) (qnode (14 * 2 ^ j) (10 * 2 ^
  j) (fast (2 + j) (2 + j) (14 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)
  (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (11 * 2 ^
  j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (6 *
  2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)
  (12 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)
  (8 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^
  j) (6 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) (10 * 2
  ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8
  * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartcacd_height (j : ℕ) : (thirteenScaledPartcacd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcacd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcacd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcacd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcacd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcbba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (8 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^ j) (0 * 2 ^
  j) (6 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (12 * 2 ^ j)
  (fast (1 + j) (4 + j) ((-10) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j) ((-9) * 2 ^ j) ((-8)
  * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j) ((-10) * 2
  ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  (10 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-14) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2
  + j) (2 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j)) (fast (3 + j) (1 + j) ((-16) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j))) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)
  (8 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartcbba_height (j : ℕ) : (thirteenScaledPartcbba j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcbbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) (4 * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^
  j) (6 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-22) * 2 ^ j) (4 *
  2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (2 + j) ((-30) *
  2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j))

theorem thirteenScaledPartcbbb_height (j : ℕ) : (thirteenScaledPartcbbb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcbbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^
  j) (8 * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) * 2 ^ j) (6 * 2 ^ j)
  (6 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-24) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartcbbc_height (j : ℕ) : (thirteenScaledPartcbbc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcbbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (6 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (qnode ((-20) * 2 ^ j) (2 * 2 ^ j) (fast (2 + j) (3
  + j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (qnode
  ((-22) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-26) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) (2 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-28) * 2 ^ j) (0 * 2 ^
  j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j))) (fast (3 + j) (2 + j) ((-24) * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (1 + j)
  ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-20) * 2 ^ j))) (fast (4 + j)
  (2 + j) ((-24) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j))
  (fast (5 + j) (1 + j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) ((-16) *
  2 ^ j))

theorem thirteenScaledPartcbbd_height (j : ℕ) : (thirteenScaledPartcbbd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcbca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (16 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) (16 * 2 ^
  j) (8 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (8 * 2 ^ j) (14
  * 2 ^ j) (16 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (20 * 2 ^ j) (fast
  (1 + j) (4 + j) ((-2) * 2 ^ j) (10 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^
  j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (16 * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j) ((-2) * 2 ^ j)
  ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (22 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (18 * 2
  ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j)
  (20 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-4) * 2 ^ j) (22 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j)
  (1 + j) ((-8) * 2 ^ j) (20 * 2 ^ j) (21 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (2 + j) ((-8) * 2 ^ j) (16 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j))) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j) ((-6) * 2
  ^ j) ((-2) * 2 ^ j))

theorem thirteenScaledPartcbca_height (j : ℕ) : (thirteenScaledPartcbca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcbcb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) (4 * 2 ^ j) (12 * 2 ^
  j) (14 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (8 * 2 ^
  j) (8 * 2 ^ j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^
  j) (12 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-22) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartcbcb_height (j : ℕ) : (thirteenScaledPartcbcb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbcb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbcb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartcbcc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) (18 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (10 * 2 ^ j) (18 * 2 ^
  j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (14 * 2 ^ j)
  (14 * 2 ^ j) (18 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j)
  (18 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16)
  * 2 ^ j) (14 * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j))

theorem thirteenScaledPartcbcc_height (j : ℕ) : (thirteenScaledPartcbcc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbcc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbcc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartcbcd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)
  (8 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (3
  + j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j))
  (qnode ((-14) * 2 ^ j) (10 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (8 * 2 ^ j) (8 *
  2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2
  ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^
  j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j)
  ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4
  + j) (1 + j) ((-24) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2 ^
  j))) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) ((-8) * 2 ^ j)
  ((-6) * 2 ^ j)) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j) ((-8)
  * 2 ^ j) ((-8) * 2 ^ j))

theorem thirteenScaledPartcbcd_height (j : ℕ) : (thirteenScaledPartcbcd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartcbcd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartcbcd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartcbcd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartcbcd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartccaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (12 * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (8
  * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) (4 * 2 ^ j) (14 * 2 ^ j)
  (12 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^
  j) (12 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) (8 * 2 ^ j) (0 * 2
  ^ j) (8 * 2 ^ j) (3 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartccaa_height (j : ℕ) : (thirteenScaledPartccaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartccab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (16 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (8 * 2 ^ j) (16 * 2 ^ j) (14 *
  2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) (14 * 2 ^ j)
  (16 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (20 * 2 ^ j) (fast (2 + j) (3 + j) (2
  * 2 ^ j) (16 * 2 ^ j) (20 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j)
  (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j)
  (22 * 2 ^ j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (20 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (1 * 2
  ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (22 * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j) (2 *
  2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j)
  (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j))

theorem thirteenScaledPartccab_height (j : ℕ) : (thirteenScaledPartccab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartccab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartccab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (8 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (0 * 2 ^ j) (14 * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartccab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartccab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
