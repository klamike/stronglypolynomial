import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenA

/-!
# Two coordinates, demands at most `13·2^j`: parts of the tree (2 of 6)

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
noncomputable def thirteenScaledPartaccd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (10 * 2 ^ j) (qnode (12 * 2 ^ j) (10 * 2 ^ j) (qnode (14 * 2 ^ j) (10 * 2 ^
  j) (fast (2 + j) (2 + j) (14 * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (14 * 2
  ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (14 * 2 ^ j)
  (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (11 * 2 ^
  j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (6 *
  2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)
  (12 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)
  (8 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^
  j) (6 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (10 * 2
  ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (9 * 2 ^ j) (8
  * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartaccd_height (j : ℕ) : (thirteenScaledPartaccd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaccd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaccd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffLo
    d (8 * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d (14 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaccd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaccd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartadaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (18 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (18 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^
  j) (0 * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (14 * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-4) * 2 ^ j) (16 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (10 * 2 ^ j)
  ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (18 * 2 ^ j) (11 * 2 ^ j)) (fast (3 + j) (3 + j) (14 * 2
  ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (14 * 2 ^ j) (18 * 2 ^ j))

theorem thirteenScaledPartadaa_height (j : ℕ) : (thirteenScaledPartadaa j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartadaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartadaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideLo d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartadaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartadaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartadab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2
  ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (1 + j) (5 + j) (8 * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) ((-8) * 2 ^ j) (9 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) ((-8)
  * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-12) * 2
  ^ j) (fast (2 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) (10 * 2
  ^ j) (10 * 2 ^ j)) (fast (1 + j) (4 + j) (8 * 2 ^ j) ((-24) * 2 ^ j) ((-8) * 2 ^ j) ((-12) * 2
  ^ j) (9 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (2 + j) (6 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)
  ((-6) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (qnode (10 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2
  + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast
  (1 + j) (3 + j) (8 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (9 * 2 ^ j) (10 * 2 ^
  j)) (fast (3 + j) (1 + j) (6 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10
  * 2 ^ j)) (fast (2 + j) (2 + j) (8 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (10 * 2 ^ j))))

theorem thirteenScaledPartadab_height (j : ℕ) : (thirteenScaledPartadab j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartadab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartadab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : SideHi d (14 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartadab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartadab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartadac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (16 * 2 ^ j) ((-2) * 2 ^ j) (qnode (20 * 2 ^ j) ((-2) * 2 ^ j) (qnode (22 * 2 ^ j) ((-2)
  * 2 ^ j) (fast (2 + j) (2 + j) (22 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (20 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (21 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (18 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (22 * 2 ^ j) (19 * 2 ^ j)) (fast (2 + j) (2 + j) (20 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (22 * 2 ^ j))) (fast (2 + j) (3 + j) (16 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (18 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (10 * 2 ^ j)
  ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (20 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (16 *
  2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (14 * 2 ^ j) (20 * 2 ^ j))) (fast (3 + j)
  (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j))
  (fast (5 + j) (1 + j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (16 * 2 ^ j) (8
  * 2 ^ j)) (fast (4 + j) (2 + j) (8 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (14 *
  2 ^ j) (16 * 2 ^ j))

theorem thirteenScaledPartadac_height (j : ℕ) : (thirteenScaledPartadac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartadac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartadac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffLo d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartadac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartadac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartadad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (12 * 2 ^ j) ((-14) * 2 ^ j) ((-10) *
  2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (2 + j) (4 + j) (8 * 2 ^ j) ((-22) * 2 ^
  j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (12 * 2 ^ j)) (fast (4 + j) (2 + j) (4 * 2 ^ j)
  ((-10) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j)) (fast (3 + j) (3 + j)
  (8 * 2 ^ j) ((-18) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) (8 * 2 ^ j) (12 * 2 ^ j))

theorem thirteenScaledPartadad_height (j : ℕ) : (thirteenScaledPartadad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartadad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartadad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : SideLo
    d (8 * 2 ^ j) ((-8) * 2 ^ j)) (f4 : DiffHi d ((-6) * 2 ^ j) (14 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartadad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartadad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartadda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-12) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-16) * 2 ^ j) ((-12) *
  2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-24) * 2 ^
  j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (2 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j)
  ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (3 + j) (3 + j)
  (6 * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem thirteenScaledPartadda_height (j : ℕ) : (thirteenScaledPartadda j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartadda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartadda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartadda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartadda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaddb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-16) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-16) * 2
  ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-34) * 2 ^ j)
  (0 * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j)
  ((-16) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-20)
  * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0 * 2 ^ j) ((-20) * 2 ^
  j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j)
  ((-14) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-22) * 2 ^ j) (fast (2 + j) (2 +
  j) (2 * 2 ^ j) ((-24) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 +
  j) (3 + j) (0 * 2 ^ j) ((-28) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j))
  (fast (3 + j) (1 + j) ((-2) * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2
  ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j))))

theorem thirteenScaledPartaddb_height (j : ℕ) : (thirteenScaledPartaddb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaddb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaddb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : SideHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaddb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaddb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartaddc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-10) * 2 ^ j) (qnode (12 * 2 ^ j) ((-10) * 2 ^ j) (qnode (14 * 2 ^ j)
  ((-10) * 2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j) (14 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-14) *
  2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2
  ^ j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (10 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (1
  + j) (2 * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j) (12 * 2 ^ j) (8 * 2 ^ j)) (fast
  (3 + j) (2 + j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (6 * 2 ^ j) (12 * 2
  ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) (4 * 2 ^
  j) (8 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2
  ^ j) (8 * 2 ^ j) (8 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)
  ((-10) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j))

theorem thirteenScaledPartaddc_height (j : ℕ) : (thirteenScaledPartaddc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaddc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaddc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaddc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaddc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartaddd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) ((-18) * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-22) * 2 ^ j) ((-18) * 2
  ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-30) * 2 ^ j)
  (0 * 2 ^ j) ((-18) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j)
  ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (0 *
  2 ^ j) ((-26) * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))

theorem thirteenScaledPartaddd_height (j : ℕ) : (thirteenScaledPartaddd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartaddd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartaddd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (8 * 2 ^ j)) (f3 : DiffHi
    d ((-8) * 2 ^ j) (8 * 2 ^ j)) (f4 : DiffHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartaddd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartaddd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^ j) (0 * 2 ^
  j) (0 * 2 ^ j) (8 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (12 * 2 ^ j)
  (fast (1 + j) (4 + j) ((-10) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8)
  * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) ((-10) * 2
  ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  (10 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-14) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2
  + j) (2 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j)) (fast (3 + j) (1 + j) ((-16) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j))) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartbbac_height (j : ℕ) : (thirteenScaledPartbbac j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d ((-14) * 2 ^ j) (0 * 2 ^ j)) (f4 : DiffLo d (0 * 2 ^ j) ((-10) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3
  + j) ((-14) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))
  (qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^ j)
  ((-12) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j)
  (2 + j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2
  ^ j)) (qnode ((-10) * 2 ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j) ((-20) * 2 ^
  j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (2 + j) ((-14) * 2
  ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j)
  (1 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2
  ^ j)) (fast (2 + j) (2 + j) ((-12) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-8) *
  2 ^ j) ((-10) * 2 ^ j))))

theorem thirteenScaledPartbbad_height (j : ℕ) : (thirteenScaledPartbbad j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d ((-14) * 2 ^ j) (0 * 2 ^ j)) (f4 : DiffHi d (0 * 2 ^ j) ((-10) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) (0 * 2 ^ j) (fast (2 + j) (5 + j) ((-18) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j) (4 + j) ((-26) * 2 ^ j) ((-8) *
  2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j)) (qnode ((-18) * 2 ^ j) (4 * 2 ^
  j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)
  ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)
  ((-18) * 2 ^ j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-22) * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j)
  (0 * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (2 + j) ((-30) * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j))) (qnode ((-18) * 2 ^ j) ((-4) * 2 ^ j)
  (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-16) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-16) * 2 ^
  j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2
  ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j)) (fast (4 + j) (2 + j) ((-30) * 2 ^ j) ((-4) * 2 ^ j)
  ((-2) * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-22) * 2 ^
  j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j)))

theorem thirteenScaledPartbbb_height (j : ℕ) : (thirteenScaledPartbbb j).height ≤ 2 * j + 7 := by
  unfold thirteenScaledPartbbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d ((-14) * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2
  ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^ j) (0 * 2 ^
  j) (6 * 2 ^ j) (8 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (12 * 2 ^ j)
  (fast (1 + j) (4 + j) ((-10) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8)
  * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j) ((-10) * 2
  ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j)
  (10 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (2 + j) (2 + j)
  ((-14) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2
  + j) (2 + j) ((-12) * 2 ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^
  j)) (fast (3 + j) (1 + j) ((-16) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)
  ((-10) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j))) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)
  (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j))

theorem thirteenScaledPartbbca_height (j : ℕ) : (thirteenScaledPartbbca j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbbcb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) (4 * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^
  j) (6 * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2 ^ j) (0 * 2 ^
  j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-18) * 2 ^ j)) (fast (3 + j) (3 + j) ((-22) * 2 ^ j)
  (4 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-30) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j) ((-14) * 2 ^ j) ((-18) * 2 ^ j))

theorem thirteenScaledPartbbcb_height (j : ℕ) : (thirteenScaledPartbbcb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbcb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbcb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbbcc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-12) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-12) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^
  j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-8) * 2 ^ j)) (fast (3 + j) (3 + j) ((-20) * 2 ^ j) (6 * 2 ^ j)
  (6 * 2 ^ j) (10 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j)) (fast (3 + j) (3 + j) ((-16) * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-24) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-12) * 2 ^ j))

theorem thirteenScaledPartbbcc_height (j : ℕ) : (thirteenScaledPartbbcc j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbcc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffLo d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbcc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbcd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-16) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-16) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (0 * 2 ^ j) ((-12) * 2 ^ j) ((-14) * 2 ^ j)) (qnode ((-20) * 2 ^ j) (2 * 2 ^ j) (fast (2 +
  j) (3 + j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))
  (qnode ((-22) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-22) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-26) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j)) (fast (2 + j) (2 + j) ((-24) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-22) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-28) * 2 ^ j)
  (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-22) * 2 ^ j))) (fast (3 + j) (2 + j) ((-24)
  * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j)) (fast (4 + j) (1
  + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-20) * 2 ^ j))) (fast (4
  + j) (2 + j) ((-24) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^
  j)) (fast (5 + j) (1 + j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) ((-14) * 2 ^ j)
  ((-16) * 2 ^ j))

theorem thirteenScaledPartbbcd_height (j : ℕ) : (thirteenScaledPartbbcd j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbcd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbcd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : DiffHi d (6 * 2 ^ j) ((-14) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbcd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbcd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (10 leaves). -/
noncomputable def thirteenScaledPartbbda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-10) * 2 ^ j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (4 + j) ((-14) * 2 ^
  j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j)
  (3 + j) ((-16) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-14) * 2 ^
  j)) (qnode ((-10) * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-10) * 2 ^ j) ((-24) * 2 ^
  j) ((-12) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (3 + j) ((-14) * 2
  ^ j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 +
  j) (2 + j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) *
  2 ^ j)) (qnode ((-10) * 2 ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-10) * 2 ^ j) ((-20) * 2
  ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j) ((-10) * 2 ^ j)) (fast (2 + j) (2 + j) ((-14) *
  2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 +
  j) (1 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) *
  2 ^ j)) (fast (2 + j) (2 + j) ((-12) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) ((-8)
  * 2 ^ j) ((-10) * 2 ^ j))))

theorem thirteenScaledPartbbda_height (j : ℕ) : (thirteenScaledPartbbda j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideLo d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `thirteenScaled` (4 leaves). -/
noncomputable def thirteenScaledPartbbdb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-18) * 2 ^ j) ((-4) * 2 ^ j) (fast (2 + j) (4 + j) ((-18) * 2 ^ j) ((-16) * 2 ^ j)
  ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)) (fast (3 + j) (3 + j) ((-26) * 2
  ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 +
  j) ((-30) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^
  j)) (fast (3 + j) (3 + j) ((-22) * 2 ^ j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-14)
  * 2 ^ j) ((-18) * 2 ^ j))

theorem thirteenScaledPartbbdb_height (j : ℕ) : (thirteenScaledPartbbdb j).height ≤ 2 * j + 6 := by
  unfold thirteenScaledPartbbdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem thirteenScaledPartbbdb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-8) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d (0 * 2 ^ j) ((-14) * 2 ^ j)) (f4 : SideHi d ((-14) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (thirteenScaledPartbbdb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaledPartbbdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
