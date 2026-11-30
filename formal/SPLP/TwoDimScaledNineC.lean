import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledNineB

/-!
# Two coordinates, demands at most `9·2^j`: parts of the tree (3 of 3)

Subtrees of the refuting tree `TwoDim.nineScaled` of
`SPLP/TwoDimScaledNine.lean`, each with its height bound and the proof that no branch agrees
with an infeasible hypothesis that satisfies the facts on the path to the subtree. The file is
generated (the tree was found by a search, which is not part of the proof); the statements to
read are in `SPLP/TwoDimScaledNine.lean`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) (10 * 2 ^ j) (qnode (4 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^
  j) (6 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^
  j) (2 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2
  ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-4) * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))) (qnode ((-4) * 2 ^
  j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)
  (0 * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10
  * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^
  j) (10 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))) (fast (4 + j) (3 + j) ((-8) * 2 ^ j) (10 * 2 ^ j)
  (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (2 + j) ((-20) * 2 ^ j) (6 * 2
  ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))

theorem nineScaledPartcc_height (j : ℕ) : (nineScaledPartcc j).height ≤ 2 * j + 7 := by
  unfold nineScaledPartcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (6 * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (2 * 2 ^ j) (qnode (12 * 2 ^ j) (2 * 2 ^ j) (qnode (14 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (14 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (11 * 2 ^ j)
  (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (12 * 2
  ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0
  * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (8
  * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (8 * 2 ^ j))

theorem nineScaledPartcda_height (j : ℕ) : (nineScaledPartcda j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (6 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideLo
    d (0 * 2 ^ j) (2 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcdb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) (2 * 2 ^ j) (fast (2 + j) (3 +
  j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode
  ((-14) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (2 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) (0 * 2 ^
  j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) ((-24) *
  2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (4 + j) (2 + j)
  ((-16) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j)
  (1 + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j))

theorem nineScaledPartcdb_height (j : ℕ) : (nineScaledPartcdb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcdb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (6 * 2 ^ j) (0 * 2 ^ j)) (f3 : SideHi
    d (0 * 2 ^ j) (2 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcdb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartdaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^
  j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-4) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) ((-4)
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (3 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j)
  ((-12) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem nineScaledPartdaa_height (j : ℕ) : (nineScaledPartdaa j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideLo d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^
  j) ((-6) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-32) * 2 ^ j)
  ((-6) * 2 ^ j) ((-8) * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j)
  ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-12)
  * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-24) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^
  j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)
  ((-6) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2 +
  j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 +
  j) (3 + j) (0 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j))
  (fast (3 + j) (1 + j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2
  ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j))))

theorem nineScaledPartdab_height (j : ℕ) : (nineScaledPartdab j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideHi d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-2) * 2 ^ j) (qnode (12 * 2 ^ j) ((-2) * 2 ^ j) (qnode (14 * 2 ^ j) ((-2) *
  2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) ((-2)
  * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j)
  ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j)
  (0 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j)
  (1 + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j))
  (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (8 *
  2 ^ j))

theorem nineScaledPartdac_height (j : ℕ) : (nineScaledPartdac j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffLo d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartdad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2
  ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-22) * 2 ^ j)
  ((-6) * 2 ^ j) ((-10) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j)
  ((-10) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (0
  * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))

theorem nineScaledPartdad_height (j : ℕ) : (nineScaledPartdad j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffHi d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-32) * 2 ^ j) ((-8)
  * 2 ^ j) ((-6) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) ((-16)
  * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-8)
  * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-2)
  * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-2) * 2 ^ j) ((-24) * 2 ^ j) ((-12) * 2 ^ j)
  (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (2 + j) ((-8) * 2 ^
  j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2
  ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) (0 *
  2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 *
  2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (1 + j) ((-8) * 2 ^ j)
  ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 +
  j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j))))

theorem nineScaledPartdba_height (j : ℕ) : (nineScaledPartdba j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideLo d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartdbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-4) * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-16) * 2 ^ j)
  ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j)
  ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-22) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)) (fast
  (3 + j) (3 + j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j)
  ((-10) * 2 ^ j))

theorem nineScaledPartdbb_height (j : ℕ) : (nineScaledPartdbb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideHi d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-2) *
  2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-2) * 2 ^ j) (fast
  (2 + j) (3 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-8) * 2
  ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) *
  2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1
  + j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)
  ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2
  ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) *
  2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j))) (fast (5 + j) (1 + j) ((-32) * 2 ^ j)
  ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j))

theorem nineScaledPartdbc_height (j : ℕ) : (nineScaledPartdbc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffLo d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartdbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-22) * 2 ^ j)
  ((-10) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2
  ^ j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 +
  j) (2 + j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) ((-6) *
  2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) ((-4) * 2 ^ j))

theorem nineScaledPartdbd_height (j : ℕ) : (nineScaledPartdbd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffHi d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-2) * 2 ^ j) (qnode (12 * 2 ^ j) ((-2) * 2 ^ j) (qnode (14 * 2 ^ j) ((-2) *
  2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) ((-2)
  * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j)
  ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j)
  (0 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j)
  (1 + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j))
  (fast (4 + j) (2 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (8 *
  2 ^ j))

theorem nineScaledPartdca_height (j : ℕ) : (nineScaledPartdca j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d ((-6) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideLo d (0 * 2 ^ j) ((-2) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdcb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-6) * 2 ^ j) ((-2) *
  2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-2) * 2 ^ j) (fast (2 +
  j) (3 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2
  ^ j)) (qnode ((-14) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-8) * 2 ^
  j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2
  ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 +
  j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)
  ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2
  ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) *
  2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (5 + j) (1 + j) ((-32) * 2 ^ j) ((-2)
  * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16)
  * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j))

theorem nineScaledPartdcb_height (j : ℕ) : (nineScaledPartdcb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartdcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdcb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d ((-6) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    SideHi d (0 * 2 ^ j) ((-2) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdcb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartdd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) ((-10) * 2 ^ j) (qnode (4 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (4 *
  2 ^ j) ((-14) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4
  + j) (0 * 2 ^ j) ((-22) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j)) (fast
  (4 + j) (2 + j) ((-4) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (0 * 2
  ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2
  ^ j) (4 * 2 ^ j))) (qnode ((-4) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j)
  ((-22) * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 +
  j) ((-12) * 2 ^ j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j))
  (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) ((-10) * 2 ^ j) ((-4) * 2
  ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) ((-10) *
  2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))) (fast (5 + j) (2 + j) ((-20) * 2 ^ j) ((-10) * 2 ^ j) ((-8)
  * 2 ^ j) ((-6) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (3 + j) ((-8) * 2 ^ j) ((-18) *
  2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))

theorem nineScaledPartdd_height (j : ℕ) : (nineScaledPartdd j).height ≤ 2 * j + 7 := by
  unfold nineScaledPartdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartdd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d ((-6) * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartdd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
