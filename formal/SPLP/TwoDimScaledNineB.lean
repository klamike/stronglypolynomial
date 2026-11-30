import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledNineA

/-!
# Two coordinates, demands at most `9·2^j`: parts of the tree (2 of 3)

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

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartbcb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (4 * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^
  j) (6 * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) (4 *
  2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j) ((-22) * 2
  ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j))

theorem nineScaledPartbcb_height (j : ℕ) : (nineScaledPartbcb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbcb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbcb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideHi d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbcb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbcb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartbcc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^ j)
  (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (6 * 2 ^ j) (6 *
  2 ^ j) (10 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (10 * 2
  ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j)
  (6 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j))

theorem nineScaledPartbcc_height (j : ℕ) : (nineScaledPartbcc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbcc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbcc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffLo d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbcc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbcc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbcd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) (2 * 2 ^ j) (fast (2 + j)
  (3 + j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j))
  (qnode ((-14) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (2 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j)
  (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16)
  * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (1 +
  j) ((-24) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (4 +
  j) (2 + j) ((-16) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j))
  (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-8)
  * 2 ^ j))

theorem nineScaledPartbcd_height (j : ℕ) : (nineScaledPartbcd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbcd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbcd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffHi d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbcd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbcd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbda (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-32) * 2 ^ j) ((-8)
  * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) ((-16)
  * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j)
  ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j)) (qnode
  ((-2) * 2 ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-2) * 2 ^ j) ((-24) * 2 ^ j) ((-12) * 2
  ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) ((-16) * 2
  ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (2 + j) ((-8)
  * 2 ^ j) ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (qnode
  ((-2) * 2 ^ j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2
  ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) ((-16) * 2
  ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (1 + j) ((-8) * 2
  ^ j) ((-14) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j)
  (2 + j) ((-4) * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^
  j))))

theorem nineScaledPartbda_height (j : ℕ) : (nineScaledPartbda j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbda
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbda_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideLo d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbda j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbda
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartbdb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) ((-4) * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-16) * 2 ^ j)
  ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^
  j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-22) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j))
  (fast (3 + j) (3 + j) ((-14) * 2 ^ j) ((-12) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j) ((-6) * 2 ^
  j) ((-10) * 2 ^ j))

theorem nineScaledPartbdb_height (j : ℕ) : (nineScaledPartbdb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbdb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbdb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideHi d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbdb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbdb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbdc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) ((-2) * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-2) *
  2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) ((-2) * 2 ^ j) (fast
  (2 + j) (3 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-10) * 2 ^ j) (0
  * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-2) * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-8) * 2
  ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) *
  2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1
  + j) ((-20) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)
  ((-14) * 2 ^ j))) (fast (4 + j) (1 + j) ((-24) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2
  ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) *
  2 ^ j) ((-2) * 2 ^ j) ((-6) * 2 ^ j) ((-12) * 2 ^ j))) (fast (5 + j) (1 + j) ((-32) * 2 ^ j)
  ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j)
  ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-8) * 2 ^ j))

theorem nineScaledPartbdc_height (j : ℕ) : (nineScaledPartbdc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbdc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbdc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffLo d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbdc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbdc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartbdd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) ((-10) * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-22) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^
  j) ((-14) * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j)
  (2 + j) ((-16) * 2 ^ j) ((-10) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-6) * 2 ^
  j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-18) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^
  j) ((-4) * 2 ^ j))

theorem nineScaledPartbdd_height (j : ℕ) : (nineScaledPartbdd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbdd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbdd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    DiffHi d ((-6) * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbdd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbdd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartcaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (3 * 2 ^ j) (10 * 2 ^ j))

theorem nineScaledPartcaa_height (j : ℕ) : (nineScaledPartcaa j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideLo
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcab (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 * 2
  ^ j) (0 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) (6 * 2 ^ j) (8
  * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2
  ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (14 * 2 ^
  j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^
  j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (1 * 2 ^ j) (0 * 2
  ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (0 *
  2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j)
  (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) (0 *
  2 ^ j) (2 * 2 ^ j))

theorem nineScaledPartcab_height (j : ℕ) : (nineScaledPartcab j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcab
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcab_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideHi
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcab j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcab
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartcac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (6 *
  2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) (10 *
  2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j)
  (6 * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j))

theorem nineScaledPartcac_height (j : ℕ) : (nineScaledPartcac j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffLo
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (2 * 2 ^ j) (qnode (12 * 2 ^ j) (2 * 2 ^ j) (qnode (14 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (14 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (11 * 2 ^ j)
  (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (6 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (12 * 2
  ^ j) (6 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (0
  * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (8
  * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (8 * 2 ^ j))

theorem nineScaledPartcad_height (j : ℕ) : (nineScaledPartcad j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffHi
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcba (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^
  j) (6 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (6
  * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (12 * 2 ^ j) (fast (1 +
  j) (4 + j) ((-2) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j)) (qnode ((-2) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (10 * 2 ^ j)
  (14 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) (12 *
  2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-4) * 2
  ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j)
  ((-8) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))) (fast (3 +
  j) (2 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2
  ^ j))

theorem nineScaledPartcba_height (j : ℕ) : (nineScaledPartcba j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcba
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcba_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideLo
    d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcba j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcba
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartcbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (4 * 2 ^ j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^
  j) (6 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) (4 * 2
  ^ j) (4 * 2 ^ j) (6 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j) ((-22) * 2 ^
  j) (0 * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j))

theorem nineScaledPartcbb_height (j : ℕ) : (nineScaledPartcbb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideHi
    d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartcbc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-4) * 2 ^ j) (10 * 2 ^ j) (fast (2 + j) (4 + j) ((-4) * 2 ^ j) (2 * 2 ^ j) (10 * 2 ^ j)
  (6 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^
  j) (10 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j)) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (10 * 2 ^
  j) (10 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-16) * 2 ^ j)
  (6 * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j))

theorem nineScaledPartcbc_height (j : ℕ) : (nineScaledPartcbc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcbc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcbc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffLo
    d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcbc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcbc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartcbd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-8) * 2 ^ j) (2 * 2 ^ j) (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^
  j) (6 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (qnode ((-12) * 2 ^ j) (2 * 2 ^ j) (fast (2 + j) (3
  + j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)) (qnode
  ((-14) * 2 ^ j) (2 * 2 ^ j) (fast (1 + j) (3 + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j)) (fast (2 + j) (2 + j) ((-16) * 2 ^ j) (2 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) ((-20) * 2 ^ j) (0 * 2 ^
  j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j))) (fast (3 + j) (2 + j) ((-16) * 2 ^ j)
  (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (1 + j)
  ((-24) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j))) (fast (4 + j)
  (2 + j) ((-16) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j))
  (fast (5 + j) (1 + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2
  ^ j))

theorem nineScaledPartcbd_height (j : ℕ) : (nineScaledPartcbd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartcbd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartcbd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : DiffLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffHi
    d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartcbd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartcbd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
