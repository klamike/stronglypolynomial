import Mathlib
import SPLP.TwoDimScale

/-!
# Two coordinates, demands at most `9·2^j`: parts of the tree (1 of 3)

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
noncomputable def nineScaledPartaa (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (0 * 2 ^ j) (fast (3 + j) (4 + j) (10 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (5 + j) (6 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^
  j) (0 * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (qnode (10 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j)
  (10 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 +
  j) (6 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3
  + j) (6 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2
  + j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j))) (qnode (10 * 2
  ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^
  j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j)
  ((-4) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) ((-4) * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) ((-12) * 2 ^ j)
  (0 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j)))

theorem nineScaledPartaa_height (j : ℕ) : (nineScaledPartaa j).height ≤ 2 * j + 7 := by
  unfold nineScaledPartaa
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartaa_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d (6 * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartaa j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartaa
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartabc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (0 * 2
  ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (8
  * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2
  ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (14 * 2 ^
  j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^
  j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (1 * 2 ^ j) (0 * 2
  ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (0 *
  2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j)
  (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j))

theorem nineScaledPartabc_height (j : ℕ) : (nineScaledPartabc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartabc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartabc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (6 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffLo
    d (0 * 2 ^ j) (2 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartabc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartabc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartabd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^
  j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0 *
  2 ^ j) ((-8) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) ((-8) * 2 ^
  j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-12) * 2 ^ j) (fast (2
  + j) (3 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j))
  (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-24) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) (1 * 2 ^ j) (2 *
  2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2 + j) (2 * 2 ^ j) ((-16) * 2
  ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (3 + j) (0 * 2 ^ j)
  ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (1 + j)
  ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (2 + j)
  (2 + j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j))))

theorem nineScaledPartabd_height (j : ℕ) : (nineScaledPartabd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartabd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartabd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d (6 * 2 ^ j) (0 * 2 ^ j)) (f3 : DiffHi
    d (0 * 2 ^ j) (2 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartabd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartabd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartaca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) (4 * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 *
  2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)
  (4 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem nineScaledPartaca_height (j : ℕ) : (nineScaledPartaca j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartaca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartaca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideLo
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartaca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartaca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartacb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) (8 * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 * 2
  ^ j) (6 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (8
  * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (12 * 2 ^ j) (fast (2 + j) (3 + j) (2 * 2
  ^ j) (8 * 2 ^ j) (12 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2
  ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (qnode (2 * 2 ^ j) (14 * 2 ^
  j) (fast (2 + j) (2 + j) (2 * 2 ^ j) (12 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^
  j)) (fast (1 + j) (3 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (1 * 2 ^ j) (0 * 2
  ^ j)) (fast (2 + j) (2 + j) (0 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) (2 * 2 ^ j) (0 *
  2 ^ j)) (fast (3 + j) (1 + j) ((-2) * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j)
  (2 * 2 ^ j))) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j) (2 * 2 ^
  j) (2 * 2 ^ j))) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (6 * 2 ^ j) (6 *
  2 ^ j) (2 * 2 ^ j))

theorem nineScaledPartacb_height (j : ℕ) : (nineScaledPartacb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartacb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartacb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideHi
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartacb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartacb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartacc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) (10 * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j) (6 *
  2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (10 *
  2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (3 + j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (10
  * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (6 * 2 ^ j) (0 * 2 ^ j)
  (6 * 2 ^ j) (6 * 2 ^ j) (4 * 2 ^ j))

theorem nineScaledPartacc_height (j : ℕ) : (nineScaledPartacc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartacc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartacc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffLo
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartacc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartacc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartacd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) (2 * 2 ^ j) (qnode (12 * 2 ^ j) (2 * 2 ^ j) (qnode (14 * 2 ^ j) (2 * 2 ^ j)
  (fast (2 + j) (2 + j) (14 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (14 * 2 ^ j) (0
  * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (11 * 2 ^ j)
  (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-2) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2
  ^ j) (6 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (12 * 2
  ^ j) (6 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (4
  * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (8
  * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1 + j) ((-14) * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j)
  (6 * 2 ^ j) (8 * 2 ^ j))

theorem nineScaledPartacd_height (j : ℕ) : (nineScaledPartacd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartacd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartacd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffHi
    d (6 * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartacd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartacd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartada (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (10 * 2 ^ j) ((-4) * 2 ^ j) (fast (3 + j) (3 + j) (10 * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^
  j) (0 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) (6 * 2 ^ j) ((-16) * 2 ^ j)
  ((-6) * 2 ^ j) ((-4) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (fast (4 + j) (2 + j) (2 * 2 ^ j) ((-4)
  * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (6 * 2 ^ j)
  ((-12) * 2 ^ j) ((-6) * 2 ^ j) ((-4) * 2 ^ j) (6 * 2 ^ j) (10 * 2 ^ j))

theorem nineScaledPartada_height (j : ℕ) : (nineScaledPartada j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartada
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartada_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideLo
    d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartada j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartada
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartadb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (2 * 2 ^ j) ((-8) * 2 ^ j) (fast (2 + j) (4 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-8) * 2 ^
  j) ((-6) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (fast (1 + j) (5 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0
  * 2 ^ j) ((-8) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j) (3 + j) ((-2) * 2 ^ j) ((-8) * 2
  ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) (2 * 2 ^ j) (6 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-12) * 2 ^ j)
  (fast (2 + j) (3 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) ((-12) * 2 ^ j) ((-6) * 2 ^ j) (2 * 2 ^ j) (2
  * 2 ^ j)) (fast (1 + j) (4 + j) (0 * 2 ^ j) ((-24) * 2 ^ j) (0 * 2 ^ j) ((-12) * 2 ^ j) (1 * 2
  ^ j) (2 * 2 ^ j)) (fast (3 + j) (2 + j) ((-2) * 2 ^ j) ((-12) * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^
  j) (2 * 2 ^ j) (2 * 2 ^ j)) (qnode (2 * 2 ^ j) ((-14) * 2 ^ j) (fast (2 + j) (2 + j) (2 * 2 ^
  j) ((-16) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (3 + j)
  (0 * 2 ^ j) ((-20) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (1 * 2 ^ j) (2 * 2 ^ j)) (fast (3 + j)
  (1 + j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j)) (fast
  (2 + j) (2 + j) (0 * 2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^
  j))))

theorem nineScaledPartadb_height (j : ℕ) : (nineScaledPartadb j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartadb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartadb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : SideHi
    d (6 * 2 ^ j) ((-6) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartadb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartadb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartadc (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (8 * 2 ^ j) ((-2) * 2 ^ j) (qnode (12 * 2 ^ j) ((-2) * 2 ^ j) (qnode (14 * 2 ^ j) ((-2) *
  2 ^ j) (fast (2 + j) (2 + j) (14 * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^
  j) (0 * 2 ^ j)) (fast (1 + j) (3 + j) (12 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)
  (13 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j) (10 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2
  ^ j) (14 * 2 ^ j) (11 * 2 ^ j)) (fast (2 + j) (2 + j) (12 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^
  j) ((-2) * 2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j))) (fast (2 + j) (3 + j) (8 * 2 ^ j) ((-8) * 2 ^ j)
  ((-2) * 2 ^ j) ((-2) * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j)) (fast (4 + j) (1 + j) (2 * 2 ^ j) ((-2)
  * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (2 + j) (8 * 2 ^ j)
  ((-6) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j))) (fast (3 + j) (3 + j)
  (0 * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (5 + j) (1
  + j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j)) (fast
  (4 + j) (2 + j) (0 * 2 ^ j) ((-6) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (6 * 2 ^ j) (8 * 2 ^ j))

theorem nineScaledPartadc_height (j : ℕ) : (nineScaledPartadc j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartadc
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartadc_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffLo
    d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartadc j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartadc
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (4 leaves). -/
noncomputable def nineScaledPartadd (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (4 * 2 ^ j) ((-10) * 2 ^ j) (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-14) * 2 ^ j) ((-10) * 2
  ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-22) * 2 ^ j)
  (0 * 2 ^ j) ((-10) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j)) (fast (4 + j) (2 + j) ((-4) * 2 ^ j)
  ((-10) * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) (4 * 2 ^ j) (6 * 2 ^ j)) (fast (3 + j) (3 + j) (0 *
  2 ^ j) ((-18) * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))

theorem nineScaledPartadd_height (j : ℕ) : (nineScaledPartadd j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartadd
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartadd_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideLo d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffHi d (0 * 2 ^ j) (6 * 2 ^ j)) (f3 : DiffHi
    d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartadd j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartadd
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbac (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^
  j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) (8 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (12 * 2 ^ j) (fast (1
  + j) (4 + j) ((-2) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (12 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j)) (qnode ((-2) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (10 * 2 ^ j)
  (14 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) (12 *
  2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-4) * 2
  ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j)
  ((-8) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))) (fast (3 +
  j) (2 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (3 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) *
  2 ^ j))

theorem nineScaledPartbac_height (j : ℕ) : (nineScaledPartbac j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbac
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbac_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d ((-6) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffLo d (0 * 2 ^ j) ((-2) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbac j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbac
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbad (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) ((-8) * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-32) * 2 ^ j) ((-8)
  * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) ((-16)
  * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (3 + j) ((-6)
  * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2
  ^ j) ((-12) * 2 ^ j) (fast (1 + j) (4 + j) ((-2) * 2 ^ j) ((-24) * 2 ^ j) ((-12) * 2 ^ j) (0 *
  2 ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (3 + j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 *
  2 ^ j) ((-12) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (2 + j) ((-8) * 2 ^ j)
  ((-12) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^
  j) ((-14) * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) ((-20) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2
  ^ j) ((-1) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2
  ^ j) ((-14) * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (3 + j) (1 + j) ((-8) * 2 ^ j) ((-14)
  * 2 ^ j) ((-13) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-4)
  * 2 ^ j) ((-18) * 2 ^ j) ((-14) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j))))

theorem nineScaledPartbad_height (j : ℕ) : (nineScaledPartbad j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbad
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbad_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideLo d ((-6) * 2 ^ j) (0 * 2 ^ j)) (f3 :
    DiffHi d (0 * 2 ^ j) ((-2) * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbad j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbad
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbb (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-10) * 2 ^ j) (0 * 2 ^ j) (fast (2 + j) (5 + j) ((-10) * 2 ^ j) ((-20) * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-6) * 2 ^ j)) (fast (3 + j) (4 + j) ((-18) * 2 ^ j) ((-8) * 2
  ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (qnode ((-10) * 2 ^ j) (4 * 2 ^
  j) (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-4) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j)
  ((-6) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j)
  (0 * 2 ^ j) ((-10) * 2 ^ j) ((-6) * 2 ^ j)) (fast (4 + j) (2 + j) ((-22) * 2 ^ j) (0 * 2 ^ j)
  (2 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))) (qnode ((-10) * 2 ^ j) ((-4) * 2 ^ j)
  (fast (2 + j) (4 + j) ((-10) * 2 ^ j) ((-16) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j)
  ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-18) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^
  j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (4 + j) (2 + j) ((-22) * 2 ^ j) ((-4) * 2 ^ j) ((-2)
  * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j)) (fast (3 + j) (3 + j) ((-14) * 2 ^ j)
  ((-12) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-10) * 2 ^ j)))

theorem nineScaledPartbb_height (j : ℕ) : (nineScaledPartbb j).height ≤ 2 * j + 7 := by
  unfold nineScaledPartbb
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbb_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : SideHi d ((-6) * 2 ^ j) (0 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbb j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbb
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

/-- A subtree of `nineScaled` (10 leaves). -/
noncomputable def nineScaledPartbca (j : ℕ) : Strat (Fin 2) Unit :=
  qnode ((-2) * 2 ^ j) (8 * 2 ^ j) (fast (1 + j) (5 + j) ((-2) * 2 ^ j) ((-14) * 2 ^ j) (8 * 2 ^
  j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (4 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (6
  * 2 ^ j) (8 * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2 ^ j)) (qnode ((-2) * 2 ^ j) (12 * 2 ^ j) (fast (1
  + j) (4 + j) ((-2) * 2 ^ j) (2 * 2 ^ j) (12 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j))
  (fast (2 + j) (3 + j) ((-6) * 2 ^ j) (8 * 2 ^ j) (6 * 2 ^ j) (12 * 2 ^ j) ((-2) * 2 ^ j) ((-2)
  * 2 ^ j)) (qnode ((-2) * 2 ^ j) (14 * 2 ^ j) (fast (1 + j) (3 + j) ((-2) * 2 ^ j) (10 * 2 ^ j)
  (14 * 2 ^ j) (0 * 2 ^ j) ((-1) * 2 ^ j) (0 * 2 ^ j)) (fast (2 + j) (2 + j) ((-6) * 2 ^ j) (12 *
  2 ^ j) (0 * 2 ^ j) (14 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (fast (2 + j) (2 + j) ((-4) * 2
  ^ j) (14 * 2 ^ j) (14 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j)) (fast (3 + j) (1 + j)
  ((-8) * 2 ^ j) (12 * 2 ^ j) (13 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j))) (fast (3 +
  j) (2 + j) ((-8) * 2 ^ j) (8 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)))
  (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-6) * 2 ^ j) ((-2) *
  2 ^ j))

theorem nineScaledPartbca_height (j : ℕ) : (nineScaledPartbca j).height ≤ 2 * j + 6 := by
  unfold nineScaledPartbca
  repeat' (refine qnode_height _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals exact fast_height_le _ (by omega)

theorem nineScaledPartbca_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (f1 : SideHi d (0 * 2 ^ j) (0 * 2 ^ j)) (f2 : DiffLo d (0 * 2 ^ j) ((-6) * 2 ^ j)) (f3 :
    SideLo d ((-6) * 2 ^ j) (6 * 2 ^ j))
    (a : Unit) : ¬ (nineScaledPartbca j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaledPartbca
  repeat' (refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f a => ?_) (fun f a => ?_)
              (fun f a => ?_) (fun f a => ?_) a)
  all_goals (refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
                (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
              (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega))

end TwoDim

end SPLP
