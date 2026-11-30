import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimUniform

/-!
# Two coordinates: `2j + 8` queries for integer demands in `[-6·2^j, 6·2^j]`

`two_dim_fast_strategy_intVal` needs `2k + 3` queries for demands in `[-2^k, 2^k]`, so
`2j + 9` for `4·2^j < R ≤ 8·2^j`. Here the tree of `SPLP/TwoDimSix.lean` (two or three queries,
then `TwoDim.fast` on a rectangle) is multiplied by `2^j`: queries at the origin, at distance
`4·2^j` on an axis and at `(±4·2^j, ±4·2^j)` in the plane of the sum and the difference, then
`fast` on a rectangle with sides `2^(nu+j)`, `2^(nv+j)`. This saves one query for
`4·2^j < R ≤ 6·2^j`. The rectangles and records at the leaves are not those of
`TwoDim.sixRefuter` multiplied by `2^j` (several of those are valid only at scale one); they
were found by a search at scales `1, 2, 3` on a finite model (not part of the proof).

* `TwoDim.sixScaled`, `TwoDim.sixScaled_height`, `TwoDim.sixScaled_no_reach`: the tree, its
  height `≤ 2j + 8`, and: no branch agrees with an infeasible full hypothesis with demands at
  most `6·2^j`.
* `two_dim_six_scaled_strategy_intVal`: for `R ≤ 6·2^j` a strategy with `2j + 8` queries
  (`_nonneg`: the preprint's convention).
* `two_dim_exact_six_scaled`: if `⌊(7·2^(j+2) + 5)/3⌋ ≤ 2R` and `R ≤ 6·2^j`, the number of
  queries is exactly `2j + 8`; the lower bound is `two_dim_lower_odd`. The range of `R` is
  `6`; `10, 11, 12`; `20, …, 24`; `38, …, 48` for `j = 0, 1, 2, 3`.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim

/-- The refuting tree for demands at most `6 · 2^j`: the tree for `6` with every query and
every rectangle multiplied by `2^j`. -/
noncomputable def sixScaled (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) (0 * 2 ^ j)
    (qnode (4 * 2 ^ j) (0 * 2 ^ j)
      (fast (3 + j) (4 + j) (4 * 2 ^ j) ((-8) * 2 ^ j)
        (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j))
      (fast (2 + j) (5 + j) (0 * 2 ^ j) ((-20) * 2 ^ j)
        (0 * 2 ^ j) (0 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j))
      (qnode (4 * 2 ^ j) (4 * 2 ^ j)
        (fast (3 + j) (3 + j) (4 * 2 ^ j) (0 * 2 ^ j)
          (4 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j))
        (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-4) * 2 ^ j)
          (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) (0 * 2 ^ j) (4 * 2 ^ j)
          (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (0 * 2 ^ j)
          (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j)))
      (qnode (4 * 2 ^ j) ((-4) * 2 ^ j)
        (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-8) * 2 ^ j)
          ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j))
        (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-16) * 2 ^ j)
          (0 * 2 ^ j) ((-4) * 2 ^ j) (2 * 2 ^ j) (4 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-4) * 2 ^ j) ((-4) * 2 ^ j)
          (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j))
        (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-12) * 2 ^ j)
          (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))))
    (qnode ((-4) * 2 ^ j) (0 * 2 ^ j)
      (fast (2 + j) (5 + j) ((-4) * 2 ^ j) ((-20) * 2 ^ j)
        (0 * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j))
      (fast (3 + j) (4 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)
        (0 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j))
      (qnode ((-4) * 2 ^ j) (4 * 2 ^ j)
        (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-4) * 2 ^ j)
          (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (0 * 2 ^ j)
          (0 * 2 ^ j) (4 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j))
        (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (4 * 2 ^ j)
          (4 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (0 * 2 ^ j)
          (2 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j)))
      (qnode ((-4) * 2 ^ j) ((-4) * 2 ^ j)
        (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-16) * 2 ^ j)
          ((-4) * 2 ^ j) (0 * 2 ^ j) ((-2) * 2 ^ j) ((-4) * 2 ^ j))
        (fast (3 + j) (3 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)
          (0 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j))
        (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-4) * 2 ^ j)
          ((-2) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j))
        (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-12) * 2 ^ j)
          ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))))
    (qnode (0 * 2 ^ j) (4 * 2 ^ j)
      (qnode (4 * 2 ^ j) (4 * 2 ^ j)
        (fast (3 + j) (3 + j) (4 * 2 ^ j) (0 * 2 ^ j)
          (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j))
        (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-4) * 2 ^ j)
          (4 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) (0 * 2 ^ j) (4 * 2 ^ j)
          (4 * 2 ^ j) (4 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-4) * 2 ^ j) (0 * 2 ^ j)
          (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)))
      (qnode ((-4) * 2 ^ j) (4 * 2 ^ j)
        (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-4) * 2 ^ j)
          (4 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) ((-12) * 2 ^ j) (0 * 2 ^ j)
          (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j))
        (fast (3 + j) (3 + j) ((-8) * 2 ^ j) (4 * 2 ^ j)
          (4 * 2 ^ j) (4 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-16) * 2 ^ j) (0 * 2 ^ j)
          (2 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j)))
      (fast (4 + j) (3 + j) ((-8) * 2 ^ j) (4 * 2 ^ j)
        (4 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
      (fast (5 + j) (2 + j) ((-20) * 2 ^ j) (0 * 2 ^ j)
        (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)))
    (qnode (0 * 2 ^ j) ((-4) * 2 ^ j)
      (qnode (4 * 2 ^ j) ((-4) * 2 ^ j)
        (fast (3 + j) (3 + j) (4 * 2 ^ j) ((-8) * 2 ^ j)
          ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j))
        (fast (2 + j) (4 + j) (0 * 2 ^ j) ((-16) * 2 ^ j)
          ((-4) * 2 ^ j) ((-4) * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-4) * 2 ^ j) ((-4) * 2 ^ j)
          (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) (0 * 2 ^ j) ((-12) * 2 ^ j)
          ((-4) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)))
      (qnode ((-4) * 2 ^ j) ((-4) * 2 ^ j)
        (fast (2 + j) (4 + j) ((-4) * 2 ^ j) ((-16) * 2 ^ j)
          ((-4) * 2 ^ j) ((-4) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) ((-12) * 2 ^ j) ((-8) * 2 ^ j)
          (0 * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j))
        (fast (4 + j) (2 + j) ((-16) * 2 ^ j) ((-4) * 2 ^ j)
          ((-2) * 2 ^ j) ((-4) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j))
        (fast (3 + j) (3 + j) ((-8) * 2 ^ j) ((-12) * 2 ^ j)
          ((-4) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j)))
      (fast (5 + j) (2 + j) ((-20) * 2 ^ j) ((-4) * 2 ^ j)
        ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))
      (fast (4 + j) (3 + j) ((-8) * 2 ^ j) ((-12) * 2 ^ j)
        ((-4) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)))

/-- The tree asks at most `2j + 8` queries on every branch. -/
theorem sixScaled_height (j : ℕ) : (sixScaled j).height ≤ 2 * j + 8 := by
  unfold sixScaled
  exact
    qnode_height_of (2 * j + 8) (2 * j + 7) (by omega)
      (qnode_height_of (2 * j + 7) (2 * j + 6) (by omega)
        (fast_height_le (2 * j + 6) (by omega))
        (fast_height_le (2 * j + 6) (by omega))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))))
      (qnode_height_of (2 * j + 7) (2 * j + 6) (by omega)
        (fast_height_le (2 * j + 6) (by omega))
        (fast_height_le (2 * j + 6) (by omega))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))))
      (qnode_height_of (2 * j + 7) (2 * j + 6) (by omega)
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (fast_height_le (2 * j + 6) (by omega))
        (fast_height_le (2 * j + 6) (by omega)))
      (qnode_height_of (2 * j + 7) (2 * j + 6) (by omega)
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (qnode_height_of (2 * j + 6) (2 * j + 5) (by omega)
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega))
          (fast_height_le (2 * j + 5) (by omega)))
        (fast_height_le (2 * j + 6) (by omega))
        (fast_height_le (2 * j + 6) (by omega)))

/-- **Every infeasible full hypothesis with demands at most `6 · 2^j` is refuted on every
branch.** At each of the `40` leaves the invariant of `fast_no_reach` is linear integer
arithmetic in the demands and in `2^j` (`omega`). -/
theorem sixScaled_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 6 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (sixScaled j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sixScaled
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
    (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf_scaled d hinf j 3 4 4 (-8) 0 0 4 4 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 2 5 0 (-20) 0 0 2 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 3 3 4 0 4 0 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 2 4 0 (-4) 0 4 0 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 0 4 0 4 4 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-4) 0 0 0 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 3 3 4 (-8) (-4) 0 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 2 4 0 (-16) 0 (-4) 2 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-4) (-4) 0 0 4 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 0 (-12) 0 (-4) 0 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf_scaled d hinf j 2 5 (-4) (-20) 0 0 (-2) 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 3 4 (-12) (-8) 0 0 (-4) (-4) ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 2 4 (-4) (-4) 4 0 0 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-12) 0 0 4 (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-8) 4 4 0 (-4) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-16) 0 2 0 (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 2 4 (-4) (-16) (-4) 0 (-2) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-12) (-8) 0 (-4) (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-16) (-4) (-2) 0 (-4) (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-8) (-12) (-4) 0 0 (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 3 3 4 0 4 0 0 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 2 4 0 (-4) 4 4 0 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 0 4 4 4 4 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-4) 0 0 0 0 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 2 4 (-4) (-4) 4 4 0 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-12) 0 0 4 0 (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-8) 4 4 4 (-4) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-16) 0 2 4 0 (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 4 3 (-8) 4 4 4 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 5 2 (-20) 0 2 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 3 3 4 (-8) (-4) 0 4 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 2 4 0 (-16) (-4) (-4) 2 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-4) (-4) 0 0 4 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 0 (-12) (-4) (-4) 0 4 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j 2 4 (-4) (-16) (-4) (-4) (-2) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-12) (-8) 0 (-4) (-4) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 4 2 (-16) (-4) (-2) (-4) (-4) 0 ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j 3 3 (-8) (-12) (-4) (-4) 0 (-4) ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 5 2 (-20) (-4) (-2) 0 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine fast_leaf_scaled d hinf j 4 3 (-8) (-12) (-4) (-4) 0 0 ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)

end TwoDim

open TwoDim

/-- **Two coordinates, `R ≤ 6·2^j`: `2j + 8` queries.** Integer demands in `[-R, R]`. There is
a decision tree that asks at most `2j + 8` label vectors on every branch and whose result meets
every demand of every hypothesis that agrees (weak convention) with all answers on the
branch. -/
theorem two_dim_six_scaled_strategy_intVal (R j : ℕ) (hR : R ≤ 6 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter 6 8 sixScaled
    (fun j d hd hinf a => sixScaled_no_reach j d hd hinf a) sixScaled_height R j hR

/-- `two_dim_six_scaled_strategy_intVal` under the preprint's convention. -/
theorem two_dim_six_scaled_strategy_intVal_nonneg (R j : ℕ) (hR : R ≤ 6 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter_nonneg 6 8 sixScaled
    (fun j d hd hinf a => sixScaled_no_reach j d hd hinf a) sixScaled_height R j hR

/-- **Two coordinates, `⌊(7·2^(j+2) + 5)/3⌋ ≤ 2R` and `R ≤ 6·2^j`: exactly `2j + 8` queries**
(weak convention). Integer demands in `[-R, R]`. Some decision tree of height at most `2j + 8`
returns a point that meets every demand of every hypothesis that agrees with all answers on its
branch, and for every decision tree of height at most `2j + 7` some hypothesis agrees with all
answers of a branch whose result misses one of its demands. The range of `R` is `6`;
`10, 11, 12`; `20, …, 24`; `38, …, 48` for `j = 0, 1, 2, 3`. -/
theorem two_dim_exact_six_scaled (j R : ℕ) (hR : (7 * 2 ^ (j + 2) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 6 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_six_scaled_strategy_intVal R j hR',
    fun S hS => two_dim_lower_odd (j + 2) R hR S (by omega)⟩

/-- `two_dim_exact_six_scaled` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_six_scaled_nonneg (j R : ℕ) (hR : (7 * 2 ^ (j + 2) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 6 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_six_scaled_strategy_intVal_nonneg R j hR',
    fun S hS => two_dim_lower_odd_nonneg (j + 2) R hR S (by omega)⟩

/-- The range of `two_dim_exact_six_scaled` is not empty: it contains `R = 6·2^j`. -/
theorem two_dim_exact_six_scaled_range (j : ℕ) :
    (7 * 2 ^ (j + 2) + 5) / 3 ≤ 2 * (6 * 2 ^ j) := by
  have h : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  omega

end SPLP
