import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledNineC
import SPLP.TwoDimUniform

/-!
# Two coordinates: `2j + 9` queries for integer demands in `[-9·2^j, 9·2^j]`

`two_dim_fast_strategy_intVal` needs `2k + 3` queries for demands in `[-2^k, 2^k]`, so
`2j + 11` for `8·2^j < R ≤ 16·2^j`, and `two_dim_six_scaled_strategy_intVal` needs `2j + 10`
for `R ≤ 12·2^j`. Here a tree with `2j + 9` queries is given for `R ≤ 9·2^j`: up to seven
queries at points whose sum and difference are multiples of `2·2^j`, then `TwoDim.fast` on a
rectangle with sides `2^(nu+j)`, `2^(nv+j)`. With the lower bound `two_dim_lower_even` the
number of queries is exact on a range of `R`.

* `TwoDim.nineScaled`, `TwoDim.nineScaled_height`, `TwoDim.nineScaled_no_reach`: the tree
  (`117` queries, `352` leaves; its parts are in `SPLP/TwoDimScaledNineA.lean`, `…B.lean` and
  `…C.lean`), its height `≤ 2j + 9`, and: no branch agrees with an infeasible full hypothesis
  with demands at most `9·2^j`. At each leaf the invariant of `TwoDim.fast_no_reach` is linear
  integer arithmetic in the demands and in `2^j` (`omega`).
* `two_dim_nine_scaled_strategy_intVal`: for `R ≤ 9·2^j` a strategy with `2j + 9` queries
  (`_nonneg`: the preprint's convention).
* `two_dim_exact_nine_scaled`: if `⌊(5·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 9·2^j`, the number of
  queries is exactly `2j + 9`. The range of `R` is `8, 9`; `14, …, 18`; `28, …, 36`;
  `54, …, 72` for `j = 0, 1, 2, 3`.

The queries were found by a search in a model that has only the centres of the hypotheses and
the rectangles; the rectangles and records at the leaves by a search on a finite model of the
hypotheses at scales `1` and `2`, each candidate then checked for every scale by an SMT solver.
None of this is part of the proof.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim


/-- The refuting tree for demands at most `9 · 2^j`: every query and every rectangle is a
multiple of `2^j`. -/
noncomputable def nineScaled (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) (0 * 2 ^ j) (qnode (6 * 2 ^ j) (0 * 2 ^ j) (nineScaledPartaa j) (qnode (2 * 2
  ^ j) (0 * 2 ^ j) (fast (2 + j) (5 + j) (2 * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (2 *
  2 ^ j) (2 * 2 ^ j)) (fast (1 + j) (6 + j) (0 * 2 ^ j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) (1 * 2 ^ j)) (nineScaledPartabc j) (nineScaledPartabd j)) (qnode (6 * 2 ^ j) (6 * 2
  ^ j) (nineScaledPartaca j) (nineScaledPartacb j) (nineScaledPartacc j) (nineScaledPartacd j))
  (qnode (6 * 2 ^ j) ((-6) * 2 ^ j) (nineScaledPartada j) (nineScaledPartadb j)
  (nineScaledPartadc j) (nineScaledPartadd j))) (qnode ((-6) * 2 ^ j) (0 * 2 ^ j) (qnode ((-2) *
  2 ^ j) (0 * 2 ^ j) (fast (1 + j) (6 + j) ((-2) * 2 ^ j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)
  (0 * 2 ^ j) ((-1) * 2 ^ j)) (fast (2 + j) (5 + j) ((-6) * 2 ^ j) ((-16) * 2 ^ j) (0 * 2 ^ j) (0
  * 2 ^ j) ((-2) * 2 ^ j) ((-2) * 2 ^ j)) (nineScaledPartbac j) (nineScaledPartbad j))
  (nineScaledPartbb j) (qnode ((-6) * 2 ^ j) (6 * 2 ^ j) (nineScaledPartbca j) (nineScaledPartbcb
  j) (nineScaledPartbcc j) (nineScaledPartbcd j)) (qnode ((-6) * 2 ^ j) ((-6) * 2 ^ j)
  (nineScaledPartbda j) (nineScaledPartbdb j) (nineScaledPartbdc j) (nineScaledPartbdd j)))
  (qnode (0 * 2 ^ j) (6 * 2 ^ j) (qnode (6 * 2 ^ j) (6 * 2 ^ j) (nineScaledPartcaa j)
  (nineScaledPartcab j) (nineScaledPartcac j) (nineScaledPartcad j)) (qnode ((-6) * 2 ^ j) (6 * 2
  ^ j) (nineScaledPartcba j) (nineScaledPartcbb j) (nineScaledPartcbc j) (nineScaledPartcbd j))
  (nineScaledPartcc j) (qnode (0 * 2 ^ j) (2 * 2 ^ j) (nineScaledPartcda j) (nineScaledPartcdb j)
  (fast (5 + j) (2 + j) ((-16) * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (2 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^
  j)) (fast (6 + j) (1 + j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (1 * 2 ^ j) (0 * 2 ^ j) (0 *
  2 ^ j)))) (qnode (0 * 2 ^ j) ((-6) * 2 ^ j) (qnode (6 * 2 ^ j) ((-6) * 2 ^ j)
  (nineScaledPartdaa j) (nineScaledPartdab j) (nineScaledPartdac j) (nineScaledPartdad j)) (qnode
  ((-6) * 2 ^ j) ((-6) * 2 ^ j) (nineScaledPartdba j) (nineScaledPartdbb j) (nineScaledPartdbc j)
  (nineScaledPartdbd j)) (qnode (0 * 2 ^ j) ((-2) * 2 ^ j) (nineScaledPartdca j)
  (nineScaledPartdcb j) (fast (6 + j) (1 + j) ((-34) * 2 ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) ((-1) *
  2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (2 + j) ((-16) * 2 ^ j) ((-6) * 2 ^ j) ((-2) * 2
  ^ j) ((-2) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))) (nineScaledPartdd j))

/-- The tree asks at most `2j + 9` queries on every branch. -/
theorem nineScaled_height (j : ℕ) : (nineScaled j).height ≤ 2 * j + 9 := by
  unfold nineScaled
  refine qnode_height _ _ _ _ _ _ (2 * j + 8) ?_ ?_ ?_ ?_
  · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
    · exact nineScaledPartaa_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · exact nineScaledPartabc_height j
      · exact nineScaledPartabd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartaca_height j
      · exact nineScaledPartacb_height j
      · exact nineScaledPartacc_height j
      · exact nineScaledPartacd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartada_height j
      · exact nineScaledPartadb_height j
      · exact nineScaledPartadc_height j
      · exact nineScaledPartadd_height j
  · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · exact nineScaledPartbac_height j
      · exact nineScaledPartbad_height j
    · exact nineScaledPartbb_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartbca_height j
      · exact nineScaledPartbcb_height j
      · exact nineScaledPartbcc_height j
      · exact nineScaledPartbcd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartbda_height j
      · exact nineScaledPartbdb_height j
      · exact nineScaledPartbdc_height j
      · exact nineScaledPartbdd_height j
  · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartcaa_height j
      · exact nineScaledPartcab_height j
      · exact nineScaledPartcac_height j
      · exact nineScaledPartcad_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartcba_height j
      · exact nineScaledPartcbb_height j
      · exact nineScaledPartcbc_height j
      · exact nineScaledPartcbd_height j
    · exact nineScaledPartcc_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartcda_height j
      · exact nineScaledPartcdb_height j
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
  · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartdaa_height j
      · exact nineScaledPartdab_height j
      · exact nineScaledPartdac_height j
      · exact nineScaledPartdad_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartdba_height j
      · exact nineScaledPartdbb_height j
      · exact nineScaledPartdbc_height j
      · exact nineScaledPartdbd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
      · exact nineScaledPartdca_height j
      · exact nineScaledPartdcb_height j
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
    · exact nineScaledPartdd_height j

/-- **Every infeasible full hypothesis with demands at most `9 · 2^j` is refuted on every
branch.** At each of the `352` leaves the invariant of `fast_no_reach`, or a contradiction
between the facts on the path and the range, is linear integer arithmetic
(`omega`, with `2^j` as one more unknown). -/
theorem nineScaled_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 9 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (nineScaled j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold nineScaled
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
    (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · exact nineScaledPartaa_no_reach j d hd hinf f1 f2 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · exact nineScaledPartabc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartabd_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartaca_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartacb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartacc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartacd_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartada_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartadb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartadc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartadd_no_reach j d hd hinf f1 f2 f3 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · exact nineScaledPartbac_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbad_no_reach j d hd hinf f1 f2 f3 a
    · exact nineScaledPartbb_no_reach j d hd hinf f1 f2 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartbca_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbcb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbcc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbcd_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartbda_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbdb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbdc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartbdd_no_reach j d hd hinf f1 f2 f3 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartcaa_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcab_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcac_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcad_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartcba_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcbb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcbc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcbd_no_reach j d hd hinf f1 f2 f3 a
    · exact nineScaledPartcc_no_reach j d hd hinf f1 f2 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartcda_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartcdb_no_reach j d hd hinf f1 f2 f3 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartdaa_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdab_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdac_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdad_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartdba_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdbb_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdbc_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdbd_no_reach j d hd hinf f1 f2 f3 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact nineScaledPartdca_no_reach j d hd hinf f1 f2 f3 a
      · exact nineScaledPartdcb_no_reach j d hd hinf f1 f2 f3 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · exact nineScaledPartdd_no_reach j d hd hinf f1 f2 a

end TwoDim

open TwoDim

/-- **Two coordinates, `R ≤ 9·2^j`: `2j + 9` queries.** Integer demands in `[-R, R]`. There
is a decision tree that asks at most `2j + 9` label vectors on every branch and whose result
meets every demand of every hypothesis that agrees (weak convention) with all answers on the
branch. -/
theorem two_dim_nine_scaled_strategy_intVal (R j : ℕ) (hR : R ≤ 9 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter 9 9 nineScaled
    (fun j d hd hinf a => nineScaled_no_reach j d hd hinf a) nineScaled_height R j hR

/-- `two_dim_nine_scaled_strategy_intVal` under the preprint's convention. -/
theorem two_dim_nine_scaled_strategy_intVal_nonneg (R j : ℕ) (hR : R ≤ 9 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter_nonneg 9 9 nineScaled
    (fun j d hd hinf a => nineScaled_no_reach j d hd hinf a) nineScaled_height R j hR

/-- **Two coordinates, `⌊(5·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 9·2^j`: exactly `2j + 9`
queries** (weak convention). Integer demands in `[-R, R]`. Some decision tree of height at most
`2j + 9` returns a point that meets every demand of every hypothesis that agrees with all
answers on its branch, and for every decision tree of height at most `2j + 8` some hypothesis
agrees with all answers of a branch whose result misses one of its demands. The range of `R`
is `8, 9`; `14, …, 18`; `28, …, 36`; `54, …, 72` for `j = 0, 1, 2, 3`. -/
theorem two_dim_exact_nine_scaled (j R : ℕ) (hR : (5 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 9 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_nine_scaled_strategy_intVal R j hR',
    fun S hS => two_dim_lower_even (j + 3) R hR S (by omega)⟩

/-- `two_dim_exact_nine_scaled` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_nine_scaled_nonneg (j R : ℕ) (hR : (5 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 9 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 8 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_nine_scaled_strategy_intVal_nonneg R j hR',
    fun S hS => two_dim_lower_even_nonneg (j + 3) R hR S (by omega)⟩

/-- The range of `two_dim_exact_nine_scaled` is not empty: it contains `R = 9·2^j`. -/
theorem two_dim_exact_nine_scaled_range (j : ℕ) :
    (5 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * (9 * 2 ^ j) := by
  have h : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  omega

end SPLP
