import Mathlib
import SPLP.TwoDimSix
import SPLP.TwoDimSevenE
import SPLP.TwoDimUniform

/-!
# Two coordinates: exactly `8` queries for integer demands in `[-7, 7]`

`SPLP/TwoDimSix.lean` has a strategy with `8` queries for `R ≤ 6`, and `SPLP/TwoDimExact.lean`
shows that `7` queries are not enough for `R ≥ 6`. Here a strategy with `8` queries is given
for `R ≤ 7`, so the number of queries for `R = 7` is exactly `8` (`two_dim_exact_seven`).
(`two_dim_fast_strategy_intVal` needs `9`.)

The strategy is a tree of queries at points with integer sum and difference
(`TwoDim.qnode`), each branch of which ends with the strategy `TwoDim.fast` of
`SPLP/TwoDimFast.lean` on a rectangle, or with no hypothesis left: `277` queries, `700` calls of
`fast`, `132` branches on which the facts given by the answers contradict the range of the
demands. The proof is the same step at every node (`qnode_no_reach`) and, at every leaf, linear
integer arithmetic (`omega`) for the invariant of `fast_no_reach` or for the contradiction.
Unlike the trees of `SPLP/TwoDimScaledSix.lean` and `SPLP/TwoDimScaledNine.lean`, this one cannot
be multiplied by `2^j`: `2j + 8` queries are not enough for `R = 7·2^j` when `j ≥ 1`
(`two_dim_seven_not_scalable`, from `two_dim_lower_even`).

* `TwoDim.sevenRefuter`, `TwoDim.sevenRefuter_height`, `TwoDim.sevenRefuter_no_reach`: the tree
  (its parts are in `SPLP/TwoDimSevenA.lean` to `SPLP/TwoDimSevenE.lean`), its height `≤ 8`, and:
  no branch agrees with an infeasible full hypothesis with demands at most `7`.
* `two_dim_seven_strategy`, `two_dim_seven_strategy_intVal`: the strategy with `8` queries for
  integer demand values of absolute value at most `7`, and for the values `-R, …, R`, `R ≤ 7`.
* `two_dim_exact_seven`: for `R = 7` the number of queries is exactly `8` (`_nonneg`: the
  preprint's convention).

The tree was found by a greedy search on a finite model of the hypotheses (at each node the
query whose answers leave the fewest hypotheses with equal gaps; not part of the proof).
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim


/-- The refuting tree for demands at most `7`. -/
noncomputable def sevenRefuter : Strat (Fin 2) Unit :=
  qnode 0 0 (qnode 4 0 (qnode 7 0 sevenRefuterPartaaa sevenRefuterPartaab (qnode 7 3
  sevenRefuterPartaaca sevenRefuterPartaacb sevenRefuterPartaacc sevenRefuterPartaacd) (qnode 7
  (-3) sevenRefuterPartaada sevenRefuterPartaadb sevenRefuterPartaadc sevenRefuterPartaadd))
  (fast 2 5 0 (-16) 0 0 0 0) (qnode 4 4 (qnode 7 3 sevenRefuterPartacaa sevenRefuterPartacab
  sevenRefuterPartacac sevenRefuterPartacad) (fast 2 4 0 (-3) 0 4 2 1) (qnode 3 7
  sevenRefuterPartacca sevenRefuterPartaccb sevenRefuterPartaccc sevenRefuterPartaccd) (fast 4 2
  (-3) 0 2 1 4 4)) (qnode 4 (-4) (qnode 7 (-3) sevenRefuterPartadaa sevenRefuterPartadab
  sevenRefuterPartadac sevenRefuterPartadad) (fast 2 4 0 (-13) 0 (-4) 1 2) (fast 4 2 (-3) (-4)
  (-2) (-1) 4 4) (qnode 3 (-7) sevenRefuterPartadda sevenRefuterPartaddb sevenRefuterPartaddc
  sevenRefuterPartaddd))) (qnode (-4) 0 (fast 2 5 (-4) (-16) 0 0 0 0) (qnode (-7) 0
  sevenRefuterPartbba sevenRefuterPartbbb (qnode (-7) 3 sevenRefuterPartbbca sevenRefuterPartbbcb
  sevenRefuterPartbbcc sevenRefuterPartbbcd) (qnode (-7) (-3) sevenRefuterPartbbda
  sevenRefuterPartbbdb sevenRefuterPartbbdc sevenRefuterPartbbdd)) (qnode (-4) 4 (fast 2 4 (-4)
  (-3) 4 0 (-2) (-1)) (qnode (-7) 3 sevenRefuterPartbcba sevenRefuterPartbcbb
  sevenRefuterPartbcbc sevenRefuterPartbcbd) (qnode (-3) 7 sevenRefuterPartbcca
  sevenRefuterPartbccb sevenRefuterPartbccc sevenRefuterPartbccd) (fast 4 2 (-13) 0 1 2 (-4)
  (-4))) (qnode (-4) (-4) (fast 2 4 (-4) (-13) (-4) 0 (-1) (-2)) (qnode (-7) (-3)
  sevenRefuterPartbdba sevenRefuterPartbdbb sevenRefuterPartbdbc sevenRefuterPartbdbd) (fast 4 2
  (-13) (-4) (-1) (-2) (-4) (-4)) (qnode (-3) (-7) sevenRefuterPartbdda sevenRefuterPartbddb
  sevenRefuterPartbddc sevenRefuterPartbddd))) (qnode 0 4 (qnode 4 4 (qnode 7 3
  sevenRefuterPartcaaa sevenRefuterPartcaab sevenRefuterPartcaac sevenRefuterPartcaad) (fast 2 4
  0 (-3) 4 4 2 1) (qnode 3 7 sevenRefuterPartcaca sevenRefuterPartcacb sevenRefuterPartcacc
  sevenRefuterPartcacd) (fast 4 2 (-3) 0 2 1 0 4)) (qnode (-4) 4 (fast 2 4 (-4) (-3) 4 4 (-2)
  (-1)) (qnode (-7) 3 sevenRefuterPartcbba sevenRefuterPartcbbb sevenRefuterPartcbbc
  sevenRefuterPartcbbd) (qnode (-3) 7 sevenRefuterPartcbca sevenRefuterPartcbcb
  sevenRefuterPartcbcc sevenRefuterPartcbcd) (fast 4 2 (-13) 0 1 2 0 (-4))) (qnode 0 7 (qnode 3 7
  sevenRefuterPartccaa sevenRefuterPartccab sevenRefuterPartccac sevenRefuterPartccad) (qnode
  (-3) 7 sevenRefuterPartccba sevenRefuterPartccbb sevenRefuterPartccbc sevenRefuterPartccbd)
  sevenRefuterPartccc sevenRefuterPartccd) (fast 5 2 (-16) 0 0 0 0 0)) (qnode 0 (-4) (qnode 4
  (-4) (qnode 7 (-3) sevenRefuterPartdaaa sevenRefuterPartdaab sevenRefuterPartdaac
  sevenRefuterPartdaad) (fast 2 4 0 (-13) (-4) (-4) 1 2) (fast 4 2 (-3) (-4) (-2) (-1) 4 0)
  (qnode 3 (-7) sevenRefuterPartdada sevenRefuterPartdadb sevenRefuterPartdadc
  sevenRefuterPartdadd)) (qnode (-4) (-4) (fast 2 4 (-4) (-13) (-4) (-4) (-1) (-2)) (qnode (-7)
  (-3) sevenRefuterPartdbba sevenRefuterPartdbbb sevenRefuterPartdbbc sevenRefuterPartdbbd) (fast
  4 2 (-13) (-4) (-1) (-2) (-4) 0) (qnode (-3) (-7) sevenRefuterPartdbda sevenRefuterPartdbdb
  sevenRefuterPartdbdc sevenRefuterPartdbdd)) (fast 5 2 (-16) (-4) 0 0 0 0) (qnode 0 (-7) (qnode
  3 (-7) sevenRefuterPartddaa sevenRefuterPartddab sevenRefuterPartddac sevenRefuterPartddad)
  (qnode (-3) (-7) sevenRefuterPartddba sevenRefuterPartddbb sevenRefuterPartddbc
  sevenRefuterPartddbd) sevenRefuterPartddc sevenRefuterPartddd))

/-- The tree asks at most `8` queries on every branch. -/
theorem sevenRefuter_height : (sevenRefuter).height ≤ 8 := by
  unfold sevenRefuter
  refine qnode_height _ _ _ _ _ _ (7) ?_ ?_ ?_ ?_
  · refine qnode_height _ _ _ _ _ _ (6) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact sevenRefuterPartaaa_height
      · exact sevenRefuterPartaab_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartaaca_height
        · exact sevenRefuterPartaacb_height
        · exact sevenRefuterPartaacc_height
        · exact sevenRefuterPartaacd_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartaada_height
        · exact sevenRefuterPartaadb_height
        · exact sevenRefuterPartaadc_height
        · exact sevenRefuterPartaadd_height
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartacaa_height
        · exact sevenRefuterPartacab_height
        · exact sevenRefuterPartacac_height
        · exact sevenRefuterPartacad_height
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartacca_height
        · exact sevenRefuterPartaccb_height
        · exact sevenRefuterPartaccc_height
        · exact sevenRefuterPartaccd_height
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartadaa_height
        · exact sevenRefuterPartadab_height
        · exact sevenRefuterPartadac_height
        · exact sevenRefuterPartadad_height
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartadda_height
        · exact sevenRefuterPartaddb_height
        · exact sevenRefuterPartaddc_height
        · exact sevenRefuterPartaddd_height
  · refine qnode_height _ _ _ _ _ _ (6) ?_ ?_ ?_ ?_
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact sevenRefuterPartbba_height
      · exact sevenRefuterPartbbb_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbbca_height
        · exact sevenRefuterPartbbcb_height
        · exact sevenRefuterPartbbcc_height
        · exact sevenRefuterPartbbcd_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbbda_height
        · exact sevenRefuterPartbbdb_height
        · exact sevenRefuterPartbbdc_height
        · exact sevenRefuterPartbbdd_height
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbcba_height
        · exact sevenRefuterPartbcbb_height
        · exact sevenRefuterPartbcbc_height
        · exact sevenRefuterPartbcbd_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbcca_height
        · exact sevenRefuterPartbccb_height
        · exact sevenRefuterPartbccc_height
        · exact sevenRefuterPartbccd_height
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbdba_height
        · exact sevenRefuterPartbdbb_height
        · exact sevenRefuterPartbdbc_height
        · exact sevenRefuterPartbdbd_height
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartbdda_height
        · exact sevenRefuterPartbddb_height
        · exact sevenRefuterPartbddc_height
        · exact sevenRefuterPartbddd_height
  · refine qnode_height _ _ _ _ _ _ (6) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartcaaa_height
        · exact sevenRefuterPartcaab_height
        · exact sevenRefuterPartcaac_height
        · exact sevenRefuterPartcaad_height
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartcaca_height
        · exact sevenRefuterPartcacb_height
        · exact sevenRefuterPartcacc_height
        · exact sevenRefuterPartcacd_height
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartcbba_height
        · exact sevenRefuterPartcbbb_height
        · exact sevenRefuterPartcbbc_height
        · exact sevenRefuterPartcbbd_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartcbca_height
        · exact sevenRefuterPartcbcb_height
        · exact sevenRefuterPartcbcc_height
        · exact sevenRefuterPartcbcd_height
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartccaa_height
        · exact sevenRefuterPartccab_height
        · exact sevenRefuterPartccac_height
        · exact sevenRefuterPartccad_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartccba_height
        · exact sevenRefuterPartccbb_height
        · exact sevenRefuterPartccbc_height
        · exact sevenRefuterPartccbd_height
      · exact sevenRefuterPartccc_height
      · exact sevenRefuterPartccd_height
    · exact fast_height_le _ (by omega)
  · refine qnode_height _ _ _ _ _ _ (6) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartdaaa_height
        · exact sevenRefuterPartdaab_height
        · exact sevenRefuterPartdaac_height
        · exact sevenRefuterPartdaad_height
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartdada_height
        · exact sevenRefuterPartdadb_height
        · exact sevenRefuterPartdadc_height
        · exact sevenRefuterPartdadd_height
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartdbba_height
        · exact sevenRefuterPartdbbb_height
        · exact sevenRefuterPartdbbc_height
        · exact sevenRefuterPartdbbd_height
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartdbda_height
        · exact sevenRefuterPartdbdb_height
        · exact sevenRefuterPartdbdc_height
        · exact sevenRefuterPartdbdd_height
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (5) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartddaa_height
        · exact sevenRefuterPartddab_height
        · exact sevenRefuterPartddac_height
        · exact sevenRefuterPartddad_height
      · refine qnode_height _ _ _ _ _ _ (4) ?_ ?_ ?_ ?_
        · exact sevenRefuterPartddba_height
        · exact sevenRefuterPartddbb_height
        · exact sevenRefuterPartddbc_height
        · exact sevenRefuterPartddbd_height
      · exact sevenRefuterPartddc_height
      · exact sevenRefuterPartddd_height

/-- **Every infeasible full hypothesis with demands at most `7` is refuted on every
branch.** At each of the `832` leaves the invariant of `fast_no_reach`, or a contradiction
between the facts on the path and the range, is linear integer arithmetic
(`omega`). -/
theorem sevenRefuter_no_reach (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 7)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (sevenRefuter).Reaches (Cons d) a := by
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold sevenRefuter
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
    (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact sevenRefuterPartaaa_no_reach d hd hinf f1 f2 f3 a
      · exact sevenRefuterPartaab_no_reach d hd hinf f1 f2 f3 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartaaca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaacb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaacc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaacd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartaada_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaadb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaadc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaadd_no_reach d hd hinf f1 f2 f3 f4 a
    · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartacaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartacab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartacac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartacad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartacca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaccb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaccc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaccd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartadaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartadab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartadac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartadad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartadda_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaddb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaddc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartaddd_no_reach d hd hinf f1 f2 f3 f4 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact sevenRefuterPartbba_no_reach d hd hinf f1 f2 f3 a
      · exact sevenRefuterPartbbb_no_reach d hd hinf f1 f2 f3 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbbca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbcb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbcc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbcd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbbda_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbdb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbdc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbbdd_no_reach d hd hinf f1 f2 f3 f4 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbcba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbcbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbcbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbcbd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbcca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbccb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbccc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbccd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbdba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbdbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbdbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbdbd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartbdda_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbddb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbddc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartbddd_no_reach d hd hinf f1 f2 f3 f4 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartcaaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcaab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcaac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcaad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartcaca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcacb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcacc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcacd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartcbba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbbd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartcbca_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbcb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbcc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartcbcd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartccaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartccba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartccbd_no_reach d hd hinf f1 f2 f3 f4 a
      · exact sevenRefuterPartccc_no_reach d hd hinf f1 f2 f3 a
      · exact sevenRefuterPartccd_no_reach d hd hinf f1 f2 f3 a
    · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartdaaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdaab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdaac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdaad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartdada_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdadb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdadc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdadd_no_reach d hd hinf f1 f2 f3 f4 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartdbba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbbd_no_reach d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartdbda_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbdb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbdc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartdbdd_no_reach d hd hinf f1 f2 f3 f4 a
    · refine fast_leaf d hinf _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartddaa_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddab_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddac_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddad_no_reach d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact sevenRefuterPartddba_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddbb_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddbc_no_reach d hd hinf f1 f2 f3 f4 a
        · exact sevenRefuterPartddbd_no_reach d hd hinf f1 f2 f3 f4 a
      · exact sevenRefuterPartddc_no_reach d hd hinf f1 f2 f3 a
      · exact sevenRefuterPartddd_no_reach d hd hinf f1 f2 f3 a

end TwoDim

open TwoDim in
/-- **Two coordinates, demands of absolute value at most `7`: `8` queries.** Integer demand
values of absolute value at most `7` on two coordinates. There is a decision tree that asks at
most `8` label vectors on every branch and whose result meets every demand of every hypothesis
that agrees (weak convention) with all answers on the branch. -/
theorem two_dim_seven_strategy {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (hrange : ∀ v, |val v| ≤ 7) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := two_dim_strategy_of_refuter 7 sevenRefuter
    (fun d hd hinf a => sevenRefuter_no_reach d (by exact_mod_cast hd) hinf a) val hint
    (by exact_mod_cast hrange)
  exact ⟨S, hS.trans sevenRefuter_height, hc⟩

/-- `two_dim_seven_strategy` for the demand values `-R, …, R` of the library, `R ≤ 7`. -/
theorem two_dim_seven_strategy_intVal (R : ℕ) (hR : R ≤ 7) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_seven_strategy (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  have h3 : (R : ℝ) ≤ 7 := by exact_mod_cast hR
  rw [intVal, abs_le]
  constructor <;> linarith

/-- The same strategy under the preprint's convention (labels constrained also at maximum
surplus zero). -/
theorem two_dim_seven_strategy_intVal_nonneg (R : ℕ) (hR : R ≤ 7) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_seven_strategy_intVal R hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

/-- **Two coordinates, `R = 7`: exactly `8` queries** (weak convention). Integer demands in
`[-7, 7]`. Some decision tree of height at most `8` returns a point that meets every demand of
every hypothesis that agrees with all answers on its branch, and for every decision tree of
height at most `7` some hypothesis agrees with all answers of a branch whose result misses one
of its demands. -/
theorem two_dim_exact_seven :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 7 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 7) p z) x →
        ∀ s ∈ H.S, intVal 7 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 7 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 7) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 7 (H.a s) ≤ sp x s :=
  ⟨two_dim_seven_strategy_intVal 7 le_rfl,
    fun S hS => two_dim_lower_seven_queries 7 (by norm_num) S hS⟩

/-- `two_dim_exact_seven` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_seven_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 7 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 7) p z) x →
        ∀ s ∈ H.S, intVal 7 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 7 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 7) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 7 (H.a s) ≤ sp x s :=
  ⟨two_dim_seven_strategy_intVal_nonneg 7 le_rfl,
    fun S hS => two_dim_lower_seven_queries_nonneg 7 (by norm_num) S hS⟩

/-- The tree for `R = 7` cannot be multiplied by `2^j`: for `j ≥ 1` and `R = 7·2^j`, every
decision tree of height at most `2j + 8` fails (weak convention). -/
theorem two_dim_seven_not_scalable (j : ℕ) (hj : 1 ≤ j) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 2 * j + 8) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * (7 * 2 ^ j) + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal (7 * 2 ^ j)) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal (7 * 2 ^ j) (H.a s) ≤ sp x s := by
  refine two_dim_lower_even (j + 3) (7 * 2 ^ j) ?_ S (by omega)
  have h : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have e : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  omega

end SPLP
