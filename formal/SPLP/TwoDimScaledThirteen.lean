import Mathlib
import SPLP.TwoDimScale
import SPLP.TwoDimScaledThirteenF
import SPLP.TwoDimUniform

/-!
# Two coordinates: `2j + 10` queries for integer demands in `[-13·2^j, 13·2^j]`

`two_dim_fast_strategy_intVal` needs `2j + 11` queries for `8·2^j < R ≤ 16·2^j`, and
`two_dim_six_scaled_strategy_intVal` needs `2j + 10` for `R ≤ 12·2^j`. Here a tree with
`2j + 10` queries is given for `R ≤ 13·2^j`: up to seven queries at points whose sum and
difference are multiples of `2·2^j`, then `TwoDim.fast` on a rectangle with sides `2^(nu+j)`,
`2^(nv+j)`. With the lower bound `two_dim_lower_odd` the number of queries is exact on a range
of `R`.

* `TwoDim.thirteenScaled`, `TwoDim.thirteenScaled_height`, `TwoDim.thirteenScaled_no_reach`:
  the tree (`273` queries, `820` leaves; its parts are in `SPLP/TwoDimScaledThirteenA.lean` to
  `SPLP/TwoDimScaledThirteenF.lean`), its height `≤ 2j + 10`, and: no branch agrees with an
  infeasible full hypothesis with demands at most `13·2^j`. At each leaf the invariant of
  `TwoDim.fast_no_reach` is linear integer arithmetic in the demands and in `2^j` (`omega`).
* `two_dim_thirteen_scaled_strategy_intVal`: for `R ≤ 13·2^j` a strategy with `2j + 10` queries
  (`_nonneg`: the preprint's convention).
* `two_dim_exact_thirteen_scaled`: if `⌊(7·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 13·2^j`, the number
  of queries is exactly `2j + 10`. The range of `R` is `10, …, 13`; `20, …, 26`; `38, …, 52`;
  `76, …, 104` for `j = 0, 1, 2, 3`.

The queries were found by a search in a model that has only the centres of the hypotheses and
the rectangles; the rectangles and records at the leaves by a search on a finite model of the
hypotheses at scales `1` and `2`, each candidate then checked for every scale by an SMT solver.
None of this is part of the proof.
-/

-- At a leaf the same `simp only` unfolds whichever of the four facts are on the path.
set_option linter.unusedSimpArgs false

namespace SPLP

namespace TwoDim


/-- The refuting tree for demands at most `13 · 2^j`: every query and every rectangle is a
multiple of `2^j`. -/
noncomputable def thirteenScaled (j : ℕ) : Strat (Fin 2) Unit :=
  qnode (0 * 2 ^ j) (0 * 2 ^ j) (qnode (8 * 2 ^ j) (0 * 2 ^ j) (qnode (14 * 2 ^ j) (0 * 2 ^ j)
  (thirteenScaledPartaaa j) (qnode (10 * 2 ^ j) (0 * 2 ^ j) (fast (2 + j) (5 + j) (10 * 2 ^ j)
  ((-16) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j)) (fast (1 + j) (6 + j) (8 * 2
  ^ j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (9 * 2 ^ j)) (thirteenScaledPartaabc
  j) (thirteenScaledPartaabd j)) (qnode (14 * 2 ^ j) (6 * 2 ^ j) (thirteenScaledPartaaca j)
  (thirteenScaledPartaacb j) (thirteenScaledPartaacc j) (thirteenScaledPartaacd j)) (qnode (14 *
  2 ^ j) ((-6) * 2 ^ j) (thirteenScaledPartaada j) (thirteenScaledPartaadb j)
  (thirteenScaledPartaadc j) (thirteenScaledPartaadd j))) (fast (3 + j) (6 + j) (0 * 2 ^ j)
  ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j)) (qnode (8 * 2 ^ j) (8 * 2 ^ j)
  (qnode (14 * 2 ^ j) (6 * 2 ^ j) (thirteenScaledPartacaa j) (thirteenScaledPartacab j)
  (thirteenScaledPartacac j) (thirteenScaledPartacad j)) (fast (3 + j) (5 + j) (0 * 2 ^ j) ((-6)
  * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (qnode (6 * 2 ^ j) (14 * 2 ^ j)
  (thirteenScaledPartacca j) (thirteenScaledPartaccb j) (thirteenScaledPartaccc j)
  (thirteenScaledPartaccd j)) (fast (5 + j) (3 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2
  ^ j) (8 * 2 ^ j) (8 * 2 ^ j))) (qnode (8 * 2 ^ j) ((-8) * 2 ^ j) (qnode (14 * 2 ^ j) ((-6) * 2
  ^ j) (thirteenScaledPartadaa j) (thirteenScaledPartadab j) (thirteenScaledPartadac j)
  (thirteenScaledPartadad j)) (fast (3 + j) (5 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) (0 * 2 ^ j) ((-8)
  * 2 ^ j) (4 * 2 ^ j) (8 * 2 ^ j)) (fast (5 + j) (3 + j) ((-6) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2
  ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j)) (qnode (6 * 2 ^ j) ((-14) * 2 ^ j)
  (thirteenScaledPartadda j) (thirteenScaledPartaddb j) (thirteenScaledPartaddc j)
  (thirteenScaledPartaddd j)))) (qnode ((-8) * 2 ^ j) (0 * 2 ^ j) (fast (3 + j) (6 + j) ((-8) * 2
  ^ j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j)) (qnode ((-14) * 2 ^ j)
  (0 * 2 ^ j) (qnode ((-10) * 2 ^ j) (0 * 2 ^ j) (fast (1 + j) (6 + j) ((-10) * 2 ^ j) ((-34) * 2
  ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-9) * 2 ^ j)) (fast (2 + j) (5 + j) ((-14) * 2 ^ j)
  ((-16) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) ((-10) * 2 ^ j) ((-10) * 2 ^ j))
  (thirteenScaledPartbbac j) (thirteenScaledPartbbad j)) (thirteenScaledPartbbb j) (qnode ((-14)
  * 2 ^ j) (6 * 2 ^ j) (thirteenScaledPartbbca j) (thirteenScaledPartbbcb j)
  (thirteenScaledPartbbcc j) (thirteenScaledPartbbcd j)) (qnode ((-14) * 2 ^ j) ((-6) * 2 ^ j)
  (thirteenScaledPartbbda j) (thirteenScaledPartbbdb j) (thirteenScaledPartbbdc j)
  (thirteenScaledPartbbdd j))) (qnode ((-8) * 2 ^ j) (8 * 2 ^ j) (fast (3 + j) (5 + j) ((-8) * 2
  ^ j) ((-6) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-14) * 2 ^ j)
  (6 * 2 ^ j) (thirteenScaledPartbcba j) (thirteenScaledPartbcbb j) (thirteenScaledPartbcbc j)
  (thirteenScaledPartbcbd j)) (qnode ((-6) * 2 ^ j) (14 * 2 ^ j) (thirteenScaledPartbcca j)
  (thirteenScaledPartbccb j) (thirteenScaledPartbccc j) (thirteenScaledPartbccd j)) (fast (5 + j)
  (3 + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j)))
  (qnode ((-8) * 2 ^ j) ((-8) * 2 ^ j) (fast (3 + j) (5 + j) ((-8) * 2 ^ j) ((-32) * 2 ^ j) ((-8)
  * 2 ^ j) (0 * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-14) * 2 ^ j) ((-6) * 2 ^ j)
  (thirteenScaledPartbdba j) (thirteenScaledPartbdbb j) (thirteenScaledPartbdbc j)
  (thirteenScaledPartbdbd j)) (fast (5 + j) (3 + j) ((-32) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j)
  (0 * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j)) (qnode ((-6) * 2 ^ j) ((-14) * 2 ^ j)
  (thirteenScaledPartbdda j) (thirteenScaledPartbddb j) (thirteenScaledPartbddc j)
  (thirteenScaledPartbddd j)))) (qnode (0 * 2 ^ j) (8 * 2 ^ j) (qnode (8 * 2 ^ j) (8 * 2 ^ j)
  (qnode (14 * 2 ^ j) (6 * 2 ^ j) (thirteenScaledPartcaaa j) (thirteenScaledPartcaab j)
  (thirteenScaledPartcaac j) (thirteenScaledPartcaad j)) (fast (3 + j) (5 + j) (0 * 2 ^ j) ((-6)
  * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (qnode (6 * 2 ^ j) (14 * 2 ^ j)
  (thirteenScaledPartcaca j) (thirteenScaledPartcacb j) (thirteenScaledPartcacc j)
  (thirteenScaledPartcacd j)) (fast (5 + j) (3 + j) ((-6) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2
  ^ j) (0 * 2 ^ j) (8 * 2 ^ j))) (qnode ((-8) * 2 ^ j) (8 * 2 ^ j) (fast (3 + j) (5 + j) ((-8) *
  2 ^ j) ((-6) * 2 ^ j) (8 * 2 ^ j) (8 * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-14) * 2 ^
  j) (6 * 2 ^ j) (thirteenScaledPartcbba j) (thirteenScaledPartcbbb j) (thirteenScaledPartcbbc j)
  (thirteenScaledPartcbbd j)) (qnode ((-6) * 2 ^ j) (14 * 2 ^ j) (thirteenScaledPartcbca j)
  (thirteenScaledPartcbcb j) (thirteenScaledPartcbcc j) (thirteenScaledPartcbcd j)) (fast (5 + j)
  (3 + j) ((-32) * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) ((-8) * 2 ^ j))) (qnode
  (0 * 2 ^ j) (14 * 2 ^ j) (qnode (6 * 2 ^ j) (14 * 2 ^ j) (thirteenScaledPartccaa j)
  (thirteenScaledPartccab j) (thirteenScaledPartccac j) (thirteenScaledPartccad j)) (qnode ((-6)
  * 2 ^ j) (14 * 2 ^ j) (thirteenScaledPartccba j) (thirteenScaledPartccbb j)
  (thirteenScaledPartccbc j) (thirteenScaledPartccbd j)) (thirteenScaledPartccc j) (qnode (0 * 2
  ^ j) (10 * 2 ^ j) (thirteenScaledPartccda j) (thirteenScaledPartccdb j) (fast (5 + j) (2 + j)
  ((-16) * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (10 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (6 + j)
  (1 + j) ((-34) * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j) (9 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)))) (fast (6
  + j) (3 + j) ((-34) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)))
  (qnode (0 * 2 ^ j) ((-8) * 2 ^ j) (qnode (8 * 2 ^ j) ((-8) * 2 ^ j) (qnode (14 * 2 ^ j) ((-6) *
  2 ^ j) (thirteenScaledPartdaaa j) (thirteenScaledPartdaab j) (thirteenScaledPartdaac j)
  (thirteenScaledPartdaad j)) (fast (3 + j) (5 + j) (0 * 2 ^ j) ((-32) * 2 ^ j) ((-8) * 2 ^ j)
  ((-8) * 2 ^ j) (4 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (3 + j) ((-6) * 2 ^ j) ((-8) * 2 ^ j)
  ((-4) * 2 ^ j) (0 * 2 ^ j) (8 * 2 ^ j) (0 * 2 ^ j)) (qnode (6 * 2 ^ j) ((-14) * 2 ^ j)
  (thirteenScaledPartdada j) (thirteenScaledPartdadb j) (thirteenScaledPartdadc j)
  (thirteenScaledPartdadd j))) (qnode ((-8) * 2 ^ j) ((-8) * 2 ^ j) (fast (3 + j) (5 + j) ((-8) *
  2 ^ j) ((-32) * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) ((-4) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-14)
  * 2 ^ j) ((-6) * 2 ^ j) (thirteenScaledPartdbba j) (thirteenScaledPartdbbb j)
  (thirteenScaledPartdbbc j) (thirteenScaledPartdbbd j)) (fast (5 + j) (3 + j) ((-32) * 2 ^ j)
  ((-8) * 2 ^ j) ((-4) * 2 ^ j) ((-8) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^ j)) (qnode ((-6) * 2 ^ j)
  ((-14) * 2 ^ j) (thirteenScaledPartdbda j) (thirteenScaledPartdbdb j) (thirteenScaledPartdbdc
  j) (thirteenScaledPartdbdd j))) (fast (6 + j) (3 + j) ((-34) * 2 ^ j) ((-8) * 2 ^ j) (0 * 2 ^
  j) ((-4) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (qnode (0 * 2 ^ j) ((-14) * 2 ^ j) (qnode (6 * 2 ^
  j) ((-14) * 2 ^ j) (thirteenScaledPartddaa j) (thirteenScaledPartddab j)
  (thirteenScaledPartddac j) (thirteenScaledPartddad j)) (qnode ((-6) * 2 ^ j) ((-14) * 2 ^ j)
  (thirteenScaledPartddba j) (thirteenScaledPartddbb j) (thirteenScaledPartddbc j)
  (thirteenScaledPartddbd j)) (qnode (0 * 2 ^ j) ((-10) * 2 ^ j) (thirteenScaledPartddca j)
  (thirteenScaledPartddcb j) (fast (6 + j) (1 + j) ((-34) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j)
  ((-9) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j)) (fast (5 + j) (2 + j) ((-16) * 2 ^ j) ((-14) * 2 ^ j)
  ((-10) * 2 ^ j) ((-10) * 2 ^ j) (0 * 2 ^ j) (0 * 2 ^ j))) (thirteenScaledPartddd j)))

/-- The tree asks at most `2j + 10` queries on every branch. -/
theorem thirteenScaled_height (j : ℕ) : (thirteenScaled j).height ≤ 2 * j + 10 := by
  unfold thirteenScaled
  refine qnode_height _ _ _ _ _ _ (2 * j + 9) ?_ ?_ ?_ ?_
  · refine qnode_height _ _ _ _ _ _ (2 * j + 8) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · exact thirteenScaledPartaaa_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact fast_height_le _ (by omega)
        · exact fast_height_le _ (by omega)
        · exact thirteenScaledPartaabc_height j
        · exact thirteenScaledPartaabd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartaaca_height j
        · exact thirteenScaledPartaacb_height j
        · exact thirteenScaledPartaacc_height j
        · exact thirteenScaledPartaacd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartaada_height j
        · exact thirteenScaledPartaadb_height j
        · exact thirteenScaledPartaadc_height j
        · exact thirteenScaledPartaadd_height j
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartacaa_height j
        · exact thirteenScaledPartacab_height j
        · exact thirteenScaledPartacac_height j
        · exact thirteenScaledPartacad_height j
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartacca_height j
        · exact thirteenScaledPartaccb_height j
        · exact thirteenScaledPartaccc_height j
        · exact thirteenScaledPartaccd_height j
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartadaa_height j
        · exact thirteenScaledPartadab_height j
        · exact thirteenScaledPartadac_height j
        · exact thirteenScaledPartadad_height j
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartadda_height j
        · exact thirteenScaledPartaddb_height j
        · exact thirteenScaledPartaddc_height j
        · exact thirteenScaledPartaddd_height j
  · refine qnode_height _ _ _ _ _ _ (2 * j + 8) ?_ ?_ ?_ ?_
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact fast_height_le _ (by omega)
        · exact fast_height_le _ (by omega)
        · exact thirteenScaledPartbbac_height j
        · exact thirteenScaledPartbbad_height j
      · exact thirteenScaledPartbbb_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbbca_height j
        · exact thirteenScaledPartbbcb_height j
        · exact thirteenScaledPartbbcc_height j
        · exact thirteenScaledPartbbcd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbbda_height j
        · exact thirteenScaledPartbbdb_height j
        · exact thirteenScaledPartbbdc_height j
        · exact thirteenScaledPartbbdd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbcba_height j
        · exact thirteenScaledPartbcbb_height j
        · exact thirteenScaledPartbcbc_height j
        · exact thirteenScaledPartbcbd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbcca_height j
        · exact thirteenScaledPartbccb_height j
        · exact thirteenScaledPartbccc_height j
        · exact thirteenScaledPartbccd_height j
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbdba_height j
        · exact thirteenScaledPartbdbb_height j
        · exact thirteenScaledPartbdbc_height j
        · exact thirteenScaledPartbdbd_height j
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartbdda_height j
        · exact thirteenScaledPartbddb_height j
        · exact thirteenScaledPartbddc_height j
        · exact thirteenScaledPartbddd_height j
  · refine qnode_height _ _ _ _ _ _ (2 * j + 8) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartcaaa_height j
        · exact thirteenScaledPartcaab_height j
        · exact thirteenScaledPartcaac_height j
        · exact thirteenScaledPartcaad_height j
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartcaca_height j
        · exact thirteenScaledPartcacb_height j
        · exact thirteenScaledPartcacc_height j
        · exact thirteenScaledPartcacd_height j
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartcbba_height j
        · exact thirteenScaledPartcbbb_height j
        · exact thirteenScaledPartcbbc_height j
        · exact thirteenScaledPartcbbd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartcbca_height j
        · exact thirteenScaledPartcbcb_height j
        · exact thirteenScaledPartcbcc_height j
        · exact thirteenScaledPartcbcd_height j
      · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartccaa_height j
        · exact thirteenScaledPartccab_height j
        · exact thirteenScaledPartccac_height j
        · exact thirteenScaledPartccad_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartccba_height j
        · exact thirteenScaledPartccbb_height j
        · exact thirteenScaledPartccbc_height j
        · exact thirteenScaledPartccbd_height j
      · exact thirteenScaledPartccc_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartccda_height j
        · exact thirteenScaledPartccdb_height j
        · exact fast_height_le _ (by omega)
        · exact fast_height_le _ (by omega)
    · exact fast_height_le _ (by omega)
  · refine qnode_height _ _ _ _ _ _ (2 * j + 8) ?_ ?_ ?_ ?_
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartdaaa_height j
        · exact thirteenScaledPartdaab_height j
        · exact thirteenScaledPartdaac_height j
        · exact thirteenScaledPartdaad_height j
      · exact fast_height_le _ (by omega)
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartdada_height j
        · exact thirteenScaledPartdadb_height j
        · exact thirteenScaledPartdadc_height j
        · exact thirteenScaledPartdadd_height j
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartdbba_height j
        · exact thirteenScaledPartdbbb_height j
        · exact thirteenScaledPartdbbc_height j
        · exact thirteenScaledPartdbbd_height j
      · exact fast_height_le _ (by omega)
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartdbda_height j
        · exact thirteenScaledPartdbdb_height j
        · exact thirteenScaledPartdbdc_height j
        · exact thirteenScaledPartdbdd_height j
    · exact fast_height_le _ (by omega)
    · refine qnode_height _ _ _ _ _ _ (2 * j + 7) ?_ ?_ ?_ ?_
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartddaa_height j
        · exact thirteenScaledPartddab_height j
        · exact thirteenScaledPartddac_height j
        · exact thirteenScaledPartddad_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartddba_height j
        · exact thirteenScaledPartddbb_height j
        · exact thirteenScaledPartddbc_height j
        · exact thirteenScaledPartddbd_height j
      · refine qnode_height _ _ _ _ _ _ (2 * j + 6) ?_ ?_ ?_ ?_
        · exact thirteenScaledPartddca_height j
        · exact thirteenScaledPartddcb_height j
        · exact fast_height_le _ (by omega)
        · exact fast_height_le _ (by omega)
      · exact thirteenScaledPartddd_height j

/-- **Every infeasible full hypothesis with demands at most `13 · 2^j` is refuted on every
branch.** At each of the `820` leaves the invariant of `fast_no_reach`, or a contradiction
between the facts on the path and the range, is linear integer arithmetic
(`omega`, with `2^j` as one more unknown). -/
theorem thirteenScaled_no_reach (j : ℕ) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ 13 * 2 ^ j)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (thirteenScaled j).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have r1 := hd (0, true)
  have r2 := hd (0, false)
  have r3 := hd (1, true)
  have r4 := hd (1, false)
  unfold thirteenScaled
  refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f1 a => ?_) (fun f1 a => ?_)
    (fun f1 a => ?_) (fun f1 a => ?_) a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · exact thirteenScaledPartaaa_no_reach j d hd hinf f1 f2 f3 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
        · exact thirteenScaledPartaabc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaabd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartaaca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaacb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaacc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaacd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartaada_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaadb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaadc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaadd_no_reach j d hd hinf f1 f2 f3 f4 a
    · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartacaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartacab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartacac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartacad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartacca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaccb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaccc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaccd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartadaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartadab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartadac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartadad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartadda_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaddb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaddc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartaddd_no_reach j d hd hinf f1 f2 f3 f4 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
        · exact thirteenScaledPartbbac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbad_no_reach j d hd hinf f1 f2 f3 f4 a
      · exact thirteenScaledPartbbb_no_reach j d hd hinf f1 f2 f3 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbbca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbcb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbcc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbcd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbbda_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbdb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbdc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbbdd_no_reach j d hd hinf f1 f2 f3 f4 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbcba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbcbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbcbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbcbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbcca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbccb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbccc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbccd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbdba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbdbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbdbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbdbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartbdda_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbddb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbddc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartbddd_no_reach j d hd hinf f1 f2 f3 f4 a
  · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f2 a => ?_) (fun f2 a => ?_)
      (fun f2 a => ?_) (fun f2 a => ?_) a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartcaaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcaab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcaac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcaad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartcaca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcacb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcacc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcacd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartcbba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartcbca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbcb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbcc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartcbcd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartccaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartccba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · exact thirteenScaledPartccc_no_reach j d hd hinf f1 f2 f3 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartccda_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartccdb_no_reach j d hd hinf f1 f2 f3 f4 a
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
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
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartdaaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdaab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdaac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdaad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartdada_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdadb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdadc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdadd_no_reach j d hd hinf f1 f2 f3 f4 a
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartdbba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
          (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartdbda_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbdb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbdc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartdbdd_no_reach j d hd hinf f1 f2 f3 f4 a
    · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
        (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
    · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f3 a => ?_) (fun f3 a => ?_)
        (fun f3 a => ?_) (fun f3 a => ?_) a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartddaa_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddab_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddac_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddad_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartddba_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddbb_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddbc_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddbd_no_reach j d hd hinf f1 f2 f3 f4 a
      · refine qnode_no_reach d hinf _ _ _ _ _ _ (fun f4 a => ?_) (fun f4 a => ?_)
          (fun f4 a => ?_) (fun f4 a => ?_) a
        · exact thirteenScaledPartddca_no_reach j d hd hinf f1 f2 f3 f4 a
        · exact thirteenScaledPartddcb_no_reach j d hd hinf f1 f2 f3 f4 a
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
        · refine fast_leaf_scaled d hinf j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
            (by unfold Corners; norm_num) (by unfold Last; norm_num) a <;>
            (simp only [SideLo, SideHi, DiffLo, DiffHi] at *; omega)
      · exact thirteenScaledPartddd_no_reach j d hd hinf f1 f2 f3 a

end TwoDim

open TwoDim

/-- **Two coordinates, `R ≤ 13·2^j`: `2j + 10` queries.** Integer demands in `[-R, R]`. There
is a decision tree that asks at most `2j + 10` label vectors on every branch and whose result
meets every demand of every hypothesis that agrees (weak convention) with all answers on the
branch. -/
theorem two_dim_thirteen_scaled_strategy_intVal (R j : ℕ) (hR : R ≤ 13 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 10 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter 13 10 thirteenScaled
    (fun j d hd hinf a => thirteenScaled_no_reach j d hd hinf a) thirteenScaled_height R j hR

/-- `two_dim_thirteen_scaled_strategy_intVal` under the preprint's convention. -/
theorem two_dim_thirteen_scaled_strategy_intVal_nonneg (R j : ℕ) (hR : R ≤ 13 * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 10 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  two_dim_strategy_of_scaled_refuter_nonneg 13 10 thirteenScaled
    (fun j d hd hinf a => thirteenScaled_no_reach j d hd hinf a) thirteenScaled_height R j hR

/-- **Two coordinates, `⌊(7·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 13·2^j`: exactly `2j + 10`
queries** (weak convention). Integer demands in `[-R, R]`. Some decision tree of height at most
`2j + 10` returns a point that meets every demand of every hypothesis that agrees with all
answers on its branch, and for every decision tree of height at most `2j + 9` some hypothesis
agrees with all answers of a branch whose result misses one of its demands. The range of `R`
is `10, …, 13`; `20, …, 26`; `38, …, 52`; `76, …, 104` for `j = 0, 1, 2, 3`. -/
theorem two_dim_exact_thirteen_scaled (j R : ℕ) (hR : (7 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 13 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 10 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_thirteen_scaled_strategy_intVal R j hR',
    fun S hS => two_dim_lower_odd (j + 3) R hR S (by omega)⟩

/-- `two_dim_exact_thirteen_scaled` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_thirteen_scaled_nonneg (j R : ℕ) (hR : (7 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 13 * 2 ^ j) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 10 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 9 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_thirteen_scaled_strategy_intVal_nonneg R j hR',
    fun S hS => two_dim_lower_odd_nonneg (j + 3) R hR S (by omega)⟩

/-- The range of `two_dim_exact_thirteen_scaled` is not empty: it contains `R = 13·2^j`. -/
theorem two_dim_exact_thirteen_scaled_range (j : ℕ) :
    (7 * 2 ^ (j + 3) + 5) / 3 ≤ 2 * (13 * 2 ^ j) := by
  have h : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  omega

end SPLP
