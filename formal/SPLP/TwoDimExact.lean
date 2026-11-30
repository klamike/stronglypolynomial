import Mathlib
import SPLP.TwoDimSplit
import SPLP.TwoDimFast

/-!
# Two coordinates: exact numbers of queries for `R = 3`, `R = 4` and `R = 8`

Two coordinates, integer demands in `[-R, R]`. "Exactly `q` queries" means: some decision tree
of height at most `q` returns a point that meets every demand of every hypothesis that agrees
with all answers on its branch, and for every decision tree of height at most `q - 1` some
hypothesis agrees with all answers of a branch whose result misses one of its demands.

`mid_exact_intVal` gives exactly `2` and `4` queries for `R = 1, 2`. Here:

* `two_dim_exact_three`: exactly `6` queries for `R = 3` (the walk of `walk_strategy_intVal`
  is optimal);
* `two_dim_exact_four`: exactly `7` queries for `R = 4` (the strategy of
  `two_dim_fast_strategy_intVal` with `k = 2` is optimal);
* `two_dim_exact_eight`: exactly `9` queries for `R = 8` (the same strategy with `k = 3`; so
  the upper bound `2k + 3` of `two_dim_window_pow_two` is attained for `k = 2, 3`);
* `two_dim_lower_five_queries`, `two_dim_lower_six_queries`, `two_dim_lower_seven_queries`,
  `two_dim_lower_eight_queries`: no decision tree of height at most `5`, `6`, `7`, `8` solves
  the problem when `R ≥ 3`, `R ≥ 4`, `R ≥ 6`, `R ≥ 8`. In particular at least `7` queries are
  needed for `R = 5` and at least `8` for `R = 6`. (`SPLP/TwoDimFive.lean` and `SPLP/TwoDimSix.lean` have strategies with `7` queries
  for `R ≤ 5` and `8` queries for `R ≤ 6`, so these numbers are exact for `R = 5` and `R = 6`.)

The lower bounds are trees of splits (`TwoDimSplit.GTree`) of the diamonds `|s| + |d| ≤ 5, 7,
11, 15` of centres into `32`, `64`, `128`, `256` cells with one centre each; the Boolean test
`TwoDimSplit.GTree.ok` is evaluated by `decide`. The trees were found by a search over
rectangles of the plane of sums and differences (not part of the proof; the test is).
Both label conventions are covered (`_nonneg`: the preprint's).
-/

namespace SPLP

namespace TwoDimSplit

/-- A tree of `5` levels of splits of the diamond `|s| + |d| ≤ 5` (`61` centres). -/
def tree5 : GTree :=
  .cutS (-1) (.cutS (-2) (.cutS (-3) (.cutS (-4) (.cutS (-5) (.leaf (-5) 0) (.leaf (-4) 1))
  (.cutD (-2) (.leaf (-3) (-2)) (.leaf (-3) (-1)))) (.cutD (-2) (.cutD (-3) (.leaf (-2) (-3))
  (.leaf (-2) (-2))) (.cutD (-1) (.leaf (-2) (-1)) (.leaf (-2) 3)))) (.cutD (-1) (.cutD (-3)
  (.cutD (-4) (.leaf (-1) (-4)) (.leaf (-1) (-3))) (.cutD (-2) (.leaf (-1) (-2)) (.leaf (-1)
  (-1)))) (.cutD 1 (.cutD 0 (.leaf (-1) 0) (.leaf (-1) 1)) (.cutD 2 (.leaf (-1) 2) (.leaf (-1)
  3))))) (.cutS 0 (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf 0 (-5)) (.leaf 0 (-4))) (.cutD
  (-3) (.leaf 0 (-3)) (.leaf 0 (-2)))) (.cutD 0 (.cutD (-1) (.leaf 0 (-1)) (.leaf 0 0)) (.cutD
  1 (.leaf 0 1) (.leaf 0 4)))) (.cutS 1 (.cutD (-3) (.cutD (-4) (.leaf 1 (-4)) (.leaf 1 (-3)))
  (.cutD (-2) (.leaf 1 (-2)) (.leaf 1 1))) (.cutS 2 (.cutD (-3) (.leaf 2 (-3)) (.leaf 2 1))
  (.cutS 3 (.leaf 3 1) (.leaf 4 (-1))))))

theorem tree5_ok : tree5.ok 5 5 (-5) 5 (-5) 5 = true := by decide

/-- A tree of `6` levels of splits of the diamond `|s| + |d| ≤ 7` (`113` centres). -/
def tree7 : GTree :=
  .cutS (-1) (.cutS (-3) (.cutS (-4) (.cutS (-5) (.cutS (-6) (.cutS (-7) (.leaf (-7) 0) (.leaf
  (-6) (-1))) (.cutD (-2) (.leaf (-5) (-2)) (.leaf (-5) 0))) (.cutD (-2) (.cutD (-3) (.leaf
  (-4) (-3)) (.leaf (-4) (-2))) (.cutD (-1) (.leaf (-4) (-1)) (.leaf (-4) 0)))) (.cutD (-1)
  (.cutD (-3) (.cutD (-4) (.leaf (-3) (-4)) (.leaf (-3) (-3))) (.cutD (-2) (.leaf (-3) (-2))
  (.leaf (-3) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-3) 0) (.leaf (-3) 1)) (.cutD 2 (.leaf (-3) 2)
  (.leaf (-3) 4))))) (.cutS (-2) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-2) (-5)) (.leaf
  (-2) (-4))) (.cutD (-3) (.leaf (-2) (-3)) (.leaf (-2) (-2)))) (.cutD 0 (.cutD (-1) (.leaf
  (-2) (-1)) (.leaf (-2) 0)) (.cutD 1 (.leaf (-2) 1) (.leaf (-2) 5)))) (.cutD (-3) (.cutD (-5)
  (.cutD (-6) (.leaf (-1) (-6)) (.leaf (-1) (-5))) (.cutD (-4) (.leaf (-1) (-4)) (.leaf (-1)
  (-3)))) (.cutD (-1) (.cutD (-2) (.leaf (-1) (-2)) (.leaf (-1) (-1))) (.cutD 0 (.leaf (-1) 0)
  (.leaf (-1) 1)))))) (.cutS 1 (.cutS 0 (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf 0 (-7))
  (.leaf 0 (-6))) (.cutD (-5) (.leaf 0 (-5)) (.leaf 0 (-4)))) (.cutD (-2) (.cutD (-3) (.leaf 0
  (-3)) (.leaf 0 (-2))) (.cutD (-1) (.leaf 0 (-1)) (.leaf 0 4)))) (.cutD (-3) (.cutD (-5)
  (.cutD (-6) (.leaf 1 (-6)) (.leaf 1 (-5))) (.cutD (-4) (.leaf 1 (-4)) (.leaf 1 (-3)))) (.cutD
  (-1) (.cutD (-2) (.leaf 1 (-2)) (.leaf 1 (-1))) (.cutD 0 (.leaf 1 0) (.leaf 1 4))))) (.cutS 2
  (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf 2 (-5)) (.leaf 2 (-4))) (.cutD (-3) (.leaf 2 (-3))
  (.leaf 2 (-2)))) (.cutD 0 (.cutD (-1) (.leaf 2 (-1)) (.leaf 2 0)) (.cutD 1 (.leaf 2 1) (.leaf
  2 3)))) (.cutS 3 (.cutD (-3) (.cutD (-4) (.leaf 3 (-4)) (.leaf 3 (-3))) (.cutD (-2) (.leaf 3
  (-2)) (.leaf 3 0))) (.cutS 4 (.cutD (-3) (.leaf 4 (-3)) (.leaf 4 3)) (.cutS 5 (.leaf 5 (-1))
  (.leaf 6 (-1)))))))

theorem tree7_ok : tree7.ok 7 6 (-7) 7 (-7) 7 = true := by decide

/-- A tree of `7` levels of splits of the diamond `|s| + |d| ≤ 11` (`265` centres). -/
def tree11 : GTree :=
  .cutS (-2) (.cutS (-5) (.cutS (-7) (.cutS (-8) (.cutS (-9) (.cutS (-10) (.cutS (-11) (.leaf
  (-11) 0) (.leaf (-10) (-1))) (.cutD (-2) (.leaf (-9) (-2)) (.leaf (-9) (-1)))) (.cutD (-2)
  (.cutD (-3) (.leaf (-8) (-3)) (.leaf (-8) (-2))) (.cutD (-1) (.leaf (-8) (-1)) (.leaf (-8)
  0)))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf (-7) (-4)) (.leaf (-7) (-3))) (.cutD (-2)
  (.leaf (-7) (-2)) (.leaf (-7) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-7) 0) (.leaf (-7) 1)) (.cutD
  2 (.leaf (-7) 2) (.leaf (-7) 4))))) (.cutS (-6) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf
  (-6) (-5)) (.leaf (-6) (-4))) (.cutD (-3) (.leaf (-6) (-3)) (.leaf (-6) (-2)))) (.cutD 0
  (.cutD (-1) (.leaf (-6) (-1)) (.leaf (-6) 0)) (.cutD 1 (.leaf (-6) 1) (.leaf (-6) 2))))
  (.cutD (-3) (.cutD (-5) (.cutD (-6) (.leaf (-5) (-6)) (.leaf (-5) (-5))) (.cutD (-4) (.leaf
  (-5) (-4)) (.leaf (-5) (-3)))) (.cutD (-1) (.cutD (-2) (.leaf (-5) (-2)) (.leaf (-5) (-1)))
  (.cutD 0 (.leaf (-5) 0) (.leaf (-5) 3)))))) (.cutS (-3) (.cutS (-4) (.cutD (-4) (.cutD (-6)
  (.cutD (-7) (.leaf (-4) (-7)) (.leaf (-4) (-6))) (.cutD (-5) (.leaf (-4) (-5)) (.leaf (-4)
  (-4)))) (.cutD (-2) (.cutD (-3) (.leaf (-4) (-3)) (.leaf (-4) (-2))) (.cutD (-1) (.leaf (-4)
  (-1)) (.leaf (-4) 0)))) (.cutD (-5) (.cutD (-7) (.cutD (-8) (.leaf (-3) (-8)) (.leaf (-3)
  (-7))) (.cutD (-6) (.leaf (-3) (-6)) (.leaf (-3) (-5)))) (.cutD (-3) (.cutD (-4) (.leaf (-3)
  (-4)) (.leaf (-3) (-3))) (.cutD (-2) (.leaf (-3) (-2)) (.leaf (-3) (-1)))))) (.cutD (-2)
  (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf (-2) (-9)) (.leaf (-2) (-8))) (.cutD (-7) (.leaf
  (-2) (-7)) (.leaf (-2) (-6)))) (.cutD (-4) (.cutD (-5) (.leaf (-2) (-5)) (.leaf (-2) (-4)))
  (.cutD (-3) (.leaf (-2) (-3)) (.leaf (-2) (-2))))) (.cutD 2 (.cutD 0 (.cutD (-1) (.leaf (-2)
  (-1)) (.leaf (-2) 0)) (.cutD 1 (.leaf (-2) 1) (.leaf (-2) 2))) (.cutD 4 (.cutD 3 (.leaf (-2)
  3) (.leaf (-2) 4)) (.cutD 5 (.leaf (-2) 5) (.leaf (-2) 6))))))) (.cutS 0 (.cutS (-1) (.cutD
  (-3) (.cutD (-7) (.cutD (-9) (.cutD (-10) (.leaf (-1) (-10)) (.leaf (-1) (-9))) (.cutD (-8)
  (.leaf (-1) (-8)) (.leaf (-1) (-7)))) (.cutD (-5) (.cutD (-6) (.leaf (-1) (-6)) (.leaf (-1)
  (-5))) (.cutD (-4) (.leaf (-1) (-4)) (.leaf (-1) (-3))))) (.cutD 1 (.cutD (-1) (.cutD (-2)
  (.leaf (-1) (-2)) (.leaf (-1) (-1))) (.cutD 0 (.leaf (-1) 0) (.leaf (-1) 1))) (.cutD 3 (.cutD
  2 (.leaf (-1) 2) (.leaf (-1) 3)) (.cutD 4 (.leaf (-1) 4) (.leaf (-1) 6))))) (.cutD (-4)
  (.cutD (-8) (.cutD (-10) (.cutD (-11) (.leaf 0 (-11)) (.leaf 0 (-10))) (.cutD (-9) (.leaf 0
  (-9)) (.leaf 0 (-8)))) (.cutD (-6) (.cutD (-7) (.leaf 0 (-7)) (.leaf 0 (-6))) (.cutD (-5)
  (.leaf 0 (-5)) (.leaf 0 (-4))))) (.cutD 0 (.cutD (-2) (.cutD (-3) (.leaf 0 (-3)) (.leaf 0
  (-2))) (.cutD (-1) (.leaf 0 (-1)) (.leaf 0 0))) (.cutD 2 (.cutD 1 (.leaf 0 1) (.leaf 0 2))
  (.cutD 3 (.leaf 0 3) (.leaf 0 4)))))) (.cutS 1 (.cutD (-3) (.cutD (-7) (.cutD (-9) (.cutD
  (-10) (.leaf 1 (-10)) (.leaf 1 (-9))) (.cutD (-8) (.leaf 1 (-8)) (.leaf 1 (-7)))) (.cutD (-5)
  (.cutD (-6) (.leaf 1 (-6)) (.leaf 1 (-5))) (.cutD (-4) (.leaf 1 (-4)) (.leaf 1 (-3)))))
  (.cutD 1 (.cutD (-1) (.cutD (-2) (.leaf 1 (-2)) (.leaf 1 (-1))) (.cutD 0 (.leaf 1 0) (.leaf 1
  1))) (.cutD 3 (.cutD 2 (.leaf 1 2) (.leaf 1 3)) (.cutD 4 (.leaf 1 4) (.leaf 1 7))))) (.cutS 2
  (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf 2 (-9)) (.leaf 2 (-8))) (.cutD (-7) (.leaf 2 (-7))
  (.leaf 2 (-6)))) (.cutD (-4) (.cutD (-5) (.leaf 2 (-5)) (.leaf 2 (-4))) (.cutD (-3) (.leaf 2
  (-3)) (.leaf 2 5)))) (.cutS 3 (.cutD (-7) (.cutD (-8) (.leaf 3 (-8)) (.leaf 3 (-7))) (.cutD
  (-6) (.leaf 3 (-6)) (.leaf 3 (-1)))) (.cutS 4 (.cutD (-7) (.leaf 4 (-7)) (.leaf 4 (-6)))
  (.cutS 5 (.leaf 5 (-1)) (.leaf 9 0)))))))

theorem tree11_ok : tree11.ok 11 7 (-11) 11 (-11) 11 = true := by decide

/-- A tree of `8` levels of splits of the diamond `|s| + |d| ≤ 15` (`481` centres). -/
def tree15 : GTree :=
  .cutS (-2) (.cutS (-6) (.cutS (-9) (.cutS (-11) (.cutS (-12) (.cutS (-13) (.cutS (-14) (.cutS
  (-15) (.leaf (-15) 0) (.leaf (-14) 1)) (.cutD (-2) (.leaf (-13) (-2)) (.leaf (-13) (-1))))
  (.cutD (-2) (.cutD (-3) (.leaf (-12) (-3)) (.leaf (-12) (-2))) (.cutD (-1) (.leaf (-12) (-1))
  (.leaf (-12) 1)))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf (-11) (-4)) (.leaf (-11) (-3)))
  (.cutD (-2) (.leaf (-11) (-2)) (.leaf (-11) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-11) 0) (.leaf
  (-11) 1)) (.cutD 2 (.leaf (-11) 2) (.leaf (-11) 3))))) (.cutS (-10) (.cutD (-2) (.cutD (-4)
  (.cutD (-5) (.leaf (-10) (-5)) (.leaf (-10) (-4))) (.cutD (-3) (.leaf (-10) (-3)) (.leaf
  (-10) (-2)))) (.cutD 0 (.cutD (-1) (.leaf (-10) (-1)) (.leaf (-10) 0)) (.cutD 1 (.leaf (-10)
  1) (.leaf (-10) 3)))) (.cutD (-3) (.cutD (-5) (.cutD (-6) (.leaf (-9) (-6)) (.leaf (-9)
  (-5))) (.cutD (-4) (.leaf (-9) (-4)) (.leaf (-9) (-3)))) (.cutD (-1) (.cutD (-2) (.leaf (-9)
  (-2)) (.leaf (-9) (-1))) (.cutD 0 (.leaf (-9) 0) (.leaf (-9) 1)))))) (.cutS (-7) (.cutS (-8)
  (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf (-8) (-7)) (.leaf (-8) (-6))) (.cutD (-5) (.leaf
  (-8) (-5)) (.leaf (-8) (-4)))) (.cutD (-2) (.cutD (-3) (.leaf (-8) (-3)) (.leaf (-8) (-2)))
  (.cutD (-1) (.leaf (-8) (-1)) (.leaf (-8) 3)))) (.cutD (-5) (.cutD (-7) (.cutD (-8) (.leaf
  (-7) (-8)) (.leaf (-7) (-7))) (.cutD (-6) (.leaf (-7) (-6)) (.leaf (-7) (-5)))) (.cutD (-3)
  (.cutD (-4) (.leaf (-7) (-4)) (.leaf (-7) (-3))) (.cutD (-2) (.leaf (-7) (-2)) (.leaf (-7)
  8))))) (.cutD (-2) (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf (-6) (-9)) (.leaf (-6) (-8)))
  (.cutD (-7) (.leaf (-6) (-7)) (.leaf (-6) (-6)))) (.cutD (-4) (.cutD (-5) (.leaf (-6) (-5))
  (.leaf (-6) (-4))) (.cutD (-3) (.leaf (-6) (-3)) (.leaf (-6) (-2))))) (.cutD 2 (.cutD 0
  (.cutD (-1) (.leaf (-6) (-1)) (.leaf (-6) 0)) (.cutD 1 (.leaf (-6) 1) (.leaf (-6) 2))) (.cutD
  4 (.cutD 3 (.leaf (-6) 3) (.leaf (-6) 4)) (.cutD 5 (.leaf (-6) 5) (.leaf (-6) 6))))))) (.cutS
  (-4) (.cutS (-5) (.cutD (-3) (.cutD (-7) (.cutD (-9) (.cutD (-10) (.leaf (-5) (-10)) (.leaf
  (-5) (-9))) (.cutD (-8) (.leaf (-5) (-8)) (.leaf (-5) (-7)))) (.cutD (-5) (.cutD (-6) (.leaf
  (-5) (-6)) (.leaf (-5) (-5))) (.cutD (-4) (.leaf (-5) (-4)) (.leaf (-5) (-3))))) (.cutD 1
  (.cutD (-1) (.cutD (-2) (.leaf (-5) (-2)) (.leaf (-5) (-1))) (.cutD 0 (.leaf (-5) 0) (.leaf
  (-5) 1))) (.cutD 3 (.cutD 2 (.leaf (-5) 2) (.leaf (-5) 3)) (.cutD 4 (.leaf (-5) 4) (.leaf
  (-5) 9))))) (.cutD (-4) (.cutD (-8) (.cutD (-10) (.cutD (-11) (.leaf (-4) (-11)) (.leaf (-4)
  (-10))) (.cutD (-9) (.leaf (-4) (-9)) (.leaf (-4) (-8)))) (.cutD (-6) (.cutD (-7) (.leaf (-4)
  (-7)) (.leaf (-4) (-6))) (.cutD (-5) (.leaf (-4) (-5)) (.leaf (-4) (-4))))) (.cutD 0 (.cutD
  (-2) (.cutD (-3) (.leaf (-4) (-3)) (.leaf (-4) (-2))) (.cutD (-1) (.leaf (-4) (-1)) (.leaf
  (-4) 0))) (.cutD 2 (.cutD 1 (.leaf (-4) 1) (.leaf (-4) 2)) (.cutD 3 (.leaf (-4) 3) (.leaf
  (-4) 5)))))) (.cutS (-3) (.cutD (-5) (.cutD (-9) (.cutD (-11) (.cutD (-12) (.leaf (-3) (-12))
  (.leaf (-3) (-11))) (.cutD (-10) (.leaf (-3) (-10)) (.leaf (-3) (-9)))) (.cutD (-7) (.cutD
  (-8) (.leaf (-3) (-8)) (.leaf (-3) (-7))) (.cutD (-6) (.leaf (-3) (-6)) (.leaf (-3) (-5)))))
  (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf (-3) (-4)) (.leaf (-3) (-3))) (.cutD (-2) (.leaf
  (-3) (-2)) (.leaf (-3) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-3) 0) (.leaf (-3) 1)) (.cutD 2
  (.leaf (-3) 2) (.leaf (-3) 6))))) (.cutD (-6) (.cutD (-10) (.cutD (-12) (.cutD (-13) (.leaf
  (-2) (-13)) (.leaf (-2) (-12))) (.cutD (-11) (.leaf (-2) (-11)) (.leaf (-2) (-10)))) (.cutD
  (-8) (.cutD (-9) (.leaf (-2) (-9)) (.leaf (-2) (-8))) (.cutD (-7) (.leaf (-2) (-7)) (.leaf
  (-2) (-6))))) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-2) (-5)) (.leaf (-2) (-4))) (.cutD
  (-3) (.leaf (-2) (-3)) (.leaf (-2) (-2)))) (.cutD 0 (.cutD (-1) (.leaf (-2) (-1)) (.leaf (-2)
  0)) (.cutD 1 (.leaf (-2) 1) (.leaf (-2) 8)))))))) (.cutS 2 (.cutS 0 (.cutS (-1) (.cutD (-7)
  (.cutD (-11) (.cutD (-13) (.cutD (-14) (.leaf (-1) (-14)) (.leaf (-1) (-13))) (.cutD (-12)
  (.leaf (-1) (-12)) (.leaf (-1) (-11)))) (.cutD (-9) (.cutD (-10) (.leaf (-1) (-10)) (.leaf
  (-1) (-9))) (.cutD (-8) (.leaf (-1) (-8)) (.leaf (-1) (-7))))) (.cutD (-3) (.cutD (-5) (.cutD
  (-6) (.leaf (-1) (-6)) (.leaf (-1) (-5))) (.cutD (-4) (.leaf (-1) (-4)) (.leaf (-1) (-3))))
  (.cutD (-1) (.cutD (-2) (.leaf (-1) (-2)) (.leaf (-1) (-1))) (.cutD 0 (.leaf (-1) 0) (.leaf
  (-1) 13))))) (.cutD (-8) (.cutD (-12) (.cutD (-14) (.cutD (-15) (.leaf 0 (-15)) (.leaf 0
  (-14))) (.cutD (-13) (.leaf 0 (-13)) (.leaf 0 (-12)))) (.cutD (-10) (.cutD (-11) (.leaf 0
  (-11)) (.leaf 0 (-10))) (.cutD (-9) (.leaf 0 (-9)) (.leaf 0 (-8))))) (.cutD (-4) (.cutD (-6)
  (.cutD (-7) (.leaf 0 (-7)) (.leaf 0 (-6))) (.cutD (-5) (.leaf 0 (-5)) (.leaf 0 (-4)))) (.cutD
  (-2) (.cutD (-3) (.leaf 0 (-3)) (.leaf 0 (-2))) (.cutD (-1) (.leaf 0 (-1)) (.leaf 0 12))))))
  (.cutS 1 (.cutD (-7) (.cutD (-11) (.cutD (-13) (.cutD (-14) (.leaf 1 (-14)) (.leaf 1 (-13)))
  (.cutD (-12) (.leaf 1 (-12)) (.leaf 1 (-11)))) (.cutD (-9) (.cutD (-10) (.leaf 1 (-10))
  (.leaf 1 (-9))) (.cutD (-8) (.leaf 1 (-8)) (.leaf 1 (-7))))) (.cutD (-3) (.cutD (-5) (.cutD
  (-6) (.leaf 1 (-6)) (.leaf 1 (-5))) (.cutD (-4) (.leaf 1 (-4)) (.leaf 1 (-3)))) (.cutD (-1)
  (.cutD (-2) (.leaf 1 (-2)) (.leaf 1 (-1))) (.cutD 0 (.leaf 1 0) (.leaf 1 3))))) (.cutD (-6)
  (.cutD (-10) (.cutD (-12) (.cutD (-13) (.leaf 2 (-13)) (.leaf 2 (-12))) (.cutD (-11) (.leaf 2
  (-11)) (.leaf 2 (-10)))) (.cutD (-8) (.cutD (-9) (.leaf 2 (-9)) (.leaf 2 (-8))) (.cutD (-7)
  (.leaf 2 (-7)) (.leaf 2 (-6))))) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf 2 (-5)) (.leaf 2
  (-4))) (.cutD (-3) (.leaf 2 (-3)) (.leaf 2 (-2)))) (.cutD 0 (.cutD (-1) (.leaf 2 (-1)) (.leaf
  2 0)) (.cutD 1 (.leaf 2 1) (.leaf 2 11))))))) (.cutS 4 (.cutS 3 (.cutD (-5) (.cutD (-9)
  (.cutD (-11) (.cutD (-12) (.leaf 3 (-12)) (.leaf 3 (-11))) (.cutD (-10) (.leaf 3 (-10))
  (.leaf 3 (-9)))) (.cutD (-7) (.cutD (-8) (.leaf 3 (-8)) (.leaf 3 (-7))) (.cutD (-6) (.leaf 3
  (-6)) (.leaf 3 (-5))))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf 3 (-4)) (.leaf 3 (-3)))
  (.cutD (-2) (.leaf 3 (-2)) (.leaf 3 (-1)))) (.cutD 1 (.cutD 0 (.leaf 3 0) (.leaf 3 1)) (.cutD
  2 (.leaf 3 2) (.leaf 3 8))))) (.cutD (-4) (.cutD (-8) (.cutD (-10) (.cutD (-11) (.leaf 4
  (-11)) (.leaf 4 (-10))) (.cutD (-9) (.leaf 4 (-9)) (.leaf 4 (-8)))) (.cutD (-6) (.cutD (-7)
  (.leaf 4 (-7)) (.leaf 4 (-6))) (.cutD (-5) (.leaf 4 (-5)) (.leaf 4 (-4))))) (.cutD 0 (.cutD
  (-2) (.cutD (-3) (.leaf 4 (-3)) (.leaf 4 (-2))) (.cutD (-1) (.leaf 4 (-1)) (.leaf 4 0)))
  (.cutD 2 (.cutD 1 (.leaf 4 1) (.leaf 4 2)) (.cutD 3 (.leaf 4 3) (.leaf 4 9)))))) (.cutS 5
  (.cutD (-3) (.cutD (-7) (.cutD (-9) (.cutD (-10) (.leaf 5 (-10)) (.leaf 5 (-9))) (.cutD (-8)
  (.leaf 5 (-8)) (.leaf 5 (-7)))) (.cutD (-5) (.cutD (-6) (.leaf 5 (-6)) (.leaf 5 (-5))) (.cutD
  (-4) (.leaf 5 (-4)) (.leaf 5 (-3))))) (.cutD 1 (.cutD (-1) (.cutD (-2) (.leaf 5 (-2)) (.leaf
  5 (-1))) (.cutD 0 (.leaf 5 0) (.leaf 5 1))) (.cutD 3 (.cutD 2 (.leaf 5 2) (.leaf 5 3)) (.cutD
  4 (.leaf 5 4) (.leaf 5 10))))) (.cutS 6 (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf 6 (-9))
  (.leaf 6 (-8))) (.cutD (-7) (.leaf 6 (-7)) (.leaf 6 (-6)))) (.cutD (-4) (.cutD (-5) (.leaf 6
  (-5)) (.leaf 6 (-4))) (.cutD (-3) (.leaf 6 (-3)) (.leaf 6 (-2))))) (.cutS 7 (.cutD (-7)
  (.cutD (-8) (.leaf 7 (-8)) (.leaf 7 (-7))) (.cutD (-6) (.leaf 7 (-6)) (.leaf 7 1))) (.cutS 8
  (.cutD (-7) (.leaf 8 (-7)) (.leaf 8 7)) (.cutS 9 (.leaf 9 (-5)) (.leaf 11 (-1)))))))))

theorem tree15_ok : tree15.ok 15 8 (-15) 15 (-15) 15 = true := by decide

end TwoDimSplit

open TwoDimSplit

/-- **Two coordinates, `R ≥ 3`: more than `5` queries.** Integer demands in `[-R, R]`,
`R ≥ 3`. For every decision tree of height at most `5` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (weak convention). -/
theorem two_dim_lower_five_queries (R : ℕ) (hR : 3 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 5) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree R 5 5 (by omega) tree5 _ _ _ _ tree5_ok S hS

/-- **Two coordinates, `R ≥ 3`: more than `5` queries.** Integer demands in `[-R, R]`,
`R ≥ 3`. For every decision tree of height at most `5` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (preprint's convention). -/
theorem two_dim_lower_five_queries_nonneg (R : ℕ) (hR : 3 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 5) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree_nonneg R 5 5 (by omega) tree5 _ _ _ _ tree5_ok S hS

/-- **Two coordinates, `R ≥ 4`: more than `6` queries.** Integer demands in `[-R, R]`,
`R ≥ 4`. For every decision tree of height at most `6` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (weak convention). -/
theorem two_dim_lower_six_queries (R : ℕ) (hR : 4 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 6) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree R 6 7 (by omega) tree7 _ _ _ _ tree7_ok S hS

/-- **Two coordinates, `R ≥ 4`: more than `6` queries.** Integer demands in `[-R, R]`,
`R ≥ 4`. For every decision tree of height at most `6` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (preprint's convention). -/
theorem two_dim_lower_six_queries_nonneg (R : ℕ) (hR : 4 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 6) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree_nonneg R 6 7 (by omega) tree7 _ _ _ _ tree7_ok S hS

/-- **Two coordinates, `R ≥ 6`: more than `7` queries.** Integer demands in `[-R, R]`,
`R ≥ 6`. For every decision tree of height at most `7` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (weak convention). -/
theorem two_dim_lower_seven_queries (R : ℕ) (hR : 6 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 7) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree R 7 11 (by omega) tree11 _ _ _ _ tree11_ok S hS

/-- **Two coordinates, `R ≥ 6`: more than `7` queries.** Integer demands in `[-R, R]`,
`R ≥ 6`. For every decision tree of height at most `7` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (preprint's convention). -/
theorem two_dim_lower_seven_queries_nonneg (R : ℕ) (hR : 6 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 7) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree_nonneg R 7 11 (by omega) tree11 _ _ _ _ tree11_ok S hS

/-- **Two coordinates, `R ≥ 8`: more than `8` queries.** Integer demands in `[-R, R]`,
`R ≥ 8`. For every decision tree of height at most `8` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (weak convention). -/
theorem two_dim_lower_eight_queries (R : ℕ) (hR : 8 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 8) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree R 8 15 (by omega) tree15 _ _ _ _ tree15_ok S hS

/-- **Two coordinates, `R ≥ 8`: more than `8` queries.** Integer demands in `[-R, R]`,
`R ≥ 8`. For every decision tree of height at most `8` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (preprint's convention). -/
theorem two_dim_lower_eight_queries_nonneg (R : ℕ) (hR : 8 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 8) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree_nonneg R 8 15 (by omega) tree15 _ _ _ _ tree15_ok S hS

/-- **Two coordinates, `R = 3`: exactly `6` queries** (weak convention). Integer demands in
`[-3, 3]`. Some decision tree of height at most `6` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (the walk), and
for every decision tree of height at most `5` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_three :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 3 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 3) p z) x →
        ∀ s ∈ H.S, intVal 3 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 5 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 3 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 3) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 3 (H.a s) ≤ sp x s :=
  ⟨walk_strategy_intVal 3,
    fun S hS => two_dim_lower_five_queries 3 (by norm_num) S hS⟩

/-- **Two coordinates, `R = 3`: exactly `6` queries** (preprint's convention). Integer demands in
`[-3, 3]`. Some decision tree of height at most `6` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (the walk), and
for every decision tree of height at most `5` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_three_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 3 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 3) p z) x →
        ∀ s ∈ H.S, intVal 3 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 5 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 3 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 3) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 3 (H.a s) ≤ sp x s :=
  ⟨(by
      obtain ⟨S, hS, hc⟩ := walk_strategy_intVal (ι := Fin 2) 3
      exact ⟨S, hS, fun H x hx => hc H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩),
    fun S hS => two_dim_lower_five_queries_nonneg 3 (by norm_num) S hS⟩

/-- **Two coordinates, `R = 4`: exactly `7` queries** (weak convention). Integer demands in
`[-4, 4]`. Some decision tree of height at most `7` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (`two_dim_fast_strategy_intVal`), and
for every decision tree of height at most `6` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_four :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 4 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 4) p z) x →
        ∀ s ∈ H.S, intVal 4 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 4 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 4) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 4 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal 4 2 (by norm_num),
    fun S hS => two_dim_lower_six_queries 4 (by norm_num) S hS⟩

/-- **Two coordinates, `R = 4`: exactly `7` queries** (preprint's convention). Integer demands in
`[-4, 4]`. Some decision tree of height at most `7` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (`two_dim_fast_strategy_intVal`), and
for every decision tree of height at most `6` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_four_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 4 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 4) p z) x →
        ∀ s ∈ H.S, intVal 4 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 6 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 4 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 4) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 4 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal_nonneg 4 2 (by norm_num),
    fun S hS => two_dim_lower_six_queries_nonneg 4 (by norm_num) S hS⟩

/-- **Two coordinates, `R = 8`: exactly `9` queries** (weak convention). Integer demands in
`[-8, 8]`. Some decision tree of height at most `9` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (`two_dim_fast_strategy_intVal`), and
for every decision tree of height at most `8` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_eight :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 8 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 8) p z) x →
        ∀ s ∈ H.S, intVal 8 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 8 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 8) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 8 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal 8 3 (by norm_num),
    fun S hS => two_dim_lower_eight_queries 8 (by norm_num) S hS⟩

/-- **Two coordinates, `R = 8`: exactly `9` queries** (preprint's convention). Integer demands in
`[-8, 8]`. Some decision tree of height at most `9` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch (`two_dim_fast_strategy_intVal`), and
for every decision tree of height at most `8` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact_eight_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 9 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 8 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 8) p z) x →
        ∀ s ∈ H.S, intVal 8 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 8 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 8 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 8) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 8 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal_nonneg 8 3 (by norm_num),
    fun S hS => two_dim_lower_eight_queries_nonneg 8 (by norm_num) S hS⟩

end SPLP
