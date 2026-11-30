import Mathlib
import SPLP.TwoDimExact

/-!
# Two coordinates: exactly `11` queries for `R = 16`

Two coordinates, integer demands in `[-R, R]`. `two_dim_fast_strategy_intVal` has `2k + 3`
queries for `R ≤ 2^k`. With the trees of `SPLP/TwoDimExact.lean` this is the exact number for
`R = 4` and `R = 8`. Here the same for `R = 16`: a tree of `10` levels of splits
(`TwoDimSplit.GTree`) of the diamond `|s| + |d| ≤ 31` of `1985` centres into `1024` cells, tested
by `decide`. So `2k + 3` is the exact number of queries for `R = 2^k`, `k = 2, 3, 4`; whether
this holds for every `k` is not decided (the search finds the splits for each diamond
separately).

* `two_dim_lower_ten_queries`: for `R ≥ 16` no decision tree of height at most `10` solves the
  problem (`_nonneg`: preprint's convention).
* `two_dim_exact_sixteen`: for `R = 16` the number of queries is exactly `11`.
-/

namespace SPLP

namespace TwoDimSplit

/-- A tree of `10` levels of splits of the diamond `|s| + |d| ≤ 31` (`1985` centres). -/
def tree31 : GTree :=
  .cutS (-5) (.cutS (-13) (.cutS (-18) (.cutS (-22) (.cutS (-25) (.cutS (-27) (.cutS (-28) (.cutS
  (-29) (.cutS (-30) (.cutS (-31) (.leaf (-31) 0) (.leaf (-30) (-1))) (.cutD (-2) (.leaf (-29)
  (-2)) (.leaf (-29) (-1)))) (.cutD (-2) (.cutD (-3) (.leaf (-28) (-3)) (.leaf (-28) (-2)))
  (.cutD (-1) (.leaf (-28) (-1)) (.leaf (-28) 0)))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf
  (-27) (-4)) (.leaf (-27) (-3))) (.cutD (-2) (.leaf (-27) (-2)) (.leaf (-27) (-1)))) (.cutD 1
  (.cutD 0 (.leaf (-27) 0) (.leaf (-27) 1)) (.cutD 2 (.leaf (-27) 2) (.leaf (-27) 3))))) (.cutS
  (-26) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-26) (-5)) (.leaf (-26) (-4))) (.cutD (-3)
  (.leaf (-26) (-3)) (.leaf (-26) (-2)))) (.cutD 0 (.cutD (-1) (.leaf (-26) (-1)) (.leaf (-26)
  0)) (.cutD 1 (.leaf (-26) 1) (.leaf (-26) 2)))) (.cutD (-3) (.cutD (-5) (.cutD (-6) (.leaf
  (-25) (-6)) (.leaf (-25) (-5))) (.cutD (-4) (.leaf (-25) (-4)) (.leaf (-25) (-3)))) (.cutD (-1)
  (.cutD (-2) (.leaf (-25) (-2)) (.leaf (-25) (-1))) (.cutD 0 (.leaf (-25) 0) (.leaf (-25)
  1)))))) (.cutS (-23) (.cutS (-24) (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf (-24) (-7)) (.leaf
  (-24) (-6))) (.cutD (-5) (.leaf (-24) (-5)) (.leaf (-24) (-4)))) (.cutD (-2) (.cutD (-3) (.leaf
  (-24) (-3)) (.leaf (-24) (-2))) (.cutD (-1) (.leaf (-24) (-1)) (.leaf (-24) 0)))) (.cutD (-5)
  (.cutD (-7) (.cutD (-8) (.leaf (-23) (-8)) (.leaf (-23) (-7))) (.cutD (-6) (.leaf (-23) (-6))
  (.leaf (-23) (-5)))) (.cutD (-3) (.cutD (-4) (.leaf (-23) (-4)) (.leaf (-23) (-3))) (.cutD (-2)
  (.leaf (-23) (-2)) (.leaf (-23) (-1)))))) (.cutD (-2) (.cutD (-6) (.cutD (-8) (.cutD (-9)
  (.leaf (-22) (-9)) (.leaf (-22) (-8))) (.cutD (-7) (.leaf (-22) (-7)) (.leaf (-22) (-6))))
  (.cutD (-4) (.cutD (-5) (.leaf (-22) (-5)) (.leaf (-22) (-4))) (.cutD (-3) (.leaf (-22) (-3))
  (.leaf (-22) (-2))))) (.cutD 2 (.cutD 0 (.cutD (-1) (.leaf (-22) (-1)) (.leaf (-22) 0)) (.cutD
  1 (.leaf (-22) 1) (.leaf (-22) 2))) (.cutD 4 (.cutD 3 (.leaf (-22) 3) (.leaf (-22) 4)) (.cutD 5
  (.leaf (-22) 5) (.leaf (-22) 6))))))) (.cutS (-20) (.cutS (-21) (.cutD (-3) (.cutD (-7) (.cutD
  (-9) (.cutD (-10) (.leaf (-21) (-10)) (.leaf (-21) (-9))) (.cutD (-8) (.leaf (-21) (-8)) (.leaf
  (-21) (-7)))) (.cutD (-5) (.cutD (-6) (.leaf (-21) (-6)) (.leaf (-21) (-5))) (.cutD (-4) (.leaf
  (-21) (-4)) (.leaf (-21) (-3))))) (.cutD 1 (.cutD (-1) (.cutD (-2) (.leaf (-21) (-2)) (.leaf
  (-21) (-1))) (.cutD 0 (.leaf (-21) 0) (.leaf (-21) 1))) (.cutD 3 (.cutD 2 (.leaf (-21) 2)
  (.leaf (-21) 3)) (.cutD 4 (.leaf (-21) 4) (.leaf (-21) 5))))) (.cutD (-4) (.cutD (-8) (.cutD
  (-10) (.cutD (-11) (.leaf (-20) (-11)) (.leaf (-20) (-10))) (.cutD (-9) (.leaf (-20) (-9))
  (.leaf (-20) (-8)))) (.cutD (-6) (.cutD (-7) (.leaf (-20) (-7)) (.leaf (-20) (-6))) (.cutD (-5)
  (.leaf (-20) (-5)) (.leaf (-20) (-4))))) (.cutD 0 (.cutD (-2) (.cutD (-3) (.leaf (-20) (-3))
  (.leaf (-20) (-2))) (.cutD (-1) (.leaf (-20) (-1)) (.leaf (-20) 0))) (.cutD 2 (.cutD 1 (.leaf
  (-20) 1) (.leaf (-20) 2)) (.cutD 3 (.leaf (-20) 3) (.leaf (-20) 4)))))) (.cutS (-19) (.cutD
  (-5) (.cutD (-9) (.cutD (-11) (.cutD (-12) (.leaf (-19) (-12)) (.leaf (-19) (-11))) (.cutD
  (-10) (.leaf (-19) (-10)) (.leaf (-19) (-9)))) (.cutD (-7) (.cutD (-8) (.leaf (-19) (-8))
  (.leaf (-19) (-7))) (.cutD (-6) (.leaf (-19) (-6)) (.leaf (-19) (-5))))) (.cutD (-1) (.cutD
  (-3) (.cutD (-4) (.leaf (-19) (-4)) (.leaf (-19) (-3))) (.cutD (-2) (.leaf (-19) (-2)) (.leaf
  (-19) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-19) 0) (.leaf (-19) 1)) (.cutD 2 (.leaf (-19) 2)
  (.leaf (-19) 3))))) (.cutD (-6) (.cutD (-10) (.cutD (-12) (.cutD (-13) (.leaf (-18) (-13))
  (.leaf (-18) (-12))) (.cutD (-11) (.leaf (-18) (-11)) (.leaf (-18) (-10)))) (.cutD (-8) (.cutD
  (-9) (.leaf (-18) (-9)) (.leaf (-18) (-8))) (.cutD (-7) (.leaf (-18) (-7)) (.leaf (-18)
  (-6))))) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-18) (-5)) (.leaf (-18) (-4))) (.cutD (-3)
  (.leaf (-18) (-3)) (.leaf (-18) (-2)))) (.cutD 0 (.cutD (-1) (.leaf (-18) (-1)) (.leaf (-18)
  0)) (.cutD 1 (.leaf (-18) 1) (.leaf (-18) 2)))))))) (.cutS (-15) (.cutS (-16) (.cutS (-17)
  (.cutD (-7) (.cutD (-11) (.cutD (-13) (.cutD (-14) (.leaf (-17) (-14)) (.leaf (-17) (-13)))
  (.cutD (-12) (.leaf (-17) (-12)) (.leaf (-17) (-11)))) (.cutD (-9) (.cutD (-10) (.leaf (-17)
  (-10)) (.leaf (-17) (-9))) (.cutD (-8) (.leaf (-17) (-8)) (.leaf (-17) (-7))))) (.cutD (-3)
  (.cutD (-5) (.cutD (-6) (.leaf (-17) (-6)) (.leaf (-17) (-5))) (.cutD (-4) (.leaf (-17) (-4))
  (.leaf (-17) (-3)))) (.cutD (-1) (.cutD (-2) (.leaf (-17) (-2)) (.leaf (-17) (-1))) (.cutD 0
  (.leaf (-17) 0) (.leaf (-17) 1))))) (.cutD (-8) (.cutD (-12) (.cutD (-14) (.cutD (-15) (.leaf
  (-16) (-15)) (.leaf (-16) (-14))) (.cutD (-13) (.leaf (-16) (-13)) (.leaf (-16) (-12)))) (.cutD
  (-10) (.cutD (-11) (.leaf (-16) (-11)) (.leaf (-16) (-10))) (.cutD (-9) (.leaf (-16) (-9))
  (.leaf (-16) (-8))))) (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf (-16) (-7)) (.leaf (-16)
  (-6))) (.cutD (-5) (.leaf (-16) (-5)) (.leaf (-16) (-4)))) (.cutD (-2) (.cutD (-3) (.leaf (-16)
  (-3)) (.leaf (-16) (-2))) (.cutD (-1) (.leaf (-16) (-1)) (.leaf (-16) 0)))))) (.cutD (-1)
  (.cutD (-9) (.cutD (-13) (.cutD (-15) (.cutD (-16) (.leaf (-15) (-16)) (.leaf (-15) (-15)))
  (.cutD (-14) (.leaf (-15) (-14)) (.leaf (-15) (-13)))) (.cutD (-11) (.cutD (-12) (.leaf (-15)
  (-12)) (.leaf (-15) (-11))) (.cutD (-10) (.leaf (-15) (-10)) (.leaf (-15) (-9))))) (.cutD (-5)
  (.cutD (-7) (.cutD (-8) (.leaf (-15) (-8)) (.leaf (-15) (-7))) (.cutD (-6) (.leaf (-15) (-6))
  (.leaf (-15) (-5)))) (.cutD (-3) (.cutD (-4) (.leaf (-15) (-4)) (.leaf (-15) (-3))) (.cutD (-2)
  (.leaf (-15) (-2)) (.leaf (-15) (-1)))))) (.cutD 7 (.cutD 3 (.cutD 1 (.cutD 0 (.leaf (-15) 0)
  (.leaf (-15) 1)) (.cutD 2 (.leaf (-15) 2) (.leaf (-15) 3))) (.cutD 5 (.cutD 4 (.leaf (-15) 4)
  (.leaf (-15) 5)) (.cutD 6 (.leaf (-15) 6) (.leaf (-15) 7)))) (.cutD 11 (.cutD 9 (.cutD 8 (.leaf
  (-15) 8) (.leaf (-15) 9)) (.cutD 10 (.leaf (-15) 10) (.leaf (-15) 11))) (.cutD 13 (.cutD 12
  (.leaf (-15) 12) (.leaf (-15) 13)) (.cutD 14 (.leaf (-15) 14) (.leaf (-15) 15))))))) (.cutS
  (-14) (.cutD (-2) (.cutD (-10) (.cutD (-14) (.cutD (-16) (.cutD (-17) (.leaf (-14) (-17))
  (.leaf (-14) (-16))) (.cutD (-15) (.leaf (-14) (-15)) (.leaf (-14) (-14)))) (.cutD (-12) (.cutD
  (-13) (.leaf (-14) (-13)) (.leaf (-14) (-12))) (.cutD (-11) (.leaf (-14) (-11)) (.leaf (-14)
  (-10))))) (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf (-14) (-9)) (.leaf (-14) (-8))) (.cutD
  (-7) (.leaf (-14) (-7)) (.leaf (-14) (-6)))) (.cutD (-4) (.cutD (-5) (.leaf (-14) (-5)) (.leaf
  (-14) (-4))) (.cutD (-3) (.leaf (-14) (-3)) (.leaf (-14) (-2)))))) (.cutD 6 (.cutD 2 (.cutD 0
  (.cutD (-1) (.leaf (-14) (-1)) (.leaf (-14) 0)) (.cutD 1 (.leaf (-14) 1) (.leaf (-14) 2)))
  (.cutD 4 (.cutD 3 (.leaf (-14) 3) (.leaf (-14) 4)) (.cutD 5 (.leaf (-14) 5) (.leaf (-14) 6))))
  (.cutD 10 (.cutD 8 (.cutD 7 (.leaf (-14) 7) (.leaf (-14) 8)) (.cutD 9 (.leaf (-14) 9) (.leaf
  (-14) 10))) (.cutD 12 (.cutD 11 (.leaf (-14) 11) (.leaf (-14) 12)) (.cutD 13 (.leaf (-14) 13)
  (.leaf (-14) 14)))))) (.cutD (-3) (.cutD (-11) (.cutD (-15) (.cutD (-17) (.cutD (-18) (.leaf
  (-13) (-18)) (.leaf (-13) (-17))) (.cutD (-16) (.leaf (-13) (-16)) (.leaf (-13) (-15)))) (.cutD
  (-13) (.cutD (-14) (.leaf (-13) (-14)) (.leaf (-13) (-13))) (.cutD (-12) (.leaf (-13) (-12))
  (.leaf (-13) (-11))))) (.cutD (-7) (.cutD (-9) (.cutD (-10) (.leaf (-13) (-10)) (.leaf (-13)
  (-9))) (.cutD (-8) (.leaf (-13) (-8)) (.leaf (-13) (-7)))) (.cutD (-5) (.cutD (-6) (.leaf (-13)
  (-6)) (.leaf (-13) (-5))) (.cutD (-4) (.leaf (-13) (-4)) (.leaf (-13) (-3)))))) (.cutD 5 (.cutD
  1 (.cutD (-1) (.cutD (-2) (.leaf (-13) (-2)) (.leaf (-13) (-1))) (.cutD 0 (.leaf (-13) 0)
  (.leaf (-13) 1))) (.cutD 3 (.cutD 2 (.leaf (-13) 2) (.leaf (-13) 3)) (.cutD 4 (.leaf (-13) 4)
  (.leaf (-13) 5)))) (.cutD 9 (.cutD 7 (.cutD 6 (.leaf (-13) 6) (.leaf (-13) 7)) (.cutD 8 (.leaf
  (-13) 8) (.leaf (-13) 9))) (.cutD 11 (.cutD 10 (.leaf (-13) 10) (.leaf (-13) 11)) (.cutD 12
  (.leaf (-13) 12) (.leaf (-13) 13))))))))) (.cutS (-9) (.cutS (-11) (.cutS (-12) (.cutD (-4)
  (.cutD (-12) (.cutD (-16) (.cutD (-18) (.cutD (-19) (.leaf (-12) (-19)) (.leaf (-12) (-18)))
  (.cutD (-17) (.leaf (-12) (-17)) (.leaf (-12) (-16)))) (.cutD (-14) (.cutD (-15) (.leaf (-12)
  (-15)) (.leaf (-12) (-14))) (.cutD (-13) (.leaf (-12) (-13)) (.leaf (-12) (-12))))) (.cutD (-8)
  (.cutD (-10) (.cutD (-11) (.leaf (-12) (-11)) (.leaf (-12) (-10))) (.cutD (-9) (.leaf (-12)
  (-9)) (.leaf (-12) (-8)))) (.cutD (-6) (.cutD (-7) (.leaf (-12) (-7)) (.leaf (-12) (-6)))
  (.cutD (-5) (.leaf (-12) (-5)) (.leaf (-12) (-4)))))) (.cutD 4 (.cutD 0 (.cutD (-2) (.cutD (-3)
  (.leaf (-12) (-3)) (.leaf (-12) (-2))) (.cutD (-1) (.leaf (-12) (-1)) (.leaf (-12) 0))) (.cutD
  2 (.cutD 1 (.leaf (-12) 1) (.leaf (-12) 2)) (.cutD 3 (.leaf (-12) 3) (.leaf (-12) 4)))) (.cutD
  8 (.cutD 6 (.cutD 5 (.leaf (-12) 5) (.leaf (-12) 6)) (.cutD 7 (.leaf (-12) 7) (.leaf (-12) 8)))
  (.cutD 10 (.cutD 9 (.leaf (-12) 9) (.leaf (-12) 10)) (.cutD 11 (.leaf (-12) 11) (.leaf (-12)
  12)))))) (.cutD (-5) (.cutD (-13) (.cutD (-17) (.cutD (-19) (.cutD (-20) (.leaf (-11) (-20))
  (.leaf (-11) (-19))) (.cutD (-18) (.leaf (-11) (-18)) (.leaf (-11) (-17)))) (.cutD (-15) (.cutD
  (-16) (.leaf (-11) (-16)) (.leaf (-11) (-15))) (.cutD (-14) (.leaf (-11) (-14)) (.leaf (-11)
  (-13))))) (.cutD (-9) (.cutD (-11) (.cutD (-12) (.leaf (-11) (-12)) (.leaf (-11) (-11))) (.cutD
  (-10) (.leaf (-11) (-10)) (.leaf (-11) (-9)))) (.cutD (-7) (.cutD (-8) (.leaf (-11) (-8))
  (.leaf (-11) (-7))) (.cutD (-6) (.leaf (-11) (-6)) (.leaf (-11) (-5)))))) (.cutD 3 (.cutD (-1)
  (.cutD (-3) (.cutD (-4) (.leaf (-11) (-4)) (.leaf (-11) (-3))) (.cutD (-2) (.leaf (-11) (-2))
  (.leaf (-11) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-11) 0) (.leaf (-11) 1)) (.cutD 2 (.leaf (-11)
  2) (.leaf (-11) 3)))) (.cutD 7 (.cutD 5 (.cutD 4 (.leaf (-11) 4) (.leaf (-11) 5)) (.cutD 6
  (.leaf (-11) 6) (.leaf (-11) 7))) (.cutD 9 (.cutD 8 (.leaf (-11) 8) (.leaf (-11) 9)) (.cutD 10
  (.leaf (-11) 10) (.leaf (-11) 11))))))) (.cutS (-10) (.cutD (-6) (.cutD (-14) (.cutD (-18)
  (.cutD (-20) (.cutD (-21) (.leaf (-10) (-21)) (.leaf (-10) (-20))) (.cutD (-19) (.leaf (-10)
  (-19)) (.leaf (-10) (-18)))) (.cutD (-16) (.cutD (-17) (.leaf (-10) (-17)) (.leaf (-10) (-16)))
  (.cutD (-15) (.leaf (-10) (-15)) (.leaf (-10) (-14))))) (.cutD (-10) (.cutD (-12) (.cutD (-13)
  (.leaf (-10) (-13)) (.leaf (-10) (-12))) (.cutD (-11) (.leaf (-10) (-11)) (.leaf (-10) (-10))))
  (.cutD (-8) (.cutD (-9) (.leaf (-10) (-9)) (.leaf (-10) (-8))) (.cutD (-7) (.leaf (-10) (-7))
  (.leaf (-10) (-6)))))) (.cutD 2 (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-10) (-5)) (.leaf
  (-10) (-4))) (.cutD (-3) (.leaf (-10) (-3)) (.leaf (-10) (-2)))) (.cutD 0 (.cutD (-1) (.leaf
  (-10) (-1)) (.leaf (-10) 0)) (.cutD 1 (.leaf (-10) 1) (.leaf (-10) 2)))) (.cutD 6 (.cutD 4
  (.cutD 3 (.leaf (-10) 3) (.leaf (-10) 4)) (.cutD 5 (.leaf (-10) 5) (.leaf (-10) 6))) (.cutD 8
  (.cutD 7 (.leaf (-10) 7) (.leaf (-10) 8)) (.cutD 9 (.leaf (-10) 9) (.leaf (-10) 10)))))) (.cutD
  (-7) (.cutD (-15) (.cutD (-19) (.cutD (-21) (.cutD (-22) (.leaf (-9) (-22)) (.leaf (-9) (-21)))
  (.cutD (-20) (.leaf (-9) (-20)) (.leaf (-9) (-19)))) (.cutD (-17) (.cutD (-18) (.leaf (-9)
  (-18)) (.leaf (-9) (-17))) (.cutD (-16) (.leaf (-9) (-16)) (.leaf (-9) (-15))))) (.cutD (-11)
  (.cutD (-13) (.cutD (-14) (.leaf (-9) (-14)) (.leaf (-9) (-13))) (.cutD (-12) (.leaf (-9)
  (-12)) (.leaf (-9) (-11)))) (.cutD (-9) (.cutD (-10) (.leaf (-9) (-10)) (.leaf (-9) (-9)))
  (.cutD (-8) (.leaf (-9) (-8)) (.leaf (-9) (-7)))))) (.cutD 1 (.cutD (-3) (.cutD (-5) (.cutD
  (-6) (.leaf (-9) (-6)) (.leaf (-9) (-5))) (.cutD (-4) (.leaf (-9) (-4)) (.leaf (-9) (-3))))
  (.cutD (-1) (.cutD (-2) (.leaf (-9) (-2)) (.leaf (-9) (-1))) (.cutD 0 (.leaf (-9) 0) (.leaf
  (-9) 1)))) (.cutD 5 (.cutD 3 (.cutD 2 (.leaf (-9) 2) (.leaf (-9) 3)) (.cutD 4 (.leaf (-9) 4)
  (.leaf (-9) 5))) (.cutD 7 (.cutD 6 (.leaf (-9) 6) (.leaf (-9) 7)) (.cutD 8 (.leaf (-9) 8)
  (.leaf (-9) 9)))))))) (.cutS (-7) (.cutS (-8) (.cutD (-8) (.cutD (-16) (.cutD (-20) (.cutD
  (-22) (.cutD (-23) (.leaf (-8) (-23)) (.leaf (-8) (-22))) (.cutD (-21) (.leaf (-8) (-21))
  (.leaf (-8) (-20)))) (.cutD (-18) (.cutD (-19) (.leaf (-8) (-19)) (.leaf (-8) (-18))) (.cutD
  (-17) (.leaf (-8) (-17)) (.leaf (-8) (-16))))) (.cutD (-12) (.cutD (-14) (.cutD (-15) (.leaf
  (-8) (-15)) (.leaf (-8) (-14))) (.cutD (-13) (.leaf (-8) (-13)) (.leaf (-8) (-12)))) (.cutD
  (-10) (.cutD (-11) (.leaf (-8) (-11)) (.leaf (-8) (-10))) (.cutD (-9) (.leaf (-8) (-9)) (.leaf
  (-8) (-8)))))) (.cutD 0 (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf (-8) (-7)) (.leaf (-8)
  (-6))) (.cutD (-5) (.leaf (-8) (-5)) (.leaf (-8) (-4)))) (.cutD (-2) (.cutD (-3) (.leaf (-8)
  (-3)) (.leaf (-8) (-2))) (.cutD (-1) (.leaf (-8) (-1)) (.leaf (-8) 0)))) (.cutD 4 (.cutD 2
  (.cutD 1 (.leaf (-8) 1) (.leaf (-8) 2)) (.cutD 3 (.leaf (-8) 3) (.leaf (-8) 4))) (.cutD 6
  (.cutD 5 (.leaf (-8) 5) (.leaf (-8) 6)) (.cutD 7 (.leaf (-8) 7) (.leaf (-8) 8)))))) (.cutD (-9)
  (.cutD (-17) (.cutD (-21) (.cutD (-23) (.cutD (-24) (.leaf (-7) (-24)) (.leaf (-7) (-23)))
  (.cutD (-22) (.leaf (-7) (-22)) (.leaf (-7) (-21)))) (.cutD (-19) (.cutD (-20) (.leaf (-7)
  (-20)) (.leaf (-7) (-19))) (.cutD (-18) (.leaf (-7) (-18)) (.leaf (-7) (-17))))) (.cutD (-13)
  (.cutD (-15) (.cutD (-16) (.leaf (-7) (-16)) (.leaf (-7) (-15))) (.cutD (-14) (.leaf (-7)
  (-14)) (.leaf (-7) (-13)))) (.cutD (-11) (.cutD (-12) (.leaf (-7) (-12)) (.leaf (-7) (-11)))
  (.cutD (-10) (.leaf (-7) (-10)) (.leaf (-7) (-9)))))) (.cutD (-1) (.cutD (-5) (.cutD (-7)
  (.cutD (-8) (.leaf (-7) (-8)) (.leaf (-7) (-7))) (.cutD (-6) (.leaf (-7) (-6)) (.leaf (-7)
  (-5)))) (.cutD (-3) (.cutD (-4) (.leaf (-7) (-4)) (.leaf (-7) (-3))) (.cutD (-2) (.leaf (-7)
  (-2)) (.leaf (-7) (-1))))) (.cutD 3 (.cutD 1 (.cutD 0 (.leaf (-7) 0) (.leaf (-7) 1)) (.cutD 2
  (.leaf (-7) 2) (.leaf (-7) 3))) (.cutD 5 (.cutD 4 (.leaf (-7) 4) (.leaf (-7) 5)) (.cutD 6
  (.leaf (-7) 6) (.leaf (-7) 7))))))) (.cutS (-6) (.cutD (-10) (.cutD (-18) (.cutD (-22) (.cutD
  (-24) (.cutD (-25) (.leaf (-6) (-25)) (.leaf (-6) (-24))) (.cutD (-23) (.leaf (-6) (-23))
  (.leaf (-6) (-22)))) (.cutD (-20) (.cutD (-21) (.leaf (-6) (-21)) (.leaf (-6) (-20))) (.cutD
  (-19) (.leaf (-6) (-19)) (.leaf (-6) (-18))))) (.cutD (-14) (.cutD (-16) (.cutD (-17) (.leaf
  (-6) (-17)) (.leaf (-6) (-16))) (.cutD (-15) (.leaf (-6) (-15)) (.leaf (-6) (-14)))) (.cutD
  (-12) (.cutD (-13) (.leaf (-6) (-13)) (.leaf (-6) (-12))) (.cutD (-11) (.leaf (-6) (-11))
  (.leaf (-6) (-10)))))) (.cutD (-2) (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf (-6) (-9)) (.leaf
  (-6) (-8))) (.cutD (-7) (.leaf (-6) (-7)) (.leaf (-6) (-6)))) (.cutD (-4) (.cutD (-5) (.leaf
  (-6) (-5)) (.leaf (-6) (-4))) (.cutD (-3) (.leaf (-6) (-3)) (.leaf (-6) (-2))))) (.cutD 2
  (.cutD 0 (.cutD (-1) (.leaf (-6) (-1)) (.leaf (-6) 0)) (.cutD 1 (.leaf (-6) 1) (.leaf (-6) 2)))
  (.cutD 4 (.cutD 3 (.leaf (-6) 3) (.leaf (-6) 4)) (.cutD 5 (.leaf (-6) 5) (.leaf (-6) 6))))))
  (.cutD (-11) (.cutD (-19) (.cutD (-23) (.cutD (-25) (.cutD (-26) (.leaf (-5) (-26)) (.leaf (-5)
  (-25))) (.cutD (-24) (.leaf (-5) (-24)) (.leaf (-5) (-23)))) (.cutD (-21) (.cutD (-22) (.leaf
  (-5) (-22)) (.leaf (-5) (-21))) (.cutD (-20) (.leaf (-5) (-20)) (.leaf (-5) (-19))))) (.cutD
  (-15) (.cutD (-17) (.cutD (-18) (.leaf (-5) (-18)) (.leaf (-5) (-17))) (.cutD (-16) (.leaf (-5)
  (-16)) (.leaf (-5) (-15)))) (.cutD (-13) (.cutD (-14) (.leaf (-5) (-14)) (.leaf (-5) (-13)))
  (.cutD (-12) (.leaf (-5) (-12)) (.leaf (-5) (-11)))))) (.cutD (-3) (.cutD (-7) (.cutD (-9)
  (.cutD (-10) (.leaf (-5) (-10)) (.leaf (-5) (-9))) (.cutD (-8) (.leaf (-5) (-8)) (.leaf (-5)
  (-7)))) (.cutD (-5) (.cutD (-6) (.leaf (-5) (-6)) (.leaf (-5) (-5))) (.cutD (-4) (.leaf (-5)
  (-4)) (.leaf (-5) (-3))))) (.cutD 1 (.cutD (-1) (.cutD (-2) (.leaf (-5) (-2)) (.leaf (-5)
  (-1))) (.cutD 0 (.leaf (-5) 0) (.leaf (-5) 1))) (.cutD 3 (.cutD 2 (.leaf (-5) 2) (.leaf (-5)
  3)) (.cutD 4 (.leaf (-5) 4) (.leaf (-5) 5)))))))))) (.cutS 3 (.cutS (-1) (.cutS (-3) (.cutS
  (-4) (.cutD (-12) (.cutD (-20) (.cutD (-24) (.cutD (-26) (.cutD (-27) (.leaf (-4) (-27)) (.leaf
  (-4) (-26))) (.cutD (-25) (.leaf (-4) (-25)) (.leaf (-4) (-24)))) (.cutD (-22) (.cutD (-23)
  (.leaf (-4) (-23)) (.leaf (-4) (-22))) (.cutD (-21) (.leaf (-4) (-21)) (.leaf (-4) (-20)))))
  (.cutD (-16) (.cutD (-18) (.cutD (-19) (.leaf (-4) (-19)) (.leaf (-4) (-18))) (.cutD (-17)
  (.leaf (-4) (-17)) (.leaf (-4) (-16)))) (.cutD (-14) (.cutD (-15) (.leaf (-4) (-15)) (.leaf
  (-4) (-14))) (.cutD (-13) (.leaf (-4) (-13)) (.leaf (-4) (-12)))))) (.cutD (-4) (.cutD (-8)
  (.cutD (-10) (.cutD (-11) (.leaf (-4) (-11)) (.leaf (-4) (-10))) (.cutD (-9) (.leaf (-4) (-9))
  (.leaf (-4) (-8)))) (.cutD (-6) (.cutD (-7) (.leaf (-4) (-7)) (.leaf (-4) (-6))) (.cutD (-5)
  (.leaf (-4) (-5)) (.leaf (-4) (-4))))) (.cutD 0 (.cutD (-2) (.cutD (-3) (.leaf (-4) (-3))
  (.leaf (-4) (-2))) (.cutD (-1) (.leaf (-4) (-1)) (.leaf (-4) 0))) (.cutD 2 (.cutD 1 (.leaf (-4)
  1) (.leaf (-4) 2)) (.cutD 3 (.leaf (-4) 3) (.leaf (-4) 4)))))) (.cutD (-13) (.cutD (-21) (.cutD
  (-25) (.cutD (-27) (.cutD (-28) (.leaf (-3) (-28)) (.leaf (-3) (-27))) (.cutD (-26) (.leaf (-3)
  (-26)) (.leaf (-3) (-25)))) (.cutD (-23) (.cutD (-24) (.leaf (-3) (-24)) (.leaf (-3) (-23)))
  (.cutD (-22) (.leaf (-3) (-22)) (.leaf (-3) (-21))))) (.cutD (-17) (.cutD (-19) (.cutD (-20)
  (.leaf (-3) (-20)) (.leaf (-3) (-19))) (.cutD (-18) (.leaf (-3) (-18)) (.leaf (-3) (-17))))
  (.cutD (-15) (.cutD (-16) (.leaf (-3) (-16)) (.leaf (-3) (-15))) (.cutD (-14) (.leaf (-3)
  (-14)) (.leaf (-3) (-13)))))) (.cutD (-5) (.cutD (-9) (.cutD (-11) (.cutD (-12) (.leaf (-3)
  (-12)) (.leaf (-3) (-11))) (.cutD (-10) (.leaf (-3) (-10)) (.leaf (-3) (-9)))) (.cutD (-7)
  (.cutD (-8) (.leaf (-3) (-8)) (.leaf (-3) (-7))) (.cutD (-6) (.leaf (-3) (-6)) (.leaf (-3)
  (-5))))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf (-3) (-4)) (.leaf (-3) (-3))) (.cutD (-2)
  (.leaf (-3) (-2)) (.leaf (-3) (-1)))) (.cutD 1 (.cutD 0 (.leaf (-3) 0) (.leaf (-3) 1)) (.cutD 2
  (.leaf (-3) 2) (.leaf (-3) 3))))))) (.cutS (-2) (.cutD (-14) (.cutD (-22) (.cutD (-26) (.cutD
  (-28) (.cutD (-29) (.leaf (-2) (-29)) (.leaf (-2) (-28))) (.cutD (-27) (.leaf (-2) (-27))
  (.leaf (-2) (-26)))) (.cutD (-24) (.cutD (-25) (.leaf (-2) (-25)) (.leaf (-2) (-24))) (.cutD
  (-23) (.leaf (-2) (-23)) (.leaf (-2) (-22))))) (.cutD (-18) (.cutD (-20) (.cutD (-21) (.leaf
  (-2) (-21)) (.leaf (-2) (-20))) (.cutD (-19) (.leaf (-2) (-19)) (.leaf (-2) (-18)))) (.cutD
  (-16) (.cutD (-17) (.leaf (-2) (-17)) (.leaf (-2) (-16))) (.cutD (-15) (.leaf (-2) (-15))
  (.leaf (-2) (-14)))))) (.cutD (-6) (.cutD (-10) (.cutD (-12) (.cutD (-13) (.leaf (-2) (-13))
  (.leaf (-2) (-12))) (.cutD (-11) (.leaf (-2) (-11)) (.leaf (-2) (-10)))) (.cutD (-8) (.cutD
  (-9) (.leaf (-2) (-9)) (.leaf (-2) (-8))) (.cutD (-7) (.leaf (-2) (-7)) (.leaf (-2) (-6)))))
  (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf (-2) (-5)) (.leaf (-2) (-4))) (.cutD (-3) (.leaf
  (-2) (-3)) (.leaf (-2) (-2)))) (.cutD 0 (.cutD (-1) (.leaf (-2) (-1)) (.leaf (-2) 0)) (.cutD 1
  (.leaf (-2) 1) (.leaf (-2) 2)))))) (.cutD (-15) (.cutD (-23) (.cutD (-27) (.cutD (-29) (.cutD
  (-30) (.leaf (-1) (-30)) (.leaf (-1) (-29))) (.cutD (-28) (.leaf (-1) (-28)) (.leaf (-1)
  (-27)))) (.cutD (-25) (.cutD (-26) (.leaf (-1) (-26)) (.leaf (-1) (-25))) (.cutD (-24) (.leaf
  (-1) (-24)) (.leaf (-1) (-23))))) (.cutD (-19) (.cutD (-21) (.cutD (-22) (.leaf (-1) (-22))
  (.leaf (-1) (-21))) (.cutD (-20) (.leaf (-1) (-20)) (.leaf (-1) (-19)))) (.cutD (-17) (.cutD
  (-18) (.leaf (-1) (-18)) (.leaf (-1) (-17))) (.cutD (-16) (.leaf (-1) (-16)) (.leaf (-1)
  (-15)))))) (.cutD (-7) (.cutD (-11) (.cutD (-13) (.cutD (-14) (.leaf (-1) (-14)) (.leaf (-1)
  (-13))) (.cutD (-12) (.leaf (-1) (-12)) (.leaf (-1) (-11)))) (.cutD (-9) (.cutD (-10) (.leaf
  (-1) (-10)) (.leaf (-1) (-9))) (.cutD (-8) (.leaf (-1) (-8)) (.leaf (-1) (-7))))) (.cutD (-3)
  (.cutD (-5) (.cutD (-6) (.leaf (-1) (-6)) (.leaf (-1) (-5))) (.cutD (-4) (.leaf (-1) (-4))
  (.leaf (-1) (-3)))) (.cutD (-1) (.cutD (-2) (.leaf (-1) (-2)) (.leaf (-1) (-1))) (.cutD 0
  (.leaf (-1) 0) (.leaf (-1) 1)))))))) (.cutS 1 (.cutS 0 (.cutD (-16) (.cutD (-24) (.cutD (-28)
  (.cutD (-30) (.cutD (-31) (.leaf 0 (-31)) (.leaf 0 (-30))) (.cutD (-29) (.leaf 0 (-29)) (.leaf
  0 (-28)))) (.cutD (-26) (.cutD (-27) (.leaf 0 (-27)) (.leaf 0 (-26))) (.cutD (-25) (.leaf 0
  (-25)) (.leaf 0 (-24))))) (.cutD (-20) (.cutD (-22) (.cutD (-23) (.leaf 0 (-23)) (.leaf 0
  (-22))) (.cutD (-21) (.leaf 0 (-21)) (.leaf 0 (-20)))) (.cutD (-18) (.cutD (-19) (.leaf 0
  (-19)) (.leaf 0 (-18))) (.cutD (-17) (.leaf 0 (-17)) (.leaf 0 (-16)))))) (.cutD (-8) (.cutD
  (-12) (.cutD (-14) (.cutD (-15) (.leaf 0 (-15)) (.leaf 0 (-14))) (.cutD (-13) (.leaf 0 (-13))
  (.leaf 0 (-12)))) (.cutD (-10) (.cutD (-11) (.leaf 0 (-11)) (.leaf 0 (-10))) (.cutD (-9) (.leaf
  0 (-9)) (.leaf 0 (-8))))) (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf 0 (-7)) (.leaf 0 (-6)))
  (.cutD (-5) (.leaf 0 (-5)) (.leaf 0 (-4)))) (.cutD (-2) (.cutD (-3) (.leaf 0 (-3)) (.leaf 0
  (-2))) (.cutD (-1) (.leaf 0 (-1)) (.leaf 0 0)))))) (.cutD (-15) (.cutD (-23) (.cutD (-27)
  (.cutD (-29) (.cutD (-30) (.leaf 1 (-30)) (.leaf 1 (-29))) (.cutD (-28) (.leaf 1 (-28)) (.leaf
  1 (-27)))) (.cutD (-25) (.cutD (-26) (.leaf 1 (-26)) (.leaf 1 (-25))) (.cutD (-24) (.leaf 1
  (-24)) (.leaf 1 (-23))))) (.cutD (-19) (.cutD (-21) (.cutD (-22) (.leaf 1 (-22)) (.leaf 1
  (-21))) (.cutD (-20) (.leaf 1 (-20)) (.leaf 1 (-19)))) (.cutD (-17) (.cutD (-18) (.leaf 1
  (-18)) (.leaf 1 (-17))) (.cutD (-16) (.leaf 1 (-16)) (.leaf 1 (-15)))))) (.cutD (-7) (.cutD
  (-11) (.cutD (-13) (.cutD (-14) (.leaf 1 (-14)) (.leaf 1 (-13))) (.cutD (-12) (.leaf 1 (-12))
  (.leaf 1 (-11)))) (.cutD (-9) (.cutD (-10) (.leaf 1 (-10)) (.leaf 1 (-9))) (.cutD (-8) (.leaf 1
  (-8)) (.leaf 1 (-7))))) (.cutD (-3) (.cutD (-5) (.cutD (-6) (.leaf 1 (-6)) (.leaf 1 (-5)))
  (.cutD (-4) (.leaf 1 (-4)) (.leaf 1 (-3)))) (.cutD (-1) (.cutD (-2) (.leaf 1 (-2)) (.leaf 1
  (-1))) (.cutD 0 (.leaf 1 0) (.leaf 1 1))))))) (.cutS 2 (.cutD (-14) (.cutD (-22) (.cutD (-26)
  (.cutD (-28) (.cutD (-29) (.leaf 2 (-29)) (.leaf 2 (-28))) (.cutD (-27) (.leaf 2 (-27)) (.leaf
  2 (-26)))) (.cutD (-24) (.cutD (-25) (.leaf 2 (-25)) (.leaf 2 (-24))) (.cutD (-23) (.leaf 2
  (-23)) (.leaf 2 (-22))))) (.cutD (-18) (.cutD (-20) (.cutD (-21) (.leaf 2 (-21)) (.leaf 2
  (-20))) (.cutD (-19) (.leaf 2 (-19)) (.leaf 2 (-18)))) (.cutD (-16) (.cutD (-17) (.leaf 2
  (-17)) (.leaf 2 (-16))) (.cutD (-15) (.leaf 2 (-15)) (.leaf 2 (-14)))))) (.cutD (-6) (.cutD
  (-10) (.cutD (-12) (.cutD (-13) (.leaf 2 (-13)) (.leaf 2 (-12))) (.cutD (-11) (.leaf 2 (-11))
  (.leaf 2 (-10)))) (.cutD (-8) (.cutD (-9) (.leaf 2 (-9)) (.leaf 2 (-8))) (.cutD (-7) (.leaf 2
  (-7)) (.leaf 2 (-6))))) (.cutD (-2) (.cutD (-4) (.cutD (-5) (.leaf 2 (-5)) (.leaf 2 (-4)))
  (.cutD (-3) (.leaf 2 (-3)) (.leaf 2 (-2)))) (.cutD 0 (.cutD (-1) (.leaf 2 (-1)) (.leaf 2 0))
  (.cutD 1 (.leaf 2 1) (.leaf 2 2)))))) (.cutD (-13) (.cutD (-21) (.cutD (-25) (.cutD (-27)
  (.cutD (-28) (.leaf 3 (-28)) (.leaf 3 (-27))) (.cutD (-26) (.leaf 3 (-26)) (.leaf 3 (-25))))
  (.cutD (-23) (.cutD (-24) (.leaf 3 (-24)) (.leaf 3 (-23))) (.cutD (-22) (.leaf 3 (-22)) (.leaf
  3 (-21))))) (.cutD (-17) (.cutD (-19) (.cutD (-20) (.leaf 3 (-20)) (.leaf 3 (-19))) (.cutD
  (-18) (.leaf 3 (-18)) (.leaf 3 (-17)))) (.cutD (-15) (.cutD (-16) (.leaf 3 (-16)) (.leaf 3
  (-15))) (.cutD (-14) (.leaf 3 (-14)) (.leaf 3 (-13)))))) (.cutD (-5) (.cutD (-9) (.cutD (-11)
  (.cutD (-12) (.leaf 3 (-12)) (.leaf 3 (-11))) (.cutD (-10) (.leaf 3 (-10)) (.leaf 3 (-9))))
  (.cutD (-7) (.cutD (-8) (.leaf 3 (-8)) (.leaf 3 (-7))) (.cutD (-6) (.leaf 3 (-6)) (.leaf 3
  (-5))))) (.cutD (-1) (.cutD (-3) (.cutD (-4) (.leaf 3 (-4)) (.leaf 3 (-3))) (.cutD (-2) (.leaf
  3 (-2)) (.leaf 3 (-1)))) (.cutD 1 (.cutD 0 (.leaf 3 0) (.leaf 3 1)) (.cutD 2 (.leaf 3 2) (.leaf
  3 3))))))))) (.cutS 7 (.cutS 5 (.cutS 4 (.cutD (-12) (.cutD (-20) (.cutD (-24) (.cutD (-26)
  (.cutD (-27) (.leaf 4 (-27)) (.leaf 4 (-26))) (.cutD (-25) (.leaf 4 (-25)) (.leaf 4 (-24))))
  (.cutD (-22) (.cutD (-23) (.leaf 4 (-23)) (.leaf 4 (-22))) (.cutD (-21) (.leaf 4 (-21)) (.leaf
  4 (-20))))) (.cutD (-16) (.cutD (-18) (.cutD (-19) (.leaf 4 (-19)) (.leaf 4 (-18))) (.cutD
  (-17) (.leaf 4 (-17)) (.leaf 4 (-16)))) (.cutD (-14) (.cutD (-15) (.leaf 4 (-15)) (.leaf 4
  (-14))) (.cutD (-13) (.leaf 4 (-13)) (.leaf 4 (-12)))))) (.cutD (-4) (.cutD (-8) (.cutD (-10)
  (.cutD (-11) (.leaf 4 (-11)) (.leaf 4 (-10))) (.cutD (-9) (.leaf 4 (-9)) (.leaf 4 (-8))))
  (.cutD (-6) (.cutD (-7) (.leaf 4 (-7)) (.leaf 4 (-6))) (.cutD (-5) (.leaf 4 (-5)) (.leaf 4
  (-4))))) (.cutD 0 (.cutD (-2) (.cutD (-3) (.leaf 4 (-3)) (.leaf 4 (-2))) (.cutD (-1) (.leaf 4
  (-1)) (.leaf 4 0))) (.cutD 2 (.cutD 1 (.leaf 4 1) (.leaf 4 2)) (.cutD 3 (.leaf 4 3) (.leaf 4
  4)))))) (.cutD (-11) (.cutD (-19) (.cutD (-23) (.cutD (-25) (.cutD (-26) (.leaf 5 (-26)) (.leaf
  5 (-25))) (.cutD (-24) (.leaf 5 (-24)) (.leaf 5 (-23)))) (.cutD (-21) (.cutD (-22) (.leaf 5
  (-22)) (.leaf 5 (-21))) (.cutD (-20) (.leaf 5 (-20)) (.leaf 5 (-19))))) (.cutD (-15) (.cutD
  (-17) (.cutD (-18) (.leaf 5 (-18)) (.leaf 5 (-17))) (.cutD (-16) (.leaf 5 (-16)) (.leaf 5
  (-15)))) (.cutD (-13) (.cutD (-14) (.leaf 5 (-14)) (.leaf 5 (-13))) (.cutD (-12) (.leaf 5
  (-12)) (.leaf 5 (-11)))))) (.cutD (-3) (.cutD (-7) (.cutD (-9) (.cutD (-10) (.leaf 5 (-10))
  (.leaf 5 (-9))) (.cutD (-8) (.leaf 5 (-8)) (.leaf 5 (-7)))) (.cutD (-5) (.cutD (-6) (.leaf 5
  (-6)) (.leaf 5 (-5))) (.cutD (-4) (.leaf 5 (-4)) (.leaf 5 (-3))))) (.cutD 1 (.cutD (-1) (.cutD
  (-2) (.leaf 5 (-2)) (.leaf 5 (-1))) (.cutD 0 (.leaf 5 0) (.leaf 5 1))) (.cutD 3 (.cutD 2 (.leaf
  5 2) (.leaf 5 3)) (.cutD 4 (.leaf 5 4) (.leaf 5 5))))))) (.cutS 6 (.cutD (-10) (.cutD (-18)
  (.cutD (-22) (.cutD (-24) (.cutD (-25) (.leaf 6 (-25)) (.leaf 6 (-24))) (.cutD (-23) (.leaf 6
  (-23)) (.leaf 6 (-22)))) (.cutD (-20) (.cutD (-21) (.leaf 6 (-21)) (.leaf 6 (-20))) (.cutD
  (-19) (.leaf 6 (-19)) (.leaf 6 (-18))))) (.cutD (-14) (.cutD (-16) (.cutD (-17) (.leaf 6 (-17))
  (.leaf 6 (-16))) (.cutD (-15) (.leaf 6 (-15)) (.leaf 6 (-14)))) (.cutD (-12) (.cutD (-13)
  (.leaf 6 (-13)) (.leaf 6 (-12))) (.cutD (-11) (.leaf 6 (-11)) (.leaf 6 (-10)))))) (.cutD (-2)
  (.cutD (-6) (.cutD (-8) (.cutD (-9) (.leaf 6 (-9)) (.leaf 6 (-8))) (.cutD (-7) (.leaf 6 (-7))
  (.leaf 6 (-6)))) (.cutD (-4) (.cutD (-5) (.leaf 6 (-5)) (.leaf 6 (-4))) (.cutD (-3) (.leaf 6
  (-3)) (.leaf 6 (-2))))) (.cutD 2 (.cutD 0 (.cutD (-1) (.leaf 6 (-1)) (.leaf 6 0)) (.cutD 1
  (.leaf 6 1) (.leaf 6 2))) (.cutD 4 (.cutD 3 (.leaf 6 3) (.leaf 6 4)) (.cutD 5 (.leaf 6 5)
  (.leaf 6 6)))))) (.cutD (-9) (.cutD (-17) (.cutD (-21) (.cutD (-23) (.cutD (-24) (.leaf 7
  (-24)) (.leaf 7 (-23))) (.cutD (-22) (.leaf 7 (-22)) (.leaf 7 (-21)))) (.cutD (-19) (.cutD
  (-20) (.leaf 7 (-20)) (.leaf 7 (-19))) (.cutD (-18) (.leaf 7 (-18)) (.leaf 7 (-17))))) (.cutD
  (-13) (.cutD (-15) (.cutD (-16) (.leaf 7 (-16)) (.leaf 7 (-15))) (.cutD (-14) (.leaf 7 (-14))
  (.leaf 7 (-13)))) (.cutD (-11) (.cutD (-12) (.leaf 7 (-12)) (.leaf 7 (-11))) (.cutD (-10)
  (.leaf 7 (-10)) (.leaf 7 (-9)))))) (.cutD (-1) (.cutD (-5) (.cutD (-7) (.cutD (-8) (.leaf 7
  (-8)) (.leaf 7 (-7))) (.cutD (-6) (.leaf 7 (-6)) (.leaf 7 (-5)))) (.cutD (-3) (.cutD (-4)
  (.leaf 7 (-4)) (.leaf 7 (-3))) (.cutD (-2) (.leaf 7 (-2)) (.leaf 7 (-1))))) (.cutD 3 (.cutD 1
  (.cutD 0 (.leaf 7 0) (.leaf 7 1)) (.cutD 2 (.leaf 7 2) (.leaf 7 3))) (.cutD 5 (.cutD 4 (.leaf 7
  4) (.leaf 7 5)) (.cutD 6 (.leaf 7 6) (.leaf 7 7)))))))) (.cutS 9 (.cutS 8 (.cutD (-8) (.cutD
  (-16) (.cutD (-20) (.cutD (-22) (.cutD (-23) (.leaf 8 (-23)) (.leaf 8 (-22))) (.cutD (-21)
  (.leaf 8 (-21)) (.leaf 8 (-20)))) (.cutD (-18) (.cutD (-19) (.leaf 8 (-19)) (.leaf 8 (-18)))
  (.cutD (-17) (.leaf 8 (-17)) (.leaf 8 (-16))))) (.cutD (-12) (.cutD (-14) (.cutD (-15) (.leaf 8
  (-15)) (.leaf 8 (-14))) (.cutD (-13) (.leaf 8 (-13)) (.leaf 8 (-12)))) (.cutD (-10) (.cutD
  (-11) (.leaf 8 (-11)) (.leaf 8 (-10))) (.cutD (-9) (.leaf 8 (-9)) (.leaf 8 (-8)))))) (.cutD 0
  (.cutD (-4) (.cutD (-6) (.cutD (-7) (.leaf 8 (-7)) (.leaf 8 (-6))) (.cutD (-5) (.leaf 8 (-5))
  (.leaf 8 (-4)))) (.cutD (-2) (.cutD (-3) (.leaf 8 (-3)) (.leaf 8 (-2))) (.cutD (-1) (.leaf 8
  (-1)) (.leaf 8 0)))) (.cutD 4 (.cutD 2 (.cutD 1 (.leaf 8 1) (.leaf 8 2)) (.cutD 3 (.leaf 8 3)
  (.leaf 8 4))) (.cutD 6 (.cutD 5 (.leaf 8 5) (.leaf 8 6)) (.cutD 7 (.leaf 8 7) (.leaf 8 8))))))
  (.cutD (-7) (.cutD (-15) (.cutD (-19) (.cutD (-21) (.cutD (-22) (.leaf 9 (-22)) (.leaf 9
  (-21))) (.cutD (-20) (.leaf 9 (-20)) (.leaf 9 (-19)))) (.cutD (-17) (.cutD (-18) (.leaf 9
  (-18)) (.leaf 9 (-17))) (.cutD (-16) (.leaf 9 (-16)) (.leaf 9 (-15))))) (.cutD (-11) (.cutD
  (-13) (.cutD (-14) (.leaf 9 (-14)) (.leaf 9 (-13))) (.cutD (-12) (.leaf 9 (-12)) (.leaf 9
  (-11)))) (.cutD (-9) (.cutD (-10) (.leaf 9 (-10)) (.leaf 9 (-9))) (.cutD (-8) (.leaf 9 (-8))
  (.leaf 9 (-7)))))) (.cutD 1 (.cutD (-3) (.cutD (-5) (.cutD (-6) (.leaf 9 (-6)) (.leaf 9 (-5)))
  (.cutD (-4) (.leaf 9 (-4)) (.leaf 9 (-3)))) (.cutD (-1) (.cutD (-2) (.leaf 9 (-2)) (.leaf 9
  (-1))) (.cutD 0 (.leaf 9 0) (.leaf 9 1)))) (.cutD 5 (.cutD 3 (.cutD 2 (.leaf 9 2) (.leaf 9 3))
  (.cutD 4 (.leaf 9 4) (.leaf 9 5))) (.cutD 7 (.cutD 6 (.leaf 9 6) (.leaf 9 7)) (.cutD 8 (.leaf 9
  8) (.leaf 9 9))))))) (.cutS 10 (.cutD (-6) (.cutD (-14) (.cutD (-18) (.cutD (-20) (.cutD (-21)
  (.leaf 10 (-21)) (.leaf 10 (-20))) (.cutD (-19) (.leaf 10 (-19)) (.leaf 10 (-18)))) (.cutD
  (-16) (.cutD (-17) (.leaf 10 (-17)) (.leaf 10 (-16))) (.cutD (-15) (.leaf 10 (-15)) (.leaf 10
  (-14))))) (.cutD (-10) (.cutD (-12) (.cutD (-13) (.leaf 10 (-13)) (.leaf 10 (-12))) (.cutD
  (-11) (.leaf 10 (-11)) (.leaf 10 (-10)))) (.cutD (-8) (.cutD (-9) (.leaf 10 (-9)) (.leaf 10
  (-8))) (.cutD (-7) (.leaf 10 (-7)) (.leaf 10 (-6)))))) (.cutD 2 (.cutD (-2) (.cutD (-4) (.cutD
  (-5) (.leaf 10 (-5)) (.leaf 10 (-4))) (.cutD (-3) (.leaf 10 (-3)) (.leaf 10 (-2)))) (.cutD 0
  (.cutD (-1) (.leaf 10 (-1)) (.leaf 10 0)) (.cutD 1 (.leaf 10 1) (.leaf 10 2)))) (.cutD 6 (.cutD
  4 (.cutD 3 (.leaf 10 3) (.leaf 10 4)) (.cutD 5 (.leaf 10 5) (.leaf 10 6))) (.cutD 8 (.cutD 7
  (.leaf 10 7) (.leaf 10 8)) (.cutD 9 (.leaf 10 9) (.leaf 10 10)))))) (.cutS 11 (.cutD (-13)
  (.cutD (-17) (.cutD (-19) (.cutD (-20) (.leaf 11 (-20)) (.leaf 11 (-19))) (.cutD (-18) (.leaf
  11 (-18)) (.leaf 11 (-17)))) (.cutD (-15) (.cutD (-16) (.leaf 11 (-16)) (.leaf 11 (-15)))
  (.cutD (-14) (.leaf 11 (-14)) (.leaf 11 (-13))))) (.cutD (-9) (.cutD (-11) (.cutD (-12) (.leaf
  11 (-12)) (.leaf 11 (-11))) (.cutD (-10) (.leaf 11 (-10)) (.leaf 11 (-9)))) (.cutD (-7) (.cutD
  (-8) (.leaf 11 (-8)) (.leaf 11 (-7))) (.cutD (-6) (.leaf 11 (-6)) (.leaf 11 (-5)))))) (.cutS 12
  (.cutD (-16) (.cutD (-18) (.cutD (-19) (.leaf 12 (-19)) (.leaf 12 (-18))) (.cutD (-17) (.leaf
  12 (-17)) (.leaf 12 (-16)))) (.cutD (-14) (.cutD (-15) (.leaf 12 (-15)) (.leaf 12 (-14)))
  (.cutD (-13) (.leaf 12 (-13)) (.leaf 12 (-12))))) (.cutS 13 (.cutD (-17) (.cutD (-18) (.leaf 13
  (-18)) (.leaf 13 (-17))) (.cutD (-16) (.leaf 13 (-16)) (.leaf 13 (-15)))) (.cutS 14 (.cutD
  (-17) (.leaf 14 (-17)) (.leaf 14 (-16))) (.cutS 15 (.leaf 15 (-16)) (.leaf 16 (-15)))))))))))

theorem tree31_ok : tree31.ok 31 10 (-31) 31 (-31) 31 = true := by decide

end TwoDimSplit

open TwoDimSplit

/-- **Two coordinates, `R ≥ 16`: more than `10` queries.** Integer demands in `[-R, R]`,
`R ≥ 16`. For every decision tree of height at most `10` some hypothesis agrees with all answers
of a branch whose result misses one of its demands (weak convention). -/
theorem two_dim_lower_ten_queries (R : ℕ) (hR : 16 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 10) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree R 10 31 (by omega) tree31 _ _ _ _ tree31_ok S hS

/-- `two_dim_lower_ten_queries` in the preprint's convention. -/
theorem two_dim_lower_ten_queries_nonneg (R : ℕ) (hR : 16 ≤ R) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 10) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  misses_of_tree_nonneg R 10 31 (by omega) tree31 _ _ _ _ tree31_ok S hS

/-- **Two coordinates, `R = 16`: exactly `11` queries** (weak convention). Integer demands in
`[-16, 16]`. Some decision tree of height at most `11` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch
(`two_dim_fast_strategy_intVal`), and for every decision tree of height at most `10` some
hypothesis agrees with all answers of a branch whose result misses one of its demands. -/
theorem two_dim_exact_sixteen :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 11 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 16 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 16) p z) x →
        ∀ s ∈ H.S, intVal 16 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 10 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 16 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 16) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 16 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal 16 4 (by norm_num),
    fun S hS => two_dim_lower_ten_queries 16 le_rfl S hS⟩

/-- `two_dim_exact_sixteen` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_sixteen_nonneg :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 11 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 16 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal 16) p z) x →
        ∀ s ∈ H.S, intVal 16 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 10 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 16 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal 16) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 16 (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal_nonneg 16 4 (by norm_num),
    fun S hS => two_dim_lower_ten_queries_nonneg 16 le_rfl S hS⟩

end SPLP
