import Mathlib
import SPLP.CubeCert

/-!
# The cube `[0, 6]³` survives `6` queries: the certificate

Data for `SPLP/CubeCert.lean`: a tree of virtual queries (`CubeCert.Cert`) of depth `5` for the
`135` centres of the corner `min c + max c ≤ 5` of the cube `[0, 6]³`, and the evaluation of
the test `CubeCert.check` on it by the kernel (`decide +kernel`: no axiom beyond the three
standard ones, no compiled code). The tree has 361 nodes, 87 of them inner nodes (84 different
ones); subtrees that occur more than once or are large are separate definitions. An option is
written as the number `4 z + mode` (`CubeCert.optOf`). The tree was produced by a search
program (not part of the proof; only the test is).

* `CubeCert.cert7_ok`: the test accepts the tree for the corner and depth `5`.
* `CubeCert.ksurv_cert7`: the cube `[0, 6]³` survives `6` queries of the game `MidLower.KSurv`
  (`CubeCert.ksurv_cube_of_corner`).
-/

namespace SPLP

namespace CubeCert

/-- The tree for the corner of the cube `[0, 6]³` and `5` queries. -/
def cert7 : Cert :=
  .node 420 614 617 [] [(3, .node 292 486 489 [] [(3, .node 164 358 361 [] [(3, .node 36 230 233
  [3, 15, 23, 27] []), (15, .node 164 358 105 [3, 15, 23, 27] []), (23, .node 292 262 489 [3, 15,
  23, 27] []), (27, .node (-220) 742 745 [7, 11, 19, 31] [])]), (15, .node 420 422 361 [] [(3,
  .node 164 166 (-151) [3, 15, 23, 27] []), (15, .node 420 614 105 [3, 15, 23, 27] []), (23,
  .node 548 230 233 [3, 15, 23, 27] []), (27, .node 196 678 361 [3, 15, 23, 27] [])]), (23, .node
  420 134 617 [] [(3, .node 164 134 393 [3, 15, 23, 27] []), (15, .node 548 262 489 [3, 15, 23,
  27] []), (23, .node 548 6 777 [3, 15, 23, 27] []), (27, .node 196 166 617 [3, 15, 23, 27]
  [])]), (27, .node 36 518 521 [] [(3, .node (-252) 38 233 [11, 12, 14, 19, 21, 31] []), (15,
  .node 164 646 393 [3, 15, 23, 27] []), (23, .node 164 358 681 [3, 15, 23, 27] []), (27, .node
  (-92) 646 873 [3, 15, 23, 27] [])])]), (15, .node 420 646 361 [] [(3, .node 292 486 (-23) []
  [(3, .node 164 166 (-151) [3, 15, 23, 27] []), (15, .node 292 486 233 [6, 9, 20, 21, 22, 24]
  []), (23, .node 420 358 105 [3, 15, 23, 27] []), (27, .node 164 614 105 [3, 15, 23, 27] [])]),
  (15, .node 548 742 233 [] [(3, .node 420 646 137 [3, 15, 23, 27] []), (15, .node 676 870 105
  [3, 15, 23, 27] []), (23, .node 804 486 233 [3, 15, 23, 27] []), (27, .node 420 870 169 [3, 15,
  23, 27] [])]), (23, .node 708 422 361 [] [(3, .node 548 230 41 [3, 15, 23, 27] []), (15, .node
  804 518 233 [3, 15, 23, 27] []), (23, .node 804 262 521 [3, 15, 23, 27] []), (27, .node 580 550
  489 [3, 15, 23, 27] [])]), (27, .node 292 774 489 [] [(3, .node (-92) 902 (-119) [3, 15, 23,
  27] []), (15, .node 292 806 233 [3, 15, 23, 27] []), (23, .node 452 678 617 [3, 15, 23, 27]
  []), (27, .node (-92) 1382 361 [3, 15, 23, 27] [])])]), (23, .node 548 262 745 [] [(3, .node
  292 262 521 [] [(3, .node 164 102 425 [3, 15, 23, 27] []), (15, .node 676 102 105 [3, 15, 23,
  27] []), (23, .node 420 134 649 [3, 15, 23, 27] []), (27, .node 36 262 777 [3, 15, 23, 27]
  [])]), (15, .node 676 390 617 [] [(3, .node 676 134 393 [3, 15, 23, 27] []), (15, .node 804 518
  489 [3, 15, 23, 27] []), (23, .node 932 134 649 [3, 15, 23, 27] []), (27, .node 548 486 489 [3,
  15, 23, 27] [])]), (23, .node 676 102 873 [] [(3, .node 292 (-250) 489 [7, 13, 14, 19, 24, 31]
  []), (15, .node 932 102 681 [3, 15, 23, 27] []), (23, .node 932 134 905 [3, 15, 23, 27] []),
  (27, .node 452 (-90) 1129 [3, 15, 23, 27] [])]), (27, .node 292 262 777 [] [(3, .node (-60)
  (-90) 873 [3, 15, 23, 27] []), (15, .node 420 390 649 [3, 15, 23, 27] []), (23, .node 292 230
  1001 [3, 15, 23, 27] []), (27, .node 164 390 905 [3, 15, 23, 27] [])])]), (27, .node 164 646
  649 [] [(3, .node (-252) 38 233 [] [(11, .node 36 998 233 [3, 15, 23, 27] []), (12, .node 36
  998 233 [3, 15, 23, 27] []), (14, .node 36 998 233 [3, 15, 23, 27] []), (19, .node 36 262 1001
  [3, 15, 23, 27] []), (21, .node (-220) 6 1257 [3, 15, 23, 27] []), (31, .node (-252) 38 233 [7,
  11, 19, 31] [])]), (15, .node 164 902 617 [] [(3, .node 36 774 489 [3, 15, 23, 27] []), (15,
  .node 164 1126 361 [3, 15, 23, 27] []), (23, .node 164 646 649 [3, 15, 23, 27] []), (27, .node
  68 1062 745 [3, 15, 23, 27] [])]), (23, .node 164 390 905 [] [(3, .node 36 486 745 [3, 15, 23,
  27] []), (15, .node 292 518 777 [3, 15, 23, 27] []), (23, .node 36 6 1257 [4, 9, 10, 21, 24,
  26] []), (27, .node 36 518 1033 [3, 15, 23, 27] [])]), (27, .node (-92) 870 873 [] [(3, .node
  (-252) 294 489 [11, 12, 14, 19, 21, 31] []), (15, .node 36 998 745 [3, 15, 23, 27] []), (23,
  .node 36 742 1001 [3, 15, 23, 27] []), (27, .node (-220) 998 1001 [3, 15, 23, 27] [])])])]

theorem cert7_ok : check 5 cert7 (cornerList 6) = true := by decide +kernel

/-- **The cube `[0, 6]³` survives `6` queries** of the game on three coordinates. -/
theorem ksurv_cert7 : MidLower.KSurv 6 (MidLower.cube (Fin 3) ((6 : ℕ) : ℤ)) :=
  ksurv_cube_of_corner 6 5 cert7 cert7_ok

end CubeCert

end SPLP
