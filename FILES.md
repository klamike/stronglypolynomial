# Files of the Lean library

Every file of [formal/SPLP/](formal/SPLP/), once, grouped by the result it belongs to. The
descriptions are those of the previous README's listing or of the file's own module
docstring; each file's docstring says what it proves. The statements of the results are in
[RESULTS.md](RESULTS.md).

Besides these, [formal/SPLP.lean](formal/SPLP.lean) imports every module, and
[formal/FinalCheck.lean](formal/FinalCheck.lean) pins the axioms of the headline theorems.
`scripts/check-readme-names.py` fails if a tracked file of `formal/SPLP` is missing from
this page or listed twice.

## Where to start

| File | Contents |
| --- | --- |
| [Summary.lean](formal/SPLP/Summary.lean) | The statements to read |

## The recursive price search (result 1)

Statements: [RESULTS.md, result 1](RESULTS.md#result-1).

| File | Contents |
| --- | --- |
| [Defs.lean](formal/SPLP/Defs.lean) | Hypotheses, experts, runs (`Exec.Valid`, `Exec.Consistent`) |
| [Market.lean](formal/SPLP/Market.lean) | Market lemma (no profit at a minimizer) |
| [Median.lean](formal/SPLP/Median.lean) | Weak medians |
| [Boost.lean](formal/SPLP/Boost.lean) | Boost profile, pivot selection |
| [Product.lean](formal/SPLP/Product.lean) | Product measures on tuples, hit probability |
| [Bonus.lean](formal/SPLP/Bonus.lean) | Bonus inequality along the probes of a node |
| [Experts.lean](formal/SPLP/Experts.lean) | Utilities, payoffs, gains of experts |
| [Weights.lean](formal/SPLP/Weights.lean) | Weights of aligned experts, transfer lemmas |
| [Invariant.lean](formal/SPLP/Invariant.lean) | Node invariant, leaf lemma, gain bounds |
| [Main.lean](formal/SPLP/Main.lean) | `Params`, charging induction, `price_search_correct` |
| [Float.lean](formal/SPLP/Float.lean) | Rounding to a fixed number of significant bits |
| [Consts.lean](formal/SPLP/Consts.lean) | Rational constants -> `Params` (log bounds) |
| [Count.lean](formal/SPLP/Count.lean) | Query count, least depth |
| [Final.lean](formal/SPLP/Final.lean) | `Consts.price_search` |
| [Instances.lean](formal/SPLP/Instances.lean) | `K3`, `K4`, `K5`, `K6` |
| [Total.lean](formal/SPLP/Total.lean) | Valid runs exist (market clears, medians exist) |
| [Compat.lean](formal/SPLP/Compat.lean) | Lemmas stated locally so the library builds under two Mathlib revisions |

## Scope of the theorems and the weaker label convention (result 1)

Statements: [RESULTS.md, scope](RESULTS.md#scope).

| File | Contents |
| --- | --- |
| [Scope.lean](formal/SPLP/Scope.lean) | Which hypotheses the correctness theorems cover |
| [Strict.lean](formal/SPLP/Strict.lean) | Consistency with labels constrained only at positive surplus |
| [StrictMain.lean](formal/SPLP/StrictMain.lean) | The search for integer demands under the weaker convention |
| [StrictFeedback.lean](formal/SPLP/StrictFeedback.lean) | The one invariant that needs the zero-surplus case |
| [StrictGains.lean](formal/SPLP/StrictGains.lean) | The instance of the counterexample |
| [StrictFail.lean](formal/SPLP/StrictFail.lean) | The verbatim theorem fails under the weaker convention |

## The search without the market (result 12)

Statements: [RESULTS.md, result 12](RESULTS.md#result-12).

| File | Contents |
| --- | --- |
| [Refute.lean](formal/SPLP/Refute.lean) | The search problem is to refute every infeasible hypothesis |
| [Halving.lean](formal/SPLP/Halving.lean) | A query that halves the consistent infeasible hypotheses; `O(N log R)` queries |
| [TwoDimLabels.lean](formal/SPLP/TwoDimLabels.lean) | What one label vector says about a hypothesis on two coordinates |
| [TwoDim.lean](formal/SPLP/TwoDim.lean) | Two coordinates: three bisections, at most `4k + 7` queries |
| [TwoDimLower.lean](formal/SPLP/TwoDimLower.lean) | Two coordinates: at least `2k - 1` queries |
| [CoarseFail.lean](formal/SPLP/CoarseFail.lean) | A common step that halves fails |

## What computing the halving query would take (result 15)

Statements: [RESULTS.md, result 15](RESULTS.md#result-15).

| File | Contents |
| --- | --- |
| [HalvingRobust.lean](formal/SPLP/HalvingRobust.lean) | Robust halving: how accurate the query point must be |
| [HalvingRobustTree.lean](formal/SPLP/HalvingRobustTree.lean) | Robust halving as a strategy |
| [DimLower.lean](formal/SPLP/DimLower.lean) | The number of queries grows with the number of coordinates |
| [Subfamily.lean](formal/SPLP/Subfamily.lean) | Which subfamilies of hypotheses suffice |
| [TranscriptPin.lean](formal/SPLP/TranscriptPin.lean) | Transcripts, survivors, one representative per hypothesis, the pinning query |
| [TranscriptCount.lean](formal/SPLP/TranscriptCount.lean) | A transcript whose infeasible survivors are as many as the independent sets of a graph |
| [TranscriptCountWeighted.lean](formal/SPLP/TranscriptCountWeighted.lean) | The weighted count, a sum over independent sets |
| [TranscriptMaxAtom.lean](formal/SPLP/TranscriptMaxAtom.lean) | Max-atom systems; a transcript that has an infeasible survivor iff the system is solvable in `[-R, R]` |
| [MaxAtomBound.lean](formal/SPLP/MaxAtomBound.lean) | A solvable max-atom system has a solution in a bounded range |

## About `N log₂ R` queries are necessary (result 17)

Statements: [RESULTS.md, result 17](RESULTS.md#result-17).

| File | Contents |
| --- | --- |
| [DimLogAdversary.lean](formal/SPLP/DimLogAdversary.lean) | The adversary: pinned hypotheses in an affine subspace, ties between coordinates, restriction to a tie hyperplane |
| [DimLogLower.lean](formal/SPLP/DimLogLower.lean) | Lower bounds in both `N` and `R` for integer demands, and an instance |

## What a tractable weight scheme must satisfy (result 18)

Statements: [RESULTS.md, result 18](RESULTS.md#result-18).

| File | Contents |
| --- | --- |
| [WeightScheme.lean](formal/SPLP/WeightScheme.lean) | The multiplicative-weights specification: three properties that give a strategy; the uniform weight as an instance |
| [ProductFail.lean](formal/SPLP/ProductFail.lean) | Ruled out: a product weight cannot follow a diagonal answer |
| [TupleCount.lean](formal/SPLP/TupleCount.lean) | How many sets of `k + 1` slots an answer charges rightly: `C(2N-1, k) + C(N-1, k+1)`, attained |
| [TupleMass.lean](formal/SPLP/TupleMass.lean) | The weight of the aligned tuples after one update; pairs with feedback right on two slots gain |
| [PairStall.lean](formal/SPLP/PairStall.lean) | A state of the pair market on two coordinates that an answer leaves unchanged |
| [HullFixed.lean](formal/SPLP/HullFixed.lean) | A fixed point of the uniform weight on the product hull of the survivors |
| [AdfFail.lean](formal/SPLP/AdfFail.lean), [AdfFail1.lean](formal/SPLP/AdfFail1.lean) | A re-fitted product posterior loses share at the first answer |

## Small ranges: the walk is optimal (result 19)

Statements: [RESULTS.md, result 19](RESULTS.md#result-19).

| File | Contents |
| --- | --- |
| [WalkOptimal.lean](formal/SPLP/WalkOptimal.lean) | At least `min(N, 2R - 1) + 1` queries; exactly `2R` when `2R ≤ N + 1` |

## Weight schemes whose step is a sub-search (result 20)

Statements: [RESULTS.md, result 20](RESULTS.md#result-20).

| File | Contents |
| --- | --- |
| [Amortized.lean](formal/SPLP/Amortized.lean) | The specification with composite steps and blocks of answers; the walk in blocks of two as an instance |
| [ChildFeedback.lean](formal/SPLP/ChildFeedback.lean) | What a child search must guarantee; the gain of experts on `k` slots with every constant |

## A smaller upper bound for the query count (result 21)

Statements: [RESULTS.md, result 21](RESULTS.md#result-21).

| File | Contents |
| --- | --- |
| [NormalizedHalving.lean](formal/SPLP/NormalizedHalving.lean) | Halving over hypotheses normalized by a shift: height at most `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2` |
| [Transport.lean](formal/SPLP/Transport.lean) | A query at a minimizer refutes; an answer moves minimizers to minimizers |
| [WeightedHalving.lean](formal/SPLP/WeightedHalving.lean) | Halving with weights: a member of weight `w` is refuted within `n` queries when the total weight is below `2^n w` |
| [TopLocal.lean](formal/SPLP/TopLocal.lean) | Agreement with an answer is a local property of the maximum surplus; an answer removes a closed orthant from the minimizers |

## A market with a child search; rank of a child's feedback (result 22)

Statements: [RESULTS.md, result 22](RESULTS.md#result-22).

| File | Contents |
| --- | --- |
| [MarketChild.lean](formal/SPLP/MarketChild.lean) | Single-slot experts, a child search and a feedback update as a complete scheme; the walk as child; the child's hypotheses force it to refute alone |
| [RankChild.lean](formal/SPLP/RankChild.lean) | The rank-`r` feedback guarantee, its witnesses, and `2R ≤ 2^height` for rank 2 |
| [LineChild.lean](formal/SPLP/LineChild.lean) | Three coordinates: queries on the coordinate lines through the proposal never give rank 2 |
| [GeoChild.lean](formal/SPLP/GeoChild.lean) | Two coordinates: steps of geometric sizes in the label directions never give rank 2 |
| [DiagRays.lean](formal/SPLP/DiagRays.lean), [DiagRaysP.lean](formal/SPLP/DiagRaysP.lean), [DiagRaysM.lean](formal/SPLP/DiagRaysM.lean) | Two hypotheses with a common answer at every point of 13 lines through a proposal (case analyses) |
| [DiagChild.lean](formal/SPLP/DiagChild.lean) | Three coordinates: queries on those 13 lines never give rank 2 |

## Lower bounds between the walk regime and the logarithmic regime (result 23)

Statements: [RESULTS.md, result 23](RESULTS.md#result-23).

| File | Contents |
| --- | --- |
| [BoxSurvive.lean](formal/SPLP/BoxSurvive.lean) | A composable invariant for adversaries on the pinned family; fix coordinates, then bisect: height `j + q` fails |
| [SlabLower.lean](formal/SPLP/SlabLower.lean) | The slab adversary: height `N + h`, and `m·N + h` when `(N + 2)^m t ≤ 2R` |
| [PlanarSurvive.lean](formal/SPLP/PlanarSurvive.lean) | Two free coordinates as a planar game; exactly `2R` queries for `2R ≤ N + 3` |
| [PlanarLog.lean](formal/SPLP/PlanarLog.lean) | Two free coordinates, both halved; two coordinates and `R = 2^k` need `2k + 1` queries |
| [PivotGame.lean](formal/SPLP/PivotGame.lean) | The adversary's game on any number of free coordinates; answers from a point that is not a query; the far-corner step |
| [CubeCert.lean](formal/SPLP/CubeCert.lean) | A certificate test for three coordinates and its soundness |
| [CubeSeven.lean](formal/SPLP/CubeSeven.lean), [CubeEight.lean](formal/SPLP/CubeEight.lean), [CubeNine.lean](formal/SPLP/CubeNine.lean) | Certificates: the cubes of side 7, 8, 9 survive 6, 7, 8 queries |
| [MidExactWide.lean](formal/SPLP/MidExactWide.lean) | Exactly `2R` queries for `N ≥ 3` and `2R ≤ N + 6` |

## Two coordinates in `2k + 3` queries (result 24)

Statements: [RESULTS.md, result 24](RESULTS.md#result-24).

| File | Contents |
| --- | --- |
| [TwoDimStrong.lean](formal/SPLP/TwoDimStrong.lean) | What one answer says about a hypothesis on two coordinates: two inequalities per case |
| [TwoDimGap.lean](formal/SPLP/TwoDimGap.lean) | The recorded-answer predicates and what they leave at a unit gap |
| [TwoDimFast.lean](formal/SPLP/TwoDimFast.lean) | The explicit strategy, its height `2k + 3`, its correctness, and the window `2k + 1 … 2k + 3` |
| [TwoDimSplit.lean](formal/SPLP/TwoDimSplit.lean) | Lower bounds for two coordinates by splitting a diamond of centres; a checked tree of splits |
| [TwoDimExact.lean](formal/SPLP/TwoDimExact.lean) | Exactly 6, 7 and 9 queries for `R = 3, 4, 8`; lower bounds for all larger ranges |
| [TwoDimSixteen.lean](formal/SPLP/TwoDimSixteen.lean) | Exactly 11 queries for `R = 16` |
| [TwoDimSix.lean](formal/SPLP/TwoDimSix.lean) | An explicit strategy of height 8 for `R ≤ 6`; exactly 8 queries for `R = 6` |
| [TwoDimFive.lean](formal/SPLP/TwoDimFive.lean) | An explicit strategy of height 7 for `R ≤ 5`; exactly 7 queries for `R = 5` |
| [TwoDimUniform.lean](formal/SPLP/TwoDimUniform.lean) | Lower bounds for every range by one induction over regions; exactly `2k + 3` at `R = 2^k` for every `k ≥ 2` |
| [TwoDimScale.lean](formal/SPLP/TwoDimScale.lean) | Lemmas for a refuting tree multiplied by `2^j` |
| [TwoDimScaledSix.lean](formal/SPLP/TwoDimScaledSix.lean) | `2j + 8` queries for `R ≤ 6·2^j`, and exactness |
| [TwoDimScaledNine.lean](formal/SPLP/TwoDimScaledNine.lean), with parts [A](formal/SPLP/TwoDimScaledNineA.lean), [B](formal/SPLP/TwoDimScaledNineB.lean), [C](formal/SPLP/TwoDimScaledNineC.lean) | `2j + 9` queries for `R ≤ 9·2^j`, and exactness |
| [TwoDimScaledThirteen.lean](formal/SPLP/TwoDimScaledThirteen.lean), with parts [A](formal/SPLP/TwoDimScaledThirteenA.lean), [B](formal/SPLP/TwoDimScaledThirteenB.lean), [C](formal/SPLP/TwoDimScaledThirteenC.lean), [D](formal/SPLP/TwoDimScaledThirteenD.lean), [E](formal/SPLP/TwoDimScaledThirteenE.lean), [F](formal/SPLP/TwoDimScaledThirteenF.lean) | `2j + 10` queries for `R ≤ 13·2^j`, and exactness |
| [TwoDimSeven.lean](formal/SPLP/TwoDimSeven.lean), with parts [A](formal/SPLP/TwoDimSevenA.lean), [B](formal/SPLP/TwoDimSevenB.lean), [C](formal/SPLP/TwoDimSevenC.lean), [D](formal/SPLP/TwoDimSevenD.lean), [E](formal/SPLP/TwoDimSevenE.lean) | Exactly 8 queries for `R = 7`; that strategy does not scale |
| [TwoDimRef.lean](formal/SPLP/TwoDimRef.lean) | Classes of hypotheses refuted in `b` queries; frames of recorded answers and their symmetries (result 30) |
| [TwoDimCorner.lean](formal/SPLP/TwoDimCorner.lean) | The leaves and the steps of the recursive strategy: boxes, strips, corners |
| [TwoDimTriangle.lean](formal/SPLP/TwoDimTriangle.lean) | The recursion for all levels: `2i + 3` and `2i + 4` queries suffice below the thresholds |
| [TwoDimFormula.lean](formal/SPLP/TwoDimFormula.lean) | The exact number of queries for every `R ≥ 2` as one formula |
| [MidWideMin.lean](formal/SPLP/MidWideMin.lean) | `N ≥ 3`: at least `min(2R, N + 6)` queries for every range; three coordinates, `R ≥ 5`: at least 9 |
| [PinnedHalving.lean](formal/SPLP/PinnedHalving.lean) | The pinned hypotheses alone are refuted in `N(k + 1) + 2` queries |
| [FlagHyp.lean](formal/SPLP/FlagHyp.lean) | The flag of a full hypothesis, the rule for sub-boxes, and why the flag is not a cover |
| [NearestPoint.lean](formal/SPLP/NearestPoint.lean) | When the nearest point of a hypothesis's box agrees with the answers the hypothesis agrees with |
| [TargetHalving.lean](formal/SPLP/TargetHalving.lean) | Branches whose labels have a common target: `N(k + 3) + 1` queries |
| [SteepCrossing.lean](formal/SPLP/SteepCrossing.lean) | Queries that are still possible leave a surviving point in a hypothesis with at most one coordinate of positive length |
| [AliveRegion.lean](formal/SPLP/AliveRegion.lean) | Surviving points near one half-integral point: one more query refutes the hypothesis |
| [SteepCrossingWide.lean](formal/SPLP/SteepCrossingWide.lean) | Two coordinates of positive length: steep crossings occur |
| [AliveSubBox.lean](formal/SPLP/AliveSubBox.lean) | Queries that are still possible leave a surviving point in every box, on every finite set of coordinates |
| [AliveMedian.lean](formal/SPLP/AliveMedian.lean) | A query that is still possible and halves any finite set of surviving points |
| [AliveHalvingTree.lean](formal/SPLP/AliveHalvingTree.lean) | Halving over points by queries that are still possible: `N(k + 1) + 2` and `N(k + 3) + 1` |
| [AliveNoConfine.lean](formal/SPLP/AliveNoConfine.lean) | No tree confines the surviving points on every branch; a hypothesis that outlives the lattice points of its box |

## Instances fixed in advance (result 25)

Statements: [RESULTS.md, result 25](RESULTS.md#result-25).

| File | Contents |
| --- | --- |
| [FixedRule.lean](formal/SPLP/FixedRule.lean) | The run of a strategy under a rule fixed in advance; refuting, reaching, missing |
| [AvgCount.lean](formal/SPLP/AvgCount.lean) | Counting hits of hidden points over coin sequences; rules given by coins |
| [AvgTieFree.lean](formal/SPLP/AvgTieFree.lean) | Independent coins: trees without ties refute at most `(2^h - 1)(2^N)^h` instances; ties cannot be ignored |
| [AvgTies.lean](formal/SPLP/AvgTies.lean) | The answer with one coin per class of equal distance; generic centres |
| [AvgTiesCount.lean](formal/SPLP/AvgTiesCount.lean) | The count for all trees, by induction over flats |
| [AvgLower.lean](formal/SPLP/AvgLower.lean) | The bound on the pinned family, mixtures, and the adaptive corollary with height `N k` |
| [PointTable.lean](formal/SPLP/PointTable.lean) | Coin tables indexed by points; trees without repeated queries; the two counts agree |
| [PointRule.lean](formal/SPLP/PointRule.lean) | The bound for rules that depend on the query point alone, also for mixtures |
| [AvgQueries.lean](formal/SPLP/AvgQueries.lean) | The number of queries until refutation; its average is at least `k·N - 1` at the threshold |
| [AvgQueriesCoins.lean](formal/SPLP/AvgQueriesCoins.lean) | The same for coins indexed by query numbers |
| [HalfGrid.lean](formal/SPLP/HalfGrid.lean) | Trees with half-integer queries on two coordinates, encoded for evaluation |
| [HalfGridCount.lean](formal/SPLP/HalfGridCount.lean) | Counting refuted instances of such a tree by a recursive function |
| [AvgSmall.lean](formal/SPLP/AvgSmall.lean) | Two coordinates, `R = 2`: an explicit tree with average `97/32` against a worst case of 4 |

## An adversary that tolerates ties (result 26)

Statements: [RESULTS.md, result 26](RESULTS.md#result-26).

| File | Contents |
| --- | --- |
| [TieTwoRank.lean](formal/SPLP/TieTwoRank.lean) | Constant, related and linked coordinates relative to a finite set of centres; a wild triple loses two degrees of freedom |
| [TieTwoAnswer.lean](formal/SPLP/TieTwoAnswer.lean) | Two tied classes: some answer keeps a quarter of the tame centres; the wild case |
| [TieTwoAdversary.lean](formal/SPLP/TieTwoAdversary.lean) | The adversary for two tied classes, in the composable form of result 23 |
| [TieTwoLower.lean](formal/SPLP/TieTwoLower.lean) | Lower bounds with range condition on `R²` against `N³ 4^k` |
| [TieManyRank.lean](formal/SPLP/TieManyRank.lean) | Ties inside a class; `r + 1` unrelated coordinates lose `r` degrees of freedom |
| [TieManyAnswer.lean](formal/SPLP/TieManyAnswer.lean) | `r` tied classes: the three cases at a query |
| [TieManyAdversary.lean](formal/SPLP/TieManyAdversary.lean) | The adversary for `r` tied classes |
| [TieManyLower.lean](formal/SPLP/TieManyLower.lean) | Lower bounds from ranges of order `N^(1+1/r)` on |
| [DimLogRange.lean](formal/SPLP/DimLogRange.lean) | Result 17 with the range `N²(k + 1)2^k` |
| [GridQueries.lean](formal/SPLP/GridQueries.lean) | Half-integer queries suffice for an adversary on integer centres |

## Three coordinates by an explicit strategy (result 27)

Statements: [RESULTS.md, result 27](RESULTS.md#result-27).

| File | Contents |
| --- | --- |
| [FullHyp.lean](formal/SPLP/FullHyp.lean) | Hypotheses with all slots and integer demands on any finite set of coordinates; what one answer says; from a refuter to a strategy |
| [ThreeDimSteps.lean](formal/SPLP/ThreeDimSteps.lean) | The inner bisection on the third coordinate and the outer step |
| [ThreeDimNested.lean](formal/SPLP/ThreeDimNested.lean) | The nested strategy for three coordinates, its height `2(2k + 3)(k + 4)` and its correctness |
| [ThreeDimLabels.lean](formal/SPLP/ThreeDimLabels.lean) | Two of the three pair claims hold; the third can fail |

## An explicit strategy for every number of coordinates (result 28)

Statements: [RESULTS.md, result 28](RESULTS.md#result-28).

| File | Contents |
| --- | --- |
| [NestedLift.lean](formal/SPLP/NestedLift.lean) | The lift by one coordinate for any finite set of coordinates |
| [NestedChain.lean](formal/SPLP/NestedChain.lean) | Chains of lifts through a list of coordinates |
| [NestedStrategy.lean](formal/SPLP/NestedStrategy.lean) | Strategies from chains over pairs and from a one-query tree |
| [NestedSingle.lean](formal/SPLP/NestedSingle.lean) | A strong two-coordinate tree with `2k + 7` queries; one chain: `(2k + 7)(k + 4)⋯(k + N + 1)` |
| [NestedWarmStart.lean](formal/SPLP/NestedWarmStart.lean) | Reusing the inner bracket at the next outer query is unsound |
| [NestedBlock.lean](formal/SPLP/NestedBlock.lean) | The lift for any certified inner search, with the bisection as instance |

## Contractions in max norm (result 16)

Statements: [RESULTS.md, result 16](RESULTS.md#result-16).

| File | Contents |
| --- | --- |
| [Contraction.lean](formal/SPLP/Contraction.lean) | Any correct search finds an approximate fixed point of a max-norm contraction from the signs of `f(x) - x` |
| [ContractionCube.lean](formal/SPLP/ContractionCube.lean) | Self-maps of the cube: clipping, existence of the fixed point, nonexpansive maps and residuals |
| [ContractionBounds.lean](formal/SPLP/ContractionBounds.lean) | Explicit numbers of evaluations with the strategies of results 1, 12 and 15; an instance |
| [ContractionGame.lean](formal/SPLP/ContractionGame.lean) | The operator of a discounted deterministic game is a max-norm contraction |
| [GameValue.lean](formal/SPLP/GameValue.lean) | Discounted sums; plays and payoffs of positional strategies |
| [GameValuePlays.lean](formal/SPLP/GameValuePlays.lean) | The fixed point of the operator is the value of the game; greedy strategies are optimal, and near-optimal for approximate values |
| [GameValueSearch.lean](formal/SPLP/GameValueSearch.lean) | History-dependent opponents; the search approximates the value; two instances |
| [ContractionExplicit.lean](formal/SPLP/ContractionExplicit.lean) | The strategies of results 21, 24 and 28 through the reduction: contraction and residual counts (result 29) |
| [GameValueExplicit.lean](formal/SPLP/GameValueExplicit.lean) | The same for the value of a discounted game; a worked instance |
| [ContractionRealize.lean](formal/SPLP/ContractionRealize.lean) | Which finite lists of sign answers come from a `(1 - γ)`-Lipschitz map with a given fixed point |
| [ContractionRules.lean](formal/SPLP/ContractionRules.lean) | Two candidate label rules: one truthful and easy, one not a contraction |
| [ContractionTransfer.lean](formal/SPLP/ContractionTransfer.lean) | From an adversary of the price search to a contraction |
| [ContractionLower.lean](formal/SPLP/ContractionLower.lean) | Two coordinates: sign-query lower bounds, with the factor depending on the tree and with a fixed factor |
| [ContractionLowerDim.lean](formal/SPLP/ContractionLowerDim.lean) | `N` coordinates: the lower bound of result 17 for contractions |
| [ContractionWindow.lean](formal/SPLP/ContractionWindow.lean) | Upper and lower bound for one class of two-coordinate contractions |

## The simple walk (result 3)

Statements: [RESULTS.md, result 3](RESULTS.md#result-3).

| File | Contents |
| --- | --- |
| [Descent.lean](formal/SPLP/Descent.lean) | Descent without experts: exact labels in 2R queries, margins |
| [DescentScope.lean](formal/SPLP/DescentScope.lean) | The half-step walk under the weaker convention; counterexamples |
| [DescentScopeMargin.lean](formal/SPLP/DescentScopeMargin.lean) | The margin descent under the weaker convention |
| [WalkFrom.lean](formal/SPLP/WalkFrom.lean) | The half-step walk from any start: 2B queries for surpluses at most B |
| [WalkTrack.lean](formal/SPLP/WalkTrack.lean) | Tracking a sequence of hypotheses: queries proportional to the increases |

## Rounding and range reduction (result 4)

Statements: [RESULTS.md, result 4](RESULTS.md#result-4).

| File | Contents |
| --- | --- |
| [Margin.lean](formal/SPLP/Margin.lean) | Margins, rounded demands, localization; rounding counterexample |
| [RoundingScope.lean](formal/SPLP/RoundingScope.lean) | The old rounding example under the weaker convention |
| [RoundingGrid.lean](formal/SPLP/RoundingGrid.lean) | What exact labels give for rounded demands at grid points |
| [RoundingStrict.lean](formal/SPLP/RoundingStrict.lean) | Counterexamples to rounding at positive surplus |
| [RoundingLower.lean](formal/SPLP/RoundingLower.lean) | Lower bound on the queries of one rounding phase |

## The hybrid (result 11)

Statements: [RESULTS.md, result 11](RESULTS.md#result-11).

| File | Contents |
| --- | --- |
| [HybridSearch.lean](formal/SPLP/HybridSearch.lean) | The recursive search recentred at predicted prices |
| [HybridBound.lean](formal/SPLP/HybridBound.lean) | Its query bound in closed form |
| [HybridDoubling.lean](formal/SPLP/HybridDoubling.lean) | Unknown error: doubling radii with a verifier |
| [HybridWalk.lean](formal/SPLP/HybridWalk.lean) | The walk as a cheap first stage of the hybrid |
| [HybridSides.lean](formal/SPLP/HybridSides.lean) | The hybrid for subspaces, with side certificates |
| [Dovetail.lean](formal/SPLP/Dovetail.lean) | Alternating two procedures costs at most twice the faster |

## The market step (result 2)

Statements: [RESULTS.md, result 2](RESULTS.md#result-2).

| File | Contents |
| --- | --- |
| [Arrangement.lean](formal/SPLP/Arrangement.lean) | Sign vectors of n affine forms in dimension k |
| [Cells.lean](formal/SPLP/Cells.lean) | Probes of a run, cells of experts, wealth constant on cells |
| [CellsMax.lean](formal/SPLP/CellsMax.lean) | Wealth depends only on the best options at past probes |
| [CellsLocal.lean](formal/SPLP/CellsLocal.lean) | The cell count in terms of the probes made so far |
| [Bits.lean](formal/SPLP/Bits.lean) | Wealth values are floats of logarithmic size |
| [Cost.lean](formal/SPLP/Cost.lean) | `ProbeCost` at every probe, totals |
| [Vertex.lean](formal/SPLP/Vertex.lean) | Vertex minimizers of the potential exist |
| [HalfInt.lean](formal/SPLP/HalfInt.lean) | Vertices are half-integral and bounded |
| [VertexRun.lean](formal/SPLP/VertexRun.lean) | Runs with vertex proposals |
| [Eval.lean](formal/SPLP/Eval.lean) | The potential as a sum over cells |
| [Local.lean](formal/SPLP/Local.lean) | Wealth relative to a node's input wealth (exact arithmetic) |
| [Approx.lean](formal/SPLP/Approx.lean) | Approximately cleared markets: correctness and query bound |
| [ApproxLevel.lean](formal/SPLP/ApproxLevel.lean) | The same with a constant tolerance (errors weighted by invested share) |
| [GainMarket.lean](formal/SPLP/GainMarket.lean) | The market condition reduced to the aggregate gain; N-number certificate |
| [ArityConst.lean](formal/SPLP/ArityConst.lean) | Constant tolerance and gain condition for arities 3, 5, 6 |
| [Returns.lean](formal/SPLP/Returns.lean) | What a child must return: scalar returns fail, thresholded returns suffice |
| [ArgmaxFactor.lean](formal/SPLP/ArgmaxFactor.lean) | The factor of the best option is not a product of pairwise comparisons |
| [ArgmaxGeneral.lean](formal/SPLP/ArgmaxGeneral.lean) | The argmax result for value-dependent pairwise factors |

## Subspaces: sides, the walk, labels from tests and centres (result 9)

Statements: [RESULTS.md, result 9](RESULTS.md#result-9).

| File | Contents |
| --- | --- |
| [Sides.lean](formal/SPLP/Sides.lean) | Sides of a subspace, visibility at prices, ideal labels |
| [SidesWalk.lean](formal/SPLP/SidesWalk.lean) | The half-step walk with ideal labels decides every side |
| [SidesTest.lean](formal/SPLP/SidesTest.lean) | Ideal labels from exact and tolerant feasibility tests |
| [SidesExist.lean](formal/SPLP/SidesExist.lean) | Every coordinate has a side (Farkas); circuit witnesses |
| [SidesKappa.lean](formal/SPLP/SidesKappa.lean) | The circuit imbalance; the walk theorem without assumptions on witnesses |
| [SidesDual.lean](formal/SPLP/SidesDual.lean) | The imbalance of the orthogonal complement |
| [SidesMinors.lean](formal/SPLP/SidesMinors.lean) | Kernels and row spaces of integer matrices: imbalance at most the largest minor |
| [SidesTol.lean](formal/SPLP/SidesTol.lean) | Sides at a tolerance |
| [SidesFrom.lean](formal/SPLP/SidesFrom.lean) | The walk on a subspace from arbitrary starting prices |
| [SidesPredict.lean](formal/SPLP/SidesPredict.lean) | Side decisions from predicted prices; the factor two is needed |
| [SidesTrack.lean](formal/SPLP/SidesTrack.lean) | Tracking a family of subspaces |
| [SidesMargin.lean](formal/SPLP/SidesMargin.lean) | Larger steps from the margin of the tolerant test |
| [SidesExample.lean](formal/SPLP/SidesExample.lean) | Small examples used by the files above |
| [SidesCut.lean](formal/SPLP/SidesCut.lean) | Cut certificates for labels; one analytic centre gives ideal labels |
| [SidesCentre.lean](formal/SPLP/SidesCentre.lean) | The centre exists at every price vector; the walk with centre labels |
| [SidesApproxCentre.lean](formal/SPLP/SidesApproxCentre.lean) | Approximate centres give ideal labels; the 2N-inequality check |
| [SidesCentreWalk.lean](formal/SPLP/SidesCentreWalk.lean) | The walk with approximate centres or checked labels |
| [SidesWarmStart.lean](formal/SPLP/SidesWarmStart.lean) | The previous centre as a starting point for the next query |

## Subspaces: the other searches with ideal labels (result 13)

Statements: [RESULTS.md, result 13](RESULTS.md#result-13).

| File | Contents |
| --- | --- |
| [SidesSearch.lean](formal/SPLP/SidesSearch.lean) | Any price search, run with ideal labels, decides the sides of a subspace |
| [SidesSearchKappa.lean](formal/SPLP/SidesSearchKappa.lean) | Deciding all sides with a number of label queries logarithmic in `log₂ κ` |
| [SidesSearchLabels.lean](formal/SPLP/SidesSearchLabels.lean) | The searches with labels from tests and from analytic centres |
| [SidesSearchPredict.lean](formal/SPLP/SidesSearchPredict.lean) | The recursive search from predicted prices decides sides |

## Subspaces: exact certificates from side decisions (result 14)

Statements: [RESULTS.md, result 14](RESULTS.md#result-14).

| File | Contents |
| --- | --- |
| [SidesRecover.lean](formal/SPLP/SidesRecover.lean) | From side decisions to an exact witness |
| [SidesFeasibility.lean](formal/SPLP/SidesFeasibility.lean) | Feasibility of a linear system from side decisions |
| [SidesComplementary.lean](formal/SPLP/SidesComplementary.lean) | A strictly complementary pair from the sides of one subspace |

## The label test and the precision constants (results 5 and 7)

Statements: [RESULTS.md, result 5](RESULTS.md#result-5).

| File | Contents |
| --- | --- |
| [LabelTest.lean](formal/SPLP/LabelTest.lean) | The label test: tolerance gives a margin, exact tests are sound |
| [PairTest.lean](formal/SPLP/PairTest.lean) | Lemma 3.1 of the preprint with explicit constants |
| [DiffConstraints.lean](formal/SPLP/DiffConstraints.lean) | Difference constraints: negative-cycle criterion, sign transfer |
| [BlockMinors.lean](formal/SPLP/BlockMinors.lean) | Cofactor vectors of a block-diagonal basis are one-sided |
| [LabelPrecision.lean](formal/SPLP/LabelPrecision.lean) | The label test at an explicit precision as one theorem, and its bit count |
| [DiffMulti.lean](formal/SPLP/DiffMulti.lean) | Difference constraints with several constraints per pair: transfer of feasibility |
| [CommonLift.lean](formal/SPLP/CommonLift.lean) | The system of the preprint's Section 4.3, transcribed, is a system of difference constraints |
| [CalibrationRows.lean](formal/SPLP/CalibrationRows.lean) | The exact rows of calibration, transcribed from Section 4.4, are echelon rows |
| [CalibratedLabelTest.lean](formal/SPLP/CalibratedLabelTest.lean) | `Q` vanishes on their span; the chain to the label test |
| [CalibrationWitness.lean](formal/SPLP/CalibrationWitness.lean) | A witness for the hypotheses of that chain |
| [UpstreamPivotRows.lean](formal/SPLP/UpstreamPivotRows.lean) | Upstream's pivot-row specification, transcribed: its rounded rows are echelon rows |
| [CalibrationAnswer.lean](formal/SPLP/CalibrationAnswer.lean) | How Section 4.4 computes a row, transcribed; the computed rows are within `3·2^-E` plus the rounding error of the exact rows |
| [CalibrationAnswerTest.lean](formal/SPLP/CalibrationAnswerTest.lean) | The precisions `calibE`, `calibK`; from sign agreement to the label test |
| [CalibrationAnswerWitness.lean](formal/SPLP/CalibrationAnswerWitness.lean) | A witness for its hypotheses |
| [CompressionPromise.lean](formal/SPLP/CompressionPromise.lean) | The promise of the preprint's Theorem 4 as a predicate; the label test from the promise |
| [CompressionPromiseWitness.lean](formal/SPLP/CompressionPromiseWitness.lean) | A witness for the promise |
| [BlockBasis.lean](formal/SPLP/BlockBasis.lean) | A block-diagonal basis of `C × C⊥` exists for every subspace; the chain with no hypothesis on the basis |
| [BlockBasisWitness.lean](formal/SPLP/BlockBasisWitness.lean) | A witness with two coordinates and two rows |
| [CalibrationPrecisionN.lean](formal/SPLP/CalibrationPrecisionN.lean) | `calibK N r ≤ 20 N`; the transcribed range bound at that precision |
| [Precision.lean](formal/SPLP/Precision.lean) | Coefficient bound `3^j`; the label test with explicit precision |

## The compression constant (result 6)

Statements: [RESULTS.md, result 6](RESULTS.md#result-6).

| File | Contents |
| --- | --- |
| [Dissociated.lean](formal/SPLP/Dissociated.lean) | Lemma 5.1 of the preprint with the constant `12 d² ⌈log₂ (d+1)⌉` |
| [SubsetSums.lean](formal/SPLP/SubsetSums.lean) | Subset sums of numbers separated by factors of two are distinct |
| [PolyCount.lean](formal/SPLP/PolyCount.lean) | Counting integer polynomials of bounded degree and 1-norm |
| [Norm1.lean](formal/SPLP/Norm1.lean) | The coefficient 1-norm |
| [Minors.lean](formal/SPLP/Minors.lean) | Minors as integer polynomials in the matrix entries |
| [CountArith.lean](formal/SPLP/CountArith.lean) | The counting inequality of Lemma 5.1 holds for a much smaller constant (module docstring) |
| [RangeBound.lean](formal/SPLP/RangeBound.lean) | Size of the preprint's demand bound as a function of its constant |
| [RangeBoundN.lean](formal/SPLP/RangeBoundN.lean) | The transcribed bound with `d = 2N` and `K ≤ a·N^j`: `log₂ R ≤ 339738624 (a + 16) N^(8+j) ⌈log₂(2N+1)⌉⁴` |

## Reweighting (result 10)

Statements: [RESULTS.md, result 10](RESULTS.md#result-10).

| File | Contents |
| --- | --- |
| [Reweight.lean](formal/SPLP/Reweight.lean) | Iterative reweighting with arbitrary initial weights: bound on the rounds |
| [ReweightConst.lean](formal/SPLP/ReweightConst.lean) | Explicit constants; uniform weights; predictions |
| [ReweightTrack.lean](formal/SPLP/ReweightTrack.lean) | Reweighting along a sequence of bases |
| [ReweightFixedShare.lean](formal/SPLP/ReweightFixedShare.lean) | The same with a share of uniform weight mixed in after each change |
| [ReweightTrackFalse.lean](formal/SPLP/ReweightTrackFalse.lean) | The bound without mixing is false |
| [ReweightLPType.lean](formal/SPLP/ReweightLPType.lean) | Why a violator set meets the optimal basis (abstract LP-type problems) |

## The strategy and upstream's query model (result 8)

Statements: [RESULTS.md, result 8](RESULTS.md#result-8).

| File | Contents |
| --- | --- |
| [Strategy.lean](formal/SPLP/Strategy.lean) | The search as one adaptive strategy; every branch is a valid run |
| [UpstreamModel.lean](formal/SPLP/UpstreamModel.lean) | A short correct tree in a copy of upstream's query model |

## Ideas that fail, as theorems (the "Ruled out" list)

Statements: [RESULTS.md, Ruled out](RESULTS.md#ruled-out).

| File | Contents |
| --- | --- |
| [SingleSlot.lean](formal/SPLP/SingleSlot.lean) | The market of single-slot experts: its potential and gains |
| [FlatMarket.lean](formal/SPLP/FlatMarket.lean) | A market over single guesses with direct label feedback cycles |
| [FlatExec.lean](formal/SPLP/FlatExec.lean) | The same through the library's algorithm with arity 1 and depth 1 |
| [SimplerExperts.lean](formal/SPLP/SimplerExperts.lean) | Single-slot experts with true demands lose wealth; a bet on every slot above a threshold loses |
| [SampleDrift.lean](formal/SPLP/SampleDrift.lean) | Samples that agree on sets drift after one update; total distance; such weights are not sparse |
| [ValueApproxGain.lean](formal/SPLP/ValueApproxGain.lean) | A near-minimizer of the potential in value can violate the gain condition |
| [SurplusHidden.lean](formal/SPLP/SurplusHidden.lean) | Labels do not reveal the value of the maximum surplus |
| [ThresholdWealth.lean](formal/SPLP/ThresholdWealth.lean) | Experts above the return threshold can hold almost all of a child's output |
| [ArgmaxGain.lean](formal/SPLP/ArgmaxGain.lean) | The update factor of an arity-3 expert is not a product of pairwise functions |
