# Lowering the complexity of strongly polynomial LP

Overview of the state of the project, the results and the current directions:
[klamike.github.io/stronglypolynomial](https://klamike.github.io/stronglypolynomial/)
(source in [docs/](docs/index.html)).

Working notes on *Strongly polynomial linear programming* (OpenAI preprint,
24 November 2026, [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026)).
The aim is to lower the complexity of the preprint's algorithm. This repository is
self-contained: it holds its own Lean development and none of the upstream files
(`scripts/fetch-upstream.sh` checks the preprint out under `src/` for reference).

This page is the short version. The full statements, with every caveat, are in
[RESULTS.md](RESULTS.md); the patches to upstream's Lean development are in
[upstream-patches/README.md](upstream-patches/README.md); the Lean files are listed in
[FILES.md](FILES.md).

## The one rule

**An argument counts only if it is formalized in Lean.** Every claim in this repository
carries one of four labels.

| Label | Meaning |
| --- | --- |
| Lean theorem | A statement of the library in `formal/` that compiles with no `sorry` and depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`. |
| Compiled patch | A patch to upstream's Lean development after which upstream's top-level theorems build with the same three axioms. |

| Ruled out | An idea that fails, recorded with the exact reason, and with the theorem where there is one. |

An inference drawn from a theorem is not a theorem. This document states theorems, compiled patches and ideas ruled out by a theorem; where a theorem takes something as a hypothesis, or something is open, it says "not proved". Estimates, readings of the preprint and experiments are not part of it.

## Three objects

- **The preprint's text.** Its engine is its Theorem 2 ("Extremal prices"): a recursive
  market algorithm that turns sign labels, reliable only at slots of maximum surplus, into
  prices meeting every demand of every consistent hypothesis. Its cost is counted in
  *probes*: one label query and one market step each.
- **Upstream's Lean development** (`lean/OAI/Optimization/LinearProgramming` in
  openai/math). It formalizes its own variant of the search (with `2^600 + 1` probes per
  node) on a machine model, and ends in `strongly_polynomial_optimization` and
  `strongly_polynomial_feasibility`, whose polynomials are existential.
- **This library** ([formal/](formal/), Lean 4 with Mathlib). It formalizes the preprint's
  recursive market algorithm with all numerical constants as parameters, in an abstract
  query model without a machine model, and proves the results below. The statements to
  read first are in [formal/SPLP/Summary.lean](formal/SPLP/Summary.lean).

## Results

The numbers are the order in which the results were found; [RESULTS.md](RESULTS.md) arranges
them by topic. `N` is the number of coordinates, `R` the range of the demands, `r₀` the
number of probes at the root of the recursion. "Check" names the Lean declarations to read,
or the script that rebuilds a patch.

| # | Statement | Label | Check | Detail |
| --- | --- | --- | --- | --- |
| 1 | The preprint's recursive search, with other constants and with wealth rounded to 41 significant bits, for expert arity 4: against every labelling rule a run exists, and every run returns prices meeting every demand of every hypothesis consistent with its labels, within `2 r₀ (2N)^46` label queries, where `r₀ ≤ 125801 + 10112 · log(1 + P)` and `P` is the size of the expert pool. Arities 3, 5, 6 give exponents 66, 39, 35. The preprint's constants give an exponent between 59 and 60 (its own stated bound; only the arithmetic is checked). Read with corrections 1 and 4. | Lean theorem | `price_search_k4_total`, `K4_r₀_le` | [A](RESULTS.md#result-1) |
| 2 | Cost of the market step. At every probe of every valid run, the experts fall into at most `(2N)^k (2ND+1) · faceBound(pairs k · Q, k)` cells with equal wealth, equal maximizing options and equal gain (`Q` the number of probes of the run, `D` the depth, `k` the arity). The search stays correct when markets are cleared only within a constant tolerance: `2^-25` for arity 4, with `2 r₀` probes at the root and at most `4 r₀ (2N)^46` label queries. These bound what a market step has to handle, not a running time. | Lean theorem | `probe_cost`, `price_search_k4_approx_const_total` | [B](RESULTS.md#result-2) |
| 3 | The problem is easy in the range. With integer demands in `[-R, R]`, moving every price by `1/2` in the direction of its label meets every demand of every consistent hypothesis after `2R` queries. From any start with integer surpluses at most `B`, the point after exactly `2B` queries meets every demand, with labels constrained only while a demand is unmet. Read with correction 1. | Lean theorem | `lockstep_2R`, `walkFrom_meets` | [A](RESULTS.md#result-3) |
| 4 | Range reduction by rounding with cheap phases is ruled out for deterministic schemes. If `2^q ≤ g`, every deterministic rule that makes `q` label queries returns, for some hypothesis on two coordinates with integer demands in `[g, 2g)` and some label rule consistent with it at every real point, a point that misses a demand rounded down to multiples of `g`. Read with correction 2. | Lean theorem; ruled out | `round_phase_lower_bound` | [A](RESULTS.md#result-4) |
| 5 | The label test has a margin governed by its tolerance. If the test with tolerance `ε` and threshold `θ` passes at coordinate `i`, every nonnegative vector of the orthogonal complement has scaled entry at `i` at most `(N - 1) ε / θ` times its largest scaled entry; with `ε = 0` the test is never wrong. No theorem turns this into a margin for the labels of the price search. | Lean theorem | `falsePositive_bound`, `exact_test_sound` | [C](RESULTS.md#result-5) |
| 6a | The compression constant. Every dissociated family of nonzero minors of a real matrix with at most `d` rows and `d` columns has fewer than `12 d² ⌈log₂ (d+1)⌉` members, which is less than the preprint's constant `(d+1)^6` for every `d ≥ 1`. For the preprint's formulas as transcribed, with `d = 2N` and precision `K ≤ a·N^j`: `log₂ R ≤ 339738624 (a + 16) N^(8+j) ⌈log₂(2N+1)⌉⁴` (`range_new_le`). That the rest of the preprint's Section 5 goes through with the smaller constant is not proved. | Lean theorem | `minors_dissociated_card_lt`, `Dnew_lt_paper` | [D](RESULTS.md#result-6) |
| 6b | Nine patches to upstream's Lean development, after which its two top-level theorems build with the standard axioms: width `(N+1)^6` to `(7N²+8)·⌈log₂(N+1)⌉ + 1`; bit bound of the compressed values from degree 48 to `6w⁴ + …` at that width `w`; `recursive_query_bound` from `x^1510` to `x^188`, `x = N + size R + 1`; the range exponent of the program behind the feasibility theorem recorded by a theorem as `1 + 1439145·n⁹ + 3343` (degree 9; it was of degree at least 1260 in upstream; against the degree-12 exponent of the first eight patches it is smaller from `n = 5` on and larger at `n = 2, 3, 4`). Upstream's top-level statements are existential and mention none of these quantities. The last two patches change upstream's algorithm, not only its analysis. Read with correction 3. | Compiled patch | [build-full.sh](upstream-patches/build-full.sh) | [patches](upstream-patches/README.md) |
| 7 | The precision constants. The preprint's Lemma 3.1 holds with explicit constants: for a convex set of vectors with entries in `[-ε, 2]`, at most one slot of each coordinate reaches the threshold `1/4` if `ε ≤ 1/(400 N)` and `Q ≤ 1/100`. Also proved: a coefficient bound `3^j`, and the label test at an explicit precision as one theorem: for exact echelon rows on whose span `Q` vanishes, known to within `1/(500·N·r·3^(r-1))`, the two facts the test needs hold, and `1.6 r + log₂ N + log₂ r + 8.4` bits suffice. For the preprint's Sections 4.3 and 4.4 as transcribed from the text and a block-diagonal basis: the system is a system of difference constraints, `K = E + ⌈log₂(E+2)⌉ + ⌈log₂ N⌉` suffices for its transfer where the preprint's requirement forces `K ≥ (N+1)(E+2)`, and the exact rows of calibration are such echelon rows. The rows the procedure computes are within `3·2^-E` plus the rounding error of the exact rows, a block-diagonal basis exists for every subspace, and the whole chain is one theorem whose only analytic hypothesis is the promise of the preprint's Theorem 4 (online compression), transcribed as a predicate: with `K ≥ calibK N r`, where `calibK N r ≤ 20 N` for `r ≤ 2N`, the label test is correct. Theorem 4 itself is not proved here. | Lean theorem | `opposing_slots_quarter`, `coeff_bound`, `label_test_composed`, `commonLift_transfer`, `promise_label_test_of_subspace`, `calibAnswer_close`, `calibK_le_linear` | [C](RESULTS.md#result-7) |
| 8 | The search as one adaptive strategy. In a verbatim copy of upstream's query model there is one tree, correct for every hidden instance, of height at most `N · 2 · (186473 + 70784 ln N + 50560 ln (R + 2)) · (2N)^46`. The same is proved against upstream's own definitions. The tree is shown to exist in the query model only: nothing is proved about computing its queries, and it is not connected to upstream's machine model. | Lean theorem | `exists_tree_explicit`, `SPLPUpstream.exists_tree_explicit` | [F](RESULTS.md#result-8) |
| 9 | Subspaces. For a subspace `C` with circuit imbalance `κ(C)`, the half-step walk with ideal labels decides the side of every coordinate after `2 (⌈log₂ κ(C)⌉ + 1)` queries. Ideal labels for all coordinates come from the exact feasibility test, from the tolerant test when `(N - 1) ε < θ / 2` and `θ ≤ 1/2`, or from one analytic centre when `8 N² ε ≤ 1`. The tests and centres are predicates, not procedures, and the bound is a condition-number statement, not a strongly polynomial one. | Lean theorem | `sign_eq_side_of_ideal_walk_logb`, `centreLabel_ideal` | [C](RESULTS.md#result-9) |
| 10 | Reweighting with predicted and tracked weights (borrows an idea from the algorithm; not part of it). For initial weights `w₀` of total `W₀`, the number `T` of light rounds that hit a basis `B` of `d` constraints satisfies `T · (log 2 − d · log(1 + ρ)) ≤ ∑_{h ∈ B} log(W₀ / (d · w₀(h)))`. A tracking version mixes a share `1/(d+1)` of uniform weight back in after each change of basis. The deterministic core only: the sampling lemma and linear programming itself are not proved here. Novelty is not established. | Lean theorem | `reweight_rounds`, `track_fixed_share` | [E](RESULTS.md#result-10) |
| 11 | A hybrid. From integral predicted prices with one-sided error `E`, the recentred search meets every demand within `Q(N, E) = 2 r₀(E) (2N)^46` label queries, with no global range. With unknown error and an assumed verifier, doubling stops after at most `(⌈log₂ E⌉ + 1) · Q(N, 2E)` queries. | Lean theorem | `hybridSearch_correct`, `hybridDoubling_correct` | [A](RESULTS.md#result-11) |
| 12 | The search without the market. In the query model alone, `2N(k + 3) + 1` queries suffice for integer demands in `[-R, R]` with `R ≤ 2^k`. For two coordinates an explicit strategy has height at most `4k + 7`, and no strategy of height at most `2k - 2` works at `R = 2^k`. Nothing is claimed about computing the query point of the first strategy. See correction 4. | Lean theorem | `halving_strategy_intVal`, `two_dim_strategy_intVal`, `two_dim_lower_intVal` | [A](RESULTS.md#result-12) |
| 13 | Any search that is correct in the abstract model, run with ideal labels of a subspace `C`, decides the sides. With `R = ⌈log₂ κ(C)⌉ + 1`: the recursive search within `2 (125801 + 91008 ln (2N) + 50560 ln (2R + 1)) (2N)^46` label vectors, the halving search within `2N (⌈log₂ R⌉ + 3) + 1`. These count label vectors, not time; the labels are assumed ideal and `R` must be known. | Lean theorem | `exists_sides_strategy` | [C](RESULTS.md#result-13) |
| 14 | From side decisions to exact certificates. With a truthful oracle for side decisions on restricted subspaces, `N - 1` calls recover a circuit witness. A system `Ax ≤ b` is feasible exactly when the homogenizing coordinate of its slack space is on the `+` side. For every real `A`, `b`, `c` one of the three outcomes of the preprint's main theorem exists. The oracle is assumed and nothing bounds its cost. | Lean theorem | `recover_circuit`, `feasible_iff_plusSide`, `lp_trichotomy` | [C](RESULTS.md#result-14) |
| 15 | What computing the halving query of result 12 would take. The query need not be exact: if at the query point the net masses of the coordinates sum, in absolute value, to at most `β` times the total weight, every answer keeps at most `(1 + β)/2` of the weight. For integer demands in `[-R, R]` with `R ≥ N + 1`, every strategy of height at most `N` fails. For transcripts given from outside: for every finite graph there is an explicit transcript whose infeasible survivors are exactly as many as the graph's independent sets, and for every max-atom system an explicit transcript that some infeasible hypothesis survives if and only if the system is solvable. | Lean theorem | `halving_of_balance`, `dim_lower_intVal_misses`, `card_infeasible_survivors_eq_card_indepSets`, `maxAtom_survivor_iff_solvable` | [A](RESULTS.md#result-15) |
| 16 | Contractions in max norm (the preprint's Section 8, in the query model). If `f` contracts towards `v` with factor `1 - 1/2^b` in the max norm and `v` lies in `[-1, 1]^N`, any correct search, answered with the signs of `f(x) - x` (right only where they exceed `7/2^(b+k+4)`), returns a point within `1/2^k` of `v`; with the halving strategy of result 12 that takes at most `2N(b + k + 8) + 1` evaluations, and `2N(b + k + 5) + 1` with smaller constants. Evaluations are counted, not bit time; a bound of this order is known. | Lean theorem | `contraction_of_strategy`, `contraction_halving`, `theorem8_halving` | [G](RESULTS.md#result-16) |
| 17 | About `N log₂ R` queries are necessary. For integer demands in `[-R, R]` with `N² (N k + 1) 2^k ≤ R`, every strategy of height at most `N k - 3` fails (`N k` by result 25), under both label conventions; result 12 has `2N(k' + 3) + 1` for `R ≤ 2^k'`. So the query count of the abstract problem is of order `N log R` when `log R` is large compared with `log N` (this comparison is not a theorem). Nothing new for `R < 2N²`. | Lean theorem | `dim_log_lower_sharp_intVal_misses`, `dim_log_lower_general` | [A](RESULTS.md#result-17) |
| 18 | What a tractable replacement for the weight on all surviving hypotheses must satisfy: if every answer multiplies the total weight by at most `ρ`, the weight attached to each agreeing infeasible hypothesis shrinks by at most `θ`, and initially it exceeds `(ρθ)^n` times the total, there is a strategy of height `n`. Weights that are a product over coordinates cannot: on the `(2R)²` pinned hypotheses of two coordinates, any product update after one diagonal answer has `ρθ ≥ (1 - 1/(2R))²`, against `1/2` for keeping the agreeing members (one state, one answer). Also at one state and one answer each: experts on `k + 1 ≤ N` slots charged by the labels at the query are charged rightly on as few as `C(2N-1, k) + C(N-1, k+1)` of the `C(2N, k+1)` sets, at most half; pairs on two coordinates leave total and attached weight unchanged; the uniform weight on the product hull has a fixed point; a re-fitted product posterior loses share at the first answer. | Lean theorem | `WeightScheme.strategy`, `product_update_rho_theta`, `charged_card_ge`, `tuple_count_half_iff`, `pair_market_stall`, `hull_fixed`, `adf_rho_theta` | [A](RESULTS.md#result-18) |
| 19 | Small ranges. For integer demands in `[-R, R]` on `N` coordinates, every strategy of height `h` with `h ≤ N` and `h + 1 ≤ 2R` fails, under both label conventions. So with `2R ≤ N + 1` the number of queries is exactly `2R`: the half-step walk of result 3 is optimal. Open: `N + 1 < 2R < 4N²` (first bounds there: result 23). | Lean theorem | `walk_optimal_intVal`, `walk_lower_intVal_misses` | [A](RESULTS.md#result-19) |
| 20 | Weight schemes whose step is a sub-search. The specification of result 18 holds with the two properties required only across a step of height at most `m`, giving height `m·n`. If a child search brings a hypothesis under `t' > 0`, the feedback is right on every slot with surplus at least `t'`, not only the top one. For experts on `k` slots drawn from a distribution `m`, with `γ` the mass above that level and `q = 1 - (1 - γ)^k`, the family's weight after one update is at least `1 - η + 2ηq`. This is the gain of one probe, not the exponent 46. | Lean theorem | `CompScheme.strategy`, `feedback_of_childBrings`, `attached_mass_heavy` | [A](RESULTS.md#result-20) |
| 21 | A smaller upper bound for result 12: for `R ≤ 2^k` a strategy of height at most `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`, by counting only hypotheses normalized by a shift. The factor of about 2 against the `N k - 2` of result 17 stays open for three or more coordinates; for two coordinates see result 24. Also proved: halving with weights, that agreement with an answer is a local property of the maximum surplus, and that an answer removes a closed orthant from the minimizers. | Lean theorem | `normalized_halving_strategy_intVal`, `strategy_of_cover` | [A](RESULTS.md#result-21) |
| 22 | A market with a child search, end to end, and what a child with feedback right on the two largest slots costs. Single-slot experts at one threshold `τ` (a pool of `2N(2R + 1)`), a proposal minimizing the market potential, a child search and a feedback update form a scheme in the sense of result 20 with `ρ = 1` and `θ = exp(-log(3/2)/(2N))`. With the `2R`-step walk from the origin as child this is a strategy of height at most `(2R + 2) · 2N(2b + 1)`, `b = a + j + 3 + 2N(j + 3)`, for `R ≤ 2^j` and `N ≤ 2^a`: worse than the walk alone. The two hypotheses on the child force it to refute every infeasible hypothesis by itself, so this checks the chain and does not make the search cheaper. A child with the rank-2 guarantee at the proposal `0` has `2R ≤ 2^height`, and for three coordinates no child that queries only on the coordinate lines through the proposal has that guarantee. Also ruled out: steps of geometric sizes for two coordinates (every integer proposal but the four corners, `R ≥ 2`), and for three coordinates searches along the 13 lines through one proposal with directions in `{-1, 0, 1}³`. | Lean theorem | `market_walk_strategy_intVal`, `child_refutes_of_brings_top`, `feedbackRank_two_height`, `lines_not_rank_two`, `geo_not_rank_two`, `diagLines_not_rank_two` | [A](RESULTS.md#result-22) |
| 23 | Lower bounds for ranges between the two settled regimes, where result 19 gave only `N + 1`. Every strategy fails whose height is at most: `N + 1` when `N + 3 ≤ 2R`; `j + q` when `j + 1 ≤ N` and `2^q + j ≤ 2R`; `j + a + b + 1` when `j + 2 ≤ N` and `2^a + 2^b + j + 1 ≤ 2R`; `N + h` when `h ≤ N`, `h + 1 ≤ t` and `(N + 2) t ≤ 2R + 1`; `m·N + h` when `h ≤ N`, `h + 1 ≤ t` and `(N + 2)^m t ≤ 2R`. The walk's `2R` is exact for `N ≥ 2` and `2R ≤ N + 3`, and for `N ≥ 3` and `2R ≤ N + 6`. For two coordinates and `R = 2^k`, `k ≥ 1`, at least `2k + 1` queries are needed, with no condition on the size of the range. | Lean theorem | `mid_lower_slab_iter_intVal_misses`, `mid_lower_two_log_intVal_misses`, `mid_exact_intVal`, `mid_exact_wide_intVal`, `two_dim_lower_pow_two` | [A](RESULTS.md#result-23) |
| 24 | Two coordinates in `2k + 3` queries. For integer demands in `[-R, R]` with `R ≤ 2^k` there is an explicit strategy on two coordinates of height at most `2k + 3` (before: `3k + 9` by halving over a family, `4k + 7` explicit). It bisects the sum and the difference of the coordinates at the centre of the current rectangle, remembers for each of the four sides where the query that produced it was, and ends with one bisection along the remaining unit gap. With result 23, for `R = 2^k` and `k ≥ 1` the number of queries is between `2k + 1` and `2k + 3`. For every `k ≥ 2` the number of queries at `R = 2^k` is exactly `2k + 3`. Lower bounds for every range (height `2i + 2` fails when `⌊(5·2^i + 5)/3⌋ ≤ 2R`, height `2i + 3` when `⌊(7·2^i + 5)/3⌋ ≤ 2R`) and three further strategies valid at every scale give the exact number for every `R ≤ 107` except ten values, and on a fixed fraction of every later octave: 2, 4, 6, 7, 7, 8, 8, 9, 9 for `R = 1, …, 9`, then 10 for `R = 10, …, 13`, 11 for `14, …, 18`, and so on. Nothing of this kind for three or more coordinates. | Lean theorem | `two_dim_fast_strategy_intVal`, `two_dim_window_pow_two`, `two_dim_exact_pow_two`, `two_dim_lower_even`, `two_dim_lower_odd`, `two_dim_exact_nine_scaled`, `two_dim_exact_seven`, `TwoDim.rot_step_strong` | [A](RESULTS.md#result-24) |
| 25 | Randomization does not beat result 17. Instances fixed before the strategy is chosen: a hidden centre `v` among `(2R)^N` and `h` coin vectors `ω`, with a rule that answers query number `t` at a point truthfully in the farthest coordinates and by the coins elsewhere (one coin per class of equal distance). A tree of height at most `h` refutes at most `(2^h - 1)(1 + 2N²h)^N (2^N)^h` of the `(2R)^N (2^N)^h` instances; with `N²(Nk + 1)2^k ≤ R` and `h ≤ k·N` that is a fraction at most `(2^h - 1)/2^(k·N)`, and for every finite mixture of such trees some instance is refuted with at most that weight. The same fraction holds for rules that depend on the query point alone (coin tables on a finite set containing the tree's queries), and the average number of queries, capped at `k·N`, is at least `k·N - 1` for every tree. For two coordinates and `R = 2` an explicit tree averages exactly `97/32` queries where the adaptive worst case is exactly 4. As a corollary the adaptive bound of result 17 holds for height `N k` instead of `N k - 3`. | Lean theorem | `card_refutes_le`, `card_refutes_point_le_pow`, `mixture_lower_point`, `avg_queries_point_ge`, `avg_below_worst_fin_two`, `dim_log_lower_avg_misses` | [A](RESULTS.md#result-25) |
| 26 | An adversary that tolerates ties, for ranges between `N` and `N²`. For any `r ≥ 1` and any `m` with `2N ≤ m` and `8 N^(r+1) ≤ m^r` (so `m` of order `N^(1+1/r)`): if `m · 2^k ≤ R`, every strategy of height `h` with `(r + 1) h + 1 ≤ k N` fails. With two tied classes: if `2 N³ 4^k ≤ R²`, every strategy with `3h + 1 ≤ k N` fails, and if `(k + 1) N³ 4^k ≤ R²`, every strategy with `2h + N + 2 ≤ k N` fails. So a lower bound of order `N log₂ R` holds from `R` of order `N^(1+1/r)` on, with the constant `1/(r + 1)`; results 17 and 25 need `R` above `N²`. Also result 17 restated with the range `N²(k + 1)2^k ≤ R` for height `h` with `h + 2N + 1 ≤ k N`. A bound with one bit per query below `N²` is not proved. | Lean theorem | `tie_many_lower_intVal_misses`, `tie_two_lower_sharp_intVal_misses`, `TieMany.adversary`, `dim_log_lower_range_intVal_misses` | [A](RESULTS.md#result-26) |
| 27 | Three coordinates by an explicit strategy with a number of queries quadratic in `k`. For integer demands in `[-R, R]` on three coordinates with `R ≤ 2^k` there is a strategy of height at most `2(2k + 3)(k + 4)`, given by an explicit recursion on a state of boundedly many integers: every query of the two-coordinate strategy of result 24 is preceded by a bisection of the third coordinate, and the whole is run on two pairs of coordinates. The count `5k + 13` of result 21 is smaller but its queries are not explicit. An answer on `N` coordinates names a coordinate `i` and gives one inequality for every other coordinate; for three coordinates, the claims hold for two of the three pairs, and the third can fail. An explicit strategy with a number of queries linear in `k` is not proved. | Lean theorem | `three_dim_nested_strategy_intVal`, `ThreeDim.refuter`, `Full.step_strong`, `ThreeDim.two_of_three`, `ThreeDim.third_claim_fails` | [A](RESULTS.md#result-27) |
| 28 | An explicit strategy for every number of coordinates. For `N ≥ 2` coordinates and `R ≤ 2^k` there is a strategy of height at most `(2k + 7)(k + 4)(k + 5)⋯(k + N + 1)`, given by an explicit recursion: one bisection per extra coordinate nested into a two-coordinate strategy of `2k + 7` queries. For three coordinates this is `(2k + 7)(k + 4)`, below the `2(2k + 3)(k + 4)` of result 27 for `k ≥ 1`. The count is polynomial in `k` for each fixed `N` and not polynomial in `N`; result 21 has `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2` with queries that are not explicit. Reusing the inner bracket at the next outer query is unsound, by an explicit instance. | Lean theorem | `nested_chain_strategy_intVal`, `three_dim_chain_strategy_intVal`, `Nested.lift_reaches`, `Nested.warm_start_fails` | [A](RESULTS.md#result-28) |
| 29 | Contractions in max norm, after result 16. Through its reduction, the explicit two-coordinate strategy finds the fixed point within `1/2^k` from at most `2(b + k) + 7` sign vectors (before `4(b + k) + 27`); the explicit strategy on `n + 2` coordinates needs `(2(b+k) + 11) ∏_{i<n}(b+k+i+6)`; the same counts hold for the value of a discounted game. A finite list of sign answers comes from a `(1 - γ)`-Lipschitz map with a given fixed point exactly when an explicit pairwise condition holds. Lower bounds for algorithms that see only signs of `f(p) - p`: on two coordinates every tree of height `2k + 1` fails on some contraction with fixed point in `[-2^k, 2^k]²`, and on `N` coordinates every tree of height `h` with `h + 4 ≤ k·N` fails when `N²(Nk+1)2^k ≤ R`; in both the contraction factor depends on the tree. With the factor fixed in advance (`8γ·2^j < 1`), on two coordinates every tree of height `2j + 1` fails. | Lean theorem | `contraction_two_dim_fast_tight`, `signData_iff_exists_lipschitz`, `two_dim_contraction_window`, `dim_contraction_fails` | [G](RESULTS.md#result-29) |
| 30 | Two coordinates, solved exactly. For every `R ≥ 2` the number of queries for integer demands in `[-R, R]` is exactly `twoDimQueries R`: with `i` the number of binary digits of `⌊(3R - 2)/5⌋`, it is `2i + 3` if `2R < ⌊(7·2^i + 5)/3⌋` and `2i + 4` otherwise. Some strategy of that height is correct and every lower one fails, under both conventions. For `R = 2, …, 20`: 4, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12. The upper bound is a recursive strategy mirroring the lower-bound induction of result 24. | Lean theorem | `two_dim_exact`, `twoDimQueries`, `two_dim_exact_odd`, `two_dim_exact_even` | [A](RESULTS.md#result-30) |
| 31 | Three or more coordinates: how far points can stand for boxes. In normal form an infeasible hypothesis with all slots present is a box, and the lower bounds of results 17, 19 and 23 are proved on single points. (a) For `N ≥ 3`, every strategy of height `h` with `h + 1 ≤ 2R` and `h + 1 ≤ N + 6` fails, for every range (result 23 had `2R ≤ N + 6`); three coordinates and `R ≥ 5`: at least 9 queries. (b) For `R ≤ 2^k` a tree of height `N(k + 1) + 2` leaves no point hypothesis (gap 1 or gap 2) in agreement with any of its branches. (c) A tree of height `N(k + 3) + 1` refutes every infeasible full hypothesis with demands at most `R` on every branch whose labels all point towards one half-integral point of `[-R, R]^N`. (d) If every query, read as a point hypothesis, agrees with the earlier answers, then every infeasible full hypothesis that agrees with all answers contains a point that agrees with all of them, on every finite set of coordinates; once all such points lie within less than `1/2` of one half-integral point, a query there refutes the hypothesis. (e) Such queries can halve points: after any such list, every nonempty finite set of points that agree with all answers has a query that agrees with all answers and at which every answer keeps at most half of the set; so a tree of height `N(k + 3) + 1`, all of whose queries agree with the earlier answers, leaves no half-integral point of `[-R, R]^N` in agreement with a branch. Ruled out: a single point standing for a box with no condition on the queries; replacing a hypothesis by its flag of pinned hypotheses; a first proof of (d), by steep crossings, for two coordinates of positive length; confining the surviving points on every branch (on two or more coordinates every tree has a branch with two surviving points of `[-R, R]^N` that differ by at least `2R - 1` in one coordinate, so (d) and (e) do not combine into a refuter that way). Not proved: any new bound on the number of queries for three coordinates beyond (a). | Lean theorem; ruled out | `three_dim_lower_nine`, `points_halving_refuter`, `target_halving_refuter`, `Full.exists_point_of_alive_all`, `Full.refuted_of_small_region_all`, `exists_alive_halving`, `alive_grid_refuter`, `no_tree_confines`, `Full.target_needed`, `Full.flag_not_cover`, `Full.two_wide_not_noSteep` | [A](RESULTS.md#result-31) |

## Corrections

Corrections are dated and stay visible, here and at the corrected claim.

1. **28 November 2026: which hypotheses the correctness theorems cover** (results 1 and 3).
   Found by an independent review. Consistency, in the preprint's Theorem 2 and in the
   theorems of result 1, constrains a label also at a point where every demand is already
   met with surplus exactly zero. A hypothesis that pins a coordinate (demands `x_i ≥ a`
   and `x_i ≤ a`) then admits no label at a solution (`no_label_at_solution`), and no valid
   arity-4 run is consistent with the pinned hypothesis on one coordinate
   (`no_consistent_run_k4`). So the theorems of result 1, like the preprint's theorem as
   stated, say nothing about pinned hypotheses, and `lockstep_2R` of result 3 is empty for
   them (`lockstep_2R_vacuous_of_pin`). The theorems are not vacuous (`Hyp.openBoxes_iff`,
   `k4_nonvacuous`). With labels constrained only while a demand is unmet, the theorem does
   not hold verbatim for one set of good constants (`strict_fails_d1_every_run`), and a
   small change repairs it for integer demands with the same bound `2 r₀ (2N)^46`
   (`price_search_k4_total_pos`); the walk has `lockstep_2R_pos`.
   [Details](RESULTS.md#scope).
2. **28 November 2026: the rounding counterexample** (result 4). Result 4 was presented as
   "with exact labels, rounding is impossible", on an example
   (`RoundingExample.no_common_label`). The review showed that the example is degenerate:
   its conflict exists only because the convention constrains labels at surplus exactly
   zero. The question was reopened and settled the same day, with the weaker convention and
   at positive surplus: the obstruction is real (`single_fail`, `no_common_label` in
   `RoundingStrict`; `round_phase_lower_bound`). Not excluded by these theorems: randomized rules, a multi-phase scheme whose phase cost grows like `log g`,
   and a scheme that never needs a label at a tie of the rounded hypothesis.
   [Details](RESULTS.md#result-4).
3. **28 November 2026: the price range of upstream's algorithm** (result 6). An earlier
   version presented two definitions of upstream's accounting, a range
   `2^(1 + onlineMinorBitFormula n)` and a query clock `subspaceQueryClock n`, as the range
   and clock of upstream's algorithm. They are not what its top-level theorems use: neither
   definition has a consumer outside its own file. The procedure behind
   `strongly_polynomial_optimization` ran its price search with a far larger range, which
   none of the reductions of the bit formula reached. The range patch fixes this for the
   feasibility theorem and records the range in a theorem; there is no such record for the
   optimization theorem. [Details](upstream-patches/README.md#correction-price-range).
4. **28 November 2026: how to read the query bound of result 1** (after result 12). The
   bound `2 r₀ (2N)^46` is not the query complexity of the price problem, which is
   `O(N log R)` in the query model alone. It is the number of queries of an algorithm whose
   every step is meant to be computable in polynomial time. The whole difficulty of the
   price search is computational. [Details](RESULTS.md#result-12).

Smaller inconsistencies of the previous README that were resolved when it was reorganized
on 29 November 2026 are listed in [RESULTS.md](RESULTS.md#reorganization).

## What is not claimed

- **No machine model in `formal/`.** Runs are mathematical objects over the reals and
  proposals are arbitrary minimizers of the potential. The cost statements bound what the
  market step has to handle (number of cells, size of the numbers), not the running time of
  an implementation.
- **No end-to-end exponent for linear programming.** Calibration, compression and the
  reduction from LP are not proved here, and `r₀` depends on `log R`, which they
  determine. The bounds on `log R` in result 6 are theorems about the preprint's formulas as transcribed, under an assumption on the precision `K`.
- **No lower bound on the cost of the algorithm.** The comparison between arities compares
  proved upper bounds. The lower bounds of results 3, 4, 12, 15, 17, 19, 22, 23, 25, 26 and 29 are on numbers of label
  queries in the abstract model.
- **Nothing about the cost of a label.** In results 9, 13 and 14 the tests, centres and
  oracles are predicates or assumptions, not procedures.
- **The preprint's exponent** (between 59 and 60) is its own stated bound; only the
  arithmetic `(5/4)^59 < 2^19 + 1 < (5/4)^60` is checked.
- **Upstream's top-level theorems do not show the patches.** Their polynomials are
  existential. Nothing in `formal/` is connected to upstream's machine-model statements;
  the tree of result 8 lives in the query model only.
- **Novelty.** "New" in [RESULTS.md](RESULTS.md) means: not in the preprint. For result 10
  novelty is not established (the argument is the standard potential argument with a prior,
  and may well be folklore). For result 6, the bound on the number of restarts is already
  in the preprint's own proof and in upstream's development; what is added is that the
  constant itself can be replaced.
- **Numerical experiments and simulations** are not part of this repository's public
  results.

## Open problems

The full list, with what was tried, is in [RESULTS.md](RESULTS.md#open); ideas that failed
are in [RESULTS.md](RESULTS.md#ruled-out). None of the following is a result.

1. A polynomial-time price search simpler than the market for three or more coordinates.
   The number of queries is settled up to a factor of about 2 for large ranges (results
   12, 17 and 21) and exactly for `2R ≤ N + 1` (result 19); the ranges in between are
   open. What is left to gain is the computation of a query: result 15 says what the
   halving query needs, result 18 what a tractable weight family must deliver (products
   over coordinates cannot), and result 20 what a child search must guarantee for experts
   on few slots. A cheap child with that guarantee, other than the preprint's recursion,
   is not known.
2. A market step whose cost does not grow with the number of completed probes. This would matter more than any further tuning of constants.
3. A procedure that produces the approximate weights which result 2 allows, and the cell
   and bit-size bounds for approximately cleared markets.
4. An explicit cost model for the market step: the number of evaluations needed to reach a
   vertex minimizer, and counting the experts of a cell.
5. Whether the price theorem holds verbatim under the weaker label convention for the
   arity-4 constants (it fails for another set of good constants).
6. Proofs that the preprint's Sections 4 and 5 go through with the smaller constants of
   results 6 and 7.
7. A margin for the labels of the LP reduction: result 5 proves a ratio bound only.
8. The cost of producing a label for a subspace, and the number of Newton steps an
   approximate centre needs.
9. A connection from the strategy of result 8 to a machine model.

## Build and check

Needs [elan](https://github.com/leanprover/elan). The first command downloads prebuilt
Mathlib instead of compiling it.

```bash
cd formal && lake exe cache get && lake build
```

Toolchain: Lean `v4.34.1` (`formal/lean-toolchain`), Mathlib `d13f23b7`, the same pair as
upstream (moved on 28 November 2026 from `v4.33.0-rc1`, which predates the kernel fixes of
Lean 4.33.1).

```bash
scripts/check-formal.sh                  # final check of the library; NOCHECKER=1 skips the kernel replay
python3 scripts/check-readme-names.py    # every Lean name and link in these documents exists
```

[scripts/check-formal.sh](scripts/check-formal.sh) scans the sources for constructs that
could make a proof unsound or run code at build time, builds the library including
[formal/FinalCheck.lean](formal/FinalCheck.lean) (which fails if a headline theorem depends
on anything but the three standard axioms), and replays every module through the kernel
with `leanchecker`. [scripts/check-readme-names.py](scripts/check-readme-names.py) checks
that each declaration name cited in the Markdown documents is declared in `formal/SPLP`,
that each link resolves, and that [FILES.md](FILES.md) lists every file. It reads the
sources as text: it does not check that a statement says what the prose claims.

<!-- counts: files=270 lines=86632 pinned=1235 -->
Size on 9 December 2026: 270 files in `formal/SPLP` and 86632 lines including
`formal/SPLP.lean` and `formal/FinalCheck.lean`; `FinalCheck.lean` pins the axioms of 1235
theorems. No `sorry`.

Upstream's development, with the patches of result 6 (a download of about 8 GB and a build
on the order of half an hour; see [upstream-patches/README.md](upstream-patches/README.md)):

```bash
scripts/fetch-upstream.sh
git -C src sparse-checkout add lean/OAI/Computability
upstream-patches/build-full.sh
```

[upstream-patches/port/build-port.sh](upstream-patches/port/build-port.sh) builds the
theorem of result 8 against upstream's own definitions.

## Layout

| Path | What it is |
| --- | --- |
| [README.md](README.md), [RESULTS.md](RESULTS.md), [FILES.md](FILES.md) | This page; the results in full, by topic; the Lean files, one line each. |
| [formal/](formal/) | The Lean project (library `SPLP`). `SPLP/Summary.lean` holds the statements to read, `FinalCheck.lean` pins the axioms. |
| [upstream-patches/](upstream-patches/) | Patches to upstream's Lean development, one report per patch, the scripts that rebuild it, and the port of result 8. |
| [scripts/](scripts/) | `check-formal.sh`, `check-readme-names.py`, `fetch-upstream.sh` (sparse checkout of openai/math into `src/`, pinned commit), `new-workspace.sh` (a working copy of the library that shares Mathlib). |
| [docs/](docs/) | The project site (GitHub Pages), one static page. |
| [CLAUDE.md](CLAUDE.md) | Instructions for the agents that work on this repository, including the rules for writing about results. |
| `src/` | Upstream reference checkout. Not tracked; nothing in `formal/` depends on it. |
| `upstream-build*/` | Outputs of the scripts in `upstream-patches/`. Not tracked. |
