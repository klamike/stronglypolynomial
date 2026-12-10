# Results in detail

The full statements behind the table in [README.md](README.md), with their caveats,
arranged by topic. The Lean sources are in [formal/SPLP/](formal/SPLP/); the statements to
read first are in [formal/SPLP/Summary.lean](formal/SPLP/Summary.lean). A file-by-file
listing is in [FILES.md](FILES.md). The patches to upstream's Lean development are described
in [upstream-patches/README.md](upstream-patches/README.md).

## How to read this document

Every claim carries one of three labels.

- **Lean theorem**: a statement of the library in `formal/` that compiles with no `sorry`
  and depends only on `propext`, `Classical.choice` and `Quot.sound`. In this document a
  statement followed by a declaration name in code font, such as `price_search_k4_total`,
  is a Lean theorem, and the name is where to check what it literally says.
- **Compiled patch**: a patch to upstream's Lean development after which its top-level
  theorems build with the same three axioms.
- **Ruled out**: an idea that fails, with the theorem that shows it. Collected in
  [Ruled out](#ruled-out).

Estimates, readings of the preprint, simulations and reports by agents are not in this
document (they were removed on 30 November 2026 and stay in the study's notes). Where a
theorem takes something as a hypothesis, or a question is open, the text says "not
proved" or lists it under [Open](#open).

"New" in a heading means: not in the preprint. It is a statement about the preprint's text
only, not a claim of novelty in the literature; where novelty is not established this is
said.

The three objects that are compared throughout:

- **The preprint**: *Strongly polynomial linear programming* (OpenAI, 24 November 2026).
  Its engine is its Theorem 2 ("Extremal prices"): a recursive market algorithm that turns
  sign labels, reliable only at slots of maximum surplus, into prices meeting every demand
  of every consistent hypothesis. Its cost is counted in *probes*: each probe makes one
  label query and one market step (minimize a potential over an implicit pool of experts,
  then update their wealth).
- **Upstream's Lean development** (`lean/OAI/Optimization/LinearProgramming` in
  openai/math). It formalizes its own variant of the search and a machine model, and ends
  in the theorems `strongly_polynomial_optimization` and `strongly_polynomial_feasibility`.
- **This library** (`formal/`). It formalizes the preprint's recursive market algorithm
  with all numerical constants as parameters, in an abstract query model, and proves the
  statements below.

### Result numbers

The results keep the numbers under which they were found (the project site and the commit
history refer to them).

| Result | Section |
| --- | --- |
| 1. Number of probes | [A](#result-1), with [scope](#scope) and the [weaker convention](#weak-convention) |
| 2. Cost of the market step | [B](#result-2) |
| 3. The problem is easy in the range of the demands | [A](#result-3) |
| 4. Range reduction by rounding | [A](#result-4) |
| 5. The label test has a margin governed by its tolerance | [C](#result-5) |
| 6. The compression constant | [D](#result-6) and [upstream-patches/README.md](upstream-patches/README.md) |
| 7. The precision constants `H`, `P`, `K` | [C](#result-7) |
| 8. The search as one strategy, in upstream's query model | [F](#result-8) |
| 9. The simple walk decides every side of a subspace | [C](#result-9) |
| 10. Reweighting with predicted and tracked weights | [E](#result-10) |
| 11. A hybrid: predicted prices, a verifier, the search as a fallback | [A](#result-11) |
| 12. The search without the market | [A](#result-12) |
| 13. Any correct search, run with ideal labels, decides the sides | [C](#result-13) |
| 14. From side decisions to exact certificates for a linear program | [C](#result-14) |
| 15. What computing the halving query would take | [A](#result-15) |
| 16. Contractions in max norm: any correct search finds the fixed point | [G](#result-16) |
| 17. About `N log₂ R` queries are necessary | [A](#result-17) |
| 18. What a tractable weight scheme must satisfy, and why product weights cannot | [A](#result-18) |
| 19. Small ranges: with at least `2R - 1` coordinates, exactly `2R` queries | [A](#result-19) |
| 20. Weight schemes whose step is a sub-search, and what the child search must guarantee | [A](#result-20) |
| 21. A smaller upper bound, `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`; the factor 2 stays open | [A](#result-21) |
| 22. A market with a child search, end to end; what a rank-2 child costs; line searches ruled out | [A](#result-22) |
| 23. Lower bounds between the walk regime and the logarithmic regime; exactly `2R` up to `2R ≤ N + 3` | [A](#result-23) |
| 24. Two coordinates in `2k + 3` queries, by an explicit strategy | [A](#result-24) |
| 25. Instances fixed in advance: randomization does not beat the bound of result 17 | [A](#result-25) |
| 26. An adversary that tolerates ties: order `N log₂ R` from ranges of order `N^(1+1/r)` on | [A](#result-26) |
| 27. Three coordinates: an explicit strategy with `2(2k + 3)(k + 4)` queries | [A](#result-27) |
| 28. An explicit strategy for every number of coordinates: `(2k + 7)(k + 4)⋯(k + N + 1)` queries | [A](#result-28) |
| 29. Contractions: explicit query counts, which sign answers a contraction can give, and lower bounds for sign queries | [G](#result-29) |
| 30. Two coordinates: the exact number of queries for every range | [A](#result-30) |
| 31. Three or more coordinates: how far points can stand for boxes | [A](#result-31) |

Further sections: [Not covered by the formal results](#not-covered),
[Where the running time comes from](#running-time),
[Ruled out](#ruled-out), [Open](#open),
[Notes on the reorganization of 29 November 2026](#reorganization).

## A. The price search in the abstract query model

The model: a hypothesis is a set of slots `s = (i, ±)` with a demand each; a query proposes
prices and receives one sign label per coordinate; a label is constrained only at slots of
maximum surplus. Results 1 to 4, 8, 11, 12 and 15 live in this model. Nothing in this part is
about the cost of producing a label.

<a id="result-1"></a>
### Result 1. Number of probes of the recursive search

Status: Lean theorems (`price_search_k4_total` and the names below), for the preprint's
algorithm with other constants and with rounded wealth. Not proved here: the preprint's own probe count (its exponent is its stated bound; `preprint_exponent` checks only the
arithmetic `(5/4)^59 < 2^19 + 1 < (5/4)^60`), and the `O(…)` comparison below, which is read
off the two bounds on `r₀` and `|E|`.

**How to read the bound (28 November 2026, after [result 12](#result-12)).**
`2 r₀ (2N)^46` is not the query complexity of the price problem, which is `O(N log R)` in
the query model alone. It is the number of queries of an algorithm whose every step is meant
to be computable in polynomial time. No machine model is formalized here, so "meant to be"
is not a theorem; see [Not covered](#not-covered).

All four algorithms below also round every updated wealth value down to 41 significant bits
(see [section B](#result-2)); the preprint keeps wealth exact. This is a deliberate change, not a
restriction: the theorems below are proved for the rounded algorithms, with the loss of at
most a factor `1 - 2^-40` per update absorbed by the constants. The general correctness
theorem (`price_search_correct`) takes the rounding as a parameter and admits the identity
(exact wealth); the four instances below fix it to 41 bits. The rounding is there because
exact wealth values grow with every completed probe .

| Theorem | Expert arity `k` | Probes per node `r` | Share `c` | Rate `η` | Label queries |
| --- | --- | --- | --- | --- | --- |
| preprint (`preprint_exponent`) | 4 | 2^19 + 1 = 524289 | 2^-14 | 1/16 | exponent between 59 and 60 |
| `price_search_k3` | 3 | 121100 | 2^-17 | 1/25 | `≤ 2 r₀ (2N)^66` |
| `price_search_k4_total` | 4 | 125800 | 2^-17 | 1/16 | `≤ 2 r₀ (2N)^46` |
| `price_search_k5_total` | 5 | 213700 | 2^-18 | 1/11 | `≤ 2 r₀ (2N)^39` |
| `price_search_k6_total` | 6 | 1352300 | 2^-22 | 1/27 | `≤ 2 r₀ (2N)^35` |

`N` is the number of coordinates and `r₀` the number of probes at the root, with
`r₀ ≤ 125801 + 10112 · log(1 + |E|)` for arity 4 (`K4_r₀_le`) and
`|E| = (2N)^k |V|^k (2DN|V| + 1)` the size of the expert pool (`card_expert`). For integer
demands in `[-R, R]` this is `O(N^46 log(NR))` against the preprint's `O(N^60 log(NR+1))`
(read off the bounds; the `O(…)` forms are not Lean statements).

Each `*_total` theorem says: for every rule answering the label queries a run of the
algorithm exists; and **every** run returns prices `x` with `val (a s) ≤ ± x_i` for every
slot `s = (i, ±)` of every hypothesis consistent with the labels it received, within the
stated number of queries. The rule in the existence part is a function of the position of
the probe in the recursion and of the queried point, not of the earlier answers; answers
that depend on the whole transcript are covered by the strategy of
[result 8](#result-8).

For arity 3 the table cites `price_search_k3`, which is the second half only (every valid
run is correct within the bound); that runs exist against every rule is
`Consts.exists_run`, for any good constants.

The general statement is `Consts.price_search`
([formal/SPLP/Final.lean](formal/SPLP/Final.lean)): any rational constants satisfying
`Consts.Good` give a correct algorithm with at most `2 r₀ (2N)^e` queries whenever
`r² ≤ (ρ²/β)^e`. Checking a new set of constants is one `norm_num` call
([formal/SPLP/Instances.lean](formal/SPLP/Instances.lean)).

Arity 4 is the one used in the rest of this document, although arities 5 and 6 have
smaller exponents in this table. What decides it is the cost of the market step: see
[Which arity](#which-arity) in section B.

#### What changed relative to the preprint's analysis of the probe count

The algorithm is the preprint's (same experts, markets, feedback rule, investment recursion,
medians) with two differences: the constants `r`, `c`, `η` and the depth, and the rounding
of every updated wealth value to 41 significant bits (result 2). The savings come from the
accounting:

- Reserve masses for future pivot levels are a free geometric sequence `ω₀ θ^i` instead of
  `2^{-i}`. The transfer constant becomes `max(ρ^k / ((δ-γ) ω₀), ρ^{k+1} / θ)` (1437 for
  arity 4) instead of `80 · (5/2)^4 = 3125`.
- Gains and losses are kept as exact logarithms, `ε = q log(1+η) + (1-q) log(1-η)` and
  `λ = -log(1-η)`, with `q = 1 - (1-γ)^k`, instead of `1/256` and `2η`.
- The bonus per failed probe `σ` is chosen so the "failed child pays for its feedback"
  inequality is tight, instead of `ε/4`; the bonus scale is `c/(1+η)` instead of `c/2`.
- Depth: `(2N)² < (ρ²/β)^D` with weak medians and no parity conditions.
- Boosting and pivot selection are done by level sets (no sorting, ties treated
  symmetrically): the valid pivots carry mass at least `δ - γ`.
- `β, δ, γ, η, c, ω₀, θ` re-optimized under the resulting constraints.

<a id="scope"></a>
### Which hypotheses can be consistent (correction of 28 November 2026)

Status: Lean theorems. This qualifies result 1, [result 3](#result-3) and every statement
that assumes the preprint's consistency.

Found by an independent review on 28 November 2026; the statements are now in
[formal/SPLP/Scope.lean](formal/SPLP/Scope.lean). Before that date the theorems of result 1
were presented here without this restriction. Consistency
is the preprint's (its Theorem 2): a slot of maximum surplus must carry its own sign as
label whenever that maximum is *nonnegative*, so the label is constrained even at a point
where every demand is already met with surplus exactly zero. A hypothesis that pins a
coordinate (demands `x_i ≥ a` and `x_i ≤ a`) then has two slots of surplus zero at every
solution and no label can serve both: `no_label_at_solution`, and `no_consistent_run_k4`
(no valid arity-4 run is consistent with the pinned hypothesis on one coordinate). So the
correctness theorems above, like the preprint's theorem as stated, say nothing about pinned
hypotheses. They are not vacuous: a hypothesis has room in every two-sided coordinate (its
two demands sum to less than zero) exactly when some label is consistent with it at every
point (`Hyp.openBoxes_iff`), and for every such hypothesis a consistent valid run exists
and the theorem applies (`k4_nonvacuous`, `k4_approx_const_nonvacuous`,
`strategy_nonvacuous`). In upstream's query model (result 8) hypotheses are one-sided and
the issue does not arise.

<a id="weak-convention"></a>
### Labels constrained only while a demand is unmet

Status: Lean theorems.

The files are [formal/SPLP/Strict.lean](formal/SPLP/Strict.lean),
[StrictMain.lean](formal/SPLP/StrictMain.lean),
[StrictFail.lean](formal/SPLP/StrictFail.lean). `Hyp.ConsistentAtPos` is the weaker
requirement that constrains a label only when the maximum surplus is positive; it admits
pinned hypotheses. Two results:

- The theorem does not hold verbatim under the weaker requirement. For a set of good
  constants (`KD1`: arity 16, depth 1, one coordinate, `KD1_good`), the hypothesis `x ≥ 1`
  and the rule "label `+` iff `x < 1`", every valid run is consistent in the weak sense and
  returns `x < 1` (`strict_fails_d1_every_run`, `strict_verbatim_fails_d1`). The proof needs
  the zero case in exactly one place: a label at a child's point that meets all demands, on
  a tight slot (`feedback_correct_pos_fails`). For the arity-4 constants the verbatim statement is not decided.
- A small change repairs it for integer demands, with the same query bound
  (`price_search_k4_total_pos`): run the unchanged algorithm on the demands lowered by
  `1/3` and round the output to the nearest integers. Then the result meets every demand of
  every hypothesis consistent in the weak sense, within `2 r₀ (2N)^46` queries. The reason
  is one lemma, `Hyp.ConsistentAtPos.shift`: weak consistency for the true demands is the
  preprint's consistency for demands lowered by any `μ > 0`. Pinned hypotheses are covered:
  for demands tight at an integer point, a natural rule is weakly consistent everywhere and
  the rounded output equals every pinned coordinate (`price_search_k4_pinned`).
  `exists_strategy_k4_pos` is the same as one adaptive strategy. Not restated under the weak
  requirement: the approximate-market theorems, the other arities and the tree of result 8.

<a id="result-12"></a>
### Result 12. The search without the market: few queries always, and a simple strategy for two coordinates (new)

Status: Lean theorems.

A look for a different, simpler price search, in the abstract query model with labels
constrained only while a demand is unmet
([formal/SPLP/Refute.lean](formal/SPLP/Refute.lean), [Halving.lean](formal/SPLP/Halving.lean),
[TwoDim.lean](formal/SPLP/TwoDim.lean), [TwoDimLabels.lean](formal/SPLP/TwoDimLabels.lean),
[TwoDimLower.lean](formal/SPLP/TwoDimLower.lean), [CoarseFail.lean](formal/SPLP/CoarseFail.lean)).

- **The problem is to refute infeasible hypotheses** (`Strat.exists_of_refuter`). Call a
  hypothesis feasible if some price vector meets all its demands. If a strategy ends, on
  every branch, with no infeasible hypothesis consistent with the answers, then a strategy
  of the same height returns prices meeting every demand of every consistent hypothesis.
  The output is obtained by choice, not computed.
- **In the query model alone, `2N(k + 3) + 1` queries suffice for range `R ≤ 2^k`**
  (`halving`, `halving_strategy_intVal`). Query the point that minimizes the sum, over the
  infeasible hypotheses still consistent, of their maximum surplus. Whatever the answer, at
  most half of them stay consistent. So the query complexity of the abstract problem is
  `O(N log R)`, far below the `2 r₀ (2N)^46` of result 1. **This changes how result 1
  should be read:** its bound is not the query complexity of the problem. It is the number
  of queries of an algorithm whose every step is meant to be computable in polynomial
  time. The halving strategy's query point minimizes a sum over exponentially many
  hypotheses, and nothing is claimed about computing it. The whole difficulty of the
  price search is computational.
- **Two coordinates: an explicit simple strategy with `Θ(log R)` queries**
  (`two_dim_strategy_intVal`, `two_dim_lower_intVal`). For `N = 2` and `R ≤ 2^k`, a
  strategy of height at most `4k + 7` meets all demands of every consistent hypothesis,
  with no market: bisect on the sum and on the difference of the two prices with one
  query per step (equal labels cut the sum, different labels cut the difference), then
  bisect along the diagonal found. No strategy of height at most `2k - 2` works at
  `R = 2^k`. So for two coordinates the answer is `Θ(log R)` by three integer bisections.
- **A common step that halves fails** (`coarse_lockstep_fails`). For two coordinates and
  demands of absolute value at most 2, the walk with steps `1, 1, 1/2, 1/2` misses a demand
  of a feasible hypothesis under consistent labels. A step `e` needs all surpluses
  congruent modulo `2e`.

Later results on the same question: for two coordinates the exact number of queries for
small ranges and an explicit strategy with `2k + 3` queries are in
[result 24](#result-24); for three coordinates an explicit strategy with a number of
queries quadratic in `k` is [result 27](#result-27). Not proved: a strategy for three or
more coordinates with polynomially many queries each computed in polynomial time, other
than the preprint's recursion.

<a id="result-15"></a>
### Result 15. What computing the halving query would take (new)

Status: Lean theorems. Added on
29 November 2026 and transcribed here from the Lean statements, their module docstrings and
the project site ([formal/SPLP/HalvingRobust.lean](formal/SPLP/HalvingRobust.lean),
[HalvingRobustTree.lean](formal/SPLP/HalvingRobustTree.lean),
[DimLower.lean](formal/SPLP/DimLower.lean), [Subfamily.lean](formal/SPLP/Subfamily.lean)).
Labels are judged with the weaker convention.

Result 12 left one question: can the query that halves the surviving hypotheses be computed
efficiently? This narrows it and proves two limits.

- **The query need not be exact** (`halving_of_balance`). Take nonnegative weights on a
  finite set of hypotheses, a point at which each of them has positive maximum surplus, and
  for each hypothesis a split of its weight among its slots of maximum surplus. If the
  resulting net masses of the coordinates sum, in absolute value, to at most `β` times the
  total weight, then whatever the answer, the hypotheses that stay consistent hold at most
  `(1 + β)/2` of the weight. So the task is to estimate `N` signed fractions to within a
  constant. As a strategy (`strategy_of_shrinks_intVal`): for integer demands in `[-R, R]`
  with `R ≤ 2^k`, any rule whose query points keep at most `3/4` of the infeasible
  hypotheses in play gives a strategy of height at most `5N(k + 3) + 1`.
- **A point that is close in objective value is not enough** (`value_approx_keeps_all`).
  For every `α > 0` there are one infeasible hypothesis on one coordinate, a point whose
  objective is within `α` of the minimum, and an answer with which the hypothesis stays
  consistent.
- **The number of queries grows with the number of coordinates**
  (`dim_lower_intVal_misses`). For integer demands in `[-R, R]` with `N + 1 ≤ R`, every
  strategy of height at most `N` returns, on some branch, a point that misses a demand of a
  hypothesis consistent with all answers on that branch. So at least `N + 1` queries are
  needed once the range exceeds `N`. [Result 17](#result-17) raises this to about `N log₂ R` for ranges large
  compared with `N²`.
- **Hypotheses with few slots do not suffice** (`full_support_of_consistent`). For three or
  more coordinates and any `L > 0` there are `2N` queries and answers such that every
  infeasible hypothesis that agrees with all of them carries all `2N` slots.

- **Counting the survivors of a transcript counts independent sets**
  (`card_infeasible_survivors_eq_card_indepSets`, `survives_countTranscript_iff`,
  `card_infeasible_survivors_weighted`; added later on 29 November 2026 in
  [TranscriptPin.lean](formal/SPLP/TranscriptPin.lean),
  [TranscriptCount.lean](formal/SPLP/TranscriptCount.lean),
  [TranscriptCountWeighted.lean](formal/SPLP/TranscriptCountWeighted.lean)). A transcript
  is a finite list of query points with label vectors; a hypothesis survives it if it
  agrees with every answer (`Hyp.Survives`). For every finite graph `G` on a vertex set
  `V` given by a list of its edges, and every `R ≥ 1`, there is an explicit transcript on
  the coordinates `V` plus one anchor, with two queries plus one per edge and integer
  prices in `[-(2R + 1), R + 1]`, such that the number of infeasible hypotheses with
  integer demands in `[-R, R]` that survive it equals the number of independent sets of
  `G`. Each hypothesis is counted once (`Hyp.Normal`: a fixed demand on the slots it does
  not carry). Without the second query the count is the sum over independent sets `I` of
  `(2R + 1)^(|V| - |I|)`.
- **Deciding whether any infeasible hypothesis survives contains max-atom**
  (`maxAtom_survivor_iff`, `maxAtom_survivor_iff_solvable`, `maxAtom_solvable_iff_bounded`;
  [TranscriptMaxAtom.lean](formal/SPLP/TranscriptMaxAtom.lean),
  [MaxAtomBound.lean](formal/SPLP/MaxAtomBound.lean)). A max-atom system is a list of
  constraints `x_a ≤ max(x_b, x_c) + k` over the integers (`MaxAtom`, `MaxAtom.Holds`).
  For every such system on a finite set `V` of variables with `|k| ≤ K`, and every
  `R ≥ 1` with `|V| · K ≤ R`, there is an explicit transcript on two coordinates per
  variable plus an anchor, with `1 + 2|V|` queries plus one per constraint, that some
  infeasible hypothesis survives if and only if the system has an integer solution. A
  system with `|k| ≤ K` has an integer solution if and only if it has one in `[-R, R]`
  whenever `|V| · K ≤ R`.

Scope of the last two items. The transcripts are given from outside, and their query
points lie outside the box `[-R, R]` (prices up to `2R + 1` in absolute value, plus `|k|`
on constraint queries). Nothing is proved for the transcripts a strategy produces itself,
nor for transcripts inside the box. The theorems are the two identities; no statement
about complexity classes is formalized. Cited from the literature, not proved here:
counting the independent sets of a graph is #P-complete, and the max-atom problem is
polynomially equivalent to mean-payoff games.

<a id="result-17"></a>
### Result 17. About `N log₂ R` queries are necessary (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/DimLogAdversary.lean](formal/SPLP/DimLogAdversary.lean),
[DimLogLower.lean](formal/SPLP/DimLogLower.lean)).

[Result 12](#result-12) gave `2N(k + 3) + 1` queries for `R ≤ 2^k`, and
[result 15](#result-15) a lower bound of `N + 1`. Since one answer carries `N` signs,
counting answers only gives about `log₂ R`. The following closes most of the gap: the
number of queries of the abstract problem is of order `N log₂ R` once the range is large
compared with `N²`.

`N` is the number of coordinates, demands are integers in `[-R, R]`, and "fails" means
what it means in `dim_lower_intVal_misses`: some hypothesis agrees with every answer on a
branch (weaker convention) and the result of that branch misses one of its demands.

| Theorem | Range | Every strategy of height `h` fails when |
| --- | --- | --- |
| `dim_log_lower_sharp_intVal_misses` | `N² (N k + 1) 2^k ≤ R` | `h + 3 ≤ k N` |
| `dim_log_lower_intVal_misses` | `N² (N + 1) 2^k ≤ R` | `h + 2k + 1 ≤ k N` |
| `dim_log_lower_half_intVal_misses` | `2 N² 2^k ≤ R` | `2h + 1 ≤ k N` |
| `dim_log_lower_pow_two_misses` | `R = 2^k`, `N² (N + 1) ≤ 2^j`, `j ≤ k` | `h + 2(k - j) + 1 ≤ (k - j) N` |
| `dim_log_lower_general` | any `R`, any natural `q` | `2 (2(q+1))^h (2(q+1) N²)^N ≤ ((2R)^N + 1) q^h` |

So with `N² (N k + 1) 2^k ≤ R` at least `N k - 2` queries are needed. The same holds under
the preprint's convention (`dim_log_lower_general_nonneg`,
`dim_log_lower_sharp_intVal_misses_nonneg`). An instance: three coordinates, `R = 1872`,
every strategy of height at most 9 fails (`dim_log_lower_fin_three`).

How it is proved (`DimLogLower.adversary`). The adversary uses only the `(2R)^N` pinned
hypotheses `x_i ≥ l_i`, `x_i ≤ l_i - 1`, whose maximum surplus at a point is `1/2` plus the
largest distance from the point to the centre; an answer constrains such a hypothesis only
in its farthest coordinates. Only a tie between two coordinates lets one answer say more
than one bit about a hypothesis. The adversary keeps a set of centres inside an affine
subspace. At a query, either most centres have their farthest coordinates tied in the same
way as the whole subspace, and then one of two complementary answers keeps half of them
(`DimLogLower.caseA`); or a fixed fraction lies on one of at most `2N²` tie hyperplanes
that do not contain the subspace, and the adversary restricts to the fullest one, which
lowers the dimension (`DimLogLower.caseB`). That can happen at most `N` times, at a cost of
`2(q+1)N²` each.

Comparison with the upper bound (not a theorem). For `R` the least power of two above
`N²(Nk + 1)2^k`, the number of queries is between `N k - 2` and
`2N(k + log₂(N²(Nk + 1)) + 4) + 1`. So it is `Θ(N log R)` when `log R` is large compared
with `log N`, with a factor of about 2 between the two bounds. [Result 21](#result-21) lowers the upper bound's leading
term from `2N k` to `(2N - 1) k`; the factor stays about 2.

What this does not settle. Nothing for `R < 2N²`; [result 19](#result-19) settles the case
`2R ≤ N + 1` exactly (the `2R`-query walk of [result 3](#result-3) is optimal there), and
the range in between is open. The factor 2 is open: the pinned family alone
cannot give more, since it has `(2R)^N` members. For two coordinates the earlier bound
`2k - 1` (`two_dim_lower_intVal`) is better. Randomized strategies are not considered here; [result 25](#result-25) covers instances fixed in advance and raises `N k - 3` to `N k`.
Whether a bound of this kind is known for the fixed point problem of
[result 16](#result-16) was not checked; the bound here is for adversarial labels, which is easier for the adversary
than labels that come from a contraction. Added 9 December 2026:
[result 29](#result-29) transfers this bound to contractions (`dim_contraction_fails`),
with a contraction factor that depends on the algorithm.

Later results: the same bound for height `N k` and for instances fixed in advance
([result 25](#result-25)); a range condition of order `N^(1+1/r)` in place of `N²`, at
the price of a constant ([result 26](#result-26)); exact values for small cases
([result 23](#result-23), [result 24](#result-24)).

<a id="result-18"></a>
### Result 18. What a tractable weight scheme must satisfy, and why product weights cannot (new)

Status: Lean theorems.
Added on 29 November 2026
([formal/SPLP/WeightScheme.lean](formal/SPLP/WeightScheme.lean),
[ProductFail.lean](formal/SPLP/ProductFail.lean)).

After [result 17](#result-17) the number of queries is settled up to a factor, and what is
left of open problem 1 is the cost of computing a query. The halving argument of results 12
and 15 puts weight on all surviving hypotheses. The preprint's market is, in effect, a
family of weights that can be handled in polynomial time. This result states exactly what
such a family has to deliver, and rules out the simplest one.

- **The specification** (`WeightScheme`, `WeightScheme.strategy`,
  `schemeTree_no_reach_of_share`, `total_le_of_balance`). A scheme has states, a query
  point and nonnegative weights on a finite set of experts for each state, an update for
  each answer, and a set of experts attached to each hypothesis. Suppose (i) every answer
  multiplies the total weight by at most `ρ`, and (ii) for every infeasible hypothesis that
  agrees with the answer, the weight attached to it shrinks by at most the factor `θ`
  (new attached weight at least old over `θ`). If (iii) at the initial state the weight
  attached to every infeasible hypothesis exceeds `(ρθ)^n` times the total, then there is a
  strategy of height at most `n` that meets every demand of every consistent hypothesis.
  Property (i) with `ρ = (1 + β)/2` follows from the balance certificate of result 15 for
  any update whose new total is at most the weight of the agreeing members. The uniform
  weight on the surviving infeasible hypotheses, updated by keeping the agreeing ones, is
  an instance with `ρ = 1/2`, `θ = 1` (`bayesScheme`), and gives back `2N(k + 3) + 1`
  (`weightScheme_strategy_intVal`). The properties are required at every state; a scheme
  that has them on reachable states is covered by restricting the type of states.
- **Product weights cannot follow a diagonal answer** (`product_update_rho_theta`,
  `product_majorant_mass`, `pinZ_agree_half`). Two coordinates, the `(2R)²` pinned
  hypotheses `x_i ≥ c_i + 1`, `x_i ≤ c_i` with `-R ≤ c_i < R`, weight 1 on each. Let the
  new weight of the hypothesis with centre `c` be `f(c_0) g(c_1)` with `f, g ≥ 0`. If no
  hypothesis that agrees with the answer `(+, +)` at the point 0 gets less than `1/θ`, and
  the new total is at most `ρ (2R)²`, then `ρθ ≥ (1 - 1/(2R))²`. At most half of the family
  agrees with that answer, so keeping exactly the agreeing members has `ρ ≤ 1/2`,
  `θ = 1`. The reason: the agreeing set is the half-plane `c_0 + c_1 ≥ 0`, and a product
  that is at least 1 on the `2R - 1` pairs `(c, -c)` has total at least `(2R - 1)²`. So a
  scheme whose weights are a product over coordinates needs about `R` queries where
  halving needs about `log R`. The theorem is about one state, one query and one answer;
  it is not a lower bound for every product scheme, and that 0 is the halving query of this family is not proved.

Other tractable families, each at one explicit state and one answer (added later on
29 November 2026; [TupleCount.lean](formal/SPLP/TupleCount.lean),
[TupleMass.lean](formal/SPLP/TupleMass.lean), [PairStall.lean](formal/SPLP/PairStall.lean),
[HullFixed.lean](formal/SPLP/HullFixed.lean), [AdfFail.lean](formal/SPLP/AdfFail.lean),
[AdfFail1.lean](formal/SPLP/AdfFail1.lean)):

- **Experts on `k` slots, charged by the labels at the query: the count**
  (`ChargedRight`, `gain_trueExp_none_iff`, `charged_card_ge`, `tuple_count_exact`,
  `tuple_count_half_iff`). A set of slots is charged rightly by an answer if each of its
  slots of largest surplus carries its own sign; this is exactly gain 1 for the library's
  expert on those slots with threshold 0. For every hypothesis with all `2N` slots and a
  strict positive top slot, and every answer it agrees with, at least
  `C(2N-1, k) + C(N-1, k+1)` of the `C(2N, k+1)` sets of `k + 1` slots are charged
  rightly, and for every `N ≥ 1` and `k` an explicit hypothesis, query and answer attain
  equality. That number is more than half of all sets exactly when `k + 1 ≥ N + 1`. So
  only the top slot of a hypothesis is guaranteed a right label, and experts on at most
  `N` slots cannot count on a majority.
- **Pairs on two coordinates do not move** (`pair_market_stall`, `pair_market_rho_theta`,
  `tuple_mass`, `tuple_mass_pairs_three`). Demands in `[-8, 8]`, weight 1 on the 64 pair
  experts aligned with four explicit hypotheses: the origin minimizes the library's
  potential, and under the answer `(+, +)` the total weight and the weight aligned with an
  infeasible hypothesis that agrees with the answer are both unchanged, for every rate
  `η`. So properties (i) and (ii) force `ρ ≥ 1` and `θ ≥ 1` there. For three coordinates
  the weight of the pairs aligned with the extremal hypothesis is multiplied by
  `1 - η/6`.
- **The uniform weight on the product hull of the survivors has a fixed point**
  (`hull_fixed`, `hull_fixed_state`). Four infeasible hypotheses on two coordinates with
  demands in `[-6, 6]`: the origin minimizes the hull potential, all four agree with
  `(+, +)` there, and the state is returned unchanged.
- **A product posterior re-fitted after an answer loses share at the first answer**
  (`adf_uniform_min`, `adf_share_before`, `adf_share_after`, `adf_rho_theta`,
  `adf1_share_after`). Two coordinates, `R = 2`, uniform prior, the origin as query (a
  minimizer), answer `(+, +)`. Fitting the marginals of the posterior, the share of an
  infeasible hypothesis that agrees with the answer goes from `1/400` to `1/686`, so
  `ρθ ≥ 343/200`. Conditioning the product on all hypotheses instead, such a share goes
  from `1/400` to `5/2583`.

Each of these is one state and one answer. Not proved: that these states are reached by a
run; anything for mixtures of `N` products or for a Markov chain on adjacent coordinates;
any lower bound on the number of queries of such a scheme. Correction of 29 November
2026, kept from the earlier text of this section: a script behind the experiments that
stood here charged an expert differently from the library's market when its best slot
ties with abstaining; the experiments are no longer cited.

<a id="result-19"></a>
### Result 19. Small ranges: with at least `2R - 1` coordinates, exactly `2R` queries (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/WalkOptimal.lean](formal/SPLP/WalkOptimal.lean)).

[Result 17](#result-17) says nothing when the range is below `2N²`. For ranges that are
small compared with the number of coordinates the answer is exact, and the simple walk of
[result 3](#result-3) is optimal.

- **Lower bound** (`walk_lower_intVal_misses`, `walk_lower_intVal_misses_nonneg`). For
  integer demands in `[-R, R]` on `N` coordinates, every strategy of height `h` with
  `h ≤ N` and `h + 1 ≤ 2R` fails, under both label conventions. So at least
  `min(N, 2R - 1) + 1` queries are needed. This contains the bound `N + 1` of
  [result 15](#result-15) and weakens its range condition from `N + 1 ≤ R` to
  `N + 1 ≤ 2R`. An instance: three coordinates, demands in `[-2, 2]`, every strategy of
  height at most 3 fails (`walk_lower_fin_three`).
- **Exact value** (`walk_optimal_intVal`, `walk_optimal_intVal_nonneg`). If
  `2R ≤ N + 1`, a strategy of height at most `2R` is correct (`walk_strategy_intVal`, the
  half-step walk as a strategy) and every strategy of height at most `2R - 1` fails. So
  with at least `2R - 1` coordinates the number of queries is exactly `2R`, and no
  strategy that exploits ties does better than the walk there. For `R ≤ N` in general the
  walk is within a factor 2 of optimal.

How it is proved (`WalkLower.step`, `WalkLower.adversary`). The adversary keeps a box of
centres of pinned hypotheses. At a query it answers every coordinate with the direction of
the end of its interval that is farther from the query, and moves one coordinate with the
largest far distance to that end. Then that coordinate is a farthest one for every
remaining centre, and a coordinate at the same distance on the wrong side has to be the
near end of an interval that the query bisects; that single point is removed. So one answer
costs one coordinate and at most one point of every other interval.

Still open: `N + 1 < 2R < 4N²`, where the lower bound is `N + 1` and the upper bound is
the smaller of `2R` and `2N(k + 3) + 1`.
Later the same day [result 23](#result-23) gave the first lower bounds above `N + 1` in
that range and extended the exact value `2R` to `2R ≤ N + 3` (for `N ≥ 2`); the range is
still not settled.

<a id="result-20"></a>
### Result 20. Weight schemes whose step is a sub-search, and what the child search must guarantee (new)

Status: Lean theorems.
Added on 29 November 2026 ([formal/SPLP/Amortized.lean](formal/SPLP/Amortized.lean),
[ChildFeedback.lean](formal/SPLP/ChildFeedback.lean)).

[Result 18](#result-18) asks a weight scheme to gain at every single answer, and found that
experts on few slots, charged directly by the labels at the query, cannot: only the top
slot of a hypothesis has a right label. The preprint's algorithm charges its experts with
the result of a child search instead. This result gives the specification in that form and
isolates what the child has to deliver.

- **The specification with composite steps** (`Strat.iter_no_reach_of_share`,
  `schemeTree_no_reach_of_block`, `CompScheme`, `CompScheme.strategy`). A step of the
  scheme may itself be a strategy (a sub-search) whose result is the next state. The two
  properties of result 18 are then required only between the two ends of a step, and only
  along branches that an infeasible hypothesis agrees with: the total weight is multiplied
  by at most `ρ`, the weight attached to that hypothesis shrinks by at most `θ`. If every
  step has height at most `m` and initially every attached weight exceeds `(ρθ)^n` times
  the total, there is a strategy of height at most `m·n`. Instances: `m` answers of any
  one-answer scheme as one step (`WeightScheme.toComp`, `bayesBlock`); and the `2R` walk in
  blocks of two answers (`walk_block_grow`, `walk_refutes_by_blocks`,
  `walk_strategy_by_blocks`), with a share that is defined only at block ends and for which
  the one-answer condition of result 18 fails for every factor
  (`walkShare_not_one_answer`), so the block form is strictly more general.
- **What the child must guarantee** (`ChildBrings`, `feedback_of_childBrings`,
  `walkChild_brings`, `walkChild_feedback`). Say a child search brings a hypothesis under
  `t'` if on every branch the hypothesis agrees with, the child's final point has every
  surplus of the hypothesis at most `t'`, and the hypothesis agrees with the final label.
  Then for `t' > 0` the feedback at the proposal `y` (the direction from `y` to the child's
  point, or the final label where they coincide) is the right sign for every slot of the
  hypothesis whose surplus at `y` is at least `t'`, not only for the top slot. The lemma
  behind it (`feedback_correct_pos`) is the one inside the proof of result 1; here it is
  stated for an arbitrary child strategy. An instance: `n` half steps from a point with
  integer surpluses of doubles at most `B₀`, followed by one label, bring the hypothesis
  under `max(B₀ - n, 1)/2`.
- **The gain of experts on `k` slots, with every constant** (`attached_mass_light`,
  `attached_mass_heavy`, `attached_mass_of_child_light`, `attached_mass_of_child_heavy`,
  `walk_child_mass_root`). Take the experts that guess `k` slots of a hypothesis correctly,
  the slots drawn independently from a distribution `m` on its slots, all with threshold
  `t`, updated by `w ↦ w(1 + η·gain)`. Let `γ` be the `m`-mass of the slots whose surplus
  at the proposal is above the level down to which the feedback is right, and
  `q = 1 - (1 - γ)^k`. Then the total weight of the family after the update is at least
  `1 + ηq` when the feedback is right down to the threshold `t`, and at least
  `1 - η + 2ηq` when it is right only above some `t' > t`. In the second case the family
  gains exactly when `(1 - γ)^k < 1/2`.

What this explains of result 1 (a reading of the constants, not a theorem). `q` is the only
place where the arity enters the gain of one probe, and `1 - η + 2ηq` is the
arithmetic-mean form of the constant `ε` of the analysis. It does not explain why the mass
`γ` above the threshold can be kept bounded below (the boosting invariant), the number of
probes per node, or the growth of the potential per level; the exponent 46 comes from
those. Not done: a `CompScheme` instance whose step is a child search followed by a
feedback update; property (i) for such a step.

What feedback right on the two largest slots buys for pairs, on one instance (added later
on 29 November 2026; [TupleMass.lean](formal/SPLP/TupleMass.lean)). For the extremal
hypothesis of [result 18](#result-18) on two coordinates and pairs of slots with uniform
weights: with the labels at the query the weight of the aligned pairs is unchanged
(`tuple_mass_pairs_two`), and with feedback right on its two largest slots it grows by at
least the factor `1 + η/2` (`pair_rank_two_gain`). One hypothesis, one query, one update.

Not proved: a cheap child search that delivers feedback right on the two largest slots
([result 22](#result-22) rules out some candidates); that a scheme with pairs and such
feedback needs a number of steps logarithmic in `R`; anything about the exponent 46 of
result 1, since the statements here concern the gain of one probe.

<a id="result-21"></a>
### Result 21. A smaller upper bound, `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`; the factor 2 stays open (new)

Status: Lean theorems. Added
on 29 November 2026
([formal/SPLP/NormalizedHalving.lean](formal/SPLP/NormalizedHalving.lean),
[Transport.lean](formal/SPLP/Transport.lean)).

An attempt to close the factor of about 2 between the `2N(k + 3) + 1` queries of
[result 12](#result-12) and the `N k - 2` of [result 17](#result-17). It did not close it.

- **One parameter less** (`normalized_halving_strategy_intVal`,
  `normalized_halving_strategy`, `strategy_of_cover`). For integer demands in `[-R, R]`
  with `R ≤ 2^k` there is a strategy of height at most
  `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`; without `k`, at most
  `log₂(2N (3R + 1)^(2N - 1)) + 1`. The halving count needs only a finite family such that
  every infeasible hypothesis agrees with no more answers than some member does; lowering
  all demands of a hypothesis until one contradicting coordinate has gap 1 or 2 gives such
  a family with `2N - 1` free demands (`exists_normCode`, `card_normCode`). For two
  coordinates this is `3k + 9`, below the `4k + 7` of the explicit strategy of result 12
  from `k = 3` on, but its query points are not explicit. The idea is that of
  `exists_small_gap_below` in [result 15](#result-15); new is the count and the strategy.
- **Two structural facts** (`Hyp.not_consistentAtPos_of_min`, `Hyp.transport_min`,
  `Hyp.top_transport_le`). A query at a point where the maximum surplus of an infeasible
  hypothesis is smallest refutes it whatever the answer. And if a hypothesis agrees with an
  answer `z` at `p`, moving every coordinate of a point that lies farther than `r` from `p`
  on the side against the label to distance `r` does not raise its maximum surplus, so
  minimizers go to minimizers by a map that does not depend on the hypothesis. Neither
  gives a query bound by itself.

Where this leaves the count: between `N k - 2` (for `N²(Nk + 1)2^k ≤ R`) and
`(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`. Shifts are the only exact pointwise domination between
hypotheses that was found, so `(2N - 1) k` is the end of this route.

Not proved: an upper bound with leading term `N k` for three or more coordinates, or a
lower bound above `N k`. For two coordinates the count is settled up to two queries, and
exactly for small ranges ([result 24](#result-24)).

**Addition, later on 29 November 2026: two coordinates.** An attempt to prove an upper
bound with leading constant below 3 for two coordinates (the bound above is `3k + 9`, the
lower bound of [result 23](#result-23) is `2k + 1` for `R = 2^k`). No such bound was
proved in this attempt; a second attempt the same day proved `2k + 3`
([result 24](#result-24)). What was proved are tools
([formal/SPLP/WeightedHalving.lean](formal/SPLP/WeightedHalving.lean),
[TopLocal.lean](formal/SPLP/TopLocal.lean)); none of them bounds a number of queries below
the count above:

- **Weighted halving** (`weighted_halving`, `weighted_halving_tree`,
  `weighted_normalized_refuter`). At a point minimizing the weighted sum of the maximum
  surpluses of a finite family of infeasible hypotheses, the members that agree with any
  answer carry at most half of the weight; so a member of weight `w` in a family of total
  weight `W` is refuted within `n` queries as soon as `W < 2^n w`. With static weights the
  worst member costs at least the base-2 logarithm of the number of members, so this alone cannot improve
  the bound above.
- **Agreement is local** (`Hyp.consistentAtPos_iff_step`, `Hyp.consistentAtPos_congr`). At
  a point of positive maximum surplus, a hypothesis agrees with an answer if and only if
  every small enough step along the labels lowers its maximum surplus by the length of the
  step; so two hypotheses whose maximum surpluses differ by a constant along those steps
  agree with the same answers there.
- **The orthant behind the query** (`Hyp.top_le_of_behind`, `Hyp.not_min_of_behind`). If
  an infeasible hypothesis agrees with the answer `z` at `p`, no point all of whose
  coordinates are on or behind `p`, seen along the labels, minimizes its maximum surplus.

The exact numbers of queries for two coordinates and small ranges, which stood here as
the outcome of an exhaustive search, are now theorems in [result 24](#result-24). An
earlier version of this addition also listed routes to a proof that had failed, among
them "bisect the diamond, then search the strip" with a reason that was wrong; see the
correction in result 24. The list was removed on 29 November 2026 with the other remarks
that had no theorem behind them.

<a id="result-22"></a>
### Result 22. A market with a child search, end to end; what a rank-2 child costs (new)

Status: Lean theorems.
Added on 29 November 2026
([formal/SPLP/MarketChild.lean](formal/SPLP/MarketChild.lean),
[RankChild.lean](formal/SPLP/RankChild.lean),
[LineChild.lean](formal/SPLP/LineChild.lean)).

[Result 20](#result-20) left two things open: an instance of its specification whose step
is a real child search, and a cheap child whose feedback is right on the two largest slots.
The first is done, with a caveat that removes most of its value; the second was not found,
and one natural class of children is ruled out.

- **A complete scheme with a child** (`marketChild`, `marketChild_strategy`,
  `market_walk_strategy_intVal`, `mUpd_total_le`, `logMean_grow`). Experts are the
  single-slot experts of the library's market, all with the same threshold `τ > 0`; there
  are `2N |V|` of them. A step proposes a minimizer `y` of the market potential, asks one
  label there, runs a child search `C y`, and multiplies each weight by `1 + gain/2` under
  the feedback computed from the child's result. Hypotheses on the child: for every `y`
  and every infeasible `H`, `ChildBrings val H (C y) τ`; and an infeasible hypothesis that
  agrees with a label at a point has a slot of surplus above `τ` there. Then the step is a
  `CompScheme` with `ρ = 1` and `θ = exp(-log(3/2)/(2N))`, and if the child has height at
  most `m` and `θ^n · (number of experts · number of hypotheses) < 1` there is a strategy
  of height at most `(m + 1) n`. The total weight of the market does not grow whatever the
  feedback; the quantity that grows is the geometric mean of the weights of the `|H.S|`
  experts aligned with `H`, by the factor `exp(log(3/2)/|H.S|)` per step. The weights of
  the `CompScheme` are therefore bookkeeping on hypotheses (`some H` carries that geometric
  mean divided by the number of hypotheses); the step itself reads only the `2N |V|` expert
  weights. For integer demands in `[-R, R]`, `τ = 1/2` and the walk of `2R` half steps
  from the origin followed by one label as child: height at most
  `(2R + 2) · 2N(2b + 1)` with `b = a + j + 3 + 2N(j + 3)`, when `R ≤ 2^j` and `N ≤ 2^a`.
- **The caveat, as a theorem** (`child_refutes_of_brings_top`). The two hypotheses on the
  child, taken together for one hypothesis `H`, imply that `H` agrees with no branch of the
  child: the child alone refutes `H`. So every child that fits `marketChild_strategy`
  already solves the problem, the bound above is worse than the `2R` of the walk
  ([result 3](#result-3)), and the theorem is a machine-checked example of the chain
  market, child, feedback, strategy, not a cheaper search. A scheme that gains from its
  children needs thresholds above the level the child reaches, which is what the
  preprint's ladder of thresholds provides.
- **What rank 2 costs** (`FeedbackRank`, `feedbackRank_one_labelChild`,
  `feedbackRank_walk`, `feedbackRank_two_height`, `card_add_one_le_of_refutes_gap`).
  `FeedbackRank val r C y`: on every branch of the child `C` that an infeasible hypothesis
  agrees with, the feedback at the proposal `y` is right on every slot of positive surplus
  that has fewer than `r` slots strictly above it. One label at `y` has rank 1. The
  `2R`-step walk from the origin has every rank at every proposal with integer coordinates
  (`2R + 1` queries). For `R ≥ 1` every child with rank 2 at the proposal `0` satisfies
  `2R ≤ 2^height`: a hypothesis `x_i ≥ a`, `x_i ≤ -b` with `a, b ≥ 1` has both slots
  among its two largest at `0`, no feedback is right on both, so the child must refute it,
  and there are `2R - 1` of them with distinct `a - b`. This is only a logarithmic bound,
  and no larger bound on the number of queries is possible, since halving refutes
  everything in `O(N log R)` queries ([result 21](#result-21)).
- **Ruled out: line searches from the proposal, three coordinates**
  (`lines_not_rank_two`, `lines_not_rank_two_val`, `line_joint`, `labelChild_onLines`).
  For integer demands in `[-R, R]`, `R ≥ 1`, and the proposal `(0, -1, -1)`: no child
  search of any height, adaptive or not, all of whose queries differ from the proposal in
  at most one coordinate, has rank 2 there. Two infeasible hypotheses with demands in
  `{-1, 0, 1}` admit a common answer at every point of the three lines, and need opposite
  feedback on the first coordinate. One proposal and three coordinates only.

- **Ruled out: steps of geometric sizes, two coordinates** (added later on 29 November
  2026; [GeoChild.lean](formal/SPLP/GeoChild.lean): `geoChild`, `geoChild_height`,
  `geo_not_rank_two`, `geoChild_not_rank_two`, `geo_proposals_card`). The child asks a
  label, moves every coordinate by `2^k` half steps in its label direction for
  `k = K, …, 0`, and asks one more label (`K + 2` queries). For two coordinates, `R ≥ 2`,
  every `K` and every integer proposal of the box `[-R, R]²` other than its four corners,
  no child that asks these queries has rank 2 at the proposal, whatever it returns. For
  `R = 2` these are 21 of the 25 integer proposals. A hypothesis with surplus 2 on one
  slot and 1 on both slots of the other coordinate must be refuted by a rank-2 child, and
  this child does not refute it.
- **Ruled out: searches along lines in diagonal directions, three coordinates**
  ([DiagRays.lean](formal/SPLP/DiagRays.lean), [DiagRaysP.lean](formal/SPLP/DiagRaysP.lean),
  [DiagRaysM.lean](formal/SPLP/DiagRaysM.lean), [DiagChild.lean](formal/SPLP/DiagChild.lean):
  `OnDiagLines`, `diag_joint`, `diagLines_not_rank_two`, `labelChild_onDiagLines`). For
  `R ≥ 2` and the proposal `(-1, -2, -2)`: no child search of any height, adaptive or
  not, all of whose queries lie on the 13 lines through the proposal with directions in
  `{-1, 0, 1}³`, has rank 2 there. This contains the coordinate lines of the previous
  item on lines and bisections along rays in the label directions. One proposal only.

Not proved: a cheap child with the rank-2 guarantee, or that none exists; anything about
the four corners in the statement on geometric steps; other proposals in the statement on
diagonal lines; a child that is a halving search over a polynomial family; the preprint's
recursion cut at depth 2 with pairs.

<a id="result-23"></a>
### Result 23. Lower bounds between the walk regime and the logarithmic regime (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/BoxSurvive.lean](formal/SPLP/BoxSurvive.lean),
[SlabLower.lean](formal/SPLP/SlabLower.lean),
[PlanarSurvive.lean](formal/SPLP/PlanarSurvive.lean),
[PlanarLog.lean](formal/SPLP/PlanarLog.lean)).

[Result 19](#result-19) is exact for `2R ≤ N + 1` and [result 17](#result-17) needs
`R ≥ N²(Nk + 1)2^k`. In between the only lower bound was `N + 1`. These are the first
bounds above it. All are for integer demands in `[-R, R]` on `N ≥ 1` coordinates and have
the form "every strategy `S` whose height satisfies the bound in the second column fails
on some hypothesis", under the weak label convention; the versions marked ✓ are also proved
under the preprint's convention (`…_nonneg`).

| Theorem | Hypotheses | Fails if height is at most | Both conventions |
| --- | --- | --- | --- |
| `mid_lower_succ_intVal_misses` | `N + 3 ≤ 2R` | `N + 1` | |
| `mid_lower_log_intVal_misses` | `j + 1 ≤ N`, `2^q + j ≤ 2R` | `j + q` | ✓ |
| `mid_lower_two_log_intVal_misses` | `j + 2 ≤ N`, `2^a + 2^b + j + 1 ≤ 2R` | `j + a + b + 1` | ✓ |
| `mid_lower_slab_intVal_misses` | `h ≤ N`, `h + 1 ≤ t`, `(N + 2) t ≤ 2R + 1` | `N + h` | ✓ |
| `mid_lower_slab_iter_intVal_misses` | `h ≤ N`, `h + 1 ≤ t`, `(N + 2)^m t ≤ 2R` | `m N + h` | |
| `mid_lower_slab_log_intVal_misses` | `j + 1 ≤ N`, `(N + 2)(2^q + j) ≤ 2R + 1` | `N + j + q` | |
| `mid_lower_corner_intVal_misses` | `N ≥ 2`, `2R ≤ N + 3` | `2R - 1` | ✓ |

- **Exactness a little further** (`mid_exact_intVal`, `mid_exact_intVal_nonneg`). For
  `N ≥ 2` and `2R ≤ N + 3` the number of queries is exactly `2R`: the walk of
  [result 3](#result-3) is optimal. Result 19 had `2R ≤ N + 1`.
- **More than `N + 1` everywhere in the open range** (`mid_lower_succ_intVal_misses`): as
  soon as `2R ≥ N + 3`, height `N + 1` is not enough.
- **Fix coordinates, then bisect** (`mid_lower_log_intVal_misses`). With `j = N - 1`:
  height `N - 1 + q` fails when `2^q + N - 1 ≤ 2R`, an additive `log₂(2R - N + 1)` on top
  of `N`. For one coordinate (`j = 0`) this is the bisection bound.
- **Two free coordinates** (`mid_lower_two_log_intVal_misses`, `two_dim_lower_pow_two`).
  With two coordinates left free the four answers act as thresholds on their sum and
  difference, and both can be halved. For two coordinates and `R = 2^k`, `k ≥ 1`: every
  strategy of height at most `2k` fails, so at least `2k + 1` queries are needed, with no
  condition on the size of the range (result 17 gives `2k - 2` only when
  `4(2k + 1)2^k ≤ R`). The upper bound for two coordinates was `3k + 9`
  ([result 21](#result-21)) when this was proved and is now `2k + 3`
  ([result 24](#result-24)).
- **Slabs** (`mid_lower_slab_intVal_misses`, `mid_lower_slab_iter_intVal_misses`). An
  answer keeps, in the farthest coordinate, its `t` farthest points, and costs every other
  interval at most `t` points. With `t = N + 1`: height `2N` fails once
  `(N + 1)(N + 2) ≤ 2R + 1`. Iterated: height `m·N + h` fails once `(N + 2)^m t ≤ 2R`, which
  is of order `N log R / log N`. This is weaker than result 17 by the factor `log N` but
  has no `N²` condition.

The adversaries play on the pinned family of result 17 (hidden centre, labels right only in
the coordinates of greatest error), through a composable invariant: a box of centres
"survives `q` queries" (`MidLower.Survives`, `MidLower.BoxSurvives`, with the steps
`BoxSurvives.freeze`, `MidLower.slab_step`, `MidLower.psurv_square`, `MidLower.psurv_cb`).

- **Exactness up to `2R ≤ N + 6`** (added later on 29 November 2026;
  [PivotGame.lean](formal/SPLP/PivotGame.lean), [CubeCert.lean](formal/SPLP/CubeCert.lean),
  [CubeSeven.lean](formal/SPLP/CubeSeven.lean), [CubeEight.lean](formal/SPLP/CubeEight.lean),
  [CubeNine.lean](formal/SPLP/CubeNine.lean), [MidExactWide.lean](formal/SPLP/MidExactWide.lean):
  `mid_exact_wide_intVal`, `mid_exact_wide_intVal_nonneg`, `MidLower.boxSurvives_wide`,
  `pinned_exact_wide`, `CubeCert.ksurv_cert7`, `CubeCert.ksurv_cert8`,
  `CubeCert.ksurv_cert9`, `CubeCert.check_sound`, `MidLower.ksurv_far_corner`,
  `MidLower.Piv.of_virtual`). For `N ≥ 3` and `2R ≤ N + 6` the number of queries is
  exactly `2R`, under both conventions. More generally a box of centres with at least
  three coordinates of at least `w + 1` points each survives `w` queries whenever
  `w + 1 ≤ u + 6`, `u` the number of such coordinates. For three coordinates this rests on
  three finite statements, that the cubes of side 7, 8 and 9 survive 6, 7 and 8 queries.
  Each is proved by a certificate (a tree of 361, 1485 and 7491 nodes for one corner of
  the cube) that a Boolean test, proved sound once, accepts; the test is evaluated by the
  kernel (`decide +kernel`, no axiom beyond the three standard ones). The adversary
  answers a query from the signs and the order of its distances to a fixed point that is
  not a query.

Not proved: any bound of order `N log(2R/N)` with one bit per query (see
[result 26](#result-26) for what the adversary that tolerates ties gives); exactness of
the walk for `2R ≤ 2N`; any strategy that exploits ties. For one coordinate the exactness
statements do not apply.

<a id="result-24"></a>
### Result 24. Two coordinates in `2k + 3` queries, by an explicit strategy (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/TwoDimStrong.lean](formal/SPLP/TwoDimStrong.lean),
[TwoDimGap.lean](formal/SPLP/TwoDimGap.lean),
[TwoDimFast.lean](formal/SPLP/TwoDimFast.lean)).

For two coordinates the upper bound was `3k + 9` ([result 21](#result-21), halving over a
family, query points not explicit) or `4k + 7` (the explicit strategy of
[result 12](#result-12)), against a lower bound of `2k + 1` ([result 23](#result-23)). The
leading constant is now 2.

- **The bound** (`two_dim_fast_strategy_intVal`, `two_dim_fast_strategy`,
  `two_dim_fast_strategy_intVal_nonneg`). For integer demands in `[-R, R]` on two
  coordinates with `R ≤ 2^k` there is a strategy of height at most `2k + 3` whose result
  meets every demand of every hypothesis that agrees with all answers on its branch. Also
  for any integer-valued demands of absolute value at most `R`, and under the preprint's
  label convention.
- **The window** (`two_dim_window_pow_two`). For `R = 2^k` with `k ≥ 1`: some strategy of
  height at most `2k + 3` solves the problem and no strategy of height at most `2k` does.
- **The strategy is explicit** (`TwoDim.fast`, `TwoDim.fastRefuter`,
  `TwoDim.fastRefuter_height`, `TwoDim.fastRefuter_no_reach`). The state is a rectangle
  for the sum `x₀ + x₁` and the difference `x₀ - x₁`, with sides `2^(k+2)` at the start,
  and four integers. Phase 1 queries the centre of the rectangle: equal labels halve the
  interval of the sum, different labels the interval of the difference, and the side that
  moved remembers the other coordinate of the query. When one interval has become a unit
  gap, phase 2 is a single bisection along the gap, of length one less than the number of
  halvings left for the other interval; which coordinate's label it reads is decided by
  comparing the two remembered integers of the gap's sides. Every query is computed from
  the state with a bounded number of additions, comparisons and halvings.
- **Why one bisection is enough** (`TwoDim.rot_step_strong`, `TwoDim.gapS_first`,
  `TwoDim.gapS_second`, `TwoDim.gapD_first`, `TwoDim.gapD_second`, `TwoDim.fast_init`).
  An answer gives two inequalities on a hypothesis, not one: for the answer `(+, +)` at a
  point with sum `σ` and difference `δ`, and `d` the demand values on the four slots,
  either `σ < d(0,+) - d(1,-)` and `σ + δ < d(0,+) - d(0,-)`, or `σ < d(1,+) - d(0,-)`
  and `σ - δ < d(1,+) - d(1,-)`. The second inequality of each pair says on which side of the query
  the contradicting coordinate lies; the strategy of result 12 did not use it. At a unit
  gap, the two answers recorded at its ends leave one of the two coordinates and an open
  interval for its position that is half as long as counting allows. The invariant of the
  proof (the four recorded answers, an order condition on adjacent sides, and "the last
  query was at the centre") holds at the start for every infeasible hypothesis
  (`TwoDim.fast_init`).

- **Exact values for small ranges** (added later on 29 November 2026;
  [TwoDimSplit.lean](formal/SPLP/TwoDimSplit.lean), [TwoDimExact.lean](formal/SPLP/TwoDimExact.lean),
  [TwoDimSixteen.lean](formal/SPLP/TwoDimSixteen.lean), [TwoDimSix.lean](formal/SPLP/TwoDimSix.lean),
  [TwoDimFive.lean](formal/SPLP/TwoDimFive.lean): `two_dim_exact_three`,
  `two_dim_exact_four`, `two_dim_exact_five`, `two_dim_exact_six`, `two_dim_exact_eight`,
  `two_dim_exact_sixteen`, `two_dim_five_strategy`, `two_dim_six_strategy`,
  `two_dim_lower_five_queries`, `two_dim_lower_six_queries`,
  `two_dim_lower_seven_queries`, `two_dim_lower_eight_queries`). For two coordinates and
  integer demands in `[-R, R]` the number of queries is exactly 6, 7, 7, 8 for
  `R = 3, 4, 5, 6`, exactly 9 for `R = 8` and exactly 11 for `R = 16`, under both
  conventions; with the values 2 and 4 for `R = 1, 2` of [result 23](#result-23) this
  gives 2, 4, 6, 7, 7, 8 for `R = 1, …, 6`. So `2k + 3` is the exact count for `R = 2^k`
  with `k = 2, 3, 4`. The upper bounds for `R = 5` and `R = 6` are two further explicit
  strategies (heights 7 and 8). The lower bounds hold for every larger range as well:
  heights 5, 6, 7, 8 fail for all `R ≥ 3, 4, 6, 8`. They use, besides the pinned
  hypotheses, those with `x_i ≥ l_i + 1`, `x_i ≤ l_i - 1`; in the coordinates sum and
  difference these centres fill a diamond, two sets separated by a line of the sum or of
  the difference that each survive `q` queries survive `q + 1` together
  (`TwoDimSplit.dsurv_split_fst`), and a lower bound is a binary tree of such splits with
  `2^q` nonempty cells, checked by evaluation in Lean.

- **Exact values at every scale** (added 30 November 2026;
  [TwoDimUniform.lean](formal/SPLP/TwoDimUniform.lean), [TwoDimScale.lean](formal/SPLP/TwoDimScale.lean),
  [TwoDimScaledSix.lean](formal/SPLP/TwoDimScaledSix.lean),
  [TwoDimScaledNine.lean](formal/SPLP/TwoDimScaledNine.lean),
  [TwoDimScaledThirteen.lean](formal/SPLP/TwoDimScaledThirteen.lean),
  [TwoDimSeven.lean](formal/SPLP/TwoDimSeven.lean) and their part files).
  - Lower bounds for every range (`two_dim_lower_even`, `two_dim_lower_odd`,
    `TwoDimSplit.dsurv_tri`, `TwoDimSplit.dsurv_lsh`): every strategy of height at most
    `2i + 2` fails when `⌊(5·2^i + 5)/3⌋ ≤ 2R`, and every strategy of height at most
    `2i + 3` fails when `⌊(7·2^i + 5)/3⌋ ≤ 2R`. So heights 5, 6, 7, 8, 9, 10, 11 fail
    from `R = 3, 4, 6, 8, 10, 14, 20` on. The proof is one induction over a class of
    regions of centres (rectangles, two rectangles side by side, right triangles; the
    diamond is four triangles), not a tree per range.
  - Powers of two (`two_dim_exact_pow_two`, `two_dim_exact_below_pow_two`): for every
    `k ≥ 2` the number of queries at `R = 2^k` is exactly `2k + 3`, and the same holds for
    every `R ≤ 2^k` with `⌊(5·2^k + 5)/3⌋ ≤ 2R`.
  - Three further strategies that work at every scale
    (`two_dim_six_scaled_strategy_intVal`, `two_dim_nine_scaled_strategy_intVal`,
    `two_dim_thirteen_scaled_strategy_intVal`): height at most `2j + 8` for
    `R ≤ 6·2^j`, `2j + 9` for `R ≤ 9·2^j`, `2j + 10` for `R ≤ 13·2^j`. With the lower
    bounds (`two_dim_exact_six_scaled`, `two_dim_exact_nine_scaled`,
    `two_dim_exact_thirteen_scaled`): exactly `2j + 8` when
    `⌊(7·2^(j+2) + 5)/3⌋ ≤ 2R` and `R ≤ 6·2^j`; exactly `2j + 9` when
    `⌊(5·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 9·2^j`; exactly `2j + 10` when
    `⌊(7·2^(j+3) + 5)/3⌋ ≤ 2R` and `R ≤ 13·2^j`.
  - `R = 7`: exactly 8 queries (`two_dim_exact_seven`). Its strategy does not scale: for
    `j ≥ 1` every strategy of height at most `2j + 8` fails at `R = 7·2^j`
    (`two_dim_seven_not_scalable`).
  - Together, for small ranges:

    | `R` | 1 | 2 | 3 | 4–5 | 6–7 | 8–9 | 10–13 | 14–18 | 20–26 | 28–36 | 38–52 | 54–72 | 76–104 |
    | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
    | queries, exactly | 2 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |

    Each entry is an instance of the theorems above or of the earlier ones; all hold under
    both conventions.

Not proved here: anything of this kind for three or more coordinates, where the upper
bound stays `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`. The ten values left open by these theorems
below `R = 107`, the gaps of the later octaves, and one formula for every `R` are settled
in [result 30](#result-30).

Correction, 29 November 2026. The addition to [result 21](#result-21) recorded, among
routes that had failed, the reading "bisect the diamond, then search the strip", with the
reason that an adversary answering only on the sum leaves a strip with all crossing
segments. That reason is wrong for bisection at the centre: this result is that strategy
with the second inequality kept, and the theorems above are the proof. The list of failed
routes was later removed from result 21 together with the other remarks that had no
theorem behind them; this correction stays.

<a id="result-25"></a>
### Result 25. Instances fixed in advance: randomization does not beat result 17 (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/FixedRule.lean](formal/SPLP/FixedRule.lean),
[AvgCount.lean](formal/SPLP/AvgCount.lean),
[AvgTieFree.lean](formal/SPLP/AvgTieFree.lean),
[AvgTies.lean](formal/SPLP/AvgTies.lean),
[AvgTiesCount.lean](formal/SPLP/AvgTiesCount.lean),
[AvgLower.lean](formal/SPLP/AvgLower.lean)).

Every lower bound before this one lets the hypothesis depend on the whole strategy. Here
the instance is fixed first, and the statement is a count over a finite family of
instances, which covers randomized strategies by averaging.

- **Runs under a fixed rule** (`Strat.run`, `Strat.Refutes`, `Strat.reaches_run`,
  `Strat.reaches_of_not_refutes`, `Strat.misses_of_not_refutes`). A rule
  `r : ℕ → (ι → ℝ) → (ι → Bool)` answers query number `t` at the point `x` by `r t x`.
  The run of a tree under `r` is a branch of it; it refutes `H` if one of its answers
  disagrees with `H`; if it does not, its result is reached on a branch that agrees with
  `H`.
- **The instances** (`tieRule`, `tieAns`, `tieRule_consistent`,
  `DimLogLower.pinHyp_no_label`). An instance is a pair `(v, ω)`: a centre `v` among the
  `(2R)^N` of the pinned family of result 17 and `h` coin vectors. Query number `t < h` at
  `x` is answered truthfully in the coordinates farthest from the centre; in every other
  coordinate the true direction is flipped by a coin of `ω t`, one coin per class of
  coordinates at equal distance. The answer agrees with the pinned hypothesis at every
  point other than the centre, also in the preprint's convention; at the centre no label
  does.
- **The count** (`card_refutes_le`, `card_fails_ge`,
  `DimLogLower.sum_hitCount_tieAns_le`). For every tree `S` of height at most `h`, the
  number of instances that the run of `S` refutes is at most
  `(2^h - 1)(1 + 2N²h)^N (2^N)^h`, out of `(2R)^N (2^N)^h`. On all others the run is a
  branch agreeing with the instance's hypothesis and its result misses a demand.
- **At the threshold of result 17** (`card_refutes_le_pow`). If `N²(Nk + 1)2^k ≤ R` and
  `h ≤ k·N`, the number `r` of refuted instances satisfies
  `r · 2^(k·N) ≤ (2^h - 1) · (2R)^N (2^N)^h`: a fraction of at most `(2^h - 1)/2^(k·N)`.
- **Mixtures** (`mixture_lower`, `exists_light_instance`). Under the same hypotheses, for
  every finite family of trees of height at most `h` with nonnegative weights there is one
  instance such that the trees refuting it have total weight at most `(2^h - 1)/2^(k·N)`
  times the total weight.
- **The adaptive bound, slightly better** (`dim_log_lower_avg_misses`,
  `dim_log_lower_avg_misses_nonneg`, `exists_unrefuted`). With `N²(Nk + 1)2^k ≤ R`, every
  strategy of height at most `N k` fails, under both conventions;
  [result 17](#result-17) had `N k - 3`. More generally a strategy of height at most `h`
  fails whenever `(2^h - 1)(1 + 2N²h)^N < (2R)^N`.
- **Plain coins, and why ties need care** (`card_refutes_le_tieFree`,
  `card_refutes_le_ties`, `cornerTree_refutes`, `card_refutes_single`). With independent
  coins on all coordinates that are not farthest (`coinRule`), a tree on whose branches a
  later query never has two farthest coordinates from an earlier one (`Strat.TieAtMost 1`)
  refutes at most `(2^h - 1)(2^N)^h` instances, with no loss; at `h = 1` this is attained.
  The condition cannot be dropped: for `R = 1` a tree of height 2 refutes every instance,
  for every `N`.

- **Rules that depend on the point alone** (added later on 29 November 2026;
  [PointTable.lean](formal/SPLP/PointTable.lean), [PointRule.lean](formal/SPLP/PointRule.lean):
  `pointRule`, `pointRule_consistent`, `card_refutes_point_le`, `card_refutes_point_le_pow`,
  `mixture_lower_point`, `card_refutes_point_mul`, `Strat.exists_queries_subset`). An
  instance is a centre `v` and a table `τ` of coin vectors indexed by a finite set `Q` of
  points; its rule answers a query at `x ∈ Q` by `tieAns` with the coins `τ x`, whatever
  the number of the query. For every tree of height at most `h` all of whose queries lie
  in `Q`, at most `(2^h - 1)(1 + 2N²h)^N (2^N)^|Q|` of the `(2R)^N (2^N)^|Q|` instances are
  refuted: the same fraction as above. At the threshold of result 17 the fraction is at
  most `(2^h - 1)/2^(k·N)`, and the mixture statement holds for trees whose queries lie in
  one common `Q`. Every tree has such a `Q`. For a tree that never repeats a query on a
  branch the two counts agree exactly, up to the sizes of the families.
- **The average number of queries** ([AvgQueries.lean](formal/SPLP/AvgQueries.lean),
  [AvgQueriesCoins.lean](formal/SPLP/AvgQueriesCoins.lean): `Strat.queriesUntil`,
  `avg_queries_point_ge`, `mixture_avg_queries_point`, `sum_queriesUntil_point_ge_pow`,
  `avg_queries_tie_ge`, `mixture_avg_queries_tie`, `card_refutes_le_height`).
  `queriesUntil … h` is the number of queries up to and including the first answer that
  disagrees with the hypothesis, capped at `h`; a run that never refutes counts `h`. If
  `N²(Nk + 1)2^k ≤ R`, then for every tree (no condition on its height) the average of
  this number with cap `k·N`, over the family of point tables on any `Q` containing its
  queries, is at least `k·N - 1`; the same for the family indexed by query numbers, and
  for mixtures of trees.
- **The average can be below the adaptive worst case** ([AvgSmall.lean](formal/SPLP/AvgSmall.lean),
  [HalfGrid.lean](formal/SPLP/HalfGrid.lean), [HalfGridCount.lean](formal/SPLP/HalfGridCount.lean):
  `AvgSmall.avg_small`, `avg_below_worst_fin_two`). For two coordinates and `R = 2` an
  explicit tree of height at most 5 refutes every instance of the point family and makes
  exactly `97/32` queries on average, while the adaptive worst case there is exactly 4
  ([result 23](#result-23)). That `97/32` is the least possible average is not proved.

Scope. The statements about averages are for the capped number of queries. The bounds for
point tables are claimed only for trees whose queries lie in the finite set `Q` on which
the table is defined. Nothing here concerns small ranges, where the walk of
[result 3](#result-3) beats `N log₂ R` deterministically, and there is no matching upper
bound on the average. Whether any of this is in the preprint was not checked.

<a id="result-26"></a>
### Result 26. An adversary that tolerates ties (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/TieTwoRank.lean](formal/SPLP/TieTwoRank.lean),
[TieTwoAnswer.lean](formal/SPLP/TieTwoAnswer.lean),
[TieTwoAdversary.lean](formal/SPLP/TieTwoAdversary.lean),
[TieTwoLower.lean](formal/SPLP/TieTwoLower.lean),
[TieManyRank.lean](formal/SPLP/TieManyRank.lean),
[TieManyAnswer.lean](formal/SPLP/TieManyAnswer.lean),
[TieManyAdversary.lean](formal/SPLP/TieManyAdversary.lean),
[TieManyLower.lean](formal/SPLP/TieManyLower.lean),
[DimLogRange.lean](formal/SPLP/DimLogRange.lean),
[GridQueries.lean](formal/SPLP/GridQueries.lean)).

The adversary of [result 17](#result-17) restricts the hidden centres to a tie hyperplane
whenever a query has many tied centres, and needs the range above `N²` for that. The slab
adversary of [result 23](#result-23) works below `N²` but loses a factor `log N`. The
adversary here answers centres with few tied classes directly and restricts only when
many classes are tied. All statements are for integer demands in `[-R, R]` on `N ≥ 1`
coordinates and say that every strategy `S` of height `h` fails on some hypothesis, under
the weak convention; the rows marked ✓ are also proved under the preprint's convention.

| Theorem | Hypotheses on the range | Fails if | Both conventions |
| --- | --- | --- | --- |
| `tie_many_lower_intVal_misses` | `r ≥ 1`, `2N ≤ m`, `8 N^(r+1) ≤ m^r`, `m · 2^k ≤ R` | `(r + 1) h + 1 ≤ k N` | ✓ |
| `tie_many_lower_log_intVal_misses` | `r ≥ 1`, `2N ≤ m`, `8 N^(r+1) ≤ m^r` | `(r + 1) h + 1 ≤ N ⌊log₂ ⌊R/m⌋⌋` | |
| `tie_many_lower_sharp_intVal_misses` | `r ≥ 1`, `(k + 1) N ≤ m`, `4 (k + 1) N^(r+1) ≤ m^r`, `m · 2^k ≤ R` | `r h + 2N + 1 ≤ k N` | |
| `tie_two_lower_intVal_misses` | `2 N³ 4^k ≤ R²` | `3h + 1 ≤ k N` | ✓ |
| `tie_two_lower_log_intVal_misses` | none | `3h + 1 ≤ N ⌊log₄ ⌊R²/(2N³)⌋⌋` | |
| `tie_two_lower_sharp_intVal_misses` | `(k + 1) N³ 4^k ≤ R²` | `2h + N + 2 ≤ k N` | |
| `dim_log_lower_range_intVal_misses` | `N² (k + 1) 2^k ≤ R` | `h + 2N + 1 ≤ k N` | ✓ |

- **What it gives.** With `r` tolerated classes the range only has to exceed a multiple of
  `N^(1+1/r)`, and the bound is `k N/(r + 1)` (or about `k N/r` with the larger
  threshold of the sharp version). So a lower bound of order `N log₂ R` holds for every
  range `R ≥ N^(1+ε)`, with a constant that depends on `ε`. The general statements with
  all parameters are `tie_two_lower_general` and `tie_many_lower_general`.
- **The last row is result 17 with other parameters** (the case `q = k` of
  `dim_log_lower_general`): the range `N²(k + 1)2^k` instead of `N²(Nk + 1)2^k`, for
  about `(k - 2) N` queries instead of `N k - 2`. It is not a new argument.
- **The adversaries** (`TieTwo.adversary`, `TieMany.adversary`,
  `TieTwo.boxSurvives_tieTwo`, `TieMany.boxSurvives_tieMany`), in the composable form of
  result 23. No affine subspace is carried: everything is relative to the current finite
  set `T` of centres. A coordinate is constant on `T`; two coordinates are related if
  their sum or difference is constant on `T`; the degrees of freedom are bounded by the
  size of a set of coordinates to which every non-constant coordinate is related
  (`TieTwo.Spans`). Three cases at a query. Centres with few tied classes: some answer is
  right for a fraction `2^(-r)` of them (`TieTwo.caseTame`, `TieMany.caseTame`). Centres
  with two farthest coordinates that are related but not tied on all of `T`: those of one
  class agree on that class, which costs a factor `N` (`TieMany.cst_doubled`,
  `TieMany.caseDbl`). Centres with `r + 1` farthest coordinates that are pairwise
  unrelated: they fall into `(2N)^(r+1)` types, and the fullest type loses `r` degrees of
  freedom (`TieMany.spans_drop_tuple`, `TieMany.caseWild`).
- **Queries on the half-integer grid are enough for an adversary**
  (`MidLower.points_gridRound`, `MidLower.survives_succ_grid`): to show that a set of
  integer centres survives one more query it suffices to answer queries whose doubled
  coordinates are integers. Auxiliary; no exact value is derived from it.
- **Instances** (`tie_two_lower_fin_256`, `tie_many_lower_fin_big`): 256 coordinates,
  `R = 2²¹`: height 839 fails; `2²⁰` coordinates, `R = 2³³`: height 1 310 719 fails.

Not proved: a bound that pays one bit per query below `N²` (these pay `r` bits per
query); a bound of order `N log(2R/N)`; that these adversaries are optimal. (Exactness of
the walk was later extended to `2R ≤ N + 6` in [result 23](#result-23).)

<a id="result-27"></a>
### Result 27. Three coordinates: an explicit strategy with `2(2k + 3)(k + 4)` queries (new)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/FullHyp.lean](formal/SPLP/FullHyp.lean),
[ThreeDimSteps.lean](formal/SPLP/ThreeDimSteps.lean),
[ThreeDimNested.lean](formal/SPLP/ThreeDimNested.lean),
[ThreeDimLabels.lean](formal/SPLP/ThreeDimLabels.lean)).

[Result 24](#result-24) solved two coordinates with an explicit strategy of `2k + 3`
queries. The aim here was the same for three coordinates with a number of queries linear
in `k`. That was not reached. What is proved:

- **An explicit strategy, quadratic in `k`** (`three_dim_nested_strategy_intVal`,
  `three_dim_nested_strategy`, `ThreeDim.refuter`, `ThreeDim.refuter_height`,
  `ThreeDim.refuter_no_reach`). For integer demands in `[-R, R]` on three coordinates with
  `R ≤ 2^k` there is a strategy of height at most `2(2k + 3)(k + 4)` whose result meets
  every demand of every hypothesis that agrees with all answers on its branch. Its queries
  are given by an explicit recursion: before each query `x` of the two-coordinate tree
  `TwoDim.fastRefuter k`, a bisection of `k + 3` queries on the third coordinate along the
  line through `x`, reading only that coordinate's label; then one query at `x` with the
  third coordinate at the end of the bisection, whose labels on the two outer coordinates
  are passed to the two-coordinate tree. This is run twice, on the pairs of coordinates
  `(0, 1)` and `(1, 2)`, so that one of the two runs contains a contradicting coordinate.
  The state is the state of `TwoDim.fast`, the two integers of the inner bisection and a
  stage. [Result 21](#result-21) has the smaller count `5k + 13` for three coordinates,
  with queries that are minimizers over the whole family of hypotheses.
- **Why the lift is sound** (`ThreeDim.lift`, `ThreeDim.lift_reaches`,
  `ThreeDim.lift_height`, `ThreeDim.fastRefuter_half`). At the end of the inner bisection
  both slots of the third coordinate have surplus at most the largest surplus of the other
  four slots (or at most 0), so the labels of the two outer coordinates agree with the
  hypothesis restricted to those coordinates. The statement holds for every two-coordinate
  tree whose queries have half-integer coordinates.
- **What one answer says, for any number of coordinates** (`Full.step_strong`). If an
  infeasible hypothesis with all slots present and integer demands `d` agrees with the
  answer `z` at `p`, there is a coordinate `i` such that for every coordinate `j`:
  `sgn(z_i) p_i + sgn(z_j) p_j < d(i, z_i) - d(j, ¬z_j)`. For two coordinates this is
  `TwoDim.rot_step_strong`.
- **Why the two-coordinate bisection does not carry over as it is**
  (`ThreeDim.two_of_three`, `ThreeDim.third_claim_fails`). For three coordinates the pair
  claims hold, in one orientation or the other, for at least two of the three pairs of
  coordinates. The third can fail in both orientations: the hypothesis
  `x₀ ≥ 11, x₀ ≤ 9, x₁ ≥ -8, x₁ ≤ -10, x₂ ≥ -8, x₂ ≤ -10` agrees with `(+, +, +)` at the
  origin, and neither claim for the pair `(1, 2)` holds. A strategy that cuts every sum
  and difference the answer names is therefore unsound.
- **A tool** (`Full.strategy_of_refuter`): for any finite set of coordinates, a tree that
  refutes every infeasible hypothesis with all slots present and integer demands at most
  `R` gives a strategy for all hypotheses of the library, of the same height.

Not proved: an explicit strategy for three coordinates with `c·k + c'` queries; that one
of the two runs suffices (which would halve the bound); anything for four or more
coordinates. The same lift from `n` to `n + 1` coordinates would multiply the count by
about `2(k + n + 2)` each time, which is polynomial in `k` for a fixed number of
coordinates and exponential in that number; it is the recursion over coordinates known
for fixed points of contractions in max norm, in this label model.

<a id="result-28"></a>
### Result 28. An explicit strategy for every number of coordinates (new)

Status: Lean theorems. Added on 30 November 2026
([formal/SPLP/NestedLift.lean](formal/SPLP/NestedLift.lean),
[NestedChain.lean](formal/SPLP/NestedChain.lean),
[NestedStrategy.lean](formal/SPLP/NestedStrategy.lean),
[NestedSingle.lean](formal/SPLP/NestedSingle.lean),
[NestedWarmStart.lean](formal/SPLP/NestedWarmStart.lean),
[NestedBlock.lean](formal/SPLP/NestedBlock.lean)).

[Result 27](#result-27) nested one bisection into the two-coordinate strategy to reach
three coordinates. Here the same lift is proved for any finite set of coordinates, and one
chain of lifts suffices.

- **The lift** (`Nested.liftAt`, `Nested.lift_reaches`, `Nested.lift_height`,
  `Nested.endpoint`). Let `T` be a tree whose queries move only the coordinates of a set
  `A`, on the grid of step `1/2^g`, and let `j ∉ A`. `liftAt j g k T` puts in front of
  every query of `T` a bisection of coordinate `j` (`k + g + 2` queries on the grid of
  step `1/2^(g+1)`) and one outer query. Every branch of the lifted tree that agrees with
  a hypothesis on `A ∪ {j}` (integer demands with those on `j` at most `R ≤ 2^k`) gives a
  branch of `T` that agrees with it on `A`. The lifted tree has height at most
  `(height of T)(k + g + 3)`.
- **A strategy for every `N`** (`nested_chain_strategy_intVal`, `nested_chain_strategy`,
  `Nested.singleChain_no_reach`, `Nested.singleChain_height`). For `N = n + 2`
  coordinates and integer demands in `[-R, R]` with `R ≤ 2^k` there is a strategy of
  height at most `(2k + 7) · ∏_{i < n} (k + i + 4)`, that is
  `(2k + 7)(k + 4)(k + 5)⋯(k + N + 1)`. Its queries are given by an explicit recursion.
  For three coordinates: `(2k + 7)(k + 4)` (`three_dim_chain_strategy_intVal`), against
  `2(2k + 3)(k + 4)` in result 27. The count is polynomial in `k` for each fixed `N` and
  grows like `k^(N-1)`; it is not polynomial in `N`.
- **Why one chain suffices** (`TwoDim.cornerFast`, `TwoDim.cornerFast_height`,
  `TwoDim.cornerFast_no_reach`, `TwoDim.fast_pos_no_reach`, `TwoDim.init_or_corner`). The
  two-coordinate tree that first queries the four corners `(±2^k, ±2^k)` and then runs the
  strategy of [result 24](#result-24) has `2k + 7` queries and is strong in this sense: for
  every hypothesis on two coordinates with integer demands at most `R ≤ 2^k`, feasible or
  not, no branch agrees with it while keeping a slot of positive surplus at every query.
  The recorded statements of result 24 contain only differences of demands, so they
  transfer to feasible hypotheses by a shift, provided no corner is feasible.
- **Two other chains** (`nested_strategy_intVal`, `nested_single_strategy_intVal`):
  `⌈N/2⌉` chains over pairs of coordinates give `⌈N/2⌉ (2k + 3)(k + 4)⋯(k + N + 1)`, and
  one chain from a one-query tree gives `(k + 3)(k + 4)⋯(k + N + 2)` for any finite
  nonempty set of coordinates.
- **Ruled out: reusing the inner bracket** (`Nested.warm_start_fails`). Three coordinates,
  the first two with both demands 0 and the third with `x₂ ≥ 1`, `x₂ ≤ 0`; outer points
  `(n, 0)` and `(m, 0)` with `1 ≤ m < n`. The bisection at the first point can end at a
  certified bracket; at the second point every certified bracket lies at least `4(n - m)`
  grid steps lower, and the labels at the old end point are wrong for the hypothesis
  restricted to the first two coordinates. So the bracket cannot be carried from one outer
  query to the next without a new search.
- **What a faster lift needs** (`Nested.CertSearch`, `Nested.liftBy_reaches`,
  `Nested.liftBy_height`, `Nested.bisSearch_cert`). The lift is proved for any inner
  search on a set `B` of new coordinates whose end point is certified, with the bisection
  of one coordinate as the instance. A certified search on two coordinates at once with
  `O(k)` queries would lower the degree in `k` from `N - 1` to `⌈N/2⌉`.

Not proved: a strategy with a number of queries polynomial in `N` and cheap queries (the
open problem of this document); any explicit strategy for three coordinates with fewer
than quadratically many queries in `k`; a certified search on a pair of coordinates; that
the corner queries can be dropped.

<a id="result-30"></a>
### Result 30. Two coordinates: the exact number of queries for every range (new)

Status: Lean theorems. Added on 9 December 2026
([formal/SPLP/TwoDimRef.lean](formal/SPLP/TwoDimRef.lean),
[TwoDimCorner.lean](formal/SPLP/TwoDimCorner.lean),
[TwoDimTriangle.lean](formal/SPLP/TwoDimTriangle.lean),
[TwoDimFormula.lean](formal/SPLP/TwoDimFormula.lean)).

[Result 24](#result-24) had the exact number of queries for two coordinates on most
ranges and left ten values open below `R = 107`, and a narrow gap in every later octave.
The gaps are closed: the lower bounds of result 24 are attained everywhere.

- **The formula** (`twoDimQueries`, `two_dim_exact`, `two_dim_exact_nonneg`,
  `two_dim_window`). Let `i` be the number of binary digits of `⌊(3R - 2)/5⌋`, and let
  `twoDimQueries R` be `2i + 3` if `2R < ⌊(7·2^i + 5)/3⌋` and `2i + 4` otherwise. For
  every `R ≥ 2` and integer demands in `[-R, R]` on two coordinates: some strategy of
  height at most `twoDimQueries R` is correct, and every strategy of smaller height
  fails. Under both conventions. This `i` is the one with
  `⌊(5·2^i + 5)/3⌋ ≤ 2R < ⌊(5·2^(i+1) + 5)/3⌋`.
- **In the windows** (`two_dim_exact_odd`, `two_dim_exact_even`, `two_dim_upper_odd`,
  `two_dim_upper_even`): exactly `2i + 3` queries when
  `⌊(5·2^i + 5)/3⌋ ≤ 2R < ⌊(7·2^i + 5)/3⌋`, and exactly `2i + 4` when
  `⌊(7·2^i + 5)/3⌋ ≤ 2R < ⌊(5·2^(i+1) + 5)/3⌋`. The new part is the upper bounds:
  `2i + 3` queries suffice whenever `2R < ⌊(7·2^i + 5)/3⌋`, and `2i + 4` whenever
  `2R < ⌊(5·2^(i+1) + 5)/3⌋`.
- **Values** (`twoDimQueries_values`, `two_dim_exact_nineteen`,
  `two_dim_exact_twenty_seven`): for `R = 2, …, 20` the number of queries is
  4, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, and the ten values
  left open in result 24 are 11, 12, 13, 14 for `R = 19, 27, 37, 53`, then 15 for
  `R = 73, 74, 75` and 16 for `R = 105, 106, 107`. For `R = 1` the number is 2
  ([result 23](#result-23)).
- **How the upper bound is proved** (`TwoDim.Ref`, `TwoDim.Frame`, `TwoDim.Frame.base`,
  `TwoDim.lev_all`, `TwoDim.ref_odd`, `TwoDim.ref_even`, `TwoDim.fast_no_reach_succ`). The
  strategy is recursive and mirrors the induction of the lower bound: its regions are
  rectangles, strips next to a diagonal and corners, and every leaf is a call of the
  strategy of result 24. A class of hypotheses is "refuted in `b` queries" (`Ref`), and a
  `Frame` packages the four kinds of recorded answers with the rules the recursion needs,
  so that the eight orientations follow from two symmetries without transforming any
  tree. The invariants are inequalities on the recorded answers. The statements say that
  a decision tree exists; it is assembled inside the proofs and is not a named
  definition.

Not proved: anything of this kind for three or more coordinates
([result 31](#result-31) has what is proved there).

<a id="result-31"></a>
### Result 31. Three or more coordinates: how far points can stand for boxes (new)

Status: Lean theorems, and four arguments ruled out by theorems. Added on 9 December 2026;
the statement on surviving points was extended to every hypothesis later the same day
([AliveSubBox.lean](formal/SPLP/AliveSubBox.lean)), and the halving of points and the limit
of the closing step were added after that
([AliveMedian.lean](formal/SPLP/AliveMedian.lean),
[AliveHalvingTree.lean](formal/SPLP/AliveHalvingTree.lean),
[AliveNoConfine.lean](formal/SPLP/AliveNoConfine.lean))
([formal/SPLP/MidWideMin.lean](formal/SPLP/MidWideMin.lean),
[PinnedHalving.lean](formal/SPLP/PinnedHalving.lean),
[FlagHyp.lean](formal/SPLP/FlagHyp.lean),
[NearestPoint.lean](formal/SPLP/NearestPoint.lean),
[TargetHalving.lean](formal/SPLP/TargetHalving.lean),
[SteepCrossing.lean](formal/SPLP/SteepCrossing.lean),
[AliveRegion.lean](formal/SPLP/AliveRegion.lean),
[SteepCrossingWide.lean](formal/SPLP/SteepCrossingWide.lean)).

[Result 30](#result-30) settles two coordinates. For three or more, the upper bound of
[result 21](#result-21) counts all hypotheses, while the lower bounds of results
[17](#result-17), [19](#result-19) and [23](#result-23) are proved on the pinned hypotheses
`DimLogLower.pinHyp`.
This result records what is proved about the relation between the two. Terms: a *full*
hypothesis has all slots present and integer demands `d`; with `h = Full.half d`, half the
largest sum of the two demands of a coordinate, its *box* is the product of the intervals
`[d(j,+) - h, h - d(j,-)]`, the set where its maximum surplus is at most `h`; a coordinate
has *positive length* when its interval does, and is *pinned* otherwise. `pinAt y` is the
hypothesis `x_j ≥ y_j + 1/2`, `x_j ≤ y_j - 1/2` on every coordinate, whose box is the
point `y`. Labels are judged with the weak convention unless stated.

- **A lower bound for every range** (`mid_lower_wide_min_intVal_misses`,
  `mid_lower_wide_min_intVal_misses_nonneg`, `three_dim_lower_nine`). For `N ≥ 3`
  coordinates and integer demands in `[-R, R]`, every strategy of height `h` with
  `h + 1 ≤ 2R` and `h + 1 ≤ N + 6` fails, under both conventions. [Result 23](#result-23)
  had this for `2R ≤ N + 6`. For three coordinates and every `R ≥ 5`: every strategy of
  height at most 8 fails. At `R = 5` the walk of [result 19](#result-19)
  (`walk_strategy_intVal`) has height `2R = 10`.
- **The pinned hypotheses alone are refuted in `N(k + 1) + 2` queries**
  (`pinned_halving_refuter`, `points_halving_refuter`, `pin2Hyp`). For `R ≤ 2^k` and any
  finite set of `N` coordinates there is a tree of height at most `N(k + 1) + 1` such that
  no pinned hypothesis `DimLogLower.pinHyp R v` agrees with all answers of any of its
  branches, and a tree of height at most `N(k + 1) + 2` with the same property for these
  and for the pinned hypotheses with demands `x_i ≥ c_i + 1`, `x_i ≤ c_i - 1` together. The
  tree depends on the family; nothing is claimed about other hypotheses.
- **Branches whose labels have a common target** (`Hyp.pinAt_consistentAtPos`,
  `Full.near`, `Full.near_consistent`, `Full.near_consistent_or`,
  `Full.reaches_pinAt_of_target`, `target_halving_refuter`). If an infeasible full
  hypothesis agrees with every answer of a branch, and every label of the branch points
  (weakly) from its query towards one point `x`, then `pinAt` of the point of its box
  nearest to `x` agrees with every answer of the branch. Hence, for `R ≤ 2^k`, a tree of
  height at most `N(k + 3) + 1` such that no infeasible full hypothesis with demands at
  most `R` agrees with all answers of a branch whose labels all point towards one
  half-integral point of `[-R, R]^N`. This is a statement about those branches only; it
  is not a bound for the search.
- **Ruled out: one point standing for a box, with no condition on the queries**
  (`Full.target_needed`). Two coordinates, the hypothesis `x₀ ≥ 2, x₀ ≤ 0, x₁ ≥ -2, x₁ ≤ 2`
  (box `{1} × [-3, 3]`): it agrees with the answer `(+, +)` at `(0, 3)` and with `(-, -)`
  at `(2, -3)`, and no `pinAt y`, for any real point `y`, agrees with both.
- **Ruled out: the flag of a hypothesis as a cover** (`Full.flat`, `Full.cons_flat_of_top`,
  `Full.cons_flat`, `Full.flag_not_cover`). For a coordinate `i`, `Full.flat d i` pins, at the centre of
  the box, the coordinates whose interval is at most as long as that of `i`. If an
  infeasible `d` agrees with an answer at `p`, so does `flat d i` for the coordinate `i`
  of any slot of `d` of greatest surplus at `p`, when that surplus is positive. But the member changes from answer to
  answer: the hypothesis `x₀ ≥ 1, x₀ ≤ -1, x₁ ≥ -1, x₁ ≤ 1` agrees with `(-, -)` at
  `(-1, 10)` and with `(+, +)` at `(-2, 3)`, and each of the two members of its flag
  disagrees with one of the two answers. So refuting every member of every flag does not
  refute the hypothesis.
- **Queries that are still possible** (`Full.boxDist`, `Full.NoSteep`,
  `Full.exists_point_of_noSteep`, `Full.noSteep_of_alive`, `Full.exists_point_of_alive`,
  `Full.two_dim_exists_point_of_alive`, `Full.alive_instance`). Take a list of answers in
  which every query `b`, as the hypothesis `pinAt b`, agrees with every earlier answer of
  the list, and an infeasible full hypothesis `d` that agrees with all answers of the
  list. If all coordinates of `d` except possibly one are pinned, some point `y` of the
  box of `d` has `pinAt y` in agreement with all answers of the list. On two coordinates
  this covers every infeasible full hypothesis. The proof goes through the absence of a
  *steep crossing*: no coordinate is labelled `+` at a query `a` and `-` at a query `b`
  with `a_j - b_j` at least the sum of the distances of `a` and `b` to the box.
- **The same for every hypothesis** (added later on 9 December 2026:
  `Full.exists_point_of_alive_all`, `Full.three_dim_exists_point_of_alive`,
  `exists_point_of_slotCons`, `SlotCons`, `SlotCons.inter_cube`, `SlotCons.exists_subbox`,
  `pinAt_consistentAtPos_iff`, `Full.slotCons_of_cons`, `Full.two_wide_covered`). The
  assumption on pinned coordinates is not needed: for every finite set of coordinates and
  every infeasible full hypothesis `d`, if `d` agrees with all answers of the list and
  every query of the list, as the hypothesis `pinAt`, agrees with every earlier answer,
  then some point `y` of the box of `d` has `pinAt y` in agreement with all answers. The
  proof is an induction over boxes with real ends: a nonempty box that agrees with an
  answer, cut by a cube of any radius around a point that agrees with that answer, still
  agrees with it (`SlotCons.inter_cube`); the box is cut by a cube around a point next to
  the last query, and all points of the cut box agree with the last answer. For any
  number of coordinates, `pinAt y` agrees with the answer `z` at `p` exactly when for
  some `i` and all `j`: `sgn(z_j)(p_j - y_j) < sgn(z_i)(y_i - p_i)`.
- **The closing step** (`Full.not_cons_of_near`, `Full.refuted_of_small_region`,
  `Full.two_dim_refuted_of_small_region`, `two_dim_pinAt_iff`,
  `Full.small_region_instance`). With the same assumptions on the list and on `d`: if
  every point `y` whose `pinAt y` agrees with all answers of the list lies within less
  than `1/2` of one half-integral point `w` in every coordinate, then `d` does not agree
  with all answers of the list and an answer at `w`. On two coordinates `pinAt y` agrees
  with the answer `z` at `p` exactly when
  `0 < sgn(z₀)(y₀ - p₀) + sgn(z₁)(y₁ - p₁)`. With the item above the assumption on `d`
  falls away (`Full.refuted_of_small_region_all`): the conclusion holds for every
  infeasible full hypothesis on every finite set of coordinates. These statements bound
  no number of queries: they reduce refuting every infeasible full hypothesis to
  shrinking the set of points that are still possible by queries taken from that set.
  Correction, later on 9 December 2026: no tree can shrink that set on all of its
  branches, see "Ruled out: confining the points on every branch" below. The closing
  step applies on a branch where the set is small, and no tree makes every branch such.
- **Queries that are still possible can halve the points** (added later on 9 December
  2026: `exists_alive_halving`, `exists_alive_dominating`, `SlotW`,
  `exists_point_of_slotW`, `alive_halving_tree`, `PickHalves`, `exists_pickHalves`,
  `alive_points_refuter`, `alive_grid_refuter`). Take a list of answers in which every
  query agrees, as a point, with the earlier answers, and a nonempty finite set `A` of
  points that agree with all answers. Then some point `q` that agrees with all answers
  has the property that, whatever label vector is returned at `q`, at most half of the
  points of `A` agree with it. It comes from moving a minimizer of the summed max-norm
  distances into the surviving set: for any point `p` there is a point that agrees with
  all answers and is, in every coordinate, no farther from each `y ∈ A` than the max-norm
  distance from `y` to `p`. Hence, for every finite set `P` of fewer than `2^n` points, a
  tree of height at most `n` in which every query agrees with the earlier answers of its
  branch and no point of `P` agrees with all answers of a branch. For `R ≤ 2^k` on `N`
  coordinates: height at most `N(k + 1) + 2` for the points all of whose coordinates are
  integers of absolute value below `R` together with those all of whose coordinates are
  integers plus `1/2` of absolute value below `R`, and height at most `N(k + 3) + 1` for
  all half-integral points of `[-R, R]^N`. These trees are stated for the hypotheses
  `pinAt y` only; the query is chosen by `Classical.choice` and nothing is claimed about
  its coordinates.
- **Ruled out: confining the points on every branch** (added later on 9 December 2026:
  `no_tree_confines`, `three_dim_no_tree_confines`, `no_branch_small_region`,
  `exists_far_points_branch`, `exists_line_branch`, `linePt_agrees`). Two or more
  coordinates, `R ≥ 1`. Every tree, of any height and with any queries, has a branch and
  two points of `[-R, R]^N` that agree with all answers of the branch and differ by at
  least `2R - 1` in one coordinate. So on that branch the points that agree with all
  answers do not lie within less than `1/2` of one point, and the assumption of the
  closing step fails there for every `w`. The answers are chosen so that every point of
  a line `x_{i₀} + x_{i₁} = s`, other coordinates `0`, agrees with them; all but
  finitely many `s` can be used.
- **A hypothesis that outlives the lattice points of its box** (added later on 9
  December 2026: `Full.segment_outlives_points`, `Full.exists_cons_of_half_lt`,
  `Full.segment_survives_lattice_query`). Three coordinates, the hypothesis
  `x₀ ≥ 1, x₀ ≤ 0, x₁ ≥ 1, x₁ ≤ -1, x₂ ≥ 1, x₂ ≤ -1` (box `[0, 1] × {0} × {0}`), the
  answer `(+, -, -)` at `(1/2, 1/2, 1/2)` and the answer `(-, +, +)` at
  `(1/2, -1/2, -1/2)`: the second query agrees with the first answer, the hypothesis
  agrees with both answers, and no point of its box whose first coordinate is an integer
  agrees with both, while the point `(1/2, 0, 0)` of the box does. After these two
  answers the hypothesis agrees with some answer at every point that agrees with both
  answers and whose coordinates are all integers or all integers plus `1/2`. So the
  tree of `alive_points_refuter`, which refutes exactly the points of those two kinds,
  is not shown to refute this hypothesis, and the instance does not show that a box
  outlives all half-integral points of its box.
- **Ruled out: the same proof with two coordinates of positive length**
  (`Full.two_wide_instance`, `Full.two_wide_not_noSteep`). Three coordinates, the
  hypothesis `x₀ ≥ -3, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 3, x₂ ≥ 1, x₂ ≤ -1` (box
  `[-4, 0] × [1, 4] × {0}`), the answers `(+, +, +)` at `(0, 0, 0)`, `(-, -, -)` at
  `(3, -1, -2)` and `(-, +, -)` at `(-2, 3, 1)`: every query agrees with the earlier
  answers, the hypothesis agrees with all three, and both coordinates of positive length
  have a steep crossing. In this instance the point `(-5/2, 3, 0)` of the box does agree
  with the three answers, so the instance rules out the proof, not the statement; the
  statement is the item "The same for every hypothesis" above.
- **A rule for sub-boxes** (`Full.cons_raise`, `Full.cons_add_const`). If `d ≤ d'` slot by
  slot and at `p` every raised slot stays strictly below some slot of `d`, then `d'`
  agrees with every answer at `p` that `d` agrees with.

Not proved: whether some tree of height `c·k + c'` with `c < 5` on three coordinates
refutes every infeasible full hypothesis with demands at most `R ≤ 2^k`; whether, for
queries on a fixed lattice that agree with the earlier answers, a box that agrees with
all answers contains a point of a fixed finite grid that agrees with all of them (which
would turn `alive_grid_refuter` into such a tree); any strategy for three coordinates with fewer queries than results
[21](#result-21) and [28](#result-28) give; any lower bound for three coordinates beyond
the first item and results [17](#result-17), [23](#result-23) and [26](#result-26); the
number of queries for three coordinates at `R = 5` (9 or 10 by the first item).

<a id="result-3"></a>
### Result 3. The problem is easy in the range of the demands (new)

Status: Lean theorems; the closing paragraph is an interpretation, not a theorem.

Not in the preprint: two elementary algorithms with no experts and no markets
([formal/SPLP/Descent.lean](formal/SPLP/Descent.lean)).

- **Exact labels, `2R` queries** (`lockstep_2R`, `lockstep_meets_demands`). In the model of
  the preprint's price theorem (integer demands in `[-R, R]`, labels correct only at slots of
  maximum surplus): start at the origin and move *every* price by `1/2` in the direction of
  its label. After `2R` queries, and at every later step, the prices meet every demand of
  every consistent hypothesis. Reason: all prices move in lockstep, so all surpluses stay in
  one residue class modulo 1; a slot that is not maximal is a full unit below the maximum and
  cannot overtake it, so the maximum surplus drops by `1/2` per query while it is nonnegative.
  The [scope remark](#scope) of result 1 applies with more force here: the theorem assumes consistency
  at every step, including the steps after the demands are met, and for a hypothesis with a
  pinned coordinate that assumption cannot hold (`lockstep_2R_vacuous_of_pin`), so the
  statement is empty for such hypotheses.
  [formal/SPLP/DescentScope.lean](formal/SPLP/DescentScope.lean) proves the version that
  covers them (`lockstep_2R_pos`): if labels are constrained only while a demand is unmet,
  and only for the first `2R` queries, the point reached after `2R` half-steps meets every
  demand. Later points need not: for the single demand `x ≥ 0` every odd step misses
  (`lockstep_pos_later_fails`), while every even step meets the demands and every later
  step is within `1/2` (`lockstep_2R_pos_later`).
- **Labels with a margin, `n₁ + e₁ - 1` queries** (`descent_meets_demands`,
  `descent_step_decrease`). If labels are correct at every slot within an additive margin
  `G` of the maximum surplus (`Hyp.ConsistentAtMargin`; `G = 0` is the preprint's notion,
  `Hyp.consistentAtMargin_zero`), steps of size `e₁ ≤ G/2` lower the maximum by `e₁` per
  query: `n₁ ≥ B₀/e₁` coarse steps and `e₁ - 1` unit steps suffice, where `B₀` bounds the
  initial surplus. Hypotheses: `e₁` is a positive integer and all surpluses at the starting
  point are integers. The margin assumption cannot hold for a two-sided coordinate narrower
  than the margin (`descent_vacuous_boxH`, for `0 ≤ x ≤ 1`), so this statement is about
  one-sided or wide hypotheses. With the margin requirement imposed only while a demand is
  unmet ([formal/SPLP/DescentScopeMargin.lean](formal/SPLP/DescentScopeMargin.lean)), some
  point among the first `n₁ + 1` meets every demand (`descent_meets_demands_pos`, no
  integrality needed), but no fixed step is guaranteed to (`descent_pos_no_fixed_step`).

- **Starting anywhere, and tracking a sequence of problems**
  ([formal/SPLP/WalkFrom.lean](formal/SPLP/WalkFrom.lean),
  [formal/SPLP/WalkTrack.lean](formal/SPLP/WalkTrack.lean); abstract query model, nothing
  about the cost of a label). The walk pays only for how far its starting prices are from
  meeting the demands. `walkFrom_meets`: from any point `p⁰` at which all surpluses are
  integers and at most `B`, with labels constrained only while a demand is unmet and only
  for the first `2B` queries, the point after exactly `2B` half-steps meets every demand.
  `B` is a one-sided error: demands already met at `p⁰` cost nothing, and `B = 0` needs no
  query. The constant is exact for the walk (`walkFrom_not_met_before`, `walkFrom_2B_sharp`;
  step `2B + 1` can fail, `walkFrom_later_fails`), the output is within `B` of `p⁰`
  (`walkFrom_dist_le`), and the labels cannot signal that the demands are met early
  (`walk_no_early_stop`). For a sequence of hypotheses `H_0, H_1, …` with integer demands,
  as in a family of problems depending on a parameter, `track_demand_increase` continues
  the walk from where the previous stage ended: if `B₀` bounds the surpluses of `H_0` at
  the start and `Δ_t` bounds the increase of every demand from `H_t` to `H_{t+1}` (and the
  surplus of every slot that appears), then after `2 (B₀ + Δ_0 + … + Δ_{t-1})` queries in
  total the current point meets every demand of `H_t`, for every `t`. Demands that decrease
  and slots that disappear cost nothing. For arbitrary deterministic rules only a
  logarithmic lower bound in `B` is proved (`any_rule_lower_bound`), so the linear cost is
  a property of the walk, not of the problem.

What this says about the complexity (an interpretation, not a theorem; no lower bound is
proved here): the price problem is trivial when cost may be linear in `R`, so what the
recursive market buys, including all the exponents above, is the replacement of `R` by
`log R`. For linear programming that is the difference between a
bound depending on the size of the numbers and a strongly polynomial one, so these
algorithms do not replace the market in general (after compression `R` is exponential in
`N`). They do replace it whenever `R` is polynomially bounded: `2R` trivial queries against
`2 r₀ (2N)^46` queries with a market step each.

<a id="result-4"></a>
### Result 4. Range reduction by rounding: what is and is not proved (new)

Status: ruled out for deterministic schemes with cheap phases, by Lean theorems
(`round_phase_lower_bound` and the counterexamples below). The first counterexample given
here was degenerate; the correction of 28 November 2026 is kept below, with the example.

Range reduction would be the largest saving available: for a bounded range the number of
cells is at most the size of the pool, whatever the number of probes.
The statements are in [formal/SPLP/Margin.lean](formal/SPLP/Margin.lean),
[RoundingStrict.lean](formal/SPLP/RoundingStrict.lean),
[RoundingGrid.lean](formal/SPLP/RoundingGrid.lean) and
[RoundingLower.lean](formal/SPLP/RoundingLower.lean).

#### The obstruction (settled on 28 November 2026, with the weaker convention and at positive surplus)

The obstruction is real.

- A non-degenerate counterexample (`single_fail`, `common_oracle_off_line`,
  `onGrid_off_line`, `no_common_label` in `RoundingStrict`): for a grid step `g` and
  `0 < d < g`, the hypotheses `{x₀ ≥ g, x₁ ≥ g + d}` and `{x₀ ≤ -(g + d), x₁ ≤ -g}` share a
  label rule that is consistent with both at every grid point, and their demands rounded
  down to multiples of `g` admit no common label at the origin, where both rounded
  surpluses equal `g > 0`. Already one hypothesis and its own consistent rule suffice: the
  rule's label at the origin is not a label for the rounded hypothesis.
- A lower bound for a phase (`round_phase_lower_bound`, `phase_lower_bound`,
  `label_lower_bound`): if `2^q ≤ g`, then for every deterministic rule that makes `q`
  label queries at real points of its choice and returns a point, there are a hypothesis
  on two coordinates with integer demands in `[g, 2g)` and a label rule consistent with it
  at every real point such that the returned point misses a demand rounded down to
  multiples of `g`, and misses a true demand by at least `g`. So a phase that brings the
  maximum surplus from below `2g` to below `g` cannot cost a number of queries that depends
  only on `N`.
- What does hold at grid points (`RoundingGrid`): exact labels are right on at least one
  rounded maximizer (`Hyp.exists_label_floorTo`); they are valid labels for the rounded
  hypothesis when the rounded maximizer is unique (`Hyp.floorTo_consistentAtPos_of_unique`);
  and demands of the form `g·m + rank`, with ranks at most the number of slots, are
  label-equivalent to the true ones (`Hyp.rankTo_consistentAtPos_iff`). Off the grid these
  fail (`halfGrid_fail`, `rank_offGrid_fail`), and the market's proposals for rounded
  demands lie on the half grid.

Upshot: range reduction with cheap phases is ruled out for deterministic schemes. Not excluded by these theorems: randomized rules, a multi-phase scheme
whose phase cost grows like `log g`, and a scheme that never needs a label at a tie of the
rounded hypothesis.

#### Sufficient conditions: what a margin buys

- **A margin allows rounded demands** (`consistentAt_of_margin_of_round`,
  `surplus_le_of_round_meets`). If labels are correct on every slot within `G` of the
  maximum surplus, they are exact labels for the hypothesis with demands rounded down by up
  to `G`, at every point. Meeting the rounded demands leaves every true surplus at most `G`.
- **Exact labels give a margin, at linear cost** (`lockstep_feedback_margin`). After `n`
  lockstep queries from an integral point `y`, the feedback at `y` is correct on every slot
  within `n/2` of the maximum surplus at `y`.
- **A margin costs no more than a price search of that range**
  (`Hyp.localize_consistentAt`, `Hyp.localize_range`, `Hyp.localize_meets`,
  `feedback_margin_of_localized`). Lower all demands by `τ ≥ 0` and truncate them to the cube
  of radius `r` around `y`. If the surpluses at `y` are below `τ + r`, the result is a
  hypothesis with demands within `r` of `y`, consistent with the original labels after an
  explicit override outside the cube. Any point meeting it yields feedback at `y` that is
  correct on every slot of surplus at least `τ`.

What this says (the theorems give sufficient conditions only; the conclusion about scaling
is informal; after the correction below it was open, and it was settled the same day by the
theorems above): a margin as large as the rounding
suffices for a rounded problem, and the two ways proved here to obtain a margin `G` cost
`2G` exact queries or one price search of range `G`, which would multiply the query count
by the cost of a full price search at every level. The informal obstacle is that all slots
in one rounded level look alike at grid points, while an exact label is guaranteed only for
the single largest one.

#### The first example, and its correction

- **An example where rounding fails, which rests on the zero-surplus convention**
  (`RoundingExample.oracle_consistent`, `RoundingExample.no_common_label`). There are two
  hypotheses on two coordinates and one label rule on the integer points, consistent with
  both, whose demands rounded down to integers require opposite labels at the origin.
  **Correction (28 November 2026).** This was presented here as "with exact labels,
  rounding is impossible". The independent review showed that the example is degenerate: at
  the origin both rounded hypotheses are already met, with surplus exactly zero, and the
  conflict exists only because the convention constrains labels at zero surplus. If labels
  are constrained only at positive surplus, the same rule is consistent with both rounded
  hypotheses at every integer point (reviewer's Lean check; in the library as
  `RoundingExample.origin_meets_hypFloor` and `RoundingExample.oracle_consistentAtPos_floor`,
  [formal/SPLP/RoundingScope.lean](formal/SPLP/RoundingScope.lean)). So the example shows a failure
  in the preprint's model as stated, not an obstruction to rounding in general. The
  obstruction was then established by other examples; see the first subsection.

<a id="result-11"></a>
### Result 11. A hybrid: predicted prices, a verifier, and the search as a fallback (new)

Status: Lean theorems. The verifier and the production of certificates are assumptions of
the theorems.

The formal core of a hybrid algorithm, in the abstract query model
([formal/SPLP/HybridSearch.lean](formal/SPLP/HybridSearch.lean),
[HybridBound.lean](formal/SPLP/HybridBound.lean),
[HybridDoubling.lean](formal/SPLP/HybridDoubling.lean),
[HybridWalk.lean](formal/SPLP/HybridWalk.lean),
[HybridSides.lean](formal/SPLP/HybridSides.lean),
[Dovetail.lean](formal/SPLP/Dovetail.lean)). The picture: some practical method supplies
predicted prices `p⁰`; a verifier can check an answer; a corrector repairs the prediction
at a cost that depends on how wrong it is, and never costs more than the full search.

- **The search from a prediction** (`hybridSearch_correct`, `hybridSearch_height`). Let
  `p⁰` be integral and let `E` bound the surpluses of the hypothesis at `p⁰`, that is, how
  far any demand is unmet there (a one-sided error: demands that are over-met do not
  count). The recursive search of result 1, recentred at `p⁰` with radius `E`, returns
  prices meeting every demand within `Q(N, E) = 2 r₀(E) (2N)^46` label queries, where
  `r₀(E) ≤ 125801 + 10112 · log(1 + (2N)^4 (2E+1)^4 (8N² · 2N(2E+1) + 1))` (`hybridR₀_le`).
  No global range occurs. Labels are assumed consistent only in the weak sense, and the
  relabelling the recentring needs uses only `p⁰`, the query point and `E`.
- **Unknown error: doubling with a verifier** (`hybridDoubling_correct`,
  `hybridDoubling_robust`). The verifier is an assumed decidable predicate `ok` on
  outputs, sound for some notion of acceptable answer and complete in the sense that an
  output meeting the demands passes. Attempts with radii `1, 2, 4, …` stop at the latest
  at the first radius above the true error, after at most
  `(⌈log₂ E⌉ + 1) · Q(N, 2E)` queries, and never more than `(⌈log₂ R⌉ + 1) · Q(N, 2R)`
  for range `R`, whatever the prediction.
- **A cheap first stage** (`hybrid_walk_stops`, `hybrid_correct`, `hybrid_robust`). Run the
  half-step walk of result 3 from `p⁰` for `2B₀` queries first. If the error is at most
  `B₀`, the hybrid stops there after one verification; otherwise the total is at most
  `2B₀` plus the doubling bound.
- **For subspaces** (`hybridSides_correct`, `hybridSides_sound`). The verifier becomes a
  certificate: every side read off the answer comes with a witness. It is sound whatever
  the labels were, because no coordinate is on both sides.
- **Dovetailing** (`Proc.time_dovetail_le`, `Proc.dovetail_right_sharp`). Running two
  procedures alternately and stopping at the first verified output takes at most twice
  the faster one, and the factor two is attained. This is the trivial hybrid: a practical
  solver raced against the strongly polynomial algorithm.

What this does and does not buy. The recentred search costs about `N^46 · log E` queries
against `2E` for the walk, so it is the better corrector only when the error `E` exceeds
roughly `N^46`. For any realistic error the corrector is the walk, and the search is a
worst-case guarantee. Nothing here is about the cost of a label, of a verification or of
the market step inside the search; the verifier and the production of certificates are
assumptions; predictions are integral; and no lower bound is proved. Numerical experiments
on what the engine's predictions look like on real instances are not part of this
repository's public results.

<a id="result-2"></a>
## B. The market step (result 2)

Status: Lean theorems for every named statement. They bound what the market step has to
handle (number of cells, size of the numbers), not the running time of an implementation;
see [Not covered](#not-covered).

The pool of experts is exponentially large in the bit length of the demands, so the market
step can only be run on aggregates. The following is proved for every valid run from the root
(`probe_cost`, [formal/SPLP/Cost.lean](formal/SPLP/Cost.lean); the pieces are in
[Cells.lean](formal/SPLP/Cells.lean), [Arrangement.lean](formal/SPLP/Arrangement.lean),
[Bits.lean](formal/SPLP/Bits.lean), [Eval.lean](formal/SPLP/Eval.lean),
[VertexRun.lean](formal/SPLP/VertexRun.lean)). At every probe, with `t` probes completed
before it:

- **Cells.** For every test point `y'` of the market step, the experts fall into at most
  `(2N)^k (2ND+1) · faceBound(pairs k · Q, k)` cells such that all experts of a cell have
  the same wealth, the same maximizing options at `y'`, and the same gain at `y'` for every
  feedback. Here `Q` is the total number of probes of the run (in the instances, the bound
  `2 r₀ (2N)^e` on it), `pairs k = (k+1 choose 2)` and
  `faceBound n k = ∑_{i ≤ k} 2^i (n choose i) ≤ (2n+1)^k`. The cells are sign classes of
  the `t + 1` probes made so far, and the sharper statement with `t + 1` in place of `Q`
  is proved as well (`probe_cost_k4_local`, `cells_at_every_probe_local`, in
  [formal/SPLP/CellsLocal.lean](formal/SPLP/CellsLocal.lean)).
- **Why that many.** Experts of one group (same slots and pivot) differ only by a point of
  `ℝ^k` (guessed demands relative to the pivot guess); each probe cuts `ℝ^k` by `pairs k`
  hyperplanes; `n` hyperplanes in `ℝ^k` have at most `faceBound n k` faces
  (`card_signVectors_le`, proved by deletion and restriction). The preprint only says the
  number of cells "remains polynomial"; the product of its interval partitions would give
  degree `(k+2 choose 2) = 15` in `t` for arity 4, against degree `k = 4` here.
- **A coarser partition suffices** (`Exec.wealth_agreeMax`): wealth depends only on which
  options were maximizing at each completed probe, not on the full order of the options. No
  better count is proved for this coarser partition.
- **Relative to a node** (`Exec.wealth_factor`, `Exec.cells_relative`,
  `Exec.potential_relative`, exact arithmetic only). At every probe below a node, wealth is
  the node's input wealth times a multiplier that is constant on the cells of the probes
  completed *inside that node*. So the potential is a sum of at most
  `(2N)^k (2ND+1) · faceBound(pairs k · (n+1), k)` terms, `n` the number of probes completed
  inside the node, each a multiplier times a sum over one cell of (input wealth × one affine
  function). This does not yet lower any cost: the input wealth still varies over the cells
  of all earlier probes, so each of those sums is as expensive as before. It also does not
  combine with rounding to significant bits, which is not compatible with factoring out an
  arbitrary input wealth.
- **One evaluation of the potential** (`Phi_eq_cellSum`): at a test point the potential equals
  the sum over cells of (wealth of the cell) × (sum of the cell's bids on its common best
  option − size of the cell × one price term). So an evaluation needs, per cell, its wealth,
  its size and one sum of bids.
- **Wealth can be rounded** (new relative to the preprint). The algorithm stays correct, with
  the same probe counts, if every updated wealth value is rounded down to `p + 1` significant
  bits (`Alg.rnd`; `p = 40` in the instances). Rounding only loses wealth, so total wealth
  still never grows, and the loss enters the analysis exactly like the investment share `c`.
  Then every wealth value is a float `m · 2^j` with `m < 2^41`, lies in `(0, |E|]`, and is at
  least `ρ₀^t · c^l` with `ρ₀ = (1 - 2^-40)(1 - c)(1 - η)` (`Exec.wealth_float`,
  `Exec.wealth_lower`). Its size is 41 bits plus an exponent which, by these two bounds,
  has a number of bits logarithmic in `t`, the depth and `log |E|` (the size of the
  exponent is not itself stated as a theorem). Rounding shortens what is stored and updated. No theorem here bounds the size of an
  exact sum of wealth over many cells; markets cleared for approximate weights are the next
  item.
- **Markets may be cleared approximately** (`price_search_k4_approx_total`,
  `price_search_correct_approx`, `Exec.wealth_approx`, in
  [formal/SPLP/Approx.lean](formal/SPLP/Approx.lean)). A proposal may minimize the potential
  for any nonnegative weights `w'` with `∑ |w' - w| ≤ ζ · ∑ w`, where `w` is the true wealth
  (`approxMarket`). Then the aggregate gain at the proposal is at most `ζ` times the total
  wealth (`approx_gain_le`), total wealth grows by at most a factor `1 + ηζ` per probe, and
  only the condition at the root changes. For arity 4, with the root making `2 r₀` probes
  and `ζ ≥ 2^-12 / (2N)^46` (depending only on `N`, not on the range or the pool), every
  such run meets all demands and makes at most `4 r₀ (2N)^46` label queries; wealth is still
  rounded to 41 bits. `ζ = 0` is the exact case.
  The tolerance can in fact be a constant (`price_search_k4_approx_const_total`,
  `Exec.wealth_approx_level`, `growthAt_zero_le_exp`, in
  [formal/SPLP/ApproxLevel.lean](formal/SPLP/ApproxLevel.lean)): a child node receives only
  the invested share `c` of the wealth and its output is added back, so the growth factor of
  a node of height `h + 1` is `((1 - c)(1 + ηζ) + c · G_h)^r`, and for arity 4,
  `c · r ≈ 0.96 < 1` makes this recursion close. With the same `2 r₀` root probes and the
  same bound `4 r₀ (2N)^46` on label queries, `ζ = 2^-25` suffices, independent of `N`, of
  the range and of the pool. So the weights entering a market step need only a constant
  relative accuracy in total, for instance a common grid of relative mesh
  `2^-25 / (number of cells)`. Not proved: a procedure producing such weights (the theorem
  takes any `w'` within the tolerance), and the cell, bit-size and vertex-proposal results
  are still stated for exactly cleared markets only.
- **The other arities** ([formal/SPLP/ArityConst.lean](formal/SPLP/ArityConst.lean)). The
  constant tolerance needs `c · r < 1`, which holds for all four instances. With the root
  making `2 r₀` probes and at most `4 r₀ (2N)^e` label queries, for approximately cleared
  markets and for the aggregate-gain condition of the next item
  (`price_search_k{3,5,6}_approx_const`, `price_search_k{3,5,6}_gain_const`):

  | Arity | `c · r` | Tolerance | `e` |
  | --- | --- | --- | --- |
  | 3 | 0.924 | `2^-22` | 66 |
  | 4 | 0.960 | `2^-25` | 46 |
  | 5 | 0.815 | `2^-21` | 39 |
  | 6 | 0.322 | `2^-18` | 35 |

  Within this argument the tolerances for arities 3, 5 and 6 cannot be doubled
  (`K3_tolerance_sharp`, `K5_tolerance_sharp`, `K6_tolerance_sharp`).
- **Only the aggregate gain matters** (`price_search_k4_gain_const`, `approxMarket_gain`,
  `gainMarket_of_selection`, in [formal/SPLP/GainMarket.lean](formal/SPLP/GainMarket.lean)).
  The proof uses a proposal `y` only through one property: for every feedback `v`, the
  aggregate gain `∑ w_e · gain(y, v, e)` is at most `ζ` times the total wealth
  (`gainMarket`). Any run whose proposals have this property with `ζ = 2^-25` meets all
  demands within the same query bound; no potential has to be minimized, exactly or
  approximately, and approximately cleared markets are a special case. The property is
  certified by `N` numbers: if each expert's weight is split among its best options at `y`
  and the resulting signed slot masses satisfy `∑_i |m_i| ≤ ζ · (total wealth)`, the proposal
  is admissible. Without ties `m_i` is the wealth betting on slot `(i, +)` minus the wealth
  betting on `(i, -)`.
- **The maximum cannot be factored** (`argmax_factor_const`, in
  [formal/SPLP/ArgmaxFactor.lean](formal/SPLP/ArgmaxFactor.lean)). The factor applied to an
  expert at a probe depends on which of its options is best. A nonvanishing function of the
  index of the maximum of three values that is a product of functions of the three pairwise
  comparisons is constant. The theorem is about three values and an exact product of three
  pairwise factors. For the library's own update factor of an expert on three slots see
  `gain_factor_not_pairwise` under [Ruled out](#ruled-out); nothing is proved about the
  wealth after several probes.
  [formal/SPLP/ArgmaxGeneral.lean](formal/SPLP/ArgmaxGeneral.lean) extends the theorem from
  factors that depend on the Boolean comparisons to factors that depend on the two values
  compared (`argmax_pairwise_general`).
- **What a child must return** ([formal/SPLP/Returns.lean](formal/SPLP/Returns.lean)). The
  cells at a node depend on every probe below it because each child hands back each
  expert's own wealth. Two theorems say how much of that is needed.
  `scalar_return_cannot_pay`: if a child returned the same multiple `G` of every expert's
  input, the charge that a failed child must pay could not be met unless
  `Pm · κ · G ≥ C (ε + λ)`, which for arity 4 means `G > 10⁶`; so returns that forget which
  experts won do not work in this proof. `price_search_k4_thr_const`: the proof does go
  through when the update of an expert is anything between
  `(1 - ep)(1 - c) · w · (1 + η g) · max(1, κ R)` and the exact update, where `R` is the
  child's multiplier for that expert (`Exec.ValidThr`; every run of the earlier kind is one,
  `Exec.validThr_of_validWith`). So an expert's individual return matters only when
  `κ R > 1`, and the experts for which it does hold at most `κ ·` (growth) of the node's
  input wealth, with `κ ≈ 7 · 10^-6` (`Exec.thr_boosted_mass`). Not a reduction of the cell
  count: the boosted experts form a union of cells of the child's arrangement, and after
  boosting they can hold most of the wealth, so they cannot be dropped within the tolerance.
- **Proposals** (`Consts.exists_vertex_run`, `exists_vertex_min`, `halfInt_of_vertex`,
  `bound_of_vertex`). The potential always has a minimizer that is a vertex (no direction
  preserves all ties between options). With integer demands in `[-R, R]`, every vertex is
  half-integral and bounded by `(l + 1) · 2R(N + 1)` at level `l`. So runs exist, against
  every labelling rule, in which each proposal coordinate is one of at most `8DR(N+1) + 1`
  half-integers, whatever the wealth.

Summing the cell bound over all probes of a run (`total_cells_k*`):

| Arity `k` | Cell bound summed over all probes |
| --- | --- |
| 3 | `2 r₀ (24 r₀ + 1)^3 (2ND+1) (2N)^267` |
| 4 | `2 r₀ (40 r₀ + 1)^4 (2ND+1) (2N)^234` |
| 5 | `2 r₀ (60 r₀ + 1)^5 (2ND+1) (2N)^239` |
| 6 | `2 r₀ (84 r₀ + 1)^6 (2ND+1) (2N)^251` |

`D` is the depth of the recursion (the least `D` with `(2N)² < (ρ²/β)^D`, logarithmic in `N`).

<a id="which-arity"></a>
### Which arity

Arity 4. In the table above it has the smallest exponent of `N` and a smaller power of `r₀`
than arities 5 and 6, and arity 3 is worse than all of them. This compares proved upper
bounds, not true costs. With rounded wealth each cell stores numbers of logarithmic size, so
the table is, up to logarithmic factors, also the size of the stored state in bits. (With
exact wealth the stored state would carry one more factor of the number of probes, which
made arities 4 and 5 nearly tie.) This does not yet cover the arithmetic of an exact market
step; see the caveat under "Wealth can be rounded" above.

## C. Subspaces and the label test

<a id="result-9"></a>
### Result 9. The simple walk decides every side of a subspace (new, first result about subspaces)

Status: Lean theorems. The tests and centres are predicates, not procedures; see "What
this does not say" at the end.

Results 1 to 4, 8, 11 and 12 live in the abstract query model. This one connects the simple walk of
result 3 to linear algebra, following Sections 1 and 2 of the preprint
([formal/SPLP/Sides.lean](formal/SPLP/Sides.lean),
[SidesWalk.lean](formal/SPLP/SidesWalk.lean), [SidesTest.lean](formal/SPLP/SidesTest.lean)).

For a subspace `C` of `ℝ^N`, coordinate `i` is on the `+` side if some nonnegative vector
of `C` is positive at `i`, and on the `-` side if such a vector lies in the orthogonal
complement; no coordinate is on both (`not_plusSide_and_minusSide`). At prices `p`,
coordinate `i` is *visible* on the `+` side if some nonnegative `c ∈ C` has scaled entry
`c_i 2^(-p_i)` positive and at least half of each of its scaled entries, and similarly on
the `-` side with `u_i 2^(p_i)`. A label vector is *ideal* at `p` if it is `+` at every
coordinate visible on the `+` side and `-` at every coordinate visible on the `-` side;
this is never contradictory, so ideal labels exist at every `p` (`exists_idealLabel`).

- **Ideal labels are consistent with every witness at once**
  (`Hyp.IsWitness.visPlus`, `IdealLabel.consistentAt_plus`, and the `-` versions). For a
  nonnegative witness `c` and a shift `b`, take the hypothesis with a slot for each
  coordinate in the support of `c` and demand `⌊log₂ c_j⌋ + b`. At any prices, a slot of
  maximum surplus is visible, because the floor loses less than a factor two. This is the
  preprint's "the label is therefore correct at every such maximizer".
- **Main theorem** (`sides_of_ideal_walk`). Let `R ≥ 1` and let the labels be ideal at the
  first `2R` points of the half-step walk from the origin. Then at the point `x` reached
  after `2R` steps: `x_i ≥ 1` for every coordinate with a `+` witness whose positive
  entries are within a factor `2^(R-1)` of each other, and `x_i ≤ -1` for every coordinate
  with such a `-` witness. If every coordinate has such a witness, the sign of `x` is the
  side, for all coordinates at once (`sign_eq_side_of_ideal_walk`). The preprint's Figure 1
  is an instance (`figure1_walk`, `R = 5`).
- **The labels can come from feasibility tests** (`sides_of_exact_test_walk`,
  `sides_of_tolerant_test_walk`). The exact test "the scaled space has a vector with entries
  in `[0, 1]` and `i`-th entry at least `1/2`" passes exactly when `i` is visible
  (`testPlus_iff_visPlus`), so labels read off it are ideal. The same holds for the
  tolerant test with entries in `[-ε, 1]` and threshold `θ ≤ 1/2`, provided
  `(N - 1) ε < θ / 2` (`tolLabel_ideal`). With a larger gap between `ε` and `θ` the
  tolerant labels are correct within a margin (`tolLabel_consistentAtMargin_plus`); the
  walk theorem derived from that is `sides_of_margin_walk`, below.

**Without assumptions on witnesses**
([SidesExist.lean](formal/SPLP/SidesExist.lean), [SidesKappa.lean](formal/SPLP/SidesKappa.lean),
[SidesDual.lean](formal/SPLP/SidesDual.lean), [SidesMinors.lean](formal/SPLP/SidesMinors.lean)).

- Every coordinate has a side (`plusSide_or_minusSide`). This is Farkas' lemma in subspace
  form, proved here without topology, by induction over deleted and contracted coordinates;
  Mathlib has it only for closed cones. A coordinate on a side has a witness that is a
  circuit, a nonzero vector of the subspace with minimal support (`PlusSide.exists_circuit`).
- The *circuit imbalance* `κ(C)` is the largest ratio `|g_j| / |g_k|` between two entries of
  a circuit `g` of `C` (`circuitImbalance`; the set of ratios is finite). Then
  (`sign_eq_side_of_ideal_walk_logb`) with ideal labels, after
  `2 (⌈log₂ κ(C)⌉ + 1)` queries the sign of the walk's point at every coordinate is its
  side, with no hypothesis on witnesses. Only the imbalance of `C` is needed, since
  `κ(orth C) ≤ max(1, κ(C))` (`circuitImbalance_orth_le_max`).
- For the kernel or the row space of an integer matrix whose square submatrices all have
  determinant at most `Δ` in absolute value, `κ ≤ Δ` by Cramer's rule, so
  `2 (⌈log₂ Δ⌉ + 1)` queries suffice (`sign_eq_side_of_ideal_walk_intKer`,
  `sign_eq_side_of_ideal_walk_intRows`). `Δ` is not bounded here in terms of the entries of
  the matrix.

**The versions one would use in practice**
([SidesTol.lean](formal/SPLP/SidesTol.lean), [SidesFrom.lean](formal/SPLP/SidesFrom.lean),
[SidesPredict.lean](formal/SPLP/SidesPredict.lean), [SidesTrack.lean](formal/SPLP/SidesTrack.lean),
[SidesMargin.lean](formal/SPLP/SidesMargin.lean), [SidesExample.lean](formal/SPLP/SidesExample.lean)).

- *At a tolerance* (`sides_at_tolerance`). Call a coordinate `δ`-robustly on a side if it
  has a witness there whose positive entries are all at least `δ` times the largest. With
  `1/δ ≤ 2^(R-1)`, the walk decides every `δ`-robust side in `2R` queries, about
  `2 log₂ (1/δ)`. Coordinates that are on a side only through much smaller entries are
  genuinely undecided (`tolerance_undetermined`: on `span{(t, 1)}` with `t ≤ δ/8`, two
  labellings that are ideal everywhere end with opposite signs at the first coordinate).
- *From predicted prices* (`sides_of_ideal_walk_from`, `plusWitnessAt_of_near`). Starting
  from integral prices `p⁰`, after `2B` queries the sign of `x_i - p⁰_i` is the side of
  every coordinate with a witness whose scaled entries at `p⁰` are within `2^(B-1)` of each
  other. If `p⁰` is within `E` of prices that balance the witness within a factor `2^k`,
  then `B = 2E + k + 1`, so about `4E` queries. The factor is real: `2E` is not enough
  (`prediction_needs_two_E`). Meeting the demands, as opposed to deciding the side, costs
  `2E` (`ideal_walk_near_demands_plus`).
- *Along a family of subspaces* (`sides_track_plus`, from `track_demand_increase`). If the
  entries of the witnesses grow by at most a factor `2^(Δ_t)` from `C_t` to `C_{t+1}`, with
  ideal labels for the current subspace, stage `t + 1` costs exactly `2 Δ_t` queries.
- *Larger steps from the tolerant test* (`sides_of_margin_walk`). When `θ · 2^(2e+1) ≤ 1`
  and `(N - 1) ε < θ²`, the tolerant test's labels are correct within a margin that allows
  steps of size `e`: about `R/e + e` queries instead of `2R`.

**All labels from one analytic centre**
([SidesCut.lean](formal/SPLP/SidesCut.lean), [SidesCentre.lean](formal/SPLP/SidesCentre.lean)).
The preprint's test is run once per coordinate. A single computation suffices.

- *Cuts* (`CutPlus`, `CutMinus`, `idealLabel_of_cuts`). If some vector `v` of the scaled
  space has `v_i` larger than twice the sum of its negative parts, then `i` is not visible
  on the `-` side, so the label `+` is safe there (a statement in the style of Chubanov's
  lemma). A label vector backed by such a cut at every coordinate is ideal.
- *The centre* (`IsCentre`, `exists_isCentre`, `centreLabel_ideal`). For a tolerance `ε`
  with `8 N² ε ≤ 1`, let `y` be the analytic centre of the vectors of the scaled space with
  all entries in `(-ε, 1)`, that is, the point where the gradient of the logarithmic
  barrier is orthogonal to the space. It exists at every price vector, and the labels
  "scaled entry of `y` larger than `2 (N - 1) ε`" are ideal, for all `N` coordinates at
  once. `sides_of_centre_walk` and `exists_centre_walk` plug this into the walk theorem.

- *Approximate centres suffice, and the labels can be checked without trusting the centre*
  ([SidesApproxCentre.lean](formal/SPLP/SidesApproxCentre.lean),
  [SidesCentreWalk.lean](formal/SPLP/SidesCentreWalk.lean),
  [SidesWarmStart.lean](formal/SPLP/SidesWarmStart.lean)). Call `(y, g)` an approximate
  centre pair with parameter `δ` if `y` is in the space with scaled entries in `(-ε, 1)`,
  `g` is in the orthogonal complement, and at every coordinate the barrier gradient differs
  from the scaled `g` by at most `δ` times the sum of the two barrier terms
  (`IsApproxCentrePair`; `δ = 0` is the exact centre, and the usual Hessian-norm proximity
  at most `δ` implies it). If `4 (1 + δ) N² ε ≤ 1 - δ`, the same label rule is ideal
  (`approxCentreLabel_ideal`); for instance `δ = 1/3` with `8 N² ε ≤ 1`. For the exact
  centre this improves the condition to `4 N² ε ≤ 1` (`centreLabel_ideal_four`).
  `idealLabel_of_checks`: for ANY `y` in the space and `g` in the complement, however
  obtained, labels that pass two explicit inequalities per coordinate (`PlusCheck`,
  `MinusCheck`) are ideal; and an approximate centre pair passes them at every coordinate
  (`IsApproxCentrePair.checks`). So an implementation can run any centring heuristic,
  check `2N` inequalities, and either hold ideal labels or know it must continue.
  `sides_of_approxCentre_walk` and `sides_at_tolerance_approxCentre` are the walk theorems
  with such labels.

What this gives and what is not proved. One centring problem replaces `N` feasibility
problems per query, and each label can be checked by an explicit cut. The previous centre,
rescaled, stays feasible and within `2 N log 2` of the optimum in barrier value
(`warmStart_feasible`, `warmStart_gap`). Not proved: how many Newton steps an approximate
centre needs, anything about rounding in the checks (they are exact real inequalities
involving `2^p`), and any running time.

What this does not say. The tests are predicates, not procedures: nothing here bounds the
cost of producing a label, and each test is itself a linear feasibility problem of the same
size. The number of queries is linear in `log κ` (or in the log-range `R`, or in
`log (1/δ)`): a condition-number statement, not a strongly polynomial one, since `κ` is
unbounded for a fixed number of coordinates. Getting the logarithm of that is what the
market of result 1 is for. Whether the ratio bound `2^(R-1)` is sharp is not proved.

<a id="result-13"></a>
### Result 13. Any correct search, run with ideal labels, decides the sides (new)

Status: Lean theorems. This result was added on 29 November 2026 and is transcribed here
from the Lean statements and module docstrings
([formal/SPLP/SidesSearch.lean](formal/SPLP/SidesSearch.lean),
[SidesSearchKappa.lean](formal/SPLP/SidesSearchKappa.lean),
[SidesSearchLabels.lean](formal/SPLP/SidesSearchLabels.lean),
[SidesSearchPredict.lean](formal/SPLP/SidesSearchPredict.lean)).

Result 9 connects only the simple walk to subspaces. This connects the other searches.

- **The bridge** (`sides_of_ideal_strategy`). Let `R ≥ 1` and let `S` be a strategy such
  that every result reached under answers consistent, in the preprint's sense, with a
  hypothesis with integer demands in `[-R, R]` meets all demands of that hypothesis. If `x`
  is a result of `S` on a branch all of whose answers are ideal label vectors of `C` at the
  queried points, then `x_i ≥ 1` for every coordinate with a `+` witness of entry ratio at
  most `2^(R-1)`, and `x_i ≤ -1` for every coordinate with such a `-` witness.
  `sides_of_ideal_strategy_pos` is the same for a strategy whose correctness uses the
  weaker convention.
- **With the circuit imbalance, no hypothesis on witnesses** (`exists_sides_strategy`). For
  every subspace `C`, with `R = ⌈log₂ κ(C)⌉ + 1`, there are a strategy of height at most
  `2 (125801 + 91008 ln (2N) + 50560 ln (2R + 1)) (2N)^46` whose queries and results are
  rational (the arity-4 recursive search, as the strategy of result 8), and a strategy of
  height at most
  `2N (⌈log₂ R⌉ + 3) + 1` (the halving search of result 12). Each has a branch on which
  all answers are ideal, and on every such branch the result `x` has `x_i > 0` exactly when
  `i` is on the `+` side and `x_i < 0` exactly when `i` is on the `-` side. For `κ(C) ≥ 4`
  there is a strategy of the second kind of height at most
  `2N (log₂ log₂ κ(C) + 5) + 1` (`sign_eq_side_of_ideal_halving_loglog`).
- **Integer matrices** (`sign_eq_side_of_ideal_search_intKer`,
  `sign_eq_side_of_ideal_search_intRows`). For the kernel or the row space of an integer
  matrix whose square submatrices have determinant at most `Δ` in absolute value, the
  recursive search with `R = ⌈log₂ Δ⌉ + 1` has the same conclusion.
- **Labels from tests and centres** (`sign_eq_side_of_test_search`,
  `sign_eq_side_of_tol_search`, `sign_eq_side_of_centre_search`). The recursive search has
  a branch whose answers come from the exact test, from the tolerant test, or from an exact
  analytic centre (under the conditions of result 9), and on every such branch the
  conclusion holds.
- **From predicted prices** (`sides_of_ideal_search_near`, `hybridSearch_height_le`). The
  recentred search of result 11 from an integral prediction, with radius `2E + k + 1`, on a
  branch all of whose answers are ideal, separates from the prediction every coordinate
  with a witness balanced within `2^k` at prices within `E` of the prediction. With radius
  `B` it asks at most
  `2 (125801 + 91008 ln (2N) + 50560 ln (2B + 1)) (2N)^46` label vectors on every branch.

What this does not say (from the module docstring of `SidesSearchKappa.lean`). The labels
are assumed ideal at every queried point. Every bound counts label vectors asked on a
branch and nothing else: not the cost of a label, and not the cost of computing the next
query, which for the recursive search is its market step and for the halving strategy is
not a procedure at all (its queries are chosen by choice among minimizers over all
hypotheses still in play). "Doubly logarithmic in `κ`" is a statement about the number of
label queries only; it is not a running time. `R` must be known: nothing here finds it. For
small `R` the walk of result 9 asks fewer queries (a comparison of the bounds, not a
theorem).

<a id="result-14"></a>
### Result 14. From side decisions to exact certificates for a linear program (new)

Status: Lean theorems. Added on 29 November 2026 and transcribed here from the Lean
statements, their module docstrings and the project site
([formal/SPLP/SidesRecover.lean](formal/SPLP/SidesRecover.lean),
[SidesFeasibility.lean](formal/SPLP/SidesFeasibility.lean),
[SidesComplementary.lean](formal/SPLP/SidesComplementary.lean)). The oracle is assumed;
these are existence statements and a recovery procedure relative to an oracle.

The preprint turns side decisions into certificates (its Section 3.2, "Recovering one
circuit").

- **Recovering a circuit** (`recover_circuit`). Fix a coordinate `i` on the `+` side of a
  subspace `C` and a truthful oracle for "is `i` still on the `+` side when these other
  coordinates are forced to zero" (`IsSideOracle`). Go through the other coordinates once,
  forcing each one to zero whenever the oracle still says yes: `N - 1` calls. Then the
  restricted subspace is a line: it contains a vector `c` with `c_i = 1`, all entries
  nonnegative, zero exactly on the coordinates forced to zero, which is a circuit of `C`,
  and every vector `v` of the restricted subspace equals `v_i · c`. `recover_circuit_minus`
  is the same for a coordinate on the `-` side.
- **Feasibility** (`feasible_iff_plusSide`, `infeasible_iff_minusSide`,
  `farkas_support_le`). A system `Ax ≤ b` is feasible exactly when the homogenizing
  coordinate of its slack space is on the `+` side, and infeasible exactly when it is on
  the `-` side. A circuit of the orthogonal complement that is nonzero at the homogenizing
  coordinate is supported on at most `rank A + 1` rows, the preprint's bound for a Farkas
  certificate.
- **The three outcomes** (`lp_trichotomy`). For every real `A`, `b`, `c`, one of the three
  outcomes of the preprint's main theorem exists: a strictly complementary primal-dual
  pair, a feasible point with an improving ray, or a Farkas certificate.

What this does not say. The oracle is assumed, not constructed, and nothing bounds its cost
or the size of the numbers. This is not an algorithm with a running time.

<a id="result-5"></a>
### Result 5. The label test has a margin governed by its tolerance (new, first step outside Theorem 2)

Status: Lean theorems for the two inequalities. No theorem turns them into a margin for the labels of the price search.

In the preprint a label comes from a feasibility test at the queried prices: give `i` the
label `+` if the scaled space has a vector with all entries at least `-ε` and `i`th entry at
least `θ` (its Section 3, with `θ = 1/4`). [formal/SPLP/LabelTest.lean](formal/SPLP/LabelTest.lean)
proves, for the test on the true scaled space:

- `falsePositive_bound`, `falsePositive_bound_max`: if the test passes at `i`, every
  nonnegative vector `u` of the orthogonal complement has scaled entry at `i` at most
  `(N - 1) ε / θ` times its largest scaled entry. A wrong `+` therefore needs the true
  witness to be invisible at `i` by that factor.
- `exact_test_sound`: with `ε = 0` the test is never wrong.

No theorem here turns the ratio bound into a margin for the labels of the price search
(`Hyp.ConsistentAtMargin`), and no test procedure is proved correct, only the inequality.
The preprint runs the test on a calibrated approximation and with compressed demands (its
Sections 4 and 5); nothing is proved here about a margin after those steps.

<a id="result-7"></a>
### Result 7. The precision constants `H`, `P`, `K` can be much smaller (new)

Status: Lean theorems for the named statements (Lemma 3.1 with explicit constants, the
criterion for difference constraints, the determinant fact, the coefficient bound, the
label test at an explicit precision as one theorem, the exact rows of calibration and the
system of Section 4.3 as transcribed from the text). The theorems about Section 4 are
about Lean definitions transcribed from the preprint; their hypotheses are listed at the
end of this section.

`log R` is of order `D⁴ K` (result 6), and `K ≈ (N+1) P` where `P ≈ 10⁴ N²` is the precision
of calibration, fixed in the preprint by `H = 2^(100 N²)`, `ε = H^-10`, `2^-P = H^-100`.
[formal/SPLP/PairTest.lean](formal/SPLP/PairTest.lean) proves the preprint's Lemma 3.1
(opposing slots cannot both pass the label test) with explicit constants: for a convex set of
vectors with entries in `[-ε, 2]` and `Q ≤ q`, at most one slot of each coordinate reaches `θ`
provided `q < ((θ - ε)/2)² - 2ε(N - 1)` (`opposing_slots`); for `θ = 1/4` it is enough that
`ε ≤ 1/(400 N)` and `Q ≤ 1/100` (`opposing_slots_quarter`). So this lemma needs a tolerance
of order `1/N`, not `2^(-1000 N²)`.

[formal/SPLP/DiffConstraints.lean](formal/SPLP/DiffConstraints.lean) proves the fact that
would remove a factor `N` from `K`. A system of difference constraints `p_i - p_j ≤ w_ij` is
feasible exactly when no closed walk with at most `n` vertices has negative weight
(`diff_feasible_iff`, `n` the number of unknowns). Hence, if the weights are integer affine
forms of 1-norm at most `A` in some data, feasibility at data `g` passes to any data `f` on
which every form of norm at most `n · A` that is nonnegative at `g` is nonnegative
(`diff_feasible_of_type`). The preprint's Lemma 4.1, for a general system, needs agreement up
to norm `(n+1) A^(n+1)`.

[formal/SPLP/BlockMinors.lean](formal/SPLP/BlockMinors.lean) proves the determinant fact
for bases that are block-diagonal; for the system of Section 4.3 as transcribed from the text see `commonLift_iff_diff` below. The preprint's inequalities (its Section 4.3) compare two
slots `s = (i, h)`, `t = (i', h')` on the support of one cofactor vector
`c_s = det B0[rows, (T, s)]`, through `h p_i - h' p_i'` with weak inequalities; they are
difference constraints when `h = h'`. For a basis of `C × C⊥` that vanishes off its two
diagonal blocks, a square minor is zero unless it uses as many positive columns as rows of
`C` (`det_eq_zero_of_block_card`), so a cofactor vector cannot be nonzero at a positive and
at a negative slot (`block_minors_one_sided`): `h = h'` always.

[formal/SPLP/Precision.lean](formal/SPLP/Precision.lean) does the same for the precision
`P`, following the preprint's own proof of Theorem 3, which derives a coefficient bound
`3^(j-1)` and then relaxes it to `2^(100 N²)`.

- `coeff_bound`: for rows with pivot entries of magnitude one, zeros at earlier pivots and
  entries at most two (the form calibration produces), a combination of sup norm at most one
  has `j`th coefficient at most `3^j`, rows counted from zero. So `H = 3^(r-1)` serves for
  `r` rows.
- `label_test_sound`: let `B` be within `η` entrywise of rows `B*` on whose span `Q`
  vanishes, and let `δ = r H η`. If `δ ≤ ε ≤ 1/(400 N)` and `δ ≤ 1/(500 N)`, then opposing
  slots never both pass the test at threshold `1/4`, and every combination of `B*` with
  coefficients at most `H`, entries in `[0, 1]` and an entry at least `1/3` makes the test
  pass at that slot. These are the two facts the preprint's "Deciding all coordinates" uses.

**The composition, as one theorem** (added 29 November 2026;
[formal/SPLP/LabelPrecision.lean](formal/SPLP/LabelPrecision.lean): `label_test_composed`,
`label_test_decides`, `label_test_bits`, `labelBits_spec`, `labelEta_log_ceil`,
`labelEta_log_ceil_of_le`, `labelEta_log_lower`, `label_test_needs_Q`,
`label_precision_witness`). Let the exact rows be echelon rows (`EchelonRows`: pivot
entries of absolute value 1, zeros at earlier pivots, entries of absolute value at most 2)
on whose span the form `Q` vanishes, and let the test be run on rows within
`η = 1/(500 · N · r · 3^(r-1))` of them entrywise (`labelEta`), with coefficient bound
`H = 3^(r-1)` and tolerance `ε = 1/(400 N)`. Then opposing slots never both pass at
threshold `1/4`, and every vector of the exact span with entries in `[0, 1]` and an entry
at least `1/3` passes at that slot. `9 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌊(8(r-1) + 4)/5⌋` bits
reach this `η` (`labelBits_spec`), and
`⌈log₂(1/η)⌉ ≤ 1.6 r + log₂ N + log₂ r + 8.4`, at most `1.6 r + 2 log₂ N + 9.4` when
`r ≤ 2N`; from below, `1.5 (r - 1) + log₂ N + log₂ r + 8 ≤ log₂(1/η)`. The preprint sets
`P = 10⁴ N²`. The hypothesis that `Q` vanishes on the span cannot be dropped: with one
echelon row `(1, 1)` known exactly, both slots pass (`label_test_needs_Q`). These are
sufficiency statements for this test, not a claim that fewer bits cannot work.

**The rows of calibration** (added 29 November 2026;
[CalibrationRows.lean](formal/SPLP/CalibrationRows.lean),
[CalibratedLabelTest.lean](formal/SPLP/CalibratedLabelTest.lean),
[CalibrationWitness.lean](formal/SPLP/CalibrationWitness.lean): `calibRows_echelon`,
`calibRows_echelon_of_commonLift`, `pivots_ne_zero`, `calibRows_Q`,
`exists_lift_label_test`, `CalibWitness.applies`). The exact rows that the preprint's
Section 4.4 defines (cofactor vectors scaled by `D(p)`, normalized at the pivot; here
`calibRows`, transcribed from the text) are echelon rows on whose span `Q` vanishes,
whenever the basis is block-diagonal with independent rows and orthogonal sides and the
scaling comes from a solution of the system of Section 4.3. So the composition above
applies to them (`exists_lift_label_test`).

**Section 4.3 as difference constraints** (added 29 November 2026;
[CommonLift.lean](formal/SPLP/CommonLift.lean), [DiffMulti.lean](formal/SPLP/DiffMulti.lean):
`cofactorVec_one_sided`, `commonLift_iff_diff`, `liftF_norm`, `commonLift_transfer`,
`diffFamily_feasible_of_type`, `lift_norm_le_pow`, `preprint_K_ge`). For the system of
Section 4.3 as transcribed (`CommonLift`) and a block-diagonal basis: every cofactor
vector is supported on one side; the system is equivalent to a family of difference
constraints whose right-hand sides, multiplied by `2^E`, are integer forms of 1-norm at
most `(E + 2) 2^E`; so a solution at the proxies `f` gives a solution at any `g` at which
every integer form of 1-norm at most `N (E + 2) 2^E` that is nonnegative at `f` is
nonnegative. `K = E + ⌈log₂(E + 2)⌉ + ⌈log₂ N⌉` satisfies `N (E + 2) 2^E ≤ 2^K`
(`lift_norm_le_pow`), while the preprint's requirement `2^K ≥ (N+1) A^(N+1)` with
`A = (E + 5) 2^E` forces `K ≥ (N + 1)(E + 2)` (`preprint_K_ge`).

**Upstream's variant** ([UpstreamPivotRows.lean](formal/SPLP/UpstreamPivotRows.lean):
`UpstreamPivot.rounded_echelon`, `UpstreamPivot.rounded_coeff_bound`). Upstream's Lean
development does not follow the preprint's Sections 3.2 and 4: it has no paired-slot box
test, no `H` and no common lift, and tests on pivot frames. For a transcription of its
pivot-row specification (file and line of every transcribed definition are in the module
docstring), the rounded rows have pivot entry 1, zeros at earlier pivots and entries of
absolute value at most 1.

**The computed rows, and the chain from the promise of Theorem 4** (added 30 November
2026; [CalibrationAnswer.lean](formal/SPLP/CalibrationAnswer.lean),
[CalibrationAnswerTest.lean](formal/SPLP/CalibrationAnswerTest.lean),
[CompressionPromise.lean](formal/SPLP/CompressionPromise.lean),
[BlockBasis.lean](formal/SPLP/BlockBasis.lean),
[CalibrationPrecisionN.lean](formal/SPLP/CalibrationPrecisionN.lean); witnesses in
[CalibrationAnswerWitness.lean](formal/SPLP/CalibrationAnswerWitness.lean),
[CompressionPromiseWitness.lean](formal/SPLP/CompressionPromiseWitness.lean),
[BlockBasisWitness.lean](formal/SPLP/BlockBasisWitness.lean)). These are theorems about
transcriptions of the preprint's Section 4.4 and of the statement of its Theorem 4.

- **The rows the procedure computes are close to the exact rows** (`CalibAnswer`,
  `calibAnswer_close`, `calib_entry_gap`, `calibAnswer_truncated`). `CalibAnswer`
  transcribes how Section 4.4 computes a row of the answer: zeros are kept, and at each
  supported slot the entry is within a rounding error `e'` of `sgn(d_{j-1} c_s) · 2^(ρ_s(f,p) - ρ_t(f,p))`.
  If the prices solve the system of Section 4.3 at `g`, the pivots maximize `ρ(f, p)`,
  `g` is within `2^-E` of the true logarithms on the minors used, and `E ≥ 2`, then every
  such answer is within `3 · 2^-E + e'` of the exact rows `calibRows`, entrywise. The
  preprint's constants at the same two places are `8e` (its (4.4)) and `9e` (proof of its
  Theorem 3), with `e = 2^-E = e'`; here they are `3e` and `4e`.
- **From sign agreement to the label test** (`calib_answer_label_test`, `calibE`,
  `calibK`, `calibE_eq`, `calibK_spec`). With
  `E = calibE N r = 11 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌊(8(r-1)+4)/5⌋` and
  `K = calibK N r = E + ⌈log₂(E+2)⌉ + ⌈log₂ N⌉`, for a block-diagonal basis with
  independent rows and orthogonal sides: if every integer form of 1-norm at most `2^K`
  that is nonnegative at `f` is nonnegative at `g`, and `g` is within `2^-E` of the true
  logarithms, then there are prices such that for every answer computed with rounding
  error `2^-E` the two facts of the label test hold (`H = 3^(r-1)`, `ε = 1/(400N)`,
  threshold `1/4`). The preprint takes `E = P + 6`.
- **The promise of Theorem 4 as one hypothesis** (`CompressionPromise`,
  `promise_label_test`, `isMinorLog_cofactor`). `CompressionPromise B0 K F f` transcribes
  what the preprint's Theorem 4 promises of the common assignment `f`: rational values
  with a common denominator and numerators at most `F` on the indices of nonzero minors,
  and agreement in sign with some `g` within `2^-K` of the logarithms of the absolute
  minors, on every integer form of 1-norm at most `2^K`. For a block-diagonal basis with
  independent rows and orthogonal sides, the promise with `K ≥ calibK N r` implies the
  conclusion of `calib_answer_label_test` for the answers computed from `f`. The bound
  `F` and the rationality are not used.
- **A block-diagonal basis exists** (`exists_blockBasis`, `finrank_add_finrank_dotPerp`,
  `promise_label_test_of_subspace`, `exists_pivotRule_seq`). For every subspace `C` of
  `ℝ^N` there is a basis of `C × C⊥` on the paired slots with exactly `N` rows that is
  block-diagonal with independent rows and orthogonal sides; `promise_label_test_of_subspace`
  states the chain for such a basis with no hypothesis on the basis. A pivot rule and a
  pivot sequence with the assumed properties exist for every basis and query.
- **The precision in terms of `N`** (`calibK_le`, `calibK_le_linear`, `range_calib_le`,
  `range_calib_ge`). For `r ≤ 2N`: `calibK N r ≤ 17 + 4⌈log₂ N⌉ + ⌊16N/5⌋ ≤ 20 N`, and for
  the transcribed bound `cF` of [result 6](#result-6),
  `4 · cF (Dnew (2N)) (calibK N r) ≤ 2^(12230590464 · N⁹ · ⌈log₂(2N+1)⌉⁴)`.
- Witnesses: `CalibWitness.answer_hypotheses`, `CalibWitness.promise` (two coordinates,
  one row), `BlockWitness.promise`, `BlockWitness.applies` (two coordinates, the basis
  `(1,1|0,0)`, `(0,0|1,-1)` of `C × C⊥`; all its nonzero minors are `±1` and `f = 0`).

What these theorems assume, and do not prove:

- The definitions `cofactorVec`, `CommonLift`, `calibRows`, `CalibAnswer`, `IsMinorLog`,
  `SameLinType`, `CompressionPromise`, `pairedSpace` are transcriptions of the preprint's
  text (Section 3.2; Section 4.1 eq. (4.1) and (4.2); the first paragraph of Section 4.2
  and the statement of Theorem 4; the displayed system of Section 4.3; Section 4.4); the
  passage for each is cited in its docstring. That they are what the preprint means is a
  reading. In `CompressionPromise` the forms are restricted to the indices of nonzero
  minors and the empty minor is left out.
- The promise of the preprint's Theorem 4 is a hypothesis of `promise_label_test`.
  Theorem 4 (online compression) is not proved here, and the promise is shown to hold only
  in the two small witnesses.
- The basis is block-diagonal. For the spaces `W` of the preprint's Sections 7 to 9, slots
  of both sides can occur in one cofactor vector, and the theorems here do not cover that
  case.
- Not proved: that the procedure's arithmetic produces entries within `e'` in polynomial
  bit time; that the exact rows span all of the scaled space; the visibility statement of
  the preprint's Theorem 3; and that the preprint's Section 5 goes through with
  `K = calibK N r` and the smaller constant of result 6. `range_calib_le` is a statement
  about the function `cF`, not about the algorithm.

<a id="result-6"></a>
## D. The compression constant (result 6): `d² log d` instead of `(d+1)^6` (new, the preprint's Section 5)

Status: Lean theorems for the counting argument and for the size of the transcribed bound
(`minors_dissociated_card_lt`, `Dnew_lt_paper`, `le_cF`, `cF_le`). Not proved: that the rest of the preprint's Section 5 goes through with the smaller constant. The size of the transcribed bound in terms of `N` is a theorem (`range_new_le`, `range_new_ge`). Compiled patches: nine patches to upstream's development, described
in [upstream-patches/README.md](upstream-patches/README.md) and summarized at the end of
this section.

The range `R` of the demands is not a property of the linear program. It is the size of the
short substitutes that the preprint's Section 5 computes for the logarithms of the minors
(Frank–Tardos rounding, on demand). That section fixes one constant, `D = (d+1)^6`, as a bound
on the size of a *dissociated* set of minors: one whose log-magnitudes have subset sums
pairwise far apart (its Lemma 5.1). `D` bounds the number of restarts of the price search and
enters every parameter that determines `R`.

[formal/SPLP/Dissociated.lean](formal/SPLP/Dissociated.lean) formalizes the counting argument
of Lemma 5.1 and shows that a much smaller constant suffices.

- `dissociated_count`: for a dissociated family of `D` integer polynomials in `n` variables,
  with individual degrees at most `δ` and coefficient 1-norms at most `L`, evaluated at any
  real point, `2^(2^D) ≤ (2 · 2^D · L^D + 1)^((δ D + 1)^n)`. The proof is the preprint's:
  subset products have magnitudes that more than double in sorted order, so all `2^(2^D)`
  subset sums of subset products are distinct values (`subsetSum_injective_of_sep`), hence
  distinct polynomials, and there are few polynomials of that shape
  (`card_le_of_degreeOf_norm1`).
- `minors_dissociated_card_lt`: every dissociated family of nonzero minors of a real matrix
  with at most `d` rows and `d` columns has fewer than `Dnew d = 12 d² ⌈log₂ (d+1)⌉` members.
  Minors are polynomials with individual degrees at most one and 1-norm at most `d!`
  (`Minors.lean`). `minors_proxy_dissociated_card_lt` is the same statement in the preprint's
  form, with proxies within `η` of the logarithms and tolerance two.
- `Dnew_lt_paper`: `Dnew d < (d+1)^6` for every `d ≥ 1`.

What is and is not new here. The last line of the preprint's own proof already yields
`(7d²+8) log₂ (d+1)`, and the upstream Lean development proves that bound for the number of
restarts (from the counting inequality as a hypothesis). Both nevertheless keep `(d+1)^6` as
the constant in the parameters of Section 5 (upstream: `paperWidth N = (N+1)^6`). The point
made here is that the constant itself can be replaced.

What the constant is worth. [formal/SPLP/RangeBound.lean](formal/SPLP/RangeBound.lean)
transcribes the preprint's formulas for the bound `F` on the substitutes (Lemmas 5.2 and 5.3
and Section 5.4; the range is `R = 4F`) as a function `cF D K` of the constant `D` and the
precision parameter `K`, and proves `D⁴ K ≤ log₂ (cF D K) ≤ 64 D⁴ (K + ⌈log₂ D⌉ + 3)`
(`le_cF`, `cF_le`). So `log R` is of order `D⁴ K`: at least `(d+1)^24 K` with the preprint's
constant (`cF_paper_ge`) and at most `64 (Dnew d)⁴ (K + ⌈log₂ (Dnew d)⌉ + 3)` with the new one
(`cF_new_le`). With `d = 2N` columns and a precision `K ≤ 10⁴ N³` the transcribed bound
satisfies `log₂ R ≤ 339738624 · 10016 · N^11 · ⌈log₂(2N+1)⌉⁴` (`range_new_le_cubic`,
below), and the bound on restarts goes from `(2N+1)^6` to `48 N² ⌈log₂ (2N+1)⌉`.

What these theorems do not prove about the algorithm:

- That the rest of Section 5 goes through with the smaller constant. On my reading it does,
  because `D` is used there only as a bound on the size of dissociated sets (`|I| < D` in
  Lemma 5.2, `m < D` in Sections 5.4 and 5.5) and in the definition of the grid `η`.
- That `cF` is the bound the algorithm needs. It is a transcription of the formulas in the
  text with the largest admissible parameters, not derived from a formalization of
  Lemmas 5.2 to 5.4.
- The value of `K` and the count of queries per side decision.

### The transcribed bound in terms of `N` (Lean theorem, added 29 November 2026)

[formal/SPLP/RangeBoundN.lean](formal/SPLP/RangeBoundN.lean) specializes `le_cF` and
`cF_new_le` to `d = 2N` columns and a precision `K ≤ a·N^j`. With
`L = ⌈log₂(2N + 1)⌉` and the constant `Dnew (2N) = 48 N² L` (`Dnew_two_mul`), for `N ≥ 1`:

- `range_new_ge`: `2^((48 N² L)⁴ · K) ≤ cF (Dnew (2N)) K`.
- `range_new_le`: if `j ≥ 1` and `K ≤ a·N^j`, then
  `4 · cF (Dnew (2N)) K ≤ 2^(339738624 · (a + 16) · N^(8+j) · L⁴)`.
- `range_new_le_cubic` (`K ≤ 10⁴ N³`): exponent `339738624 · 10016 · N^11 · L⁴`;
  `range_new_le_linear` (`K ≤ a·N`): exponent `339738624 · (a + 16) · N⁹ · L⁴`.

These are statements about the function `cF`, the transcription of the formulas of the
preprint's Lemmas 5.2 and 5.3 and Section 5.4. They do not say that `cF` is the bound the
preprint's algorithm needs, that Section 5 goes through with the smaller constant, or what
`K` is.

### In upstream's development: compiled patches

Full description, with one section per patch and the reports:
[upstream-patches/README.md](upstream-patches/README.md). In short, with all nine patches
applied in the order of [upstream-patches/build-full.sh](upstream-patches/build-full.sh),
upstream's top-level theorems `strongly_polynomial_optimization` and
`strongly_polynomial_feasibility` build and depend only on the standard axioms, and:

| Quantity in upstream's development | Upstream | With the patches |
| --- | --- | --- |
| width `paperWidth N` | `(N+1)^6` | `(7N²+8)·Nat.size N + 1`, `Nat.size N = ⌈log₂(N+1)⌉` (`(7N²+8)·N + 1` after the first eight patches) |
| bit bound of the compressed values, as a function of `N` | `onlineMinorBitFormula`, a polynomial of degree 48 | `minorBits N = 6w⁴ + (33N+154)w³ + (198N+785)w² + (405N+1503)w + 249N + 895` at the width `w` above (degree 12 after the first eight patches) |
| radius `paperRadius N` | `100 (N+1)³` | `6N + 16` |
| probes per node of its price search | `2^600 + 1` | `2^77 + 1` |
| `recursive_query_bound`, `x = N + size R + 1` | `x^1510` | `x^188` |
| range of the price search in the program behind `strongly_polynomial_feasibility` | `2^(1 + B.eval n)`, `B` of degree at least 1260 | `2^(1 + 1439145·n⁹ + 3343)`, recorded by `strongly_polynomial_feasibility_log_price_range` (after the first eight patches: exponent `1 + onlineMinorBitPolynomial.eval n` of degree 12, recorded by `strongly_polynomial_feasibility_price_range`) |

What the table does not say:

- Upstream's top-level statements are existential in their polynomials and mention none of
  these quantities. An improvement is visible only where a theorem records it.
- The eighth patch (moment) changes upstream's algorithm (its scoring procedure, including
  the program on its machine model), not only its analysis. So does the ninth (logwidth):
  the width at which commitments are computed, and the program that computes it.
- The ninth patch's range exponent `1439145·n⁹ + 3343` is not below the degree-12 exponent
  of the first eight patches for every `n`: it is smaller from `n = 5` on
  (`logMinorBitPolynomial_le`), equal at `n = 0, 1`, and larger at `n = 2, 3, 4`
  (`logMinorBitPolynomial_gt`). The exact bound `minorBits` it over-estimates is never
  above the old polynomial (`minorBits_le_polynomial`).
- The radius patch weakens the interface of upstream's compression theorem (it promises
  agreement only to the smaller radius). The w8 and rows patches each add a field to a
  hypothesis structure (`ValidEpochCommit`, `GoodRequestRows`), so theorems that assume it
  assume more, and three theorems gained a hypothesis or parameters. The top-level
  statements are unchanged.
- There is no record of the range for `strongly_polynomial_optimization`, and the overall
  running-time polynomial, which upstream leaves existential, is still dominated by clocks.
- No theorem here relates upstream's formal search, with its own constants, to the preprint's recursion. Result 1 is about the preprint's recursion.

**Correction (28 November 2026).** An earlier version of this section presented two
definitions of upstream's accounting, the range `2^(1 + onlineMinorBitFormula n)` of
`initializeOnlineEpoch` and the query clock `subspaceQueryClock n`, as the range and clock
of upstream's algorithm. They are not what its top-level theorems use: neither definition
has a consumer outside its own file. Before the range patch, the procedure behind
`strongly_polynomial_optimization` ran the price search with a range far larger than the
compression theorem's bound, and none of the reductions of the bit formula reached it. The
range patch fixes this for the feasibility theorem. The full text of the correction is in
[upstream-patches/README.md](upstream-patches/README.md#correction-price-range).

<a id="result-10"></a>
## E. A result that borrows an idea: reweighting with predicted and tracked weights (result 10)

Status: Lean theorems, for the deterministic core only. Novelty is not established.

This result is not about the preprint's algorithm. It takes one idea from it (weights on
hypotheses, where the weight of a correct one grows while the total grows slowly) and
applies it to a classical method for linear programs with many more constraints than
variables: sample constraints with probability proportional to weights, solve the small
problem, double the weights of the constraints its solution violates (Clarkson's
iterative reweighting). **Novelty is not established.** The argument is the standard
potential argument with a prior, and the tracking version is the fixed-share idea from
online learning; this may well be folklore. What is here is a machine-checked statement
with explicit constants ([formal/SPLP/Reweight.lean](formal/SPLP/Reweight.lean),
[ReweightConst.lean](formal/SPLP/ReweightConst.lean),
[ReweightTrack.lean](formal/SPLP/ReweightTrack.lean),
[ReweightFixedShare.lean](formal/SPLP/ReweightFixedShare.lean),
[ReweightTrackFalse.lean](formal/SPLP/ReweightTrackFalse.lean),
[ReweightLPType.lean](formal/SPLP/ReweightLPType.lean)).

Setting: a finite set `H` of constraints with positive initial weights `w₀`, a set `B` of
`d` constraints (an optimal basis), and rounds in which a set `V_t` has its weights
doubled. A round counts if it is *light* (`w(V_t) ≤ ρ · W`) and *hits* the basis
(`V_t ∩ B ≠ ∅`).

- `reweight_rounds`: the number `T` of such rounds satisfies
  `T · (log 2 − d · log(1 + ρ)) ≤ ∑_{h ∈ B} log(W₀ / (d · w₀(h)))`. With `q = w₀ / W₀` the
  right-hand side is `d` times the Kullback–Leibler divergence from the uniform
  distribution on `B` to `q` (`sum_log_eq_kl`, as an explicit sum).
- Constants: `T ≤ 2.78 · Φ` for `ρ = 1/(3d)` and `T ≤ 2.13 · Φ` for Clarkson's
  `ρ = 2/(9d − 1)`, where `Φ` is that right-hand side (`reweight_rounds_third`,
  `reweight_rounds_clarkson`).
- Uniform weights on `n` constraints give the classical `C · d · log(n/d)`. *Predictions*:
  if every constraint of the basis has initial weight at least `1/(c·d)` of the total, then
  `T ≤ C · d · log c`, independent of the number of constraints.
- *Tracking a sequence of problems* (`track_fixed_share`,
  `track_uniform_fixed_share_third`): let the basis in force change over time, and after
  each change mix a share `1/(d+1)` of uniform weight back in. Then from uniform weights
  `T ≤ 2.78 · (d · log(n/d) + S + K · log(n(d+1)))`, with `S` the number of changes and
  `K` the total number of constraints entering a basis. Without the mixing step the
  natural bound, charging an entering constraint its initial weight, is false
  (`initial_weight_candidate_false`, a counterexample with 6 constraints).
- The hitting hypothesis is justified abstractly (`LPType.exists_basis_violator`): for a
  monotone, local objective on sets of constraints with optimal basis `B`, if the optimum
  of a sample differs from the global one, some constraint of `B` violates it.

What this does not say. It is the deterministic core only: that a random sample makes a
round light with constant probability (the sampling lemma), the expected running time, and linear programming itself are not proved here; "light" is a hypothesis. The constants are
those of this argument, not lower bounds.

<a id="result-8"></a>
## F. The search as one strategy, and the bridge to upstream's query model (result 8, new)

Status: Lean theorems, in this library and, for the last statement, under upstream's
toolchain against upstream's own definitions. The tree is shown to exist and to be short in
the query model only.

Results 1 and 2 are relational: every valid run is correct and short, and valid runs exist.
[formal/SPLP/Strategy.lean](formal/SPLP/Strategy.lean) turns the search into a single
adaptive strategy, a tree whose next query depends only on the answers so far. Proposals
are chosen canonically (a vertex minimizer), and every branch of the program is shown to be
a valid run (`prog_spec`). `exists_strategy_k4`: for integer demands there is a strategy of
height at most `2 r₀ (2N)^46` whose queried points and output are rational and whose output
meets all demands of every hypothesis consistent with the answers on its branch.

Upstream's development states its price search (their Theorem 1.3) in a small model
(`PriceGame/Model.lean`): a query asks for the label of one coordinate at a rational price
vector; a hidden instance has a sign, an active set and costs in `[0, R]`; a reply is
constrained only when the coordinate is active and minimizes cost plus signed price; a
strategy tree must output the sign, and its height counts queries.
[formal/SPLP/UpstreamModel.lean](formal/SPLP/UpstreamModel.lean) proves, for a verbatim copy
of those definitions, that there is one tree, correct for every hidden instance, of height
at most `N · 2 r₀ (2N)^46` (`exists_tree`), and with the root probes made explicit
(`exists_tree_explicit`)

    height ≤ N · 2 · (186473 + 70784 ln N + 50560 ln (R + 2)) · (2N)^46.

Each label vector of the search costs `N` single-coordinate queries, the demands are
`R + 1 - cost`, and the answer is the sign of the returned price at the anchor.

The same theorem is proved against upstream's actual definitions, under upstream's
toolchain: [upstream-patches/port/SPLPUpstream/Tree.lean](upstream-patches/port/SPLPUpstream/Tree.lean)
imports upstream's unchanged `PriceGame/Model.lean` and this library, and proves
`SPLPUpstream.exists_tree_explicit` for `OAI.Optimization.LinearProgramming.PriceGame.Tree`
and `Tree.Correct`, with standard axioms only
([upstream-patches/port/build-port.sh](upstream-patches/port/build-port.sh)). The whole
library in `formal/` now uses that toolchain itself.

For comparison, upstream's own strategy in that model has the bound `x^1510` with
`x = N + size R + 1` (`recursive_query_bound`; after the patches of result 6, `x^989`, then
`x^284`, then `x^188`, the last with a change to upstream's scoring procedure; see
[upstream-patches/README.md](upstream-patches/README.md)). Here the
dependence on `R` is logarithmic and the degree in `N` is 47, up to the logarithm.

What this does not do. Upstream's end-to-end theorem runs its own strategy on its machine
model and accounts for the cost of every step. The tree here is only shown to exist and to be
short in the query model: its proposals are chosen by `Classical.choose`, so nothing is
proved about the cost of computing them (that is the market-step cost of result 2), and it
is not connected to upstream's machine-model layer.

<a id="result-16"></a>
## G. Contractions in max norm (result 16): any correct search finds the fixed point (new, the preprint's Section 8 in the query model)

Status: Lean theorems. Added on 29 November 2026
([formal/SPLP/Contraction.lean](formal/SPLP/Contraction.lean),
[ContractionCube.lean](formal/SPLP/ContractionCube.lean),
[ContractionBounds.lean](formal/SPLP/ContractionBounds.lean),
[ContractionGame.lean](formal/SPLP/ContractionGame.lean)).

Section 8 of the preprint (its Theorem 8) reduces the approximation of the fixed point `v` of
a contraction in the max norm to the price problem: at a price vector `p` the point is
`x = δp`, and the labels are the signs of `f(x) - x`. This is that reduction as a theorem
about an arbitrary strategy, like results 13 and 14 for linear programming. The metric on
`ι → ℝ` is Mathlib's, which is the max norm. What is counted is label vectors, one
evaluation of the map each; nothing is said about bits or about the cost of computing a
query point.

- **The reduction** (`fixHyp_consistentAt`, `contraction_of_strategy`,
  `contraction_of_strategy_pos`, `contraction_of_strategy_trace`, `contraction_run`). Let
  `f` contract towards `v`: `dist (f x) v ≤ (1 - γ) dist x v` for all `x`, with
  `0 ≤ γ ≤ 1` and `|v i| ≤ 1` (a `(1 - γ)`-Lipschitz map with fixed point `v` satisfies
  this). Let `ε ≥ 0`, `δ > 0`, `1 + ε/2 ≤ δR` and `η + (1 - γ)δ < γε/2`. Call a label vector
  admissible at `p` if it is `+` in every coordinate where `f(δp) - δp > η` and `-` where
  it is `< -η`; the other coordinates are arbitrary (`SignLabel`). Then the hypothesis with
  demands `⌊(h·v_i - ε/2)/δ⌋` on both slots of every coordinate is consistent with every
  admissible label vector at every point, under the preprint's convention and hence under
  the weaker one. So for any strategy that is correct for integer demands in `[-R, R]`,
  every result `x` of a branch whose answers are admissible satisfies
  `dist (δ x) v < ε/2 + δ`, after at most as many label vectors as the height of the
  strategy. The signs of `g(δp) - δp`, for any `g` within `η` of `f`, are admissible
  (`signLabel_of_approx`), and following the strategy with them gives such a branch.
- **Explicit counts for `γ = 1/2^b` and target `1/2^k`**
  ([ContractionBounds.lean](formal/SPLP/ContractionBounds.lean)). `N` is the number of
  coordinates.

  | Strategy | Label vectors at most | Theorem |
  | --- | --- | --- |
  | halving (result 12), the preprint's constants `δ = 1/2^(b+k+4)`, `R = 2^(b+k+5)` | `2N(b + k + 8) + 1` | `contraction_halving` |
  | halving, `δ = 1/2^(b+k+1)`, labels right above `1/2^(b+k+2)` | `2N(b + k + 5) + 1` | `contraction_halving_tight` |
  | any rule that keeps at most `3/4` (result 15) | `5N(b + k + 8) + 1` | `contraction_of_shrinks` |
  | two coordinates (result 12) | `4(b + k) + 27` | `contraction_two_dim` |
  | the recursive search of result 1 | `2 r₀ (2N)^46`, at most `2(125801 + 91008 ln(2N) + 50560 (b + k + 7) ln 2)(2N)^46` | `contraction_search`, `contraction_search_height_le` |

  With the preprint's constants the labels have to be right only where `|f(x) - x|`
  exceeds `7δ` (`consts_preprint`); the preprint's oracle accounting delivers them above
  `2δ`. Its constants check as written; the second row shows they are not tight.
- **On the cube, with existence of the fixed point** (`exists_unique_fixedPoint_cube`,
  `contraction_cube_of_strategy`, `theorem8_halving`, `theorem8_halving_run`). For a
  self-map of `[-1, 1]^N` that is `(1 - 1/2^b)`-Lipschitz on the cube, the fixed point
  exists and is unique; with labels from `f ∘ clip`, the clipped result of the halving
  strategy, and every point within `δ/2` of it, is within `1/2^k` of the fixed point. As a
  run: with any `g` within `7δ` of `f ∘ clip`, at most `2N(b + k + 8) + 1` evaluations of
  `g`.
- **Nonexpansive maps** (`residual_of_strategy`, `residual_halving`). For a nonexpansive
  self-map of the cube, running the same search on `(1 - 1/2^(k+1)) f` returns a point with
  `dist x (f x) < 1/2^k` after at most `2N(2k + 11) + 1` label vectors.
- **Discounted deterministic games** (`DGame.dist_op_le`, `DGame.exists_unique_fixedPoint`,
  `game_value_halving`). The operator of a two-player game on a finite graph (maximum or
  minimum over the actions at a vertex of reward plus `β` times the value at the target) is
  `β`-Lipschitz in the max norm. For discount `1 - 1/2^b` and rewards of absolute value at
  most `1/2^b`, its fixed point exists, is unique, lies in the cube, and is approximated to
  `1/2^k` with at most `2N(b + k + 8) + 1` label vectors.
- **The fixed point is the value of the game** (added later on 29 November 2026;
  [GameValue.lean](formal/SPLP/GameValue.lean),
  [GameValuePlays.lean](formal/SPLP/GameValuePlays.lean),
  [GameValueSearch.lean](formal/SPLP/GameValueSearch.lean)). A play is any infinite sequence
  of available moves, and its payoff is the discounted sum of its rewards. Call `v` the
  value if there are positional strategies `σ` for the maximizer and `τ` for the minimizer
  such that every play that follows `σ` at the maximizer's vertices pays at least `v` at
  its start, and every play that follows `τ` at the minimizer's vertices pays at most that
  (`DGame.IsValue`; the opponent's moves are arbitrary, so history-dependent opponents are
  covered, and `DGame.exists_optimal_history` states it for strategies that are functions of
  the history). For `0 ≤ β < 1` on a finite graph, `v` is the value exactly when it is the
  fixed point of the operator, and exactly one value exists (`DGame.isValue_iff_fixedPoint`,
  `DGame.existsUnique_isValue`); positional strategies that are greedy for `v` are optimal
  (`DGame.exists_optimal_positional`). A strategy that is greedy for a vector within `ε` of
  the value secures the value up to `2βε/(1 - β)` against any opponent
  (`DGame.le_playPayoff_of_greedyMax`, `DGame.playPayoff_le_of_greedyMin`). Combined with
  the search (`game_value_halving_isValue`): for discount `1 - 1/2^b` and rewards of
  absolute value at most `1/2^b`, at most `2N(b + k + 8) + 1` label vectors give a point
  within `1/2^k` of the value, and strategies greedy for that point secure the value up to
  `2^(b+1)/2^k`, which says something only for `k > b + 1`. Two instances with their values
  computed: `exGame_isValue`, and `exGame₂_isValue` where the players interact (value
  `(1/3, -1/3)` at discount `1/2`). The value theorem for these games is classical; new
  here is its formalization and the link to the search. Strategies are deterministic;
  nothing is proved about randomized strategies or expectations.
- **A non-degenerate instance** (`exMap_lipschitz`, `exMap_fixed`, `exMap_approx`): the map
  `(x₀, x₁) ↦ ((x₁ + 1)/2, x₀/2)` with fixed point `(2/3, 1/3)`; a branch exists and every
  admissible branch of the two-coordinate strategy, of at most `4k + 31` queries, ends
  within `1/2^k`.

What is and is not new. A bound of order `n log(1/ε)` evaluations for max-norm contractions
is known: the preprint attributes it to Chen, Li and Yannakakis, and its own Theorem 8 is
the reduction formalized here. New here: the Lean proof; the statement for an arbitrary
correct strategy with every constant; that it needs only contraction towards the fixed
point and only signs, with all signs below the threshold adversarial; and the smaller
constants of the second row (a constant, not a structural change).

Not covered. The preprint's Theorem 8 is a statement about bit time; here only label
vectors are counted, and the halving strategy's query points are not computed (results 12
and 15). The preprint's rounding of the query point is proved as a lemma
(`signLabel_of_rounded`: labels with `η = 3δ/2`) but is not composed into the final
statements. Its Corollary 9 (exact fixed points of rational circuits) is not proved here.
In the game statements the greedy strategies are shown to exist, not computed. In the row for result 1, the search is correct under
the preprint's convention, and the hypothesis used here has room in every coordinate, so
the restriction of the [scope section](#scope) does not bite.

<a id="result-29"></a>
### Result 29. Contractions: explicit counts, realizable sign answers, lower bounds (new)

Status: Lean theorems. Added on 9 December 2026
([formal/SPLP/ContractionExplicit.lean](formal/SPLP/ContractionExplicit.lean),
[GameValueExplicit.lean](formal/SPLP/GameValueExplicit.lean),
[ContractionRealize.lean](formal/SPLP/ContractionRealize.lean),
[ContractionRules.lean](formal/SPLP/ContractionRules.lean),
[ContractionTransfer.lean](formal/SPLP/ContractionTransfer.lean),
[ContractionLower.lean](formal/SPLP/ContractionLower.lean),
[ContractionLowerDim.lean](formal/SPLP/ContractionLowerDim.lean),
[ContractionWindow.lean](formal/SPLP/ContractionWindow.lean)). None of the counts or lower
bounds below is in the preprint.

**The newer strategies through the reduction of result 16.** "Preprint's constants" means
the hypotheses of `contraction_two_dim` and `contraction_halving` unchanged
(`δ = 1/2^(b+k+4)`, labels right above `7δ`); "smaller constants" means those of
`contraction_halving_tight` (`δ = 1/2^(b+k+1)`, labels right above `1/2^(b+k+2)`). Each
entry is the number of label vectors that suffice.

| Statement | Preprint's constants | Smaller constants |
| --- | --- | --- |
| contraction, 2 coordinates, explicit (result 24) | `2(b+k) + 13` (`contraction_two_dim_fast`) | `2(b+k) + 7` (`contraction_two_dim_fast_tight`) |
| contraction, `n + 2` coordinates, explicit (result 28) | `(2(b+k) + 17) ∏_{i<n} (b+k+i+9)` (`contraction_nested_chain`) | `(2(b+k) + 11) ∏_{i<n} (b+k+i+6)` (`contraction_nested_chain_tight`) |
| contraction, `N` coordinates, queries not explicit (result 21) | `(2N-1)(b+k+7) + ⌊log₂ N⌋ + 2` (`contraction_normalized_halving`) | `(2N-1)(b+k+4) + ⌊log₂ N⌋ + 2` (`contraction_normalized_halving_tight`) |
| residual below `1/2^k`, 2 coordinates | `4k + 19` (`residual_two_dim_fast`) | `4k + 13` (`residual_two_dim_fast_tight`) |
| residual, `n + 2` coordinates | | `(4k + 17) ∏_{i<n} (2k+i+9)` (`residual_nested_chain_tight`) |
| residual, `N` coordinates | `(2N-1)(2k+10) + ⌊log₂ N⌋ + 2` (`residual_normalized_halving`) | `(2N-1)(2k+7) + ⌊log₂ N⌋ + 2` (`residual_normalized_halving_tight`) |
| game value, 2 positions | `2(b+k) + 13` (`game_value_two_isValue`) | `2(b+k) + 7` (`game_value_two_isValue_tight`) |
| game value, `n + 2` positions | | `(2(b+k) + 11) ∏_{i<n} (b+k+i+6)` (`game_value_nested_isValue_tight`) |
| game value, `N` positions | `(2N-1)(b+k+7) + ⌊log₂ N⌋ + 2` (`game_value_normalized_isValue`) | `(2N-1)(b+k+4) + ⌊log₂ N⌋ + 2` (`game_value_normalized_isValue_tight`) |

Before: `4(b+k) + 27` for two coordinates and `2N(b+k+8) + 1`, `2N(b+k+5) + 1` in general.
For three coordinates the explicit counts are `(2(b+k)+17)(b+k+9)` and
`(2(b+k)+11)(b+k+6)` (`contraction_three_dim_chain`, `contraction_three_dim_chain_tight`).
The general forms, for any strategy correct under the weak convention, are
`contraction_of_correct`, `residual_of_correct`, `game_value_isValue_of_solver`. Instance:
for the game `exGame₂` at most `2k + 9` label vectors give a point within `1/2^k` of its
value `(1/3, -1/3)`, and greedy strategies for that point secure the value up to `4/2^k`
(`exGame₂_search`). Not proved: the list of query points of a run (the strategies sit
behind an existence statement).

**Which sign answers come from a contraction** (`SignData`, `RightFor`, `Apart`,
`signData_iff_exists_lipschitz`, `points_iff_rightFor_zero`, `le_of_apart`,
`towards_lipschitz`, `truthful_bisection`, `not_lipschitz_of_fixes_nonfarthest`).

- A finite list of queries, each with a sign vector, is the list of strict signs of
  `f(p) - p` for some map `f` that is `(1 - γ)`-Lipschitz in the max norm on `ℝ^N` with
  fixed point `m` exactly when: no query labelled `+` in a coordinate lies, in that
  coordinate, at least `(1 - γ)` times their distance above a query labelled `-` or above
  `m`, and `m` does not lie that far above a query labelled `-` (for `γ ≤ 1`).
- The label rule of the pinned hypotheses of results 17 and 24 is the one-query condition
  for `γ = 0`.
- A `(1 - γ)`-Lipschitz map with fixed point `m` cannot move up a coordinate in which the
  query lies at least `(1 - γ) · dist` above `m`. For `γ > 0` this constrains more
  coordinates than the farthest ones, which is why the adversaries of the price search do
  not transfer with a factor fixed in advance.
- The map `x ↦ x + λ(c - x)` is `(1 - λ)`-Lipschitz and its signs are right in every
  coordinate; for it `n` queries give `|x_i - c_i| ≤ 2^k/2^n` in any number of
  coordinates. So this family carries no lower bound beyond a logarithm.
- Ruled out: a map that leaves unchanged every coordinate that is not farthest from `c`
  is not `(1 - γ)`-Lipschitz for any `γ > 0` on two or more coordinates.

**From an adversary of the price search to a contraction** (`transfer`,
`contraction_of_rightFor`, `contraction_of_points`). For every decision tree `S` there is
a tree `S'`, not higher, such that every branch of `S'` whose answers are admissible for a
centre `m` and the factor `1 - γ` gives a branch of `S` with the same result that is
answered by the strict signs of a `(1 - γ)`-Lipschitz map with fixed point `m`. For the
pinned rule itself the map is `(1 - γ)`-Lipschitz for some `γ > 0` that depends on the
branch.

**Sign queries that every algorithm needs.** A decision tree here asks for the signs of
`f(p) - p` and returns a point.

- Two coordinates, `k ≥ 2` (`two_dim_contraction_fails`): for every tree of height at
  most `2k + 1` there are `γ` with `0 < γ ≤ 1` and a `(1 - γ)`-Lipschitz map of `ℝ²` with
  fixed point `v`, `|v_i| ≤ 2^k`, on which the tree returns a point at distance at least
  `1/4` from `v`. The factor depends on the tree.
- `N` coordinates (`dim_contraction_fails`): if `N²(Nk + 1)2^k ≤ R`, the same for every
  tree of height `h` with `h + 4 ≤ k N`, with `|v_i| ≤ R` and distance at least `1/2`. The
  factor depends on the tree. This answers the question left open in
  [result 17](#result-17) whether its bound survives for labels that come from a
  contraction: it does, up to one query and with a factor that is not fixed in advance.
- Two coordinates with the factor fixed in advance (`two_dim_contraction_fails_uniform`,
  `TwoDimSplit.gsurv_rect`): for every `γ ≥ 0` with `8γ · 2^j < 1` and every tree of
  height at most `2j + 1` there is a `(1 - γ)`-Lipschitz map of `ℝ²` with fixed point `v`,
  `|v_i| ≤ 2^j`, on which the tree returns a point at distance at least `1/4` from `v`.
- A two-sided statement for one class (`two_dim_contraction_window`): for `b ≥ j + 4` and
  the maps of `ℝ²` that are `(1 - 1/2^b)`-Lipschitz with a fixed point `v`, `|v_i| ≤ 2^j`,
  some tree of height at most `2(b + j) + 11` returns a point at distance less than `1/4`
  from `v` on every such map, and every tree of height at most `2j + 1` returns a point at
  distance at least `1/4` from `v` on some such map.

Not proved: whether the term `2b` in the upper bound is needed; a lower bound with a
fixed factor on more than two coordinates; any lower bound for algorithms that see the
values of the map and not only signs; the maps of the lower bounds are maps of `ℝ^N`, not
self-maps of a given cube (`maps_cube_of_lipschitz` shows they map `[-L, L]^N` to itself
when `2 · max|v_i| ≤ γL`, which is not composed into the statements). Whether bounds of
this kind are known in the literature on fixed points of contractions was not established.

<a id="not-covered"></a>
## Not covered by the formal results

- **No machine model.** Runs are mathematical objects over the reals and proposals are
  arbitrary minimizers of the potential. The cost statements bound what the market step has to
  handle (number of cells, size of the numbers), not the running time of an implementation.
  Missing between the two:
  - the number of potential evaluations one market step needs to find a vertex minimizer (it
    depends on the convex minimization method; the preprint uses the ellipsoid method). What
    is proved is that the target is a half-integral point of a bounded box;
  - the cost of the per-cell aggregates (how many experts a cell contains and the sum of
    their bids), which the preprint obtains by eliminating the guessed demands one at a time.
    What is proved is that these two numbers per cell, with the cell's wealth, suffice.
- **No end-to-end exponent for LP.** Calibration, compression and the reduction from LP are not proved here, and `r₀` depends on `log R`, which they determine.
- The comparison figure for the preprint (59 to 60) is its own stated bound; only the
  arithmetic `(5/4)^59 < 2^19 + 1 < (5/4)^60` is checked.
- The upstream repository's Lean development (`lean/OAI/Optimization/LinearProgramming` in
  openai/math) formalizes
  a different variant with `2^600 + 1` probes per node (`PriceGame/Complexity.lean`,
  `trial_nodes_le`: `(2n)^602` nodes) and an existential exponent in the final theorem. Its
  sources are not part of this repository. The patches of result 6 are changes inside that
  development, built in a separate tree; the port of result 8 uses only its definition of
  the query model. Nothing in `formal/` is connected to its RAM-level statement.
- The arity comparison compares proved upper bounds. No lower bound on any cost is proved.

<a id="running-time"></a>
## Where the running time comes from: what is and is not proved

No theorem here gives a running time for linear programming. The pieces that are proved:

- Probes of one price search: at most `2 r₀ (2N)^46` ([result 1](#result-1)), with `r₀`
  logarithmic in the size of the pool, which depends on the range `R`.
- The range: for the preprint's formulas as transcribed, `log₂ R` is bounded in terms of
  `N` and the precision `K` by `range_new_le` ([result 6](#result-6)); in upstream's
  development the feasibility procedure runs with range exponent `1 + 1439145·n⁹ + 3343`
  (ninth patch).
- Not proved: how these multiply. Restarts of compression, the side decisions per
  recovered witness and the primal-dual reduction are outside the library.

<a id="ruled-out"></a>
## Ruled out

Each item gives the exact reason and the theorem that shows it.

- **Weights that are a product over coordinates, as a replacement for the weight on all
  surviving hypotheses** ([result 18](#result-18)). On the `(2R)²` pinned hypotheses of two
  coordinates, any product reweighting after the answer `(+, +)` at the centre has
  `ρθ ≥ (1 - 1/(2R))²`, against `1/2` for keeping the agreeing members
  (`product_update_rho_theta`). One state and one answer; not a lower bound for every
  product scheme.
- **Range reduction by rounding with cheap phases, for deterministic schemes**
  ([result 4](#result-4)). If `2^q ≤ g`, every deterministic rule that makes `q` label
  queries fails on some two-coordinate hypothesis with integer demands in `[g, 2g)` and a
  label rule consistent with it at every real point (`round_phase_lower_bound`,
  `phase_lower_bound`, `label_lower_bound`); a non-degenerate counterexample to rounding at
  positive surplus is `single_fail`, `no_common_label` in `RoundingStrict`. Not excluded by these theorems: randomized rules, a multi-phase scheme whose phase
  cost grows like `log g`, and a scheme that never needs a label at a tie of the rounded
  hypothesis.
- **Rank information inside each rounded level** (demands `g·m + rank`). Label-equivalent
  to the true demands at grid points (`Hyp.rankTo_consistentAtPos_iff`), but not off the
  grid (`rank_offGrid_fail`, `halfGrid_fail`), and the market's proposals for rounded
  demands lie on the half grid.
- **The price theorem verbatim under the weaker convention**
  ([above](#weak-convention)). For the constants `KD1` every valid run is consistent in the
  weak sense and misses a demand (`strict_fails_d1_every_run`, `strict_verbatim_fails_d1`).
  For the arity-4 constants the verbatim statement is not decided; the repair for integer
  demands is `price_search_k4_total_pos`.
- **A common step that halves; coarse descent** ([result 12](#result-12)). For two
  coordinates and demands of absolute value at most 2, the walk with steps `1, 1, 1/2, 1/2`
  misses a demand of a feasible hypothesis under consistent labels
  (`coarse_lockstep_fails`). A step `e` needs all surpluses congruent modulo `2e`.
- **Reading the answer off the walk at another step, under the weaker convention.** With
  the margin
  requirement imposed only while a demand is unmet, no fixed step of the margin descent is
  guaranteed to meet the demands (`descent_pos_no_fixed_step`). For the half-step walk the
  point after exactly `2B` steps meets them, but step `2B + 1` can fail
  (`walkFrom_later_fails`, `lockstep_pos_later_fails`), and the labels cannot signal that
  the demands are met early (`walk_no_early_stop`).
- **Returns from a child that forget which experts won** ([result 2](#result-2)). If a
  child returned the same multiple `G` of every expert's input, the charge that a failed
  child must pay could not be met unless `Pm · κ · G ≥ C (ε + λ)`, which for arity 4 means
  `G > 10⁶` (`scalar_return_cannot_pay`). With thresholded returns the experts whose
  individual return must be kept hold at most `κ` times the child's output in input wealth
  (`boosted_mass_le`), but they can hold almost all of the output: for every `n ≥ 1`,
  `0 < κ ≤ 1` and `0 < θ < 1` there are positive input and output weights on `n + 1`
  experts with equal totals where every expert but one has `1 < κ · (output/input)` and
  those `n` hold the fraction `θ` of the output (`boosted_hold_most`, added 29 November
  2026). The vectors are explicit and not shown to arise from a run; nothing is proved
  about the number of cells.
- **Factoring the maximum into pairwise comparisons** ([result 2](#result-2)). A
  nonvanishing function of the index of the maximum of three values that is a product of
  functions of the three pairwise comparisons is constant (`argmax_factor_const`; for
  factors that depend on the two values compared, `argmax_pairwise_general`). For an expert
  of arity 3 on three coordinates the library's update factor `1 + η·gain` is not a product
  of positive functions of pairs of its three option utilities, for `η ≠ 0`, `|η| < 1`
  (`gain_factor_not_pairwise`, added 29 November 2026; one probe, one feedback vector).
  Nothing is proved about the wealth after several probes.
- **Independent per-slot pools** (a market over single guesses with the labels at the
  proposal fed back directly; added 29 November 2026, `FlatMarket.lean`, `FlatExec.lean`,
  `SingleSlot.lean`). For two coordinates, demands in `{-1, 0, 1}`, the feasible hypothesis
  `x₀ ≥ 0, x₁ ≥ 1` and a label rule consistent with it at every point: for every rate
  `1/3 < η < 1` a run exists, and in every run the proposals are `(0,0), (-1,1), (0,0), …`
  for ever, none meeting the demands (`product_market_cycles`). The library's algorithm
  with arity 1, depth 1, effective rate `(1 - c)η` in `(1/3, 1)`, no rounding and an odd
  number of probes returns prices that miss a demand in every valid run with these labels
  (`Flat.arity_one_depth_one_fails`, `Flat.arity_one_depth_one_example`). One hypothesis
  and one label rule; rates at most `1/3` are not covered.
- **Simpler experts** (added 29 November 2026, `SimplerExperts.lean`). In every run of the
  market of the previous item each single guess with a true demand has wealth
  `((1 - η)(1 + η))^m` after `2m` steps (`Flat.true_single_wealth`,
  `Flat.true_single_log`), while at the same proposals and labels the arity-2 expert with
  both true demands has gain 1 at every step (`Flat.true_pair_gain`). A bet on every slot
  above the threshold pays `-1` at a probe where the library's arity-3 expert gains 1
  (`basket_loses`: three coordinates, one probe; `basketPay` is defined for this
  statement, and no market with such experts is formalized).
- **A sparse weighted sample of experts as the approximate weights** (added 29 November
  2026, `SampleDrift.lean`). A half-size sample with exactly the same total and the same
  mass on four sets is off by `2η` (`η/2` of the total) on one of those sets after one
  update with gains `±1` (`range_exact_not_stable`, an abstract four-point example).
  Relative total distance degrades by at most `(1 + η)/(1 - η)` per library update
  (`gain_update_rel_l1`) and can grow by the factor `1 + η` (`rel_l1_grows`). Weights
  within total distance `ζ |E|` of uniform wealth are supported on at least `(1 - ζ)|E|`
  experts (`card_support_of_l1`). Correction, 29 November 2026: this item used to say that
  closeness in total variation is stable under the updates and gave the factor
  `1 + η(k+1)` for ranges; the first is false as stated (`rel_l1_grows`) and the second is
  not proved.
- **An approximate minimizer of the potential in value** (added 29 November 2026,
  `ValueApproxGain.lean`). For the library's market with two single guesses `x ≥ 0` and
  `x ≤ 0` of wealth 1 each, the point `y = δ` is within `δ` of the minimum of `Phi` for
  every `δ > 0`, yet the aggregate gain there is 1 out of total wealth 2, so `gainMarket ζ`
  fails for every `ζ < 1/2` (`value_approx_violates_gain`, `value_approx_not_gainMarket`);
  the exact minimizer satisfies it (`exact_min_gainMarket`). The matching statement for the
  halving query is `value_approx_keeps_all` ([result 15](#result-15)).
- **Learning the maximum surplus from labels** (added 29 November 2026,
  `SurplusHidden.lean`). On one coordinate the hypotheses with both demands 0 and both
  demands `R` agree with exactly the same label vectors at every point, so every strategy
  has the same branches for both, while their maximum surpluses differ by `R` everywhere;
  one is feasible and, for `R ≥ 1`, the other is not (`max_surplus_hidden`; weak
  convention: `max_surplus_hidden_pos`). For two feasible one-slot hypotheses with
  different demands, no strategy of any height outputs the maximum surplus at a given
  point for both (`no_strategy_outputs_top`).
- **Doubling the constant tolerances for arities 3, 5 and 6** within the argument of
  result 2 (`K3_tolerance_sharp`, `K5_tolerance_sharp`, `K6_tolerance_sharp`).
- **Tracking in reweighting without the mixing step** ([result 10](#result-10)). The
  natural bound, charging an entering constraint its initial weight, is false
  (`initial_weight_candidate_false`, a counterexample with 6 constraints).

<a id="open"></a>
## Open

Nothing in this section is a result. These are open questions.

1. **A polynomial-time search simpler than the market, for three or more coordinates.**
   The number of queries is no longer the issue: `O(N log R)` suffice
   ([result 12](#result-12), [result 21](#result-21)), about `N log₂ R` are necessary once
   the range is large compared with `N²` ([result 17](#result-17)), and for
   `2R ≤ N + 1` the exact number is `2R` ([result 19](#result-19)). Open on the count: the
   factor of about 2 for large ranges and three or more coordinates (for two coordinates
   [result 24](#result-24) leaves a window of two queries), and the ranges with
   `N + 3 < 2R < 4N²`, where
   [result 23](#result-23) has lower bounds of order `N log R / log N` and
   [result 26](#result-26) has order `N log R` with a constant that degrades as the range
   approaches `N` (for `R = N^(1+β)`, about `β²/4` times `N log₂ N`). The
   difficulty is computational. [Result 15](#result-15) says what computing the halving
   query would take; [result 18](#result-18) states what a tractable weight family must
   satisfy and rules out products over coordinates; [result 20](#result-20) gives the
   specification for schemes whose steps are sub-searches and isolates what a child search
   must guarantee (feedback right on every slot above a level, in the tests: on the two
   largest slots for pairs); [result 22](#result-22) builds one complete scheme with a
   child, shows that its hypotheses force the child to solve the problem alone, and rules
   out line searches from the proposal as a child for three coordinates. Open: a cheap
   child search that reaches a ladder of thresholds other than the preprint's recursion,
   or any other family of weights that meets the specification. The
   set of hypotheses kept by one answer is not convex, which is what blocks a
   centre-of-mass method; multi-phase scaling with logarithmic phase cost was not tested.
2. **A market step whose cost does not grow with the number of completed probes.** The
   total cost is roughly (probes)^(k+1): each point of the probe exponent costs five in the
   total for arity 4. Fewer cells, or cells that can be merged or forgotten, would matter
   more than any further constant tuning. An independent search (and my own) found no
   variant of the scheme with fewer cells: betting on the best of `k` slots with
   abstention, together with exact conservation of total wealth under per-expert
   compounding, appears to force about `t^k` distinct wealth values per group. Any further
   gain would have to come from sharing work between evaluations (range-sum structures over
   cells), for which there is no cost model here. Open lead:
   the wealth evolution is a sequence of range updates on the cells of a tropical
   arrangement, and the sets summed are simplicial cones; whether partition trees with lazy updates lower the cost per
   update or evaluation below `t^k` has not been analysed.
3. **Approximately cleared markets as a procedure.** That markets may be cleared within a
   constant tolerance is proved for all four arities ([result 2](#result-2)). Open: a
   formal procedure that produces the approximate weights from the cells; the cell,
   bit-size and vertex-proposal results for approximately cleared markets; and the
   approximate-market theorems, the other arities and the tree of result 8 under the weaker
   convention.
4. **An explicit cost model for the market step.** The two missing pieces: the number of
   evaluations needed to reach a vertex minimizer, and counting the experts of a cell.
   There is no machine model in `formal/` ([Not covered](#not-covered)).
5. **The probe exponent.** Inside the present analysis the arity-4 probe exponent cannot go
   below about 45.5 (numerical optimum of the constraints in `Consts.Good`; not a theorem).
   The three remaining multiplicative losses are the pivot band `1/(δ-γ)`, the tuple
   transfer `ρ^k`, and the loss-to-gain ratio `1 + λ/ε ≈ 1 + 1/(2q-1)`. Removing any one
   needs a change to the scheme.
6. **The price theorem verbatim under the weaker convention, for the arity-4 constants.**
   Not decided; it fails for `KD1` ([above](#weak-convention)).
7. **The constants feeding `log R`, with proofs.** Results 6 and 7 prove the lemmas with
   smaller constants; that the preprint's Sections 4 and 5 go through with them is not proved; the hypotheses the theorems take are listed in each result. In upstream's development:
   lowering the degree of the bit formula below 12 needs a different rounding lemma; there
   is no record of the range for `strongly_polynomial_optimization`; the running-time
   polynomial is still dominated by clocks; and carrying the analysis of result 1 into
   upstream's search is not a local change
   ([upstream-patches/README.md](upstream-patches/README.md)).
8. **A margin for the labels of the LP reduction.** [Result 5](#result-5) proves a ratio
   bound for the test on the true scaled space. No theorem turns it into a margin for the
   labels of the price search (`Hyp.ConsistentAtMargin`), and it is not checked that a
   margin survives the preprint's calibration and compression. The price theorem does not
   use a margin.
9. **Subspaces.** The cost of producing a label: the tests are predicates, and each is a
   linear feasibility problem of the same size. How many Newton steps an approximate centre needs is not proved, and nothing is proved about rounding in the checks.
   Whether the ratio bound `2^(R-1)` of result 9 is sharp is not proved. In result 13, `R`
   has to be known.
10. **From the query model to a machine model.** The strategy of [result 8](#result-8) is
    chosen by `Classical.choose`; it is not connected to upstream's machine-model layer.
11. **Range reduction** by a scheme outside the lower bound of result 4 (randomized, or
    with phase cost growing like `log g`, or never needing a label at a tie).
12. **Reweighting** ([result 10](#result-10)): the sampling lemma, the expected running
    time and linear programming itself are not proved here, and novelty is not established.

<a id="reorganization"></a>
## Notes on the reorganization of 29 November 2026

This document and [README.md](README.md) replace a single README that had grown by
accretion. The reorganization was meant to change no claim. Where the old text contradicted
itself, the later or the weaker statement was kept:

- The old README put all twelve results under a heading "Proved" and said that everything
  under it is machine-checked, although the results contained paragraphs that were not theorems. The labels are now attached to the statements.

- Result 9 said of the margin of the tolerant test that "no walk theorem is derived from
  that yet"; the same result later stated one (`sides_of_margin_walk`). The sentence now
  points to it.
- Result 8 quoted upstream's bound as `x^989` "after the patch of result 6"; result 6 has
  since reached `x^284` and `x^188`. All three are now quoted.
- "Not covered" said of upstream's development "It is untouched; nothing here is connected
  to its RAM-level statement", which predates the patches of result 6 and the port of
  result 8. It now says what is and is not connected.
- The list of open directions said that the LP label oracle is correct "within a polynomial
  additive margin of the maximum surplus"; result 5 says that this reading is informal and
  unchecked, and an earlier item of the same list said the margin is a constant factor
  only. It is now listed as open (item 8). The constant-factor remark was removed on 30 November 2026 with the other remarks that had no theorem behind them.
- The same list still described approximate markets as an unproved estimate in one place
  and as proved "for arity 4" in another; result 2 proves them for all four arities.
- The item "Range reduction by rounding" of 25 November 2026 cited the first, degenerate
  example as the reason for failure; the reason is now the lower bound of result 4.
- The number of theorems pinned by `formal/FinalCheck.lean` was given as 45; it is counted
  from the file in [README.md](README.md).
- Results 13, 14 and 15 were on the project site but not in the README; they are
  transcribed here from the Lean sources and the site.
