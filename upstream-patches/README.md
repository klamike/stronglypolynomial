# Patches to upstream's Lean development (result 6)

This directory holds patches against the Lean development that accompanies the preprint
(`lean/OAI/Optimization/LinearProgramming` in
[openai/math](https://github.com/openai/math)), one report per patch, and the scripts that
rebuild upstream's development with them. It is the second half of result 6; the first
half, the Lean theorems about the compression constant in this repository's own library,
is in [RESULTS.md](../RESULTS.md#result-6). None of upstream's files is stored here:
[scripts/fetch-upstream.sh](../scripts/fetch-upstream.sh) checks them out under `src/`.

Label of everything in this document unless marked otherwise: **compiled patch**. That
means: with the patch applied, upstream's two top-level targets build, and
`strongly_polynomial_optimization` and `strongly_polynomial_feasibility` depend only on
`propext`, `Classical.choice` and `Quot.sound`. It does not mean more than that:

- The top-level statements are existential in their polynomials and mention none of the
  quantities below. A change reaches a reader of those statements only where a theorem
  records it. Each section says which statements changed.
- Sentences marked "not formalized", "by the agent's reading" or "from the agent's report"
  have no Lean statement behind them.
- Upstream's formal price search is its own variant of the preprint's recursion. The
  numbers below are about that variant; result 1 of [RESULTS.md](../RESULTS.md#result-1) is
  about the preprint's recursion.

## Summary

The nine patches, in the order in which [build-full.sh](build-full.sh) applies them.
"Needs" is what the script requires to be applied before.

| # | Patch | Needs | Size | What it changes | Report |
| --- | --- | --- | --- | --- | --- |
| 1 | [full-width.patch](full-width.patch) | | 17 files, 308 lines | The width `paperWidth N` from `(N+1)^6` to `(7N²+8)·N + 1`. The polynomial in the exponent of the compression bound drops from degree 48 to degree 24 in `N`. | [WIDTH-REPORT.md](WIDTH-REPORT.md) |
| 2 | [clock.patch](clock.patch) | 1 | 27 files | Constants of upstream's price search: probes per node `2^600 + 1` to `2^557 + 1`, `recursive_query_bound` from `x^1510` to `x^989`, with `x = N + size R + 1`. | [CLOCK-REPORT.md](CLOCK-REPORT.md) |
| 3 | [radius.patch](radius.patch) | 1, 2 | 25 files | The precision radius `paperRadius N` from `100 (N+1)³` to `6N + 16`. A constant factor of about 18 in the bit count, not a degree. Weakens the interface of the compression theorem. | [RADIUS-REPORT.md](RADIUS-REPORT.md) |
| 4 | [w8.patch](w8.patch) | 1 to 3 | 12 files | `onlineMinorBitFormula` from about `80 w⁸` to about `10 w⁵` in the width `w`: degree 24 to 15 in `N`. Adds the file `Compression/PinnedPoint.lean`; `ValidEpochCommit` gains a field. | [W8-REPORT.md](W8-REPORT.md) |
| 5 | [sigma.patch](sigma.patch) | 1 to 3 | 69 files | Retunes the price search: skeleton size 64 to 12, `σ` from `2^-272` to `2^-70`, probes per node `2^557 + 1` to `2^150 + 1`, `recursive_query_bound` from `x^989` to `x^284`. | [SIGMA-REPORT.md](SIGMA-REPORT.md) |
| 6 | [range.patch](range.patch) | 4 | 9 files | The program behind `strongly_polynomial_feasibility` runs its price search with range `2^(1 + onlineMinorBitPolynomial.eval n)`; the new theorem `strongly_polynomial_feasibility_price_range` records it. | [RANGE-REPORT.md](RANGE-REPORT.md) |
| 7 | [rows.patch](rows.patch) | 4 | 18 files | `onlineMinorBitFormula` from about `10 w⁵` to about `6 w⁴`: degree 15 to 12 in `N`. `GoodRequestRows` gains a field. | [ROWS-REPORT.md](ROWS-REPORT.md) |
| 8 | [moment.patch](moment.patch) | 1 to 7 | 51 files | **Changes upstream's algorithm** (its scoring procedure), not only its analysis. Probes per node `2^150 + 1` to `2^77 + 1`, `recursive_query_bound` from `x^284` to `x^188`. | [MOMENT-REPORT.md](MOMENT-REPORT.md) |
| 9 | [logwidth.patch](logwidth.patch) | 1 to 8 | 9 files | **Changes upstream's algorithm** (the width of its commitments): `paperWidth N` from `(7N²+8)·N + 1` to `(7N²+8)·Nat.size N + 1`. The range exponent of the program behind `strongly_polynomial_feasibility` goes from degree 12 to `1439145·n⁹ + 3343`; it is larger than before at `n = 2, 3, 4` and smaller from `n = 5` on. Recorded by `strongly_polynomial_feasibility_log_price_range`. | [LOGWIDTH-REPORT.md](LOGWIDTH-REPORT.md) |

Two more patches concern only the mathematical core of the compression section and are
applied by [build-core.sh](build-core.sh), not by `build-full.sh`:
[core-width.patch](core-width.patch) (3 files, 52 lines) and
[core-logwidth.patch](core-logwidth.patch) (3 files, 268 lines; it contains the first and
adds width-generic theorems). See [section 0](#core).

One correction applies to the reading of these numbers:
[the price range of upstream's algorithm](#correction-price-range) (28 November 2026).

## How to rebuild

```bash
scripts/fetch-upstream.sh
git -C src sparse-checkout add lean/OAI/Computability
upstream-patches/build-full.sh          # all nine patches, both top-level targets
upstream-patches/build-core.sh          # the compression core only, unchanged and patched
```

Both scripts download the Lean 4.34.1 toolchain and Mathlib with its cache (about 8 GB;
`build-full.sh` also the Hex lattice libraries) into `upstream-build/`, or into the
directory given as first argument. The full build takes on the order of half an hour.
`build-full.sh` applies a patch only if the patches it needs are applied; setting one of
`CLOCK`, `RADIUS`, `W8`, `SIGMA`, `RANGE`, `ROWS`, `MOMENT` to `0` leaves that patch out.
`build-core.sh` applies `core-logwidth.patch` unless `PATCH` names the other one.

## The patches

<a id="core"></a>
### 0. The mathematical core: `core-width.patch` and `core-logwidth.patch`

Label: compiled, for the core only; the top-level theorems are not built by
`build-core.sh`.

Checked by the compiler in upstream's own development. With the width `(N+1)^6` replaced by
the polynomial `(7N²+8)·N + 1`, the mathematical core of upstream's compression section
builds: its theorem `minor_transcript_guarantees` (restart bound, and a common rational
assignment for all nonzero minors with numerators and denominators below
`2^(onlineMinorBitPolynomial.eval N)`) holds unchanged in form, with standard axioms only,
and the polynomial in the exponent drops from degree 48 to degree 24 in `N` (for `N = 16`,
from about `2^202` bits to about `2^129`). The change is three files and 52 lines of diff:
[core-width.patch](core-width.patch), reproducible with
[build-core.sh](build-core.sh) (Lean 4.34.1 and upstream's
Mathlib revision; the unchanged core is built first as a control). The core is the 54
modules that `MinorAssignments`, `AdaptiveRequests`, `BitBudget` and `Offline` import, and
needs only Mathlib.

The same core also builds with a width of order `N² log N`
([core-logwidth.patch](core-logwidth.patch), additive: it
keeps every existing declaration and adds width-generic versions). With
`logWidth N = (7N²+8) · Nat.size N + 1`, the theorem `minor_transcript_guarantees_logWidth`
gives the same conclusion with the bit bound `2^(onlineMinorBitFormulaW (logWidth N) N)`,
standard axioms only. Evaluated, the base-two logarithm of that exponent grows by about
17.5 per doubling of `N` against 24 for the polynomial width and 48 for upstream's
(`N = 1024`: `2^227`, `2^272`, `2^486` bits). This bound is not a polynomial in `N`, which
upstream's machine-model layer requires, so it is a statement about the mathematics of the
section only.

### 1. `full-width.patch`: the polynomial width through all layers

The layers above the core also build with the polynomial width
([full-width.patch](full-width.patch), 308 lines, with a
list of every edit in [WIDTH-REPORT.md](WIDTH-REPORT.md)).
All 769 modules in the import closure of the files that mention `paperWidth` build, and so
do the modules that state upstream's compression theorem on its machine model
(`onlineMinorCompression : OnlineMinorLogCompression`, their Theorem 1.4), with standard
axioms only. Beyond the three core files the patch changes no statement: it adds the lemma
`paperWidth N ≤ (N+1)^6`, a monotonicity lemma, the body of one private definition that
computes the width, and 17 proof repairs that replace a definitional use of the old closed
form by that lemma. Upstream's fuel, clock and degree bounds stated with `(N+1)^6` are kept
as over-estimates, so its running-time polynomials are unchanged by this patch; what
changes is the bound on the compressed values and hence on the range `R` of the price
search.

End to end: with the same patch and no further edits, upstream's top-level theorems
`strongly_polynomial_optimization` and `strongly_polynomial_feasibility` build (1552 modules,
10781 jobs, no errors or warnings) and depend only on the standard axioms
([build-full.sh](build-full.sh) reproduces this). Two
definitions in upstream's accounting are stated through the bit formula and therefore
shrink with it: a range for the price search, `2^(1 + onlineMinorBitFormula n)`
(`initializeOnlineEpoch`, `BitRAM/NativePriceEpoch.lean`), and a query clock of a side
decision, `subspaceQueryClock n = (n + onlineMinorBitFormula n + 3)^1510`
(`Geometry/DimensionBounds.lean`).

<a id="correction-price-range"></a>
#### Correction (28 November 2026): the price range of upstream's algorithm

**Correction (28 November 2026).** An earlier version of this section presented those two
definitions as the range and clock of upstream's algorithm. They are not what its top-level
theorems use: neither definition has a consumer outside its own file. The procedure behind
`strongly_polynomial_optimization` takes its range from `normal_decision_of_primitives`
(`NormalSubspace/Main.lean`), which sets `B := coef · (X+1)^degree`, one polynomial that
bounds the clock, the reply bits and the height of the compression service at once
(`service_of_online`, `Geometry/BorderService.lean`), and runs the price search with range
`2^(1 + B.eval n)`. The clock has a far larger degree than the bit bound, so the range
actually used is far larger than the compression theorem's bound, and none of the
reductions of the bit formula in this section reaches it yet. What the patches change is
the bound proved by the compression theorems themselves (`minor_transcript_guarantees`,
`onlineMinorCompression`). The range patch (section 6) fixes this for the
feasibility theorem. The top-level statements are existential in their polynomials and
mention neither quantity.

### 2. `clock.patch`: the constants of upstream's price search

The constants of upstream's price search can also be lowered within its own proofs
([clock.patch](clock.patch), 27 files, applied on top of
the width patch; trace and list of edits in
[CLOCK-REPORT.md](CLOCK-REPORT.md)). Upstream's formal
search is not the preprint's with its constants: it uses `2^600 + 1` probes per node and
`x^300` rounds, `x = N + size R + 1`, and proves at most `x^1510` label queries
(`recursive_query_bound`). With the patch the top-level theorems still build with standard
axioms, and:

| Quantity | Upstream | Patched |
| --- | --- | --- |
| probes per node | `2^600 + 1` | `2^557 + 1` |
| per-trial query bound | `(2(N+1))^605` | `(2(N+1))^561` |
| rounds | `x^300` | `x^260` |
| `recursive_query_bound` | `x^1510` | `x^989` |
| `subspaceQueryClock n` | `(n + bits + 3)^1510` | `(n + bits + 3)^989` |

The parameter changes alone give `x^1382`; the rest comes from one added lemma,
`(2N)^10 ≤ (N+1)^13`, used in place of `2(N+1) ≤ x²` when the per-trial bound is written as
a power of `x`. What remains is structural: the `557` is forced by upstream's charging
constant `σ = 2^-272`, and that accounts for the gap to the `(2N)^46` proved in `formal/`
([result 1](../RESULTS.md#result-1)) for the preprint's recursion. Upstream's formal search is its own, cruder
variant of that recursion (by the agent's reading: depth `log₂ N + 1`, skeletons on 64
coordinates, majority votes over the rounds), so carrying the sharper analysis into
upstream's development is not a local change; its machine-model layer implements that
variant. Sections 5 and 8 lower these constants further.

### 3. `radius.patch`: the precision radius

Upstream's precision can be lowered as well
([radius.patch](radius.patch), 25 files, on top of the width
and clock patches; trace in [RADIUS-REPORT.md](RADIUS-REPORT.md)).
Its radius `paperRadius N = 100 (N+1)³`, the number of bits to which logarithms of minors
are compared, is needed from below in only three places, the binding one being
`projection_precision` (`Geometry/Triangular.lean`), whose proof uses exactly
`16 + 6n ≤ radius`. With `paperRadius N = 6N + 16` the top-level theorems build with standard
axioms. Upstream's formal geometry does not contain the preprint's `H = 2^(100 N²)`; its
label test uses pivot frames with coefficient sums at most `2^n`, which agrees with the
reading in [result 7](../RESULTS.md#result-7) that a precision linear in `N` suffices. Two caveats. The interface of
upstream's compression theorem (`ValidMinorAssignment`, `OnlineMinorLogCompression`) now
promises agreement only to the smaller radius, which is a weaker statement, sufficient for
its one consumer; the top-level theorem statements do not mention the radius. And the gain
is a constant factor, not a degree: with the polynomial width the bit formula is dominated
by `80 w⁸` either way, so its degree stays 24 and the bit count drops by a factor of about
18 (4 or 5 in the base-two logarithm of the exponent). The fuel and resource polynomials of
the machine-model layer are kept at the old radius as over-estimates.

### 4. `w8.patch`: the bit formula, from `80 w⁸` to `10 w⁵`

The bit formula itself can be tightened
([w8.patch](w8.patch), 12 files, on top of the width, clock
and radius patches; trace and list of edits in
[W8-REPORT.md](W8-REPORT.md)). Upstream's formal chain
bounds the bit length of the compressed values by about `80 w⁸` in the width `w`, where
the preprint's text gives order `D⁴ K`, which in upstream's parametrization is `w⁵`. Three
powers of `w` were artefacts of the formal proof: the height of the commitment entered
Cramer's bound for the pinned point as if it were a row height (two powers), and each
coordinate of that point was treated as a separate fraction (one power). With a common
denominator for the commitment and for the pinned point, and three smaller tightenings,
`onlineMinorBitFormula` is about `10 w⁵`: its degree in `N` goes from 24 to 15, and the
top-level theorems build with standard axioms (1555 modules, 10782 jobs).

| `N` | 1 | 4 | 16 | 64 | 256 | 1024 |
| --- | --- | --- | --- | --- | --- | --- |
| `⌊log₂⌋` of the bit formula, before | 41 | 77 | 124 | 172 | 220 | 268 |
| after | 26 | 48 | 77 | 107 | 137 | 167 |

Caveats. This patch adds mathematics, not only arithmetic: a new file
`Compression/PinnedPoint.lean` (388 lines) repeats the tight-rank and Cramer argument for a
point with a common denominator. The structure `ValidEpochCommit` gained a field (the
commitment is an integer vector over one denominator), so theorems that assume it, such as
`minor_transcript_guarantees`, now assume more; both producers of commitments in the
development supply the field, and one theorem (`validEpochCommit_of_encoded_signs`) gained
a hypothesis. No theorem was deleted, the old bound is kept as
`fiber_manuscript_value_height_coarse`, and the fuel formulas of the machine-model layer
are unchanged.

### 5. `sigma.patch`: the price search retuned

The constants of the clock patch (section 2) were then retuned further
([sigma.patch](sigma.patch), 69 files; constraint system
and list of edits in [SIGMA-REPORT.md](SIGMA-REPORT.md)).
The size of upstream's skeletons, 64 coordinates, enters its proof only through an
inequality `(31/32)^d ≤ 1/4`, which already holds at `d = 44`; re-choosing three charging
constants (the split of the quantile band, the gain fraction of a passing probe, and the
failure threshold) allows `d = 12` and `σ = 2^-70`. The top-level theorems build with
standard axioms.

| Quantity | After the clock patch | Retuned |
| --- | --- | --- |
| skeleton size | 64 | 12 |
| charging constant `σ` | `2^-272` | `2^-70` |
| probes per node | `2^557 + 1` | `2^150 + 1` |
| per-trial query bound | `(2(N+1))^561` | `(2(N+1))^154` |
| rounds | `x^260` | `x^84` |
| `recursive_query_bound` | `x^989` | `x^284` |

The end results change only in their literals; the intermediate charging lemmas are
restated with the new constants and are not comparable with the old versions. What remains
(from the agent's report, not formalized): the exponent of the number of probes is still
about `2 log₂ (1/σ)`, because upstream's moment bound for local experts forces the learning
rate to be proportional to `σ`; removing that square needs a different lemma, not other
numbers, and is the main distance to the `(2N)^46` of result 1.

### 6. `range.patch`: the range of the price search in the top-level procedure

The top-level procedure now uses the bit bound of the compression theorem for its range
([range.patch](range.patch), 9 files;
[RANGE-REPORT.md](RANGE-REPORT.md)). The range of the
price search has to dominate only the magnitude of the compressed values (the costs), not
the clock or the reply length of the compression service. With a separate polynomial for
that magnitude, the program behind `strongly_polynomial_feasibility` runs its price search
with range `2^(1 + onlineMinorBitPolynomial.eval n)`, and a new theorem records it, because
the top-level statement hides the range:

    theorem strongly_polynomial_feasibility_price_range :
        ∃ spec : NormalSubspace.Spec,
          NormalSubspace.PriceRange Compression.onlineMinorBitPolynomial spec ∧ ...

(the remaining conjuncts repeat the conclusion of the feasibility theorem for the program
built on `spec`). No existing statement changed. Before the patch the exponent of the range
was a polynomial of degree at least 1260 in `n`; after it, it is the bit formula, of degree
12 in the tree with all patches (`build-full.sh` applies the rows patch after this one;
between the two the bit formula has degree 15). Caveats: the record is about the literal program (`PriceRange` says which program
`spec` is and which range its learner contract uses), not a statement about every
invocation along a trace; there is no such record for `strongly_polynomial_optimization`,
which is derived from feasibility as a black box; and one factor of the service clock
remains in the time bound, so the overall running-time polynomial, which upstream leaves
existential, is still dominated by clocks.

### 7. `rows.patch`: the bit formula, from `10 w⁵` to `6 w⁴`

After the w8 patch (section 4), one more power of `w` was removed
([rows.patch](rows.patch), 18 files, all in
`Compression/`; [ROWS-REPORT.md](ROWS-REPORT.md)).
Upstream cleared each row of the clipping system as if its entries had unrelated
denominators, although the rows its algorithm produces share one. With that common
denominator threaded through, and a square subsystem in place of a Gram matrix,
`onlineMinorBitFormula` is about `6 w⁴`, of degree 12 in `N`:

| `N` | 1 | 4 | 16 | 64 | 256 | 1024 |
| --- | --- | --- | --- | --- | --- | --- |
| `⌊log₂⌋` of the bit formula | 20 | 38 | 61 | 85 | 109 | 133 |

Statement changes: the hypothesis structure `GoodRequestRows` gained a field (a common
denominator), which all three producers of request rows supply, and two internal theorems
(`epoch_realization`, `epoch_commit_extends_accepted`) gained the matching parameters,
supplied by their only callers. The files with the top-level theorems and with
`onlineMinorCompression` are untouched. Lowering the degree below 12 needs a different
rounding lemma (the remaining term is the commitment, of order `w²` times the number of
cuts, as in the preprint's text).

### 8. `moment.patch`: the learning rate made a constant

The square left by the sigma patch (section 5) has since been removed
([moment.patch](moment.patch), 51 files;
[MOMENT-REPORT.md](MOMENT-REPORT.md)). The learning rate
had to be below `σ/2` because the score threshold on the mean gain was charged to a full
unit of weight. Scoring the local experts with their own threshold and scale makes the
learning rate a constant (`3/2^15`). **This changes upstream's algorithm (its scoring
procedure, including the program on its machine model), not only its analysis**; the
top-level theorems keep their statements and build with standard axioms.

| Quantity | Retuned | After the moment patch |
| --- | --- | --- |
| probes per node | `2^150 + 1` | `2^77 + 1` |
| per-trial query bound | `(2(N+1))^154` | `(2(N+1))^81` |
| rounds | `x^84` | `x^83` |
| `recursive_query_bound` | `x^284` | `x^188` |

### 9. `logwidth.patch`: the logarithmic width in the top-level procedure

The width-generic theorems of the core ([section 0](#core)) are carried through to the
procedure ([logwidth.patch](logwidth.patch), 9 files;
[LOGWIDTH-REPORT.md](LOGWIDTH-REPORT.md)). The commitment of an epoch is computed at the
width `(7N²+8)·Nat.size N + 1`, with `Nat.size N = ⌈log₂(N+1)⌉`, and the program that
computes the width is changed accordingly. **This changes upstream's algorithm, not only
its analysis.** The top-level theorems keep their statements and build with standard
axioms.

| Quantity | With eight patches | With the ninth |
| --- | --- | --- |
| width `paperWidth N` | `(7N²+8)·N + 1` | `(7N²+8)·Nat.size N + 1` |
| exact bit bound of the common assignment | `onlineMinorBitFormula N`, degree 12 | `minorBits N = 6w⁴ + (33N+154)w³ + (198N+785)w² + (405N+1503)w + 249N + 895` at the new width `w` |
| range exponent of the program behind `strongly_polynomial_feasibility` | `1 + onlineMinorBitPolynomial.eval n`, degree 12 | `1 + 1439145·n⁹ + 3343`, degree 9 |

The new range exponent bounds `minorBits` for every `N` (`minorBits_le_logPolynomial`) and
is below the old exponent from `N = 5` on (`logMinorBitPolynomial_le`). At `N = 2, 3, 4` it
is larger than the old one (`logMinorBitPolynomial_gt`), and at `N = 0, 1` equal. The
exact bound `minorBits` is never above the old polynomial (`minorBits_le_polynomial`). The
record is `strongly_polynomial_feasibility_log_price_range`; as for range.patch, it
describes the literal program, and there is none for the optimization theorem.

## Background: how upstream's development handles the constant (not formalized)

This paragraph dates from 25 November 2026 and predates most of the patches above. It is
kept as the record of the reading that led to them; where it says "would" or "looks like",
the sections above say what was then done.

How the upstream Lean development handles the constant `(d+1)^6` (from reading its sources; apart
from the core just described, nothing in this paragraph is checked by a compiler). Its `paperWidth N =
(N+1)^6` occurs 88 times in 31 files of `Compression/`. The mathematical core is generic in a
`width` with hypotheses of the form `I.card ≤ width` (`epoch_realization`,
`epoch_commit_extends_accepted`, `exists_offline_assignment_of_dissociated_bound`); no step
was found that needs the width to be large. Its final bound is cruder than the text's:
`log₂ F` is about `8 w⁷ (10 w + 12 B)` with `w` the width and `B = 100 (N+1)³`, so about
`80 (N+1)^48` as it stands. With `w` of order `N² log N` that would be of order
`N^17 log⁷ N`. Replacing the width in the mathematics looks like a local change (definitions
and about 25 short arithmetic repairs). Lowering the stated bound all the way is not local
there, because the bit budget is evaluated on the machine model as a polynomial in `N` and a
logarithm is not one; a polynomial width of order `N³`, which `log_bound_lt_cutoff` already
supports, keeps everything polynomial and would give order `N^24`.

## The port of result 8

[port/](port/) is not a patch. It holds
[port/SPLPUpstream/Tree.lean](port/SPLPUpstream/Tree.lean), which imports upstream's
unchanged `PriceGame/Model.lean` and this repository's library and proves
`SPLPUpstream.exists_tree_explicit` against upstream's own definitions, and
[port/build-port.sh](port/build-port.sh), which builds it. See
[result 8](../RESULTS.md#result-8).

## Files

| File | What it is |
| --- | --- |
| `*.patch` | The patches (`diff -ruN`, applied with `patch -p1`). |
| `*-REPORT.md` | One report per patch: the trace that led to it and the list of edits. |
| [build-full.sh](build-full.sh), [modules-top.txt](modules-top.txt), [lakefile-full.lean](lakefile-full.lean) | Rebuild of upstream's two top-level targets with the patches. |
| [build-core.sh](build-core.sh), [modules-core.txt](modules-core.txt), [lakefile.lean](lakefile.lean) | Rebuild of the compression core. |
| [port/](port/) | The port of result 8. |
