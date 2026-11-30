# The logarithmic width in the top-level procedure: range exponent from degree 12 to degree 9

Build directory: `upstream-build-logwidth/` (Lean v4.34.1, pins unchanged, the eight earlier
patches left in place). Paths are relative to `OAI/Optimization/LinearProgramming/`. The
patch is [logwidth.patch](logwidth.patch) (9 files, 690 insertions, 21 deletions), a
`diff -ruN` against the tree with the first eight patches.

Label of everything here unless marked otherwise: **compiled patch**. Both top-level
targets build (10788 jobs), and `strongly_polynomial_optimization`,
`strongly_polynomial_feasibility`, `strongly_polynomial_feasibility_log_price_range` and
`strongly_polynomial_feasibility_price_range` depend only on `propext`, `Classical.choice`
and `Quot.sound` (printed by the agent and again by the orchestrating session on
29 November 2026). The patch round-trips with `patch -p1`. `Specification.lean`,
`RAM/Basic.lean` and `Optimization.lean` are byte-identical to upstream's, and the
statement of `strongly_polynomial_feasibility` is unchanged.

## What changes

| Quantity | Before (eight patches) | After |
| --- | --- | --- |
| width `paperWidth N` | `(7N²+8)·N + 1` | `(7N²+8)·Nat.size N + 1`, `Nat.size N = ⌈log₂(N+1)⌉` |
| exact bound on the common assignment | `2^(onlineMinorBitFormula N)`, a polynomial of degree 12 | `2^(minorBits N)`, `minorBits N = 6w⁴ + (33N+154)w³ + (198N+785)w² + (405N+1503)w + 249N + 895` at the new width `w` (`minorBits_eq`) |
| range of the price search in the program behind `strongly_polynomial_feasibility` | `2^(1 + onlineMinorBitPolynomial.eval n)`, degree 12 | `2^(1 + logMinorBitPolynomial.eval n)`, `logMinorBitPolynomial = 1439145·X⁹ + 3343`, degree 9 |

The old exponent, expanded (`onlineMinorBitFormula_expand`):
`14406 N^12 + 77175 N^10 + 61054 N^9 + 151704 N^8 + 223881 N^7 + 193235 N^6 + 272496 N^5 +
191468 N^4 + 135057 N^3 + 89312 N^2 + 29357 N + 3343`.

Theorems that record the change (all in `Compression/LogWidthBits.lean` unless said):

- `logMinorBitPolynomial_eval : logMinorBitPolynomial.eval N = 1439145*N^9+3343`
- `logMinorBitPolynomial_natDegree : logMinorBitPolynomial.natDegree = 9`,
  `onlineMinorBitPolynomial_natDegree : … = 12`
- `minorBits_le_logPolynomial : ∀ N, minorBits N ≤ logMinorBitPolynomial.eval N`
  (through `size_pow_four_le : (Nat.size N)^4 ≤ 41*N`)
- `minorBits_le_polynomial : minorBits N ≤ onlineMinorBitPolynomial.eval N`
  (`Compression/AdaptiveRequests.lean`): the exact bound never grows.
- `strongly_polynomial_feasibility_log_price_range` (`Feasibility.lean`): there is a `spec`
  with `NormalSubspace.PriceRange Compression.logMinorBitPolynomial spec` whose program
  decides feasibility within the public clock and height; `strongly_polynomial_feasibility`
  is now proved from this `spec` (`NormalSubspace.normal_decision_logRange`).

## The new exponent is not below the old one for every `N`

- `logMinorBitPolynomial_le : 5 ≤ N → logMinorBitPolynomial.eval N ≤ onlineMinorBitPolynomial.eval N`
- `logMinorBitPolynomial_eval_zero`, `logMinorBitPolynomial_eval_one`: equal at `N = 0, 1`.
- `logMinorBitPolynomial_gt : 2 ≤ N → N ≤ 4 → onlineMinorBitPolynomial.eval N < logMinorBitPolynomial.eval N`:
  **the new exponent is larger at `N = 2, 3, 4`.**

So this patch does not follow the project's rule "keep the old formula and prove
`new ≤ old`" for the range polynomial: that inequality is false at three values of `N`.
The machine-model polynomials (fuel, clock, resources) are kept unchanged as
over-estimates. Not formalized (the agent's arithmetic): no polynomial of degree 9 with
natural coefficients lies between `minorBits` and the old polynomial for every `N`.

## This changes upstream's algorithm

The width at which an epoch's commitment is computed changes, and so does the program that
computes it (`Compression/RoundingBudgets.lean`: the private `width` now multiplies by the
binary length of `n`, computed by a new private `usize`). This is the same kind of change
as in full-width.patch.

## Reach

The change reaches the top-level procedure of the feasibility theorem in the same sense as
range.patch: `PriceRange` names the literal program, whose learner contract uses
`priceInput (2^(1+β.eval n))`. There is no record for `strongly_polynomial_optimization`,
which is derived from feasibility as a black box, and no trace-level statement about
learner invocations. The top-level statements are existential and show none of this.

## Edits

- `Compression/BitBudget.lean` (additions only): `width_request_cutoff_le_two_pow`,
  `width_request_height_le_two_pow`; `onlineMinorBitFormulaW`, `onlineMinorBitFormula_eq_W`,
  `onlineMinorBitPolynomial_eval_eq_W`, `onlineMinorBitFormulaW_eq`,
  `onlineMinorBitFormulaW_mono`; `fiber_value_height_W`.
- `Compression/AdaptiveRequests.lean`: definition `paperWidth` changed; new
  `paperWidth_le_cubic`, `paperWidth_le_pow` re-proved; new `minorBits`,
  `minorBits_le_polynomial`, `ValidMinorAssignmentBits`,
  `validMinorAssignmentBits_polynomial`, `ValidMinorAssignmentBits.mono`, `.toValid`,
  `all_successful_requests_extend_bits`, `all_prefixes_extend_bits`;
  `all_successful_requests_extend` keeps its statement and is proved from the `_bits`
  version.
- `Compression/MinorAssignments.lean`: proof of the second conjunct of
  `minorProxy_independent_bound` now uses `Nat.lt_size_self`; new
  `minor_transcript_guarantees_bits`.
- `Compression/MinorNative.lean`: new `matrixMinorRequest_common_all_bits`;
  `matrixMinorRequest_common_all` keeps its statement.
- `Compression/RoundingBudgets.lean`: new import; new private `usize`; body of private
  `width` changed.
- `Compression/LogWidthBits.lean` (new): the polynomial and its theorems.
- `Compression/ServiceLogRange.lean` (new): `nativeHistory_extension_bits`,
  `serviceBudgetWith`, `MinorServiceBits`, `onlineMinorCompressionLogBits`,
  `minorService_log_and_polynomial` and the lemmas between them.
- `NormalSubspace/Unconditional.lean`: new `normal_decision_logRange`; `normal_decision`
  proved from it; `normal_decision_range` kept.
- `Feasibility.lean`: new `strongly_polynomial_feasibility_log_price_range`; the proof of
  `strongly_polynomial_feasibility` uses `normal_decision_logRange`.

## Changed statements

No theorem was deleted, and none gained or lost a hypothesis in its text. The one changed
definition is `paperWidth`; by the agent's count it appears in the statements of 68
declarations in 26 files of `Compression/`, whose meaning changes with it:

- conclusions `J.card ≤ paperWidth N` (`minorProxy_independent_bound`, `_all`) are stronger;
- hypotheses `g ≤ paperWidth n` or `J.card ≤ paperWidth n` in the machine layer cover fewer
  `g`; their only suppliers obtain the bound from `minorProxy_independent_bound_all`, which
  proves the new one;
- hypotheses and conclusions `ValidEpochCommit … (paperWidth N) …` are at the new width;
  the producers `matrixMinorCommit` and `canonicalMinorCommit` use `paperWidth` and supply
  it.

No downstream repair was needed.

## Not done

- The program evaluates the degree-9 polynomial, not the exact `minorBits` (of order
  `N⁸ log⁴ N`); that would need a size loop on the address machine.
- A from-scratch run of `build-full.sh` with the ninth patch was not done; the build was
  incremental in a copy of the tree with eight patches.
- No record for the optimization theorem.
