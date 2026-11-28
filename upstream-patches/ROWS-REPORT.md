# Row clearing by single multipliers (`onlineMinorBitFormula`: `10·w^5 → 6·w^4`)

Build directory: `/Users/mike/Git/stronglypolynomial/upstream-build-rows` (Lean v4.34.1, pins
unchanged; width, clock, radius and w8 patches in place). Reference state:
`/Users/mike/Git/stronglypolynomial/upstream-build-w8`. All paths below are relative to
`OAI/Optimization/LinearProgramming/Compression/`; line numbers are in this tree.

## Result

| quantity | before (w8) | item 1 | item 2 | item 3 |
|---|---|---|---|---|
| leading term in `w = (7N^2+8)N+1` | `10·w^5` | `12·w^4` | `6·w^4` | `6·w^4` |
| leading term in `N` | `168070·N^15` | `28812·N^12` | `14406·N^12` | `14406·N^12` |
| degree in `N` | 15 | 12 | 12 | 12 |
| value at `N = 1` | 100293404 | 5788670 | 2999242 | 1442488 |
| value at `N = 4` | 334685560245095 | 801891011267 | 401699911123 | 353361241603 |

All three items of section 3 of `W8-REPORT.md` were carried out, each verified by a full
build of the two top-level targets before the next was started, each with its own
checkpoint patch. No `sorry`, `axiom`, `native_decide`. No declaration deleted (checked
mechanically: every `theorem/def/structure` name of the 17 changed reference files is still
present). 17 files changed and 1 file added (`ClearedRows.lean`), all under `Compression/`;
nothing outside `Compression/` was edited.

## Table

`#eval` of `Nat.log 2 (onlineMinorBitFormula N)` (the formula is a bound on `log2` of the
heights, so this is `log2 log2`):

| N | 1 | 4 | 16 | 64 | 256 | 1024 |
|---|---|---|---|---|---|---|
| before (w8) | 26 | 48 | 77 | 107 | 137 | 167 |
| item 1 (`rows-checkpoint-1.patch`, `rows-axioms-1.out`) | 22 | 39 | 62 | 86 | 110 | 134 |
| item 2 (`rows-checkpoint-2.patch`, `rows-axioms-2.out`) | 21 | 38 | 61 | 85 | 109 | 133 |
| item 3 = final (`rows.patch`, `rows-axioms.out`) | 20 | 38 | 61 | 85 | 109 | 133 |

The item 1 row is exactly the row predicted in `W8-REPORT.md` (22, 39, 62, 86, 110, 134).

Final formula (`#print`, `rows-axioms.out`):

    let w := (7*N^2+8)*N+1
    let B := 6*N+16
    let a := w+3*N+B+13
    let L := ((B+17)+(2+a)+1)+((B+7)+(w+3*N+6)*4)
    let n := w+1
    let cuts := 1+(n+((n*n+L*n)+L))
    let m := w+1+cuts+1
    let commitment := fiberCommitCapFormula w m
    let point := (w+1)*(w+1)+L*(w+1)+commitment
    w+1+(a+1)*(w+2)+point

`L ≈ 5w`, `cuts ≈ n^2 + L·n ≈ 6w^2`, `commitment ≈ m·w^2 ≈ 6w^4`. It is still a polynomial
in `N`: `onlineMinorBitPolynomial : Polynomial ℕ` and `onlineMinorBitPolynomial_eval` are
unchanged in text.

## Builds

    lake build OAI.Optimization.LinearProgramming.Optimization OAI.Optimization.LinearProgramming.Feasibility
    Build completed successfully (10783 jobs).

(10782 jobs of the reference plus the new module `ClearedRows`.) Logs in this directory:

* `rows-build-0.log`: the tree as received, no-op, 10782 jobs.
* `rows-build-core-1.log`, `rows-build-full-1.log`: item 1 (`…Compression.MinorAssignments`,
  3308 jobs; the two targets, 10783 jobs).
* `rows-build-core-2.log`, `rows-build-full-2.log`: item 2 (10783 jobs).
* `rows-build-core-3.log`, `rows-build-full-3.log`: item 3 (10783 jobs).
* `rows-build-full-4.log`: after removing one redundant `have` from a private proof in
  `ProxyFuel.lean` (the only edit after checkpoint 3), 10783 jobs.
* `rows-build-all.log`: every one of the 1556 `.lean` files under `OAI/` passed as a target,
  10785 jobs (the two extra jobs are the aggregates `OAI/WidthAll`, `OAI/WidthExtra`).
* `rows-build-final.log`: confirming run of the two targets, 10783 jobs.

None of the logs contains `error` or `warning:`; the only non-`✔` lines are the replayed
`info:` lines of the dependency `HexBareiss`. Not built: nothing else exists in this trimmed
tree. No git command was run.

Axioms (`rows-axioms.out`, temporary file outside the tree, `lake env lean`, deleted):
`[propext, Classical.choice, Quot.sound]` for `strongly_polynomial_optimization`,
`strongly_polynomial_feasibility`, `onlineMinorCompression`, `epoch_realization`,
`all_prefixes_extend`, `fiber_manuscript_value_height`, `clipping_rows_clear`,
`bounded_integer_obstruction`.

`Optimization.lean`, `Feasibility.lean` and `Compression/ServiceTheorem.lean` (which hold
the two top-level theorems and `onlineMinorCompression`) are not in the patch: their
statements are textually the ones of the reference; `#check` of the three is in
`rows-axioms.out`.

## 1. The plan of `W8-REPORT.md` §3, claim by claim

| claim | verdict |
|---|---|
| `runMinorRequest` (`RequestAlgorithm.lean:75`) returns `requestSlope z i = -z i / z last` (`Request.lean:164`) and an offset `k/q` | correct; `q = paperGrid N` in all three producers |
| one denominator `|z last| ≤ requestCutoff` for the coefficient row | correct (`requestGraph_coords_le`). Proved as `runMinorRequest_commonDenominator`, `RequestSize.lean:89`. It needs **no** hypothesis on the oracle, the rounding or the basis: only `runMinorRequest … = some f` and `0 < q` |
| completed minors: ternary coefficients, offsets `k/E` (`exists_completed_affineFamily`, `Representatives.lean:58`) | correct |
| endpoints of `comparisonRow` are multiples of `1/E`; proved inside `comparisonRow_endpoint_bounds` (`AffineRows.lean:212`), stated only as `den ≤ E` | correct. The integrality is now the statement of `comparisonRow_endpoint_grid` (`AffineRows.lean:225`); `comparisonRow_endpoint_bounds` (`:268`, statement unchanged) is derived from it |
| a four-term row is cleared by `E·∏ D_u ≤ E·C^4` to integers `≤ (B+17+4C)(E·C^4) = H` | correct: `clipping_rows_clear`, `AffineRows.lean:307`, stated with separate bounds `C` (magnitudes) and `D` (denominators): cleared height `(B+17+4C)(E·D^4)` |
| (b) new clause in `GoodRequestRows`, "supplied by `knownRequestFamily_spec`" | the clause is needed; it is **not** routed through `knownRequestFamily_spec`. A separate hypothesis-free lemma `knownRequestFamily_commonDenominator` (`RequestFamily.lean:154`) supplies it, so `knownRequestFamily_spec`, `knownRequestFamily_spec_of_raw`, `latticeRequestRaw_family` keep their statements |
| (c) "the same clause through `exists_completed_affineFamily`" | done without a new hypothesis: `exists_completed_affineFamily_structured` (`Representatives.lean:59`) has the old hypotheses and two more conclusions (accepted rows are the known rows padded by zeros; the other rows are integral with offset `k/D`). `exists_completed_affineFamily` (`:129`, statement unchanged) is its corollary |
| (e) variants of `exists_integer_projection_system_of_unit` and `exists_common_denominator_feasible_with_fixed`; `RowClears` has the right shape | correct. `RowClears` is used unchanged through `rowClears_of_clearsTo` (`PinnedPoint.lean:72`) |
| (f) `fiberClearedRowBound d B := B` | **not done this way**: redefining it would make the kept theorems `exists_integer_projection_system_of_unit`, `rational_projection_of_preserving_affine_tests_of_unit`, `preserves_generator_fiber` false. `fiberClearedRowBound` and those theorems are unchanged; `fiberProjectionBudget` now sums `projectionCoefficientBound d H` directly |
| `epoch_realization`, `epoch_commit_extends_accepted` gain a hypothesis | correct |
| predicted `log2` row 22, 39, 62, 86, 110, 134 and `12·w^4` | exact |
| estimate 350-450 lines, about 14 files | item 1: 16 files, +719/−90 lines of patch (about 130 of the added lines are moved or re-stated text) |

## 2. Edits

### Item 1: rows cleared by one multiplier

* **`ClearedRows.lean`** (new, 101 lines). `integralRat` (`:24`, the subring of integral
  rationals), `natAbs_le_of_cast_eq_mul` (`:30`),
  `CommonDenominator T E v c` (`:41`: one `D ≤ T` with `D•v` integral and `D·E·c` integral),
  `.mono`, `.of_forall` (padding/relabeling), `commonDenominator_of_integral` (`:62`),
  `ClearsTo T v c` (`:74`: one multiplier `M ≤ T` with `M•v`, `M·c` integral of magnitude
  `≤ T`), `.mono`, `.comp`, `clearsTo_of_unit` (`:91`).
* **`AffineRows.lean`**: `boundedSum_abs_le` (`:130`), `comparisonRow_endpoint_grid` (`:225`),
  `comparisonRow_endpoint_bounds` re-derived (`:268`), `clipping_rows_clear` (`:307`).
  `clipping_system_height`, `clipping_entries_bounds`, `boundedSum_bounds` unchanged.
* **`RequestSize.lean:89`** `runMinorRequest_commonDenominator`.
* **`RequestFamily.lean:154`** `knownRequestFamily_commonDenominator`.
* **`Representatives.lean:59,129`** as in the table above.
* **`ProjectionRational.lean`**: `clearedTestBitBound` (`:45`),
  `clearedTestBitBound_le_fiberTestBitBound` (`:51`, 'new ≤ old'),
  `cleared_test_height_le_pow` (`:110`), `exists_integer_projection_system_of_cleared`
  (`:334`), private `integer_projection_presentation_of_cleared` (`:373`),
  `rational_projection_of_preserving_affine_tests_of_cleared` (`:404`). The `…_of_unit`
  theorems are unchanged.
* **`FiberProjection.lean:59`** `preserves_generator_fiber_of_cleared`;
  `preserves_generator_fiber` unchanged.
* **`PinnedPoint.lean`**: `rowClears_of_clearsTo` (`:72`);
  `exists_common_denominator_feasible_with_fixed_of_rows` (`:251`, the former proof with the
  row hypothesis abstracted to `RowClears T (T*G) q`);
  `exists_common_denominator_feasible_with_fixed` (`:315`, statement unchanged, now a
  corollary); `exists_common_denominator_feasible_with_fixed_of_cleared` (`:339`, bound
  `(s+1)!·T^(s+1)·G`).
* **`BitBudget.lean`**: `fiberProjectionBudget` (`:24`), `fiberProjectionBudget_term_le`
  (`:27`), `fiberProjectionBits` (`:35`); new `clearedPointCap s H G = (s+1)!·H^(s+1)·G`
  (`:324`) with `_mono`, `clearedPointCap_le_pinnedPointCap` (`:335`, 'new ≤ old'),
  `_le_two_pow`, `clearedPointBits`, `clearedPointHeight_le_two_pow`, `clearedValueBits`
  (`:364`), `clearedValueHeight_le_two_pow`, `clearedValueBits_mono`,
  `clearedValueBits_le_pinnedValueBits` (`:387`, 'new ≤ old'),
  `cleared_uniform_value_height_le_two_pow` (`:397`); the formula (`:487`);
  `fiber_manuscript_value_height` (`:512`); the former statement about `pinnedPointCap` kept
  as `fiber_manuscript_value_height_pinned` (`:549`) with its own exponent `pinnedValueBits`.
  All `pinned…`, `fiber…` definitions and theorems are kept.
* **`Epoch.lean`**: `epochValueCap` (`:78`), `epoch_realization` (`:95`),
  `epoch_commit_extends_accepted` (`:156`).
* **`AdaptiveRequests.lean`**: `GoodRequestRows.common` (`:81`);
  `all_successful_requests_extend` (`:88`) passes it on.
* **`RequestGraphRounding.lean:59`**, **`RequestNative.lean:67`**, **`RequestRows.lean:13`**:
  the three producers of `GoodRequestRows` prove the new field.
* **`ProxyFuel.lean:56,69`** (private lemmas): the kept cutoff formula
  `proxyRoundingInputFormula` / `manuscriptProxyFuelFormula` is **unchanged**; the private
  'new ≤ old' lemma `fiberCommitInputBits_le_coarse` is re-proved for the smaller exponent.
* **`RoundingBudgets.lean:70,81`** (private procedures `proj`, `fiber`): compute the new
  `fiberProjectionBudget`.

### Item 2: square subsystem instead of the Gram matrix

* **`Projection.lean`**: import of `ProjectionVertex`;
  `exists_bounded_square_integer_solution` (`:149`): independent columns give a nonsingular
  square subsystem (`exists_feasible_tight_submatrix` of `ProjectionVertex.lean`, applied to
  the homogeneous system, already provides the row selection), Cramer on it, bound
  `n!·B^n`. `projectionMultiplierBound d B = (d+1)!·(max 1 B)^(d+1)` (`:208`, was
  `(d+1)!·((d+1)·max 1 B^2)^(d+1)`). `bounded_integer_obstruction` (`:214`) uses the new
  lemma; `exists_bounded_scaled_integer_solution` (Gram) is kept.
* **`ProjectionCuts.lean:21`** `projectionCoefficientBound_le_pow`: statement unchanged (old
  exponent kept as an upper bound), proof adapted.
* **`ProjectionRational.lean`**: `projectionCoefficientBound_le_two_pow_square` (`:62`,
  exponent `n + n·n + u·n + u`); `projectionCoefficientBound_le_two_pow` (`:79`, statement
  unchanged, now derived); `clearedTestBitBound d L = n + ((n·n + L·n) + L)`.
* **`BitBudget.lean`** formula: `cuts := … n*n+L*n …`; **`ProxyFuel.lean:69`**,
  **`RoundingBudgets.lean:70`** follow.

### Item 3: lower-order slack

* (3a) no bits for the `max` with `2E`: `cleared_dominant_value_height_le_two_pow`
  (`BitBudget.lean:414`) takes `2·2^(B+7) ≤ X`; `a := w+3N+B+13`.
* (3b) `fiberProjectionBits = 1 + clearedTestBitBound width L` (`BitBudget.lean:35`): the
  summands' exponents increase strictly, so the sum over the dimensions is at most twice its
  last term (`fiberProjectionBudget_le_two_pow`, `:37`, by induction).
* (3c) denominators bounded separately from heights: `epochClearedHeight B E C D =
  (B+17+4C)(E·D^4)` (`Epoch.lean:26`), `epochClearedHeight_le_epochRowHeight` (`:30`,
  'new ≤ old'); `epochHeightFor` (`AdaptiveRequests.lean:46`) uses it with
  `D = requestCutoff (k+1)`; `clearedClipBits`, `clearedClipHeight_le_two_pow`,
  `clearedClipBits_le_fiberClipBits` (`BitBudget.lean:158-174`),
  `manuscript_request_cutoff_le_two_pow` (`:431`); `L := … (w+3N+6)*4`. The previous cap is
  kept as `fiber_manuscript_value_height_cleared` (`:532`). `epochRowHeight` is kept.
  `RoundingBudgets.lean:63` (private `height`) computes the new `epochHeightFor`;
  `ProxyFuel.lean:81` `manuscript_commit_inputWidth` is stated for the new height.

## 3. Statement changes, and who supplies what

**A. New clause threaded (the only places where a hypothesis was added).**

1. `structure GoodRequestRows` (`AdaptiveRequests.lean:72`): new field `common` (`:81`):
   every accepted row has `CommonDenominator (requestCutoff (J.card+1)) (paperGrid N)`.
   *Suppliers:* all three constructors of the structure in the tree,
   `requestUsingSigns_goodRequestRows`, `nativeMinorRequest_goodRequestRows`,
   `latticeRequestRaw_goodRequestRows`, each by `knownRequestFamily_commonDenominator`, whose
   only hypothesis is `0 < q`. The instance used by the machine model is
   `nativeMinorRequest_goodRequestRows` at `MinorNative.lean:57` (unchanged text).
   *Consumers* (text unchanged, assume more through the structure):
   `all_successful_requests_extend`, `all_prefixes_extend`,
   `minor_transcript_guarantees_all`, `minor_transcript_guarantees`.
2. `epoch_commit_extends_accepted` (`Epoch.lean:156`): new parameter `D`, new hypotheses
   `hD : 0 < D` and `hd : ∀ u ∈ accepted, CommonDenominator D E (known.coefficient u)
   (known.offset u)`; `hγ` is at `epochClearedHeight B E (max H (2E)) D` (was
   `epochRowHeight B E (max H (2E))`); the cap in the conclusion is `epochValueCap … C D`.
   *Supplier:* its only caller `all_successful_requests_extend`, with
   `D = requestCutoff (J.card+1)`, `hD` by `Nat.mul_pos`, `hd = hrows.common J hJ`.
3. `epoch_realization` (`Epoch.lean:95`): new parameter `D`; `hC : 0 < C` replaced by
   `hD : 0 < D`; new `hden : ∀ u, CommonDenominator D E (F.coefficient u) (F.offset u)`;
   `hγ` at `epochClearedHeight B E C D`; cap `epochValueCap … C D`.
   *Supplier:* its only caller `epoch_commit_extends_accepted`, which proves `hden` for the
   completed family from `hd` on the accepted rows and from the shape of the other rows
   (`exists_completed_affineFamily_structured`).

Nothing is vacuous: the chain ends in a lemma about the definition of `runMinorRequest`.

**B. Explicit statement text changed, no hypothesis added.**

4. `fiberProjectionBudget_term_le` (`BitBudget.lean:27`): left side
   `projectionCoefficientBound d H` (was `… (fiberClearedRowBound d H)`).
5. `fiber_manuscript_value_height` (`BitBudget.lean:512`): the cap on the left is
   `pinnedValueCap dim C (clearedPointCap dim H …)` with
   `H := (B+17+4C)(E·requestCutoff(k+1)^4)` (was `pinnedPointCap` and `E·C^4`); right side
   `2^(onlineMinorBitPolynomial.eval N)` as before. Used only by
   `all_successful_requests_extend`.
6. `manuscript_commit_inputWidth` (`ProxyFuel.lean:81`, machine layer):
   `H := (B+17+4C)(E·requestCutoff(j+1)^4)` (was `E·C^4`); conclusion unchanged. Its only
   user `manuscript_commit_fuel` (`ProxyFuelQueries.lean`) is unchanged in text.
7. Private procedures `proj`, `fiber`, `height` of `RoundingBudgets.lean` (types follow the
   definitions; `epochBudgetP` etc. unchanged in text).

**C. Definitions changed in value** (statements that mention them change only through them):
`fiberProjectionBudget`, `fiberProjectionBits` (hence `fiberCommitInputBits`,
`fiberCommitBits`, `fiberPinnedHeight`, …), `projectionMultiplierBound` (hence
`projectionCoefficientBound`; `bounded_integer_obstruction`, `exists_bounded_projection_cut`,
`projection_of_preserving_affine_tests`, `rational_projection_…` become stronger),
`epochValueCap` (one more argument), `epochHeightFor`, `onlineMinorBitFormula`.
`ValidEpochCommit` is unchanged in text; it refers to the smaller budget, its producers
`epochCommit_valid`, `computedEpochCommit_valid`, `computedEpochCommitWith_valid` are
parametric in the row height and unchanged. The hypotheses
`ValidEpochCommit … (epochHeightFor N J.card)` of `all_successful_requests_extend`,
`all_prefixes_extend`, `minor_transcript_guarantees(_all)` are supplied, as before, by
`MinorNative.lean` for the same `epochHeightFor`.

**D. Statements unchanged, proofs changed:** `comparisonRow_endpoint_bounds`,
`exists_completed_affineFamily`, `exists_common_denominator_feasible_with_fixed`,
`projectionCoefficientBound_le_pow`, `projectionCoefficientBound_le_two_pow`,
`bounded_integer_obstruction`, `fiberProjectionBudget_le_two_pow`, `fiberValueBits_mono`,
`pinnedValueBits_mono`, `all_successful_requests_extend`, the three `…_goodRequestRows`,
and the private `projectionInputBits_mono`, `fiberCommitInputBits_le_coarse`.

**Machine-model layer.** `proxyRoundingInputFormula`, `manuscriptProxyFuelFormula` (fuel),
the clocks and the resource polynomials are unchanged. `RoundingBudgets.budgetBound` is the
bound carried by the procedure `both`, so it follows the three private procedures; its users
treat it as an opaque polynomial and recompiled unchanged (as for the w8 patch).

## 4. Patches

* `rows.patch`: `diff -uN` of the 18 files against the same paths under
  `upstream-build-w8`, headers `--- a/OAI/…` / `+++ b/OAI/…`. Round trip: applied with
  `patch -p1` to a fresh copy of the 17 reference files (the 18th is created) and compared
  byte for byte with this directory.
* `rows-checkpoint-1.patch` (item 1, 16 files), `rows-checkpoint-2.patch` (items 1-2,
  18 files), `rows-checkpoint-3.patch` (items 1-3): same format, each saved after the full
  build of its item and round-trip tested. `rows.patch` differs from checkpoint 3 by one
  deleted redundant line in `ProxyFuel.lean`.

## 5. What remains

1. **Leading constant `6 → 5`.** `cuts ≈ n·n + L·n`: the `n·n` comes from
   `(d+1)! ≤ 2^((d+1)·(d+1))` in `projectionCoefficientBound_le_two_pow_square`. With the
   manuscript width `d+1 ≤ 2^(3N+4)` (as in `manuscript_request_cutoff_le_two_pow`) the
   factorial costs `(d+1)(3N+4)` bits, which is of lower order. Needs an `N`-specific
   variant of `fiberProjectionBudget_le_two_pow`; not started.
2. **`L ≈ 5w`** is the cleared height of a four-term row: four denominators `≤ 2^κ` and one
   magnitude, `κ = w+3N+6` the bits of the request cutoff. The magnitude is still taken
   from the height `C = requestCutoff·E`, although the coefficients and offsets of a request
   row are bounded by `requestCutoff` in absolute value; using that needs one more clause
   in `GoodRequestRows` and saves `B+7` bits of `L` (lower order).
3. **`commitment ≈ m·w^2`** (`fiberCommitCapFormula`): not a loss against the rounding
   lemma of `Lattice/Rounding.lean`; lowering the degree 12 needs a different rounding
   lemma, as noted in `W8-REPORT.md`.

## 6. Failures and incidents

* Item 3, first attempt: `all_successful_requests_extend` timed out (`whnf`, 200000
  heartbeats) at `by dsimp [requestCutoff]; positivity` for `0 < requestCutoff (J.card+1)`.
  Replaced by the term `Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)`.
* The session scratch directory turned out to be shared with another agent, which
  overwrote my helper script `mkpatch.sh` with its own script of the same name. Running it
  created one stray file `/Users/mike/Git/stronglypolynomial/rows-checkpoint-3.patch`
  (a diff of two other build directories). I deleted that file; nothing else outside this
  directory was written. The checkpoint was then regenerated with a script under a private
  name. Conversely, my script sat at that shared path from 11:10 to 11:27; had the other
  agent run it in that window it would only have written a patch of its own tree to the
  output name it passed (it writes nowhere else).
