# Skeleton size, `sigma`, probes and rounds of the price search: constraint system and retuning

Build directory: `/Users/mike/Git/stronglypolynomial/upstream-build-sigma` (Lean v4.34.1, pins
unchanged, width, clock and radius patches left in place). Paths are relative to
`OAI/Optimization/LinearProgramming/`. Line numbers refer to the files *before* this change,
i.e. to `/Users/mike/Git/stronglypolynomial/upstream-build-radius`.

## Result

| quantity | where | old | new |
|---|---|---|---|
| skeleton size `d` (slots of an expert) | `PriceGame/Experts.lean:36` | 64 | 12 |
| violation threshold `δ` | `PriceGame/StatesMass.lean:177`, `ChargingProbe.lean:43-45` | 1/16 | 1/16 (unchanged) |
| quantile bands: feedback / pivot | `PriceGame/ChargingQuantile.lean:70-75` | `(0,δ/2)` / `(δ/2,δ)` | `(0,15δ/16)` / `(15δ/16,δ)` |
| pivot probability cap | `ChargingProbe.lean:54` | `32·mᵢ` | `256·mᵢ` |
| gain of a passing probe | `ChargingProbe.lean:57` | `mass/2` | `3·mass/128` |
| "many failed calls" threshold | `Charging.lean:156,293` | `δ/32` | `δ/256` |
| one-step transfer constant `C₀` | `ChargingTransfer.lean:194` | `8·16^65 = 2^263` | `64·16^13 = 2^58` |
| `chargeSigma` = `Moment.sigmaQ` = `Moment.sigma` | `ChargingState.lean:18`, `Moment.lean:14`, `MomentConstants.lean:13` | `2^-272` | `2^-70` |
| `tau = eta` (`etaQ`) | `MomentConstants.lean:14-15`, `MomentRational.lean:12` | `sigma/8 = 2^-275` | `sigma/4 = 2^-72` |
| `scale = 2/sigma` | `MomentConstants.lean:16` | `2^273` | `2^71` |
| threshold of `trialBranch_of_threshold` | `MomentConstants.lean:44` | `277·2^274` | `74·2^72` |
| `Moment.probes` = `Complexity.probes` | `MomentConstants.lean:17`, `Complexity.lean:16` | `2^557+1` | `2^150+1` |
| trial tree nodes `trial_nodes_le` | `Complexity.lean:52` | `(2N)^559` | `(2N)^152` |
| probe log `probeBranchPow_le` | `TrialQueryArithmetic.lean` | `(2(N+1))^560` | `(2(N+1))^153` |
| per-trial queries `queryBound_polynomial` | `TrialExecutionComplexity.lean` | `(2(N+1))^561` | `(2(N+1))^154` |
| `skeleton_size_power` | `LearningPolynomial.lean:46` | `B^201` | `B^43` |
| `exceptionExponent` | `LearningPolynomial.lean:61` | 225 | 57 |
| tests per probe | `LearningSkeleton.lean:182` | 4160 | 156 |
| `catalogueExponent` | `LearningPolynomial.lean:85` | `1+(201+1692·66^2)` = 7 370 554 | `1+(43+466·14^2)` = 91 380 |
| `rounds N R` | `CampaignRounds.lean:13` | `x^130·x^130 = x^260` | `x^42·x^42 = x^84` |
| `recursive_query_bound` | `RecursiveRecovery.lean` | `x^989` | `x^284` |
| `recursive_query_bound_machine`, `campaignSolver_queryBound` | `RecursiveRecovery.lean`, `ControlSign.lean` | `2^989·(…)^989` | `2^284·(…)^284` |
| `subspaceQueryClock n`, `subspaceMinorCallsPolynomial` | `Geometry/DimensionBounds.lean` | `(n+bits+3)^989` | `(n+bits+3)^284` |
| `Replay.fuelPolynomial` | `ControlReplayBound.lean` | `x^260·(5(2x)^559+(2(x+1))^561)+1` | `x^84·(5(2x)^152+(2(x+1))^154)+1` |
| `Wire.queryPolynomial` | `ControlCampaignWirePolynomial.lean` | `Formula.query 260 561` | `Formula.query 84 154` |

`x = inputSize N R = N + R.size + 1`. In `N` and `log R` separately the query bound is
`x^84 · N · (2N)^153` (old: `x^260 · N · (2N)^560`).

Not lowered (kept as upper bounds, see section 3): the machine-layer score cap `(2N)^274`
(the scores are now `≤ (2N)^72`), the arity dispatch `Fin 66` of the learning machines and
`Bits.commonDenominator = lcm(1..66)`.

No `sorry`, `axiom`, `native_decide`. No theorem deleted.

## Final build

    lake build OAI.Optimization.LinearProgramming.Optimization OAI.Optimization.LinearProgramming.Feasibility
    Build completed successfully (10781 jobs).

Logs: `sigma-build-8.log` (full build of the final sources, 224 modules rebuilt, no warning,
no error), `sigma-build-final.log` (confirming run, nothing rebuilt), `sigma-build-all.log`
(every one of the 1554 `.lean` files under `OAI/` passed as a target: 10783 jobs, only the
two aggregates `OAI/WidthAll`, `OAI/WidthExtra` were stale). Earlier logs: `-1`, `-2`, `-3`
(checkpoint 1), `-4`, `-5` (checkpoint 2), `-6` (checkpoint 3), `-7` (partial). No git
command was run.

No proof failed at any stage. Repairs after a first build were three warnings, all in lines
changed by this patch: two "exponent exceeds the threshold" (`RecursiveRecovery.lean`,
`TrialExecutionSize.lean`; removed before checkpoint 1) and one unused-hypothesis linter
warning in `MomentThreshold.roundedScore_moment` (step 4 below; the binder is now `_hσ`).

`sigma.patch`: `diff -uN` of the 69 changed files against `upstream-build-radius`, headers
`--- a/OAI/...`, `+++ b/OAI/...`; applied with `patch -p1` to a fresh copy of those files and
compared byte for byte with this directory (`sigma-mkpatch.sh`). Checkpoints, each built through both targets:

| file | content | probes | per trial | rounds | `recursive_query_bound` |
|---|---|---|---|---|---|
| `sigma-checkpoint-1.patch` | `d = 44` only | `2^397+1` | 401 | `x^195` | `x^716` |
| `sigma-checkpoint-2.patch` | `d = 12`, new charging constants | `2^152+1` | 156 | `x^87` | `x^296` |
| `sigma-checkpoint-3.patch` | plus two tighter absorptions | `2^152+1` | 156 | `x^84` | `x^287` |
| `sigma.patch` | plus `eta = tau = sigma/4` | `2^150+1` | 154 | `x^84` | `x^284` |

`sigma-retune.py D S P [--core2] [--tight] [--moment4]` regenerates the changed files from
`upstream-build-radius` and checks the numerical side conditions first (final state:
`12 70 150 --core2 --tight --moment4`; checkpoint 1: `44 192 397`; checkpoints 2 and 3 came
from earlier revisions of the script and differ from its present output in a few local
hypothesis names and one docstring).

## 1. The constraint system

Symbols: `F = 8`, `f = 1/2` mass factors; `δ` violation threshold; `d` skeleton size; `κ` the
split point of the quantile band; `c_p` cap on pivot probabilities; `θ` gain fraction of a
passing probe; `φ` failure fraction; `P_c` pivot part of the transfer; `C₀` transfer constant;
`σ = 2^-S`; `τ, η` moment rates, `ε` the share of `σ` given to the incoming moment; `C` score
scale; `r = probes = 2^P+1`; `T = rounds = x^p`. "Old" is the value before this patch.

**States (not changed).**
* (M1) `StatesMass.lean:32` `factor = 8` or `1/2`; `:176-180` `child_mass_le_one`:
  `f·(mass of S) + F·(mass of U) ≤ 1` needs the strict violators `U` to have mass `≤ 1/16`.
  So `δ ≤ (1-f)/F = 1/16`. Used as `admissibleTest` (`ChargingProbe.lean:43-45`),
  `StatesReachable.lean:164,187`, `ChargingActualProbe.lean:109,120`.
* (M2) `StatesMass.lean:29` `depth n = log2 n + 1`, forced by `F·f = 4`
  (`weight_product` `:80`, `depth_first` `:91`).

**Charging (Section 6).**
* (Q) `ChargingQuantile.lean:80-88` `quantile_pivots`: pivots are drawn from the mass band
  `(κδ, δ)`, so `p_i ≤ m_i/((1-κ)δ) =: c_p·m_i`, the mass strictly above a pivot is `< δ`, and
  the common feedback set (band `(0, κδ)`) has mass `≥ κδ`. Old `κ = 1/2`: `c_p = 32`, mass
  `≥ 1/32`.
* (S) `ChargingSampling.lean:84-98` `high_surplus_expected_gain`: a tuple of `d` draws that
  hits the feedback set gains 1, otherwise `≥ -1`; so the gain is `≥ 1 - 2(1-κδ)^d`, and
  this must be `≥ θ`. Old: `(31/32)^64 ≤ 1/4`, `θ = 1/2`. The low case (`:211-227`) gives
  `gain ≥ mass`, which is `≥ θ·mass` for any `θ ≤ 1`.
* (P) `ChargingProbe.lean:49-57` `ProbeTest`: `cap : density (some i) ≤ c_p·m_i`,
  `pass_gain : θ·positiveMass ≤ G`.
* (G1) `Charging.lean:91-109` `expected_probe_gain`: with median mass `≥ δ/2` and failed probe
  fraction `≤ 2φδ`: mean gain `≥ θ·δ/2 - (1+θ)·2φδ =: g₀·δ`. Old: `δ/4 - (3/2)(δ/16) ≥ δ/8`.
* (G2) `Charging.lean:259-262`: fewer than `φδ` failures among both halves gives probe
  failures `≤ 2φδ` and final failures `< 1/2`.
* (T) `ChargingTransfer.lean:257-269` child mass `≤ F·` parent mass; `:133-138` one slot
  costs `2F = 16`; `:140-179` `sum_childPivot_le` needs `P_c ≥ max(1, 2c_p, 4F)`; `:185-223`
  `one_step_transfer`: `C₀ = 2·(2F)^d·P_c`. Old `P_c = 64`, `C₀ = 8·16^(d+1)`. In
  `Charging.lean`/`ChargingTrial.lean` this is written `8/δ^(d+1)`; that equals `C₀` only
  because `2F = 1/δ` (`ChargingState.lean:96`).
* (D) `Charging.lean:150-168` `deeper_charge_threshold`: `σ ≤ φδ/C₀`.
* (L) `Charging.lean:113-125` `local_charge_threshold`: `σ ≤ M^d/4 · g₀δ` for every active
  mass `M ≥ δ`, i.e. `σ ≤ δ^(d+1)·g₀/4`.
* (σ) `Charging.lean:268-309` `failed_node_charge` takes `σ = φδ/C₀` (old
  `δ/(32·(8/δ^(d+1)))`); instantiated at `d = 64`, `δ = 1/16` in
  `ChargingInduction.lean:46,85`, named `chargeSigma` (`ChargingState.lean:18`), identified
  with `Moment.sigmaQ` (`StatesChargingScores.lean:44`) and `Moment.sigma`
  (`Moment.lean:17`). Old: `2^-4 / (2^5 · 2^263) = 2^-272`. (D) is the binding one; (L) had
  a factor `2^7` to spare.

**Moment (Section 5).**
* (E1) `MomentThreshold.lean:50-76` `roundedScore_moment`: `C ≤ K`,
  `1 + 2·2^(-Kσ/4) ≤ 2^τ`, and the incoming moment `≤ 2^(εKσ)`, old `ε = 1/8`. Its proof
  has the tail `2·2^(-Kσ(1/2-ε))`, so with `ε = 1/8` it only used `1/4` of the available
  `3/8`. `C = scale = 2/σ` (`Charging.lean:57-76` turns mean gain `σ` into one unit of
  score).
* (E2) `MomentGroups.lean:44-65` deeper experts: `K = 2r`; `hrhs` (`:60-63`) forces `τ = εσ`.
* (E3) `MomentGroups.lean:14-41` local experts: `K = η·r/ln 2`; `hscale` (`:28-33`) matches
  `exp(η²r)` of `MomentLocal.lean:95-126` with `2^(εKσ)` and forces `η = εσ`.
* (E4) `MomentConstants.lean:44-68`: `L` with `2·2^-L = τ/2`, and `K ≥ 4L/σ = L·2^(S+2)`.
  For (E2) this is `2r ≥ L·2^(S+2)`; for (E3) `r ≥ L·2^(S+2)·ln 2/η`. Old (`ε = 1/8`,
  `L = S+5`, `ln 2 ≤ 9/10`): `2^P ≥ (9/10)·L·2^(2S+5)`.
* (E5) `Majority.lean:212-226`, `Campaign.lean:126-131`: `τ + log2(64/63) < 1/8` (no
  constraint in practice).
* (N) `Complexity.lean:52-59`, `TrialQueryArithmetic.lean`, `TrialExecutionComplexity.lean`:
  nodes `(2r+1)^depth ≤ (2N)^(P+2)`, queries `≤ (2(N+1))^(P+4)`.

**Learning and vote (Section 7).**
* (K1) `Skeletons.lean:118-119`: `#skeletons ≤ depth·2·(2N²)^d·(1+depth·2N²)`;
  `Experts.lean:53` `sources ≤ d+1`, hence `d+2` compact coordinates.
* (K2) `LearningReset.lean:36-46`, `PhasesTrace.lean:80`: exceptions
  `E ≤ #skeletons·(d+2)²·(1+(d+2)(1+size R))`.
* (K3) `LearningSkeleton.lean:182` `d(d+1)` tests per probe; `LearningPool.lean:86-94` pool
  `m ≤ T·#skeletons·(2·T·probeBudget·d(d+1)+1)^((d+2)²)`.
* (V) `Majority.lean:165-210`: `E + (E+1)·log2(64m) < T/4`, used as `E ≤ X^e`
  (`exception_size_power`), `m ≤ (XT)^c` (`catalogue_size_power`),
  `4(13+2c(e+1+j+1)) < 2^j` (`trial_exponent_adequate`), `T = X^(e+1+j)`
  (`CampaignRecovery.lean:19-22,206-209`).

**Free and forced.** `F, f, δ` belong to the states layer and its machine encodings. Given
them, the free parameters are `d, κ, θ, φ` and `ε`; everything else follows:
`c_p = 1/((1-κ)δ)`, `P_c = max(2c_p, 32)`, `C₀ = 2·16^d·P_c`, `σ = φδ/C₀`, `τ = η = εσ`,
`P` by (E4), the exponents of Section 7 by (K1)-(V). The constraints on the free ones are
(S) `1 - 2(1-κδ)^d ≥ θ`, (L) `g₀ = θ/2 - 2φ(1+θ) ≥ 4φ/(C₀·δ^d)` (the lemmas use the
rounder `g₀ ≥ 1/512`, which keeps `local_charge_threshold` valid for every `δ ≤ 1`), and
`ε ≤ 1/4` (tail exponent `1/2 - ε ≥ 1/4`).

So `S = log2(1/φ) + 4 + 1 + 4d + log2 P_c`. Nothing in this system needs `d = 64`: with the
old `κ, θ` constraint (S) reads `(31/32)^d ≤ 1/4`, which holds from `d = 44` on.

## 2. Retuning: estimates and what was done

Estimates were computed from the system above before each step; the built values agree with
them, because every exponent is determined by `(d, S, P)`. Row (iii a) was not built: its
numbers are estimates only.

| candidate | change | `S` | probes exp. | rounds exp. | cost |
|---|---|---|---|---|---|
| (i) smaller skeleton, nothing else | `d = 44` | 192 | 397 | 195 | literals only; built (checkpoint 1) |
| (ii) larger `sigma` at `d = 64` | none available | 272 | 557 | 260 | (D) is tight up to the chosen `φ`; the slack `2^7` is in (L), not binding |
| (iii a) `θ, φ` | `d = 23`, `θ = 1/32`, `φ = 1/256` | 111 | 234 | 126 | 5 statements in the charging core; superseded |
| (iii b) `θ, φ, κ` | `d = 12`, `κ = 15/16`, `θ = 3/128`, `φ = 1/256` | 70 | 152 | 87 | (iii a) plus quantile and transfer constants; built (checkpoint 2) |
| (iv) rounds | follows `d` (`3d+9`); `depth ≤ N`, multiplier | – | – | 84 | `LearningPolynomial.lean` only; built (checkpoint 3) |
| (iii c) moment constants | `ε = 1/4`: `η = τ = σ/4`, `ln 2 ≤ 4/5` | 70 | 150 | 84 | 7 files; built (final) |

A search over `d`, `κ = 1-2^-a`, `φ = 2^-b` and the largest admissible `θ` (a script, not
Lean) gives `S = 70` as the minimum of this family; `d = 11` needs `κ ≥ 127/128` and ends at
the same `S`.

**Step 1 (checkpoint 1): `d = 64 → 44`.** Pure substitution of `64`, `65 = d+1`,
`66 = d+2`, `4160 = d(d+1)` in the source-level files, with `(31/32)^44 ≤ 1/4`. `S = 192`,
`L = 197`, `P = 397`.

**Step 2 (checkpoint 2): `d = 12` with re-chosen charging constants.**
`κ = 15/16`: `c_p = 256`, `P_c = 512`, `C₀ = 2·16^12·512 = 64·16^13`; (S)
`(241/256)^12 ≤ 125/256`, so `θ = 3/128`; `φ = 1/256`; (G1)
`(3/128)(δ/2) - (131/128)(δ/128) = 61δ/16384 ≥ δ/512`; (L) `δ^(d+2)/16384 ≤ δ^(d+1)/2048`;
`σ = δ/(256·(64/δ^(d+1))) = 2^-70` at `δ = 1/16`. `L = 75`, `P = 152`.

**Step 3 (checkpoint 3): two absorptions in the closed forms.**
* `skeleton_size_power`: `depth N ≤ N` (from `Nat.log2_lt`, `Nat.lt_two_pow_self`) instead of
  `≤ B^2`: `3d+9 → 3d+7 = 43`. `exception_size_power`: `1+14(1+size R) ≤ 32·X ≤ X^6`
  instead of `X^7`. `e = 43 + 8 + 6 = 57`, `p = e + 1 + j = 84` with gap `j = 26`.
* `RecursiveRecovery.lean`: split the exponent of `(2N)` into blocks of ten plus a remainder
  with its own lemma, instead of rounding it up to a multiple of ten.

**Step 4 (final): `ε = 1/8 → 1/4`.** `tau = eta = sigma/4`, `etaQ = sigmaQ/4`; the incoming
moment in `roundedScore_moment` is `2^(Kσ/4)` and its tail is then exactly the `2^(-Kσ/4)`
of `hbranch` (the proof no longer needs `0 ≤ σ`); `L = 74`; `ln 2 ≤ 4/5` (from
`1 + x + x²/2 ≤ exp x`). (E4) becomes `2^P ≥ (4/5)·74·2^144`, so `P = 150`. Gap `j = 26`
again: `4(13+2·91380·85) = 62 138 452 < 2^26`, and it fails for 25. One trial:
`153 = 10·15 + 3`, new private `double_pow_three_le : (2N)^3 ≤ (N+1)^4`,
`N·(2N)^153 ≤ x·((x^13)^15·x^4) = x^200`; `284 = 84 + 200`.

## 3. Edits

69 files (68 in `PriceGame/`, plus `Geometry/DimensionBounds.lean`).

**A. Skeleton size (literal `64 → 12`, `65 → 13`, `66 → 14`, `4160 → 156`).**
`Experts` (type `Skeleton`, `tuple`, `origin`, `card_sources_le ≤ 13`, `accepts`, `utility`,
`pairTest`, `outsideTest`, `testsAt`), `Skeletons` (`enumerate`, `length_enumerate_le`),
`ChargingSampling`, `ChargingSamplingBand`, `ChargingProbe`, `ChargingInduction`,
`ChargingState`, `ChargingSkeleton`, `ChargingExpertsAllocation`,
`ChargingRecordedAllocation`, `ChargingActualProbe`, `ChargingColdLists`,
`ChargingColdSkeletons`, `StatesReachable`, `TrialExecutionCharge`, `TrialMarketDataBounds`,
`ControlCampaignData`, `LearningPackedTests`, `LearningSkeleton` (`coord_card_le ≤ 14`,
`testsAt_length_le ≤ 156`), `LearningPool`, `LearningReset`, `PhasesTrace` (`budget`),
`CampaignRecovery` (`RootSkeleton`).
RAM side: `ChargingColdLists.rowExperts`/`rowExpertsP` build 12-tuples
(`tupleWordsP Nat.bits 0 12`); `ControlEncodingBounds.expertBound` and
`FixedSharePopulationWire.poolEnvelope` count 12 addresses per expert.
Kept at the old value, as upper bounds: `Fin 66` dispatch (`LearningCellMachine`,
`LearningGenerationCost*`, `LearningGroupingRows`, `LearningGeneratorWire`),
`Bits.commonDenominator`. They consume `sources.card ≤ 65`; new lemma
`Skeleton.card_sources_le_machine` (`Experts.lean`), used in `LearningBatchMachine` (2),
`LearningGroupingRows`, `CatalogueGrid`.

**B. Charging constants.**
* `ChargingQuantile`: `pivotProbability`, `feedbackSet`, `quantile_pivots` (proof re-run with
  the two lengths `15δ/16` and `δ/16`), `exists_quantile_pivots`, `positive_surplus_pivots`:
  cap `16w/δ`, band `15δ/16`.
* `ChargingSampling`: `high_surplus_expected_gain` (`15/256`, `241/256`, `3/128`),
  `passing_probe_expected_gain`. `ChargingSamplingBand.high_probe_pivots`.
* `ChargingProbe`: `ProbeTest.cap`, `ProbeTest.pass_gain`, `exists_probe_test`.
* `Charging`: `expected_probe_gain`, `local_charge_threshold`, `deeper_charge_threshold`,
  `local_charge_from_probes`, `small_failure_fraction` (private), `failed_node_charge`.
  One proof step rewritten (`simpa` → `simp only …; linarith only`).
* `ChargingTrial.failed_price_trial`; `ChargingTransfer` (`sum_childPivot_le`,
  `one_step_transfer`, `transition_expertWeight_le`, `reindexedWeight_transfer`);
  `ChargingTransferScores` (three theorems); `ChargingDeep` (two);
  `ChargingInduction.trial_charge_of_child_states`; `ChargingState.chargeSigma`,
  `charge_state_node`; `StatesChargingScores.paper_sigma_eq`.

**C. `sigma` and the moment constants.** `MomentConstants` (`sigma`, `tau`, `eta`, `probes`,
`sigma_eq_trial_constants`, `trialBranch_of_threshold` with `74·2^72`, `ln 2 ≤ 4/5`, the
private power splittings renamed `powSigma`, `powScale`, `powTail`; `trialBranch_of_large`
keeps its statement `2^325 ≤ K`), `Moment.sigmaQ`, `MomentRational.etaQ`,
`MomentThreshold.roundedScore_moment` (hypothesis `havg` with `Kσ/4`, which is weaker than
before; the binder `hσ` is now `_hσ` because the proof does not use it; both callers pass it
by position), `MomentGroups` (`hscale`, `hrhs`), `Campaign` (`tau = 1/2^72`),
`Majority.source_gamma_bound` (`1/2^72`; it implies the old statement),
`FixedShareActualBounds`, `TrialExecutionWeightCost`, `TrialExecutionPackets`,
`TrialExecutionSize.exists_integral_scale` (witness `2^71`, statement `C+2 ≤ 2^274`
unchanged). The RAM procedures read `scaleQ`, `sigmaQ`, `etaQ`, `Moment.probes` by name
(`ControlScoreQuantize.scoreP`, `ControlWeightFolds.gainMultiplierP`), so they follow.

**D. Probes, queries, rounds, leaf exponents.** The same files and lines as the clock patch,
with `557/559/560/561/260/989 → 150/152/153/154/84/284`: `Complexity`,
`TrialQueryArithmetic`, `TrialExecutionComplexity`, `TrialExecutionSize`,
`LearningPolynomial`, `CampaignRounds`, `CampaignRecovery`, `OracleTrialCount`
(`trialCountUnaryP`/`BinaryP` compute `x^84`), `RecursiveRecovery`, `ControlSign`,
`Geometry/DimensionBounds`, and the literal carriers `ControlCampaignArrayBounds`,
`ControlCampaignNative`, `ControlCampaignWireGuard`, `ControlCampaignWirePolynomial`,
`ControlPrepareBudget`, `ControlReplayBound`, `ControlTrialCost`, `ControlTrialEnvelope`,
`ControlTrialRoundWidth`, `CampaignWeightCost`, `FixedShareActualAllReplies`,
`FixedShareCombinedWire`, `FixedShareCursorWire`, `FixedSharePopulationWire`,
`TrialWireBound`. `LearningPolynomial`: `skeleton_size_power B^43`, `exceptionExponent 57`,
`probeBudget_power B^455`, `catalogueExponent`, `trial_exponent_adequate` (gap 26).

**What the statement changes are.** Public end results (`recover_sign`,
`recursive_query_bound`, the machine theorems, the two top-level theorems) change only in the
literals of the table, or not at all. The intermediate lemmas of group B are restated with
the new constants; they are *not* comparable with the old ones (for example
`expected_probe_gain` now assumes less about a passing probe, `3v/128` instead of `v/2`, more
about the failure fraction, `δ/128` instead of `δ/16`, and concludes `δ/512` instead of
`δ/8`). The generic ones keep their range `0 < δ ≤ 1` and arbitrary `d`. New declarations:
`Skeleton.card_sources_le_machine`; private `double_pow_three_le`.

## 4. What blocks further gains

1. **The square.** `P = 2S + 10`: (E3) forces `η = εσ`, so the local experts need
   `r ≈ L·ln 2/(ε(1/2-ε)σ²)` probes. Getting `r ≈ 1/σ` needs a different moment bound for
   the local group (`MomentLocal.local_exponential_estimate`,
   `MomentGroups.local_rounded_moment`), not other numbers. This is the main distance to the
   `(2N)^46` of the independent formalization.
2. **`4d` of the 70 bits.** Each slot costs `2F = 16` in the transfer (T), and (S) needs
   `d ≥ 12` at `δ = 1/16`. Both come from `F = 8`, `f = 1/2`, i.e. from
   `States.Mass.factor`, `weight`, `depth` and the machine encodings of the weights
   (`weight_dyadic`, `numerator_le`). Not attempted. A rough estimate for other factor pairs
   (not formalized): `F = 4` roughly halves `S` but doubles the depth (`F·f = 2`), so the
   node exponent does not improve.
3. **The other 22 bits**: `4` (`δ`), `8` (`φ`), `1`, `9` (`P_c = 512`). Within the family
   `(d, κ, θ, φ)` 70 is the minimum (script).
4. **`P = 150` for `S = 70`** is the least `P` with `probes = 2^P+1`: `ε = 1/4` maximizes
   `ε(1/2-ε)`, and (E4) needs `2^P ≥ 74·ln 2·2^144 ≈ 2^149.7`. A `probes` not of the form
   `2^n+1` (e.g. `2^150-1`) would save one in the node exponent only.
5. **Rounds `84 = 57 + 1 + 26`.** `57 = 43 + 8 + 6`: `(2N²)^12 ≤ X^36` is the number of
   vertex tuples. `26` pays for the constant `8·catalogueExponent·(e+2+j)` as a power of
   `X ≥ 2`; avoiding it needs `rounds` of the form `C·x^e`, which changes
   `polynomial_trials_vote`'s interface and `sourcePowerUnaryP`.
6. **`284 = 84 + 200`**, `200 = 13·15 + 4 + 1`; the best integer for `N·(2N)^153` as a power
   of `x ≥ N+1` is 199.
7. **Machine-layer bounds left alone**: score cap `(2N)^274` (16 files, including the
   procedure `scoreCapP`; it clips at a value the scores never reach), `Fin 66`,
   `lcm(1..66)`. Lowering them is literal work but outside the requested exponents and not
   tried.

## Axioms

`lake env lean` on a temporary file (deleted), output saved as `sigma-axioms.out`:

```
'OAI.Optimization.LinearProgramming.strongly_polynomial_optimization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.strongly_polynomial_feasibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Campaign.recursive_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Campaign.recover_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Control.campaignSolver_queryBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.Geometry.subspaceMinorCalls_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@PriceGame.Campaign.recursive_query_bound : ∀ {N : ℕ} (R : ℕ) (anchor : Fin N),
  (PriceGame.Campaign.referenceStrategy R (PriceGame.Campaign.rounds N R) anchor).height ≤
    PriceGame.Campaign.inputSize N R ^ 284
PriceGame.Campaign.rounds_eq : ∀ (N R : ℕ), PriceGame.Campaign.rounds N R = PriceGame.Campaign.inputSize N R ^ 84
PriceGame.TrialExecution.queryBound_polynomial : ∀ (N : ℕ),
  PriceGame.TrialExecution.queryBound N PriceGame.Moment.probes (PriceGame.States.Mass.depth N) 0 ≤ (2 * (N + 1)) ^ 154
def OAI.Optimization.LinearProgramming.PriceGame.Moment.probes : ℕ :=
2 ^ 150 + 1
def OAI.Optimization.LinearProgramming.PriceGame.Moment.sigma : ℝ :=
1 / 2 ^ 70
def OAI.Optimization.LinearProgramming.PriceGame.Charging.chargeSigma : ℚ :=
1 / 16 / (256 * (64 / (1 / 16) ^ 13))
```
