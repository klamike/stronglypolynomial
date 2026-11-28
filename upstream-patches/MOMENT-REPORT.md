# The square in the probe count: why upstream's local moment bound ties `eta` to `sigma`, and its removal

Build directory: `/Users/mike/Git/stronglypolynomial/upstream-build-moment` (Lean v4.34.1, pins
unchanged, all earlier patches left in place). Paths are relative to
`OAI/Optimization/LinearProgramming/`. Line numbers refer to the files *before* this change,
i.e. to `/Users/mike/Git/stronglypolynomial/upstream-build-all`.

Labels: "compiled patch" = built here through both top-level targets, axioms printed.
"Not formalized" = arithmetic or reasoning of mine, no Lean statement behind it.

## Result (compiled patch)

| quantity | where | old | new |
|---|---|---|---|
| threshold on the mean probe gain of a **local** expert | `PriceGame/MomentTrial.lean` `Trial.score`, new `Moment.localSigmaQ` | `sigma/2 = 2^-71` | `localSigmaQ/2 = 2^-14` (`δ/1024`) |
| scale of a local score | new `Moment.localScaleQ` | `scale = 2/sigma = 2^71` | `2^64` (`4096/δ^13`) |
| learning rate `eta` = `etaQ` | `MomentConstants.lean`, `MomentRational.lean` | `sigma/4 = 2^-72` | `3/2^15` (a constant, no `sigma`) |
| `tau` | `MomentConstants.lean` | `sigma/4 = 2^-72` | `sigma/8 = 2^-73` |
| `sigma`, `scale`, score of a deeper expert | | `2^-70`, `2^71` | unchanged |
| `Moment.probes` = `Complexity.probes` | `MomentConstants.lean`, `Complexity.lean` | `2^150+1` | `2^77+1` |
| trial tree nodes `trial_nodes_le` | `Complexity.lean` | `(2N)^152` | `(2N)^79` |
| probe log `probeBranchPow_le` | `TrialQueryArithmetic.lean` | `(2(N+1))^153` | `(2(N+1))^80` |
| per-trial queries `queryBound_polynomial` | `TrialExecutionComplexity.lean` | `(2(N+1))^154` | `(2(N+1))^81` |
| `probeBudget N` | `LearningPolynomial.lean` | `probes*(2N)^152` | `probes*(2N)^79` |
| `catalogueExponent` | `LearningPolynomial.lean` | `1+(43+466·14^2)` = 91 380 | `1+(43+247·14^2)` = 48 456 |
| `rounds N R` | `CampaignRounds.lean` | `x^42·x^42 = x^84` | `x^41·x^42 = x^83` |
| `recursive_query_bound` | `RecursiveRecovery.lean` | `x^284` | `x^188` |
| `recursive_query_bound_machine`, `campaignSolver_queryBound` | `RecursiveRecovery.lean`, `ControlSign.lean` | `2^284·(…)^284` | `2^188·(…)^188` |
| `subspaceQueryClock n`, `subspaceMinorCallsPolynomial` | `Geometry/DimensionBounds.lean` | `(n+bits+3)^284` | `(n+bits+3)^188` |
| `Replay.fuelPolynomial` | `ControlReplayBound.lean` | `x^84·(5(2x)^152+(2(x+1))^154)+1` | `x^83·(5(2x)^79+(2(x+1))^81)+1` |
| `Wire.queryPolynomial` | `ControlCampaignWirePolynomial.lean` | `Formula.query 84 154` | `Formula.query 83 81` |

`x = inputSize N R = N + R.size + 1`. In `N` and `log R` separately the query bound is
`x^83 · N · (2N)^80` (old: `x^84 · N · (2N)^153`).

The probes exponent went from `2S + 10` to `S + 7` (`S = 70`, `sigma = 2^-S`): the count is now
of the order of `log(1/sigma)/sigma`, not of its square.

This is a change of the algorithm, not only of its analysis: the score a trial assigns to a
*local* expert is rounded with a different threshold and scale than before, and the local
weights are updated with a different learning rate. The RAM-layer procedures compute the new
values: `frameScoreAtP` by an edit (it calls the new `localScoreP` for local experts),
`gainMultiplierP` and the probe count by name, the trial counter by its literal (section 3,
group C). So the change reaches the procedure that the top-level proofs
construct (its programs read `Moment.probes`, `etaQ`, `rounds` by name and now contain
`localScoreP`), but the statements of `strongly_polynomial_optimization` and
`strongly_polynomial_feasibility` are untouched: they are existential in their polynomials,
so the improvement is recorded only by the intermediate theorems of the table.

No `sorry`, `axiom`, `native_decide`. No theorem deleted. Not lowered (kept as upper bounds,
as before): the machine-layer score cap `(2N)^274`, `Fin 66`, `lcm(1..66)`.

## Final build

    lake build OAI.Optimization.LinearProgramming.Optimization OAI.Optimization.LinearProgramming.Feasibility
    Build completed successfully (10786 jobs).

Logs, all in this directory: `moment-build-1.log` (target `PriceGame.RecursiveRecovery`, 3595
jobs), `moment-build-2.log` (first full build of the final sources through both targets: 227
modules rebuilt, no warning, no error; the one `info` block is the replay of the dependency
`HexBareiss`), `moment-build-all.log` (every one of the 1559 `.lean` files under `OAI/`
passed as a target: 10788 jobs, only the aggregates `OAI/WidthAll`, `OAI/WidthExtra` were
stale), `moment-build-final.log` (confirming run of the two targets, nothing rebuilt). No git
command was run.

Every file compiled on its first build; the only repair was an unused-hypothesis linter
warning in the new `roundedScore_le_height_step_of_le` (the hypothesis was removed before
`moment-build-1.log`).

`moment.patch`: `diff -uN` of the 51 changed files against the same paths under
`upstream-build-all`, headers `--- a/OAI/...`, `+++ b/OAI/...`; applied with `patch -p1` to a
fresh copy of those 51 files and compared byte for byte with this directory
(`moment-mkpatch.sh`: "files: 51, round trip ok"). `moment-checkpoint-1.patch` is identical
to `moment.patch`: there was one stage. `Specification.lean`, `RAM/Basic.lean`,
`Optimization.lean`, `Feasibility.lean` are byte-identical to the reference.

Scripts (copies in this directory; the originals are in the scratch directory
`…/scratchpad/t-moment`): `moment-estimate.py` (section 2), `moment-retune.py 77` (the literal
edits of group E, works in place), `moment-mkpatch.sh`.

## 1. Why (E3) forces `eta ∝ sigma`

### 1a. What the local group has to prove

At a node the local experts `e` have weights `w_e ≥ 0` and receive, at each of the
`r = probes` probes, a gain `g_t(e)`; all the moment proof knows about the gains is
(`Trial.Admissible`, `MomentTrial.lean:66-73`):

* `|g_t(e)| ≤ 1` (from `allocationGain_abs_le_one`, `MomentLocal.lean:16-21`: a gain is
  `Σ_i f(e,i)·u(e)·z(i)` with allocation mass `≤ 1` and signs `±1`);
* market balance against the *current* weights:
  `Σ_e w_e·Π_{j<t}(1+η g_j(e)) · g_t(e) = 0` (`localWeight`, `MomentLocal.lean:37`;
  `allocationGain_balanced`, `:23-34`).

Balance gives conservation of wealth, `Σ_e w_e·Π_{t<r}(1+η g_t(e)) = Σ_e w_e`
(`localWeight_sum_eq`, `MomentLocal.lean:49-63`). The score of a local expert is
`⌈C·max(0, H_e − σ/2)⌉` with `H_e = (Σ_t g_t(e))/r` and `C = scale = 2/σ`
(`roundedScore`, `MomentThreshold.lean:14`; `Trial.score`, `MomentTrial.lean:44-48`), and the
claim is `Σ_e w_e·2^score_e ≤ 2^τ·Σ_e w_e` (`local_rounded_moment`, `MomentGroups.lean:14-41`).

### 1b. The four steps and the inequality that needs `η ≤ σ/4`

1. **Rounding, pointwise** (`roundedScore_pointwise`, `MomentThreshold.lean:32-48`). For any
   `K ≥ C`: `2^score ≤ 1 + 2·2^(−Kσ/2)·2^(K·H)`. (`score ≤ 1 + K(H − σ/2)` above the
   threshold, `score = 0` below.) `σ/2` is the threshold on the mean gain, `K` the exponent
   at which wealth pays for score.
2. **Second-order term** (`sub_sq_le_log_one_add`, `MomentLocal.lean:66-81`;
   `exp_gain_sub_sq_le_update`, `:83-93`). `log(1+x) ≥ x − x²` on `|x| ≤ 1/2`, hence
   `exp(ηg − η²) ≤ 1 + ηg`. The loss `(ηg)²` is bounded by `η²` using only `|g| ≤ 1`: the
   gain is treated as if it had variance 1. (The lemma behind it,
   `Complex.norm_log_one_add_sub_self_le`, has the constant `1/(2(1−|x|))`; `:76-79` rounds it
   to 1.)
3. **Exponential moment of the log-wealth** (`local_exponential_estimate`,
   `MomentLocal.lean:95-124`). Multiply step 2 over the probes and use conservation:
   `Σ_e w_e·exp(η·Σ_t g_t(e)) ≤ exp(η² r)·Σ_e w_e`.
4. **Matching** (`local_rounded_moment`). With `K := η r/ln 2` one has
   `2^(K·H_e) = exp(η·Σ_t g_t(e))` (`hmean`, `MomentGroups.lean:23-27`), so step 3 reads
   `Σ w·2^(K H) ≤ 2^(Kη)·Σ w`. `roundedScore_moment` (`MomentThreshold.lean:50-76`) accepts an
   incoming moment of exactly `2^(Kσ/4)`; `hscale` (`MomentGroups.lean:28-33`) is the
   *equation* `2^((η r/ln 2)·σ/4) = exp(η² r)`, which holds iff `η = σ/4`. This is (E3).

Without the hard-wired `σ/4`, steps 1 and 3 combine to

    Σ_e w_e·2^score_e ≤ (1 + 2·2^(−K(σ/2 − η)))·Σ_e w_e,

so the real requirement is `η < σ/2`: per unit of `K`, the drift at the threshold is `σ/2`
and the second-order loss is `η`. Writing `η = εσ`, the tail condition (E4)
(`trialBranch_of_threshold`, `MomentConstants.lean:44-68`: `2·2^(−L) = τ/2`) needs
`K ≥ L/((1/2−ε)σ)`, and `K = η r/ln 2` then gives

    r ≥ L·ln 2 / (ε(1/2−ε)·σ²),          old values: ε = 1/4, L = 74, r ≥ 2^149.68.

### 1c. Where the threshold `σ/2` comes from, and why the square is forced by it

The threshold is dictated by the charging side. `roundCharge_weighted`
(`Charging.lean:62-77`) knows only the *aggregate* mean gain of a group of total weight `≤ 1`:
from `Σ_e w_e H_e ≥ σ` and `H_e ≤ σ/2 + (σ/2)·score_e` (`hp`, `:65-71`) it gets
`Σ_e w_e·score_e ≥ 1`. The term `(σ/2)·Σ_e w_e ≤ σ/2` (`hmass'`, `:74`) is the threshold
charged to the whole unit of weight, so the threshold must stay below the aggregate `σ`.

For the local group the aggregate is tiny for a reason that has nothing to do with the size of
the gains: `local_charge_threshold` (`Charging.lean:115-127`) and `local_charge_from_probes`
(`:173-188`) take local weights `w_e = (M^d/4)·q_e`, where `q` is the tuple distribution
(`ChargingInduction.lean:77-80`: `Σ q = 1`) and `M ≥ δ` the active mass, and a mean gain
*under `q`* of at least `δ/512` (`expected_probe_gain`, `Charging.lean:91-109`). So

    Σ_e w_e H_e ≥ (M^d/4)·(δ/512) ≥ δ^(d+1)/2048 = 2^-63 ≥ σ = 2^-70

is the product of a small **weight** `ρ = M^d/4 ≥ 2^-50` and a moderate **drift**
`γ = δ/512 = 2^-13`. Upstream's score formula charges the threshold to weight 1 instead of to
`ρ`, so its threshold is `≈ ργ` where the data would allow `≈ γ`.

With a threshold `θ < σ` on the mean of a `[−1,1]`-valued gain the square is unavoidable
(not formalized): an expert whose gains are `±1` with mean `θ` has wealth
`Π(1+ηg) = exp(r(θ·atanh η + log(1−η²)/2)) ≤ exp(r·θ²/2·(1+o(1)))` for every `η`, and step 1
needs this wealth to be `≥ 2/(τ ln 2)` at the threshold (the expert has score 1 and nothing
but its own wealth to pay for it). Hence `r ≥ 2·ln(2/(τ ln 2))/θ² ≥ 2^146.7` for every
`θ ≤ σ` and every bound of this shape, whatever second-order constant or exact product
formula is used.

### 1d. The step when the first-order gain is not small

Let the threshold `θ` and the learning rate `η` be constants of the order of the drift `γ`,
and let `c·η²` be the second-order loss per probe (`c = 1` in upstream's lemma, `c → 1/2` for
small `η`). Steps 1 to 4 become

    Σ_e w_e·2^score_e ≤ (1 + 2·2^(−K(θ − cη)))·Σ_e w_e,      K = η r/ln 2 ≥ C_loc,

where `C_loc` is the scale of the local scores. The tail condition `K(θ − cη) ≥ L` is now
harmless (`θ − cη` is a constant, `K` is huge). What binds is `K ≥ C_loc`: an expert with a
score of `C_loc·(H − θ)` units must have wealth `exp(η r H)` to pay for them, i.e.

    r ≥ C_loc·ln 2/η,

and the charging side fixes `C_loc = 1/(ρ(γ − θ))` (one unit of score from weight `ρ` with
surplus `γ − θ`). So `r ≈ ln 2/(ρ(γ−θ)η)` with `η < θ/c`: at `θ = γ/2`,
`r ≈ 4c·ln 2/(ργ²)`. This is `1/(ρ γ) = 1/σ_loc` times the constant `1/γ`, not
`1/σ_loc²`. In the terms of the independent formalization: the drift of the log-wealth of a
good expert per probe is `ε(η) ≥ ηγ − cη²`, a constant, and the probe count is
(log-wealth to be reached, `C_loc·(γ−θ)·ln 2 = ln 2/ρ` per unit of surplus) divided by it.

## 2. Candidates, constraint systems and estimates

Script: `moment-estimate.py` (exact rationals for every side condition of the
proofs, floats only for logarithms). Its numbers were computed before implementing and are
**not formalized**, except the last line, which is what was then built.

Notation: `ρ = δ^d/4 = 2^-50`, `γ = δ/512 = 2^-13`, `L(τ)` = least integer with
`2·2^-L ≤ τ/2`, `c` = second-order constant, `θ` = threshold on the mean gain.

| candidate | constraint system | least probes exponent `P` | cost |
|---|---|---|---|
| current | `η = εσ`, `K = ηr/ln 2 ≥ L/((1/2−ε)σ)` | 150 | – |
| (iii) smaller second-order constant, same threshold `σ/2` | `η = εσ`, `K(σ/2 − cη) ≥ L`; `c = 2/3`: `2^149.10`; `c = 4/7`: `2^148.87`; `c = 1/2`: `2^148.68` | 149 | one lemma, literals |
| (i) any sharper bound of the same shape (Bernstein/Hoeffding with the true variance, exact two-point product), threshold `θ ≤ σ` | `r ≥ 2 ln(2/(τ ln 2))/θ²` (section 1c): `θ = σ/2`: `2^148.68`; `θ = σ`: `2^146.68` | ≥ 147 | the true variance of a gain is not small (a `±1` gain is admissible), so no bound of this shape removes the square |
| (ii a) local threshold decoupled from `σ`, upstream's lemma (`c = 1`), `τ = σ/4` | local: `K = ηr/ln 2 ≥ max(1/(ρ(γ−θ)), L/(θ−cη))`; deeper: `2r(σ/2 − τ) ≥ L`. Local `2^77.49`, deeper `2^77.21` | 78 | score definition, charging step, RAM score procedure |
| (ii b) the same with `c = 4/7` (`η ≤ 1/8`) and `τ = σ/8` | local `2^76.69` (`2^76.89` with the chosen round literals), deeper `2^76.64` | **77** | (ii a) plus one lemma; **built** |

The deeper experts never had a square: their exponent is `K = 2r` and their constraint
`2r(σ/2 − τ) ≥ L(τ)` (E2/E4). With `τ = εσ` its minimum over `ε` is `r ≥ 2^76.32`
(`ε = 1/128`), so `P = 77` is the least exponent with `probes = 2^P + 1` for the deeper group
alone; `τ = σ/4` gives `2^77.21` (needs `P = 78`), `τ = σ/8` gives `2^76.64`. After (ii) the
two groups bind at the same `P`.

Downstream of `P` (same formulas as the sigma patch): nodes `P+2`, probe log `P+3`, queries
`P+4`; `probeBudget ≤ B^(3P+5)`, `catalogueExponent = 1 + (43 + (3P+16)·14²)`; gap `j` = least
`j` with `4(13 + 2·cat·(57+2+j)) < 2^j`; `rounds = x^(58+j)`; one trial `N·(2N)^(P+3) ≤ x^TQ`.
For `P = 77`: `cat = 48 456`, `j = 25` (`32 562 484 < 2^25`; fails for 24), rounds `x^83`,
`80 = 10·8` so `TQ = 13·8 + 1 = 105`, total `83 + 105 = 188`. (`P = 78` would give
`TQ = 118`, total 201, because 81 is not a multiple of ten.)

## 3. What was implemented: candidate (ii b)

### The mathematics

* **Charging** (`Charging.lean`). New `scaledCharge C σ v = ⌈C·max(0, v − σ/2)⌉` (scale and
  threshold separate; `roundCharge σ = scaledCharge (2/σ) σ` by `rfl`),
  `scaledCharge_weighted` (if `Σ w H ≥ 1/C + (σ/2)·Σ w` then `Σ w·score ≥ 1`: the threshold is
  charged to the actual weight of the group), and `local_scaled_charge_from_probes`: with
  weights `(M^d/4)·q`, `Σ q ≤ 1`, `M ≥ δ` and the hypotheses of `expected_probe_gain`,

      1 ≤ Σ_e (M^d/4)·q_e · scaledCharge (4096/δ^(d+1)) (δ/512) (mean gain of e),

  because `(δ^d/4)·(δ/512 − δ/1024)·4096/δ^(d+1) = 1`. `failed_node_charge`,
  `failed_price_trial`, `trial_charge_of_child_states`, `charge_state_node` use it for the
  local term; the deeper term is unchanged.
* **Second-order constant** (`MomentLocal.lean`). `sub_four_sevenths_sq_le_log_one_add`:
  `x − (4/7)x² ≤ log(1+x)` for `|x| ≤ 1/8`; `exp_gain_sub_four_sevenths_sq_le_update`;
  `local_exponential_estimate_sharp`: `Σ w·exp(η Σ g) ≤ exp((4/7)η² r)·Σ w` for `η ≤ 1/8`.
* **Rounding with a free margin** (`MomentThreshold.lean`). `roundedScore_moment_of_margin`:
  incoming moment `2^(K·a)`, tail `1 + 2·2^(−K(σ/2 − a)) ≤ 2^τ`, for any `a`.
* **Constants** (`MomentConstants.lean`). `tail_le_tau : 75 ≤ x → 1 + 2·2^(−x) ≤ 2^tau`
  (`2·2^-75 = tau/2`). `trialBranch_deeper`: `K = 2·probes`, margin `sigma/2 − tau`:
  `(2^78+2)·(3/8)·2^-70 ≥ 96 ≥ 75`. `trialBranch_local`: `K = eta·probes/log 2 ≥ localScale`
  because `2^64·(3/4) ≤ (3/2^15)(2^77+1)` and `log 2 ≤ 3/4`
  (`log_two_le_three_quarters`, from `1 + x + x²/2 ≤ exp x`); margin
  `localSigma/2 − (4/7)·eta = 1/(7·2^14)`, and `2^64/(7·2^14) ≥ 75`.
* **Groups** (`MomentGroups.lean`). `local_rounded_moment` is now stated for
  `roundedScore localScale localSigma` and proved from the three lemmas above;
  `deep_rounded_moment` keeps its statement and uses the margin `tau`.
* **Trial** (`MomentTrial.lean`). `Trial.score C σ`: a local expert gets
  `rationalScore localScaleQ localSigmaQ (mean gain)`, a deeper one
  `rationalScore C σ (mean child score)` as before. `Trial.moment` (`Moment.lean`) keeps its
  statement.

Why the constants: `θ = localSigma/2 = γ/2` maximizes `(γ−θ)·θ`; `C_loc = 4096/δ^13 = 2^64`;
`η = 3/2^15 = (3/4)·2^-13` satisfies both `η ≥ ln 2·2^-13` (so that `K ≥ 2^64` at
`r = 2^77`) and `(4/7)η < θ = 2^-14` (so that the margin is positive). With upstream's
constant `c = 1` the second would need `η < 2^-14 < ln 2·2^-13`: at `θ = γ/2` the two
conditions are compatible only for `c < 1/(2 ln 2) ≈ 0.72`, and over all `θ` the constant
`c = 1` needs `r ≥ 2^77.49` (section 2). That is why the new lemma with `4/7` is needed for
`P = 77`. `τ = σ/8` instead of `σ/4` is needed by the deeper group (section 2).

### Edits

51 files (50 in `PriceGame/`, plus `Geometry/DimensionBounds.lean`).

**A. Moment layer.**
* `MomentThreshold.lean`: new `roundedScore_moment_of_margin`, `localSigmaQ`, `localScaleQ`,
  `localSigmaQ_nonneg`, `localScaleQ_nonneg`. Nothing existing changed
  (`roundedScore_moment` stays, now unused).
* `MomentLocal.lean`: three new theorems (above). Nothing existing changed
  (`local_exponential_estimate` stays, now unused).
* `MomentConstants.lean`: `tau := sigma/8`, `eta := 3/2^15`, new `localSigma := 1/2^13`,
  `localScale := 2^64`, `probes := 2^77+1`; new `localSigma_pos`, `localScale_pos`,
  `local_eq_trial_constants`, `tail_le_tau`, `log_two_le_three_quarters`. Restated:
  `trialBranch_of_threshold` (hypothesis `75·2^72 ≤ K`, was `74·2^72`; with `tau = sigma/8` the
  old one is false), `trialBranch_deeper` (tail `2^(−(2·probes·(sigma/2 − tau)))`, was
  `2^(−2·probes·sigma/4)`), `trialBranch_local` (`localScale ≤ eta·probes/log 2` and tail
  `2^(−(eta·probes/log 2·(localSigma/2 − 4/7·eta)))`, was `scale ≤ …` and `…·sigma/4`).
  `trialBranch_of_large` (`2^325 ≤ K`), `sigma_eq_trial_constants`, `probes_pos`, `probes_odd`
  keep their statements. `eta_pos` is re-proved.
* `MomentGroups.lean`: `local_rounded_moment` restated (`roundedScore localScale localSigma`
  instead of `roundedScore scale sigma`; hypotheses unchanged, `eta` has its new value);
  `deep_rounded_moment` statement unchanged, proof uses `roundedScore_moment_of_margin`.
* `MomentTrial.lean`: definition `Trial.score` (local branch); `Trial.score_node` restated
  to match; `Trial.moment_of_groups`: hypothesis `hl` is about
  `roundedScore localScaleQ localSigmaQ`. Supplied by `Trial.moment`.
* `MomentScoreBound.lean`: new `roundedScore_le_height_step_of_le`; `Trial.score_le_height`
  and `Trial.multiplier_size_le` take the new hypothesis `hl : localScaleQ ≤ (C : ℚ)`.
  Supplied in `TrialExecutionSize.certified_multiplier_size_le` from the new
  `Moment.localScaleQ_le_scaleQ` (`2^64 ≤ 2^71`); that theorem and everything after it keep
  their statements.
* `Moment.lean`: new `localSigmaQ_cast`, `localScaleQ_cast`, `localScaleQ_le_scaleQ`;
  `Trial.moment` statement unchanged.
* `MomentRational.lean`: `etaQ := 3/2^15` (was `sigmaQ/4`).

**B. Charging.**
* `Charging.lean`: new `scaledCharge`, `roundCharge_eq_scaledCharge`,
  `scaledCharge_weighted`, `local_scaled_charge_from_probes`. `failed_node_charge`:
  hypothesis `hmLocal : Σ_e M^d/4·q e ≤ 1` replaced by `hqSum : Σ_e q e ≤ 1`; local term of
  the conclusion is `scaledCharge (4096/δ^(d+1)) (δ/512) (…)` instead of `roundCharge σ (…)`.
  `local_charge_threshold`, `local_charge_from_probes`, `roundCharge_weighted` stay (the
  first two now unused).
* `ChargingTrial.failed_price_trial`: the same two changes. `hqSum` is supplied by
  `ChargingInduction.trial_charge_of_child_states` from `sum_drawWeight` (the tuple
  distribution sums to 1); its local `hloc` is removed and its conclusion has the local term
  `scaledCharge (4096/(1/16)^13) ((1/16)/512) (…)`. The new hypothesis is weaker than the
  old one wherever `M ≤ 1`, and it is what the only caller has.
* `ChargingState.lean`: new `chargeLocalScale := 4096/(1/16)^13`,
  `chargeLocalSigma := (1/16)/512`; `charge_state_node`: hypothesis `localScore` is stated
  with `scaledCharge chargeLocalScale chargeLocalSigma`. Supplied by
  `TrialExecutionCharge.execute_charge_odd` via `nodeScores_local`.
* `StatesChargingScores.lean`: new `paper_localScale_eq`, `paper_localSigma_eq`,
  `rationalScore_eq_scaledCharge`; `nodeScores_local` and `assembled_score_eq_charge` state
  the local score as `scaledCharge localScaleQ localSigmaQ (…)`.
* `TrialExecutionCharge.lean`: one proof step in `execute_charge_odd` (rewrites the two local
  constants).

**C. Execution and RAM layer (what the machine computes).**
* `TrialExecutionAssemble.nodeScores` (definition): local branch
  `rationalScore localScaleQ localSigmaQ`. `nodeScores_eq` unchanged.
* `ControlAssemblyValue.scoreAt`, `ControlTrialPackets.assemblePacketSized` (definitions),
  `ControlAssemblySpec.scoreAt_eq_indexed` (private): the same local branch.
* `ControlScoreQuantize.lean`: new procedure `localScoreP` (the program of `scoreP` with the
  constants `localSigmaQ/2`, `localScaleQ`). `ControlAssemblyMachine.frameScoreAtP` selects
  `localScoreP` for local experts, `scoreP` for deeper ones.
* `ControlWeightFolds.gainMultiplierP` reads `etaQ` by name and follows (file unchanged);
  `learningRateBits = etaQ.den.size` is now 16 instead of 73 (by name everywhere).
* `TrialExecutionWeightCost.lean`, `TrialExecutionPackets.lean`: the proofs of `0 ≤ etaQ`,
  `etaQ ≤ 1` (two lines each).
* `TrialExecutionSize.lean`: passes `localScaleQ ≤ C` (above); `(2N)^152 → (2N)^79` in
  `run_trial_calls_le`. `exists_integral_scale` (`C+2 ≤ 2^274`) and the score cap
  `(2N)^274` are unchanged: the local scores are below `2^64 + 1`, the deeper ones as before.
* `OracleTrialCount.lean`: `trialCountUnaryP`/`trialCountBinaryP` compute `x^83`.

**D. `tau`.** `Campaign.lean` (`Moment.tau = 1/2^73`), `Majority.source_gamma_bound`
(`1/2^73 + logb 2 (64/63) < 1/8`, implied by the old statement),
`FixedShareActualBounds.moment_tau_le_one` (proof).

**E. Literals `150/152/153/154/84/284 → 77/79/80/81/83/188`**, the same files and lines as
group D of the sigma patch (script `moment-retune.py`, which maps a number only on lines that an
earlier patch introduced): `Complexity`, `TrialQueryArithmetic`, `TrialExecutionComplexity`,
`LearningPolynomial` (`probeBudget`, `probeBudget_power B^236`, `catalogueExponent`,
`catalogue_size_power`, `trial_exponent_adequate` with gap 25), `CampaignRounds`,
`CampaignRecovery`, `RecursiveRecovery` (`trial_queries_le_size : … ≤ x^105` from
`80 = 10·8`; the private `double_pow_three_le` stays, unused), `ControlSign`,
`Geometry/DimensionBounds`, and the carriers `CampaignWeightCost`,
`ControlCampaignArrayBounds`, `ControlCampaignNative`, `ControlCampaignWireGuard`,
`ControlCampaignWirePolynomial`, `ControlPrepareBudget`, `ControlReplayBound`,
`ControlTrialCost`, `ControlTrialEnvelope`, `ControlTrialRoundWidth`,
`FixedShareActualAllReplies`, `FixedShareCombinedWire`, `FixedShareCursorWire`,
`FixedSharePopulationWire`, `TrialWireBound`.

### Changed statements, in one list

Definitions with a new value: `Moment.tau`, `Moment.eta`, `Moment.etaQ`, `Moment.probes`,
`Complexity.probes`, `Moment.Trial.score`, `TrialExecution.nodeScores`,
`Control.Trial.scoreAt`, `Control.Trial.assemblePacketSized`, `frameScoreAtP` (program),
`Learning.Pool.probeBudget`, `Learning.Pool.catalogueExponent`, `Campaign.rounds`,
`trialCountUnaryP`, `trialCountBinaryP`, `totalTrialTicks`, `Replay.fuelPolynomial`,
`Wire.queryPolynomial` and the other literal carriers of group E, `subspaceQueryClock`,
`subspaceMinorCallsPolynomial`.

Theorems restated otherwise than in a literal of the table: `trialBranch_of_threshold`,
`trialBranch_deeper`, `trialBranch_local`, `local_rounded_moment`, `Trial.score_node`,
`Trial.moment_of_groups`, `Trial.score_le_height`, `Trial.multiplier_size_le`,
`failed_node_charge`, `failed_price_trial`, `trial_charge_of_child_states`,
`charge_state_node`, `nodeScores_local`, `assembled_score_eq_charge`, `source_gamma_bound`,
private `scoreAt_eq_indexed`. They are intermediate; the restated ones are not comparable
with the old ones (a different score is computed). Every theorem that mentions
`Trial.score`, `nodeScores`, `etaQ`, `probes` or `rounds` by name keeps its text and now
speaks about the new value.

Unchanged statements (text): `Trial.moment`, `deep_rounded_moment`, `recover_sign`,
`guarantees`, `run_failure_charge`, `exists_integral_scale`, `certified_score_le_public`,
`strongly_polynomial_optimization`, `strongly_polynomial_feasibility`.

New declarations: listed under A, B, C above (21 theorems, 7 definitions, 1 procedure).

## 4. What blocks further gains

Everything in this section is an estimate or a reading of the proofs: not formalized.

1. **`P = S + 7` is the floor of both groups at `sigma = 2^-70`.** Deeper experts:
   `2r(σ/2 − τ) ≥ L(τ)` has the minimum `r ≥ 2^76.32` over `τ`. Local experts:
   `r ≥ 4c·ln 2/(ργ²) ≥ 2^76.47` even with `c = 1/2`. Not formalized. One more unit
   (`P = 76`) would need both: (a) for the deeper group a threshold above `σ/2` (score
   `⌈(4/σ)·max(0, H − 3σ/4)⌉` gives `r ≥ 2^75.73`), which changes `roundCharge` and
   `rationalScore`'s hard-wired `σ/2`; (b) for the local group the true constant of
   `expected_probe_gain`, `61δ/16384` instead of the rounded `δ/512`. Not attempted: about
   as many files as this patch for one unit.
2. **`S = 70`** is unchanged and is now the whole exponent: items 2 and 3 of section 4 of
   `SIGMA-REPORT.md` (`4d` bits from the transfer factor `2F = 16` per slot, 22 bits from
   `δ`, `φ`, `P_c`). The local group no longer depends on `S` at all: its probe count is
   `≈ 2^76.9` whatever `sigma` is, so a larger `sigma` would now be limited by the local
   group at `P = 77` unless `ρ = δ^d/4` improves with it (it would: `ρ` and `sigma` both
   come from `δ^d`).
3. **The factor `log(1/σ)`** (`L = 75`, about 6 of the 7 bits) is the tail of the rounding
   step, `2·2^(−K·margin) ≤ τ/2` with `τ ∝ σ`. It needs `τ ∝ σ` because the deeper moment
   compounds `2r` child moments `2^τ` against a threshold `σ/2`. A rounding without the
   additive tail would remove it; not looked at.
4. **Rounds `83 = 57 + 1 + 25`** and **`188 = 83 + 105`**: as items 5 and 6 of
   `SIGMA-REPORT.md`; `105 = 13·8 + 1` uses `(2N)^10 ≤ (N+1)^13`.
5. **Machine-layer bounds left alone**: score cap `(2N)^274`, `Fin 66`, `lcm(1..66)`.

## Axioms

`lake env lean` on a temporary file (deleted afterwards), output saved as
`moment-axioms.out`:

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
'OAI.Optimization.LinearProgramming.PriceGame.Moment.Trial.moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Moment.local_rounded_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Charging.local_scaled_charge_from_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.Optimization.LinearProgramming.PriceGame.Charging.charge_state_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@PriceGame.Campaign.recursive_query_bound : ∀ {N : ℕ} (R : ℕ) (anchor : Fin N),
  (PriceGame.Campaign.referenceStrategy R (PriceGame.Campaign.rounds N R) anchor).height ≤
    PriceGame.Campaign.inputSize N R ^ 188
PriceGame.Campaign.rounds_eq : ∀ (N R : ℕ), PriceGame.Campaign.rounds N R = PriceGame.Campaign.inputSize N R ^ 83
PriceGame.TrialExecution.queryBound_polynomial : ∀ (N : ℕ),
  PriceGame.TrialExecution.queryBound N PriceGame.Moment.probes (PriceGame.States.Mass.depth N) 0 ≤ (2 * (N + 1)) ^ 81
PriceGame.Complexity.trial_nodes_le : ∀ (n : ℕ),
  0 < n →
    PriceGame.Complexity.nodeCount (2 * PriceGame.Complexity.probes) (PriceGame.States.Mass.depth n) ≤ (2 * n) ^ 79
@PriceGame.Moment.Trial.moment : ∀ {E : Type u_1} [inst : Fintype E]
  (tr : PriceGame.Moment.Trial E PriceGame.Moment.probes) (w : E → ℝ),
  (∀ (e : E), 0 ≤ w e) →
    PriceGame.Moment.Trial.Admissible PriceGame.Moment.scaleQ PriceGame.Moment.sigmaQ PriceGame.Moment.eta tr w →
      ∑ e, w e * 2 ^ PriceGame.Moment.Trial.score PriceGame.Moment.scaleQ PriceGame.Moment.sigmaQ tr e ≤
        2 ^ PriceGame.Moment.tau * ∑ e, w e
@PriceGame.Moment.local_rounded_moment : ∀ {E : Type u_1} [inst : Fintype E] (w : E → ℝ) (gain : ℕ → E → ℝ),
  (∀ (e : E), 0 ≤ w e) →
    (∀ t < PriceGame.Moment.probes, ∀ (e : E), |gain t e| ≤ 1) →
      (∀ t < PriceGame.Moment.probes,
          ∑ e, PriceGame.Moment.localWeight PriceGame.Moment.eta w gain t e * gain t e = 0) →
        ∑ e,
            w e *
              2 ^
                PriceGame.Moment.roundedScore PriceGame.Moment.localScale PriceGame.Moment.localSigma
                  ((∑ t ∈ Finset.range PriceGame.Moment.probes, gain t e) / ↑PriceGame.Moment.probes) ≤
          2 ^ PriceGame.Moment.tau * ∑ e, w e
def OAI.Optimization.LinearProgramming.PriceGame.Moment.probes : ℕ :=
2 ^ 77 + 1
def OAI.Optimization.LinearProgramming.PriceGame.Moment.sigma : ℝ :=
1 / 2 ^ 70
def OAI.Optimization.LinearProgramming.PriceGame.Moment.tau : ℝ :=
PriceGame.Moment.sigma / 8
def OAI.Optimization.LinearProgramming.PriceGame.Moment.eta : ℝ :=
3 / 2 ^ 15
def OAI.Optimization.LinearProgramming.PriceGame.Moment.etaQ : ℚ :=
3 / 2 ^ 15
def OAI.Optimization.LinearProgramming.PriceGame.Moment.localSigmaQ : ℚ :=
1 / 2 ^ 13
def OAI.Optimization.LinearProgramming.PriceGame.Moment.localScaleQ : ℚ :=
2 ^ 64
def OAI.Optimization.LinearProgramming.PriceGame.Moment.Trial.score.{u_1} : {E : Type u_1} →
  {r : ℕ} → ℚ → ℚ → PriceGame.Moment.Trial E r → E → ℕ :=
fun {E} {r} C σ x x_1 =>
  PriceGame.Moment.Trial.brecOn (motive := fun x => E → ℕ) x (PriceGame.Moment.Trial.score._f C σ) x_1
```
