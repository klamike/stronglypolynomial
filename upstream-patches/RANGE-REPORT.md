# Decoupling the price range from the service clock: report

Outcome: **done, builds, standard axioms.** The marked-subspace program behind
`strongly_polynomial_feasibility` now runs its price search with range
`2^(1 + onlineMinorBitPolynomial.eval n)` (exactly `1 + bits`), while the minor service keeps
its own clock polynomial `C*(X+1)^k`. A recording theorem states this. No existing statement
changed; no file under `Compression/` was edited (one new file was added there).

Paths are relative to `OAI/Optimization/LinearProgramming/`. "ref" line numbers are in the
reference tree `upstream-build-w8`; "new" line numbers are in `upstream-build-range`.

## 1. Confirmed trace (before the change)

All of the following was read in the reference tree; items marked (Lean) are also exercised
by the build of the new generalised statements.

1. `OracleSpec/Compression.lean` ref 122-136, `OnlineMinorLogCompression`: one number
   `dimBound = C*(n+1)^k` is the per-call clock, the reply-length argument of `Processes`
   (ref 132; `ratBits q ≤ outputBits`, ref 91) and the exponent of `extension` (ref 135;
   `|f u| ≤ 2^exponent`, ref 102-105).
2. `Compression/ServiceContract.lean`: the implementation proves reply length
   `≤ 3+2*onlineMinorBitPolynomial.eval n` (`hf.output_bits`, ref 104) and
   `extension n (onlineMinorBitPolynomial.eval n)` (`nativeHistory_correct_all`,
   `OracleSpec/NativeAll.lean` ref 14-21), then weakens both to the common clock bound
   (`.trans outBits` ref 104, `bigger_extension` ref 123). Public constants:
   `C = P.eval 1`, `k = P.natDegree`, `P = serviceBudget c k'` (ref 30-32, 128-132).
3. `Geometry/BorderService.lean` ref 17-41: `Service` has fields `clock`, `height`,
   `outputBits`; `outputBits` is both the reply length and the `extension` exponent (ref 26).
   `service_of_online` sets `S.clock = S.outputBits = C*(r+s+1)^k` (ref 33).
4. `Geometry/BorderFixedService.lean` ref 15-22, `FixedServiceAt init serve B Cr`:
   `S.clock = B.eval n ∧ S.outputBits = B.eval n ∧ S.height = B.eval (totalBits …)`.
5. `NormalSubspace/Main.lean` ref 100-112, `normal_decision_of_primitives`:
   `B := C coef*(X+1)^degree` (ref 104), `T := learnerBound B learnerC learnerE` (ref 105),
   and `fixedRationalSpecWithRestarts … B T …` (ref 24-83) whose learner hypothesis is
   `priceInput (2^(1+B.eval n))` and whose program is
   `decisionProgram (joined init serve p B T) …`.
6. `NormalSubspace/Joined.lean` ref 16-17: `joined init minor p B T =
   seq (numericCall (numericInitialize init (T.eval 1) T.natDegree)) (subspaceKernel p B minor)`;
   `joined_run` (ref 36-97) requires `S.clock = B.eval n` and `S.outputBits = B.eval n`.
7. `Recovery/SubspaceKernel.lean` ref 54-74: the kernel needs `bits : B.eval n = S.outputBits`
   only for `range : 2^(1+B.eval n) = 2*2^S.outputBits` (ref 68), i.e. to turn
   `Service.serveWord_clean_priceConsistent` (costs `≤ 2*2^S.outputBits`,
   `Geometry/SealedSignRecovery.lean` ref 45-52) into the hypothesis `consistent` of
   `physical_restart` (`Recovery/PhysicalRestart.lean` ref 26-39: costs `≤ 2^(1+B.eval n)`).
   Below that point (`physical_epoch`, `resetEpoch`, `initializeEpoch`) `B` is only the range
   polynomial; `S.clock` and `S.outputBits` are separate arguments.
8. Where the costs come from: `SealedSignRecovery.lean` ref 29-41 ←
   `WireEpoch.lean` ref 51-71 (`AdmissibleMinorAssignment D E (2^S.outputBits) f`) ←
   `BorderServiceRuns.lean` ref 79-90 (`Follows.epoch`, `|f u| ≤ 2^S.outputBits`) ← the
   `extension` field of `Service`.
9. Where the range enters the program: `Recovery/EpochSetup.lean` ref 30-40
   (`resetEpoch p B`, `resetEpoch_run`: the learner is left in
   `p.initial (priceInput (2^(1+B.eval n)) anchor)`), via
   `BitRAM/NativePriceEpoch.lean` ref 17-30, 65-79 (`AddressHorner.block 72 B` evaluates `B`).
10. Learner clock: `Recovery/SubspaceBounds.lean` ref 22-45, `learnerBound B c e =
    C c*(X+B+3)^e`, from `ExtremalSignRecovery` (`OracleSpec/PriceGame.lean` ref 43-47,
    bound `c*(N+log2(R+1)+1)^e`).

**Which bound the range must dominate.** Only the magnitude of the common assignment (the
`extension` exponent), because that is what bounds the costs of the price game. Neither the
clock nor the reply length (`ratBits`) is needed: the reply length enters the scalar width
envelope (`geometricIncrement … S.outputBits`) and nothing else. This is now a Lean fact:
`subspaceKernel_run_of_consistent` and `joined_run_range` (section 3) have no hypothesis
relating the range polynomial to `S.clock` or `S.outputBits`.

**Unconsumed definitions (confirmed by grep over the tree).** `initializeOnlineEpoch`
(`BitRAM/NativePriceEpoch.lean` ref 82), `minorCostMagnitude`, `subspaceQueryClock`
(`Geometry/DimensionBounds.lean` ref 36, 42) have no user outside their own files.

**Degree of the clock polynomial.** `k = natDegree (serviceBudget c k')`,
`k' = natDegree (timePolynomial numericMinorTime rom + heightPolynomial numericMinorHeight)`
(`Compression/ServiceImplementation.lean` ref 88-103).

* Checked by me: the fuel polynomial has degree 42 (`Compression/ProxyFuel.lean` 12-34:
  `w=(N+1)^6`, rounding input degree 18, query width `L*(p*p+1)` degree 30+12), and
  `heightPolynomial h ⊇ C(h.eval 1)*(20*(X+1)^10+1)^h.natDegree` with
  `NumericROM.height P = 100*(arity+fuel+…)^3` (`NumericROMBounds.lean` 39-43), so
  **k ≥ 10·3·42 = 1260** (the plan's figure).
* A delegated read-only analysis (scripts under the session scratchpad, not Lean; I checked
  the shapes of the definitions it cites but did not re-derive every degree) gives
  `k = k' = 336·max(336, p+168)` with `p = natDegree Inner.clock`, hence **k ≥ 112 896**
  unconditionally, the time side (`numericPortPolynomial`: a degree-`E` cost composed with
  the degree-336 `firstResidentPolynomial`, `E = capExponent ≥ 336`) dominating the height side.
* **`k` has no computable exact value.** `Inner.clock`
  (`Compression/InnerClock.lean` 16-23) is built from `Procedure` bounds that pass through
  `Fuel.polynomial := Classical.choice (polynomial_exists p q)`
  (`OracleSpec/PolynomialFuel.lean` 88-93, confirmed). Only lower bounds exist; the same
  analysis reports a hand-traced `p ≥ 1 166 436` (so `k ≥ 391 978 944`) and far larger
  script-derived figures, which I did not verify.

So before the change the range exponent was `1 + C*(n+1)^k` with `k ≥ 1260` certainly and
`k ≥ 112 896` by the delegated analysis; the bit polynomial (degree 15) entered only through
`serviceBudget`.

## 2. Design

No change to `Service`, `FixedServiceAt`, `OnlineMinorLogCompression` or any Recovery kernel
program. Instead of splitting the field `Service.outputBits` (which would change the
statements of about ten lemmas), the magnitude role is expressed by a predicate on a service:

    Service.Magnitude S m  :=  ∀ us, ∀ j ≤ (S.events us).length,
                                 extension n m (logarithm D E) ((S.events us).take j)

with `S.magnitude_outputBits : S.Magnitude S.outputBits`, so every old statement is the case
`m = S.outputBits`. The four lemmas between `extension` and the price game are repeated for
an arbitrary `m`. On the compression side a statement with the three resources separated
(`OnlineMinorLogCompressionWithBits bits`: clock `C*(n+1)^k`, reply length `3+2*bits n`,
magnitude `bits n`) is proved by the existing argument without the final weakening, with the
same programs and constants. A service built from it has `outputBits = 3+2*bits n` and
`Magnitude (bits n)`. Three polynomials are threaded through the top: `B` (clock/height),
`ω` (reply length), `β` (range); `FixedServiceAt B` is the case `B = ω = β`.

The range is exactly `2^(1+β.eval n)` with `β = onlineMinorBitPolynomial`; the plan's
shortcut `2^(4+2·bits)` was not needed.

## 3. Edits

New files (3):

* `OracleSpec/CompressionRange.lean`: `MinorLog.extension_mono`,
  `MinorLog.Processes.mono_outputBits`, `def OnlineMinorLogCompressionWithBits (bits : ℕ → ℕ)`,
  `OnlineMinorLogCompressionWithBits.toOnline` (it implies `OnlineMinorLogCompression`).
* `Compression/ServiceRange.lean` (new file; imports `ServiceTheorem`; uses only the names
  `serviceBudget`, `ImplementsMinorStep`, `onlineMinorBitPolynomial`,
  `ValidMinorAssignment.output_bits`, `nativeHistory_correct_all`): `def MinorServiceRange`,
  `minorServiceRange_of_implements`, `MinorServiceRange.toMinorServiceWith`,
  `onlineMinorLogCompressionWithBits_of_implements`,
  `onlineMinorCompressionWithBits : OnlineMinorLogCompressionWithBits (fun n => onlineMinorBitPolynomial.eval n)`.
* `Geometry/ServiceMagnitude.lean`: `Service.Magnitude`, `magnitude_outputBits`,
  `Magnitude.mono`, `magnitude_of_processes`, `Follows.epoch_of_magnitude`,
  `Service.serveWord_common_of_magnitude`, `serveWord_clean_of_sign_of_magnitude`,
  `serveWord_clean_priceConsistent_of_magnitude` (costs `≤ 2^(1+m)`),
  `service_of_online_bits`, `def FixedServiceRange init serve B ω β Cr`, `FixedServiceAt.toRange`.

Edited files (6), additions only apart from the re-derivations listed in section 4:

* `Recovery/SubspaceKernel.lean`: new `subspaceKernel_run_of_consistent` (new 56).
* `Recovery/SubspaceBounds.lean`: new `learnerBound_eval` (24), `subspaceTimeRange` (74),
  `subspaceTimePolynomial_eq_range` (77, `rfl`), `subspaceTimeRange_bound` (95).
* `NormalSubspace/Joined.lean`: import of `ServiceMagnitude`; new `joinedTimeRange` (30),
  `joinedTime_eq_range` (33, `rfl`), `joined_run_range` (48).
* `NormalSubspace/Main.lean`: import; new `fixedRationalSpecRange` (28),
  `joined_reset_shape` (136), `def PriceRange` (160), `normal_decision_of_primitives_range` (175).
* `NormalSubspace/Unconditional.lean`: import of `Compression/ServiceRange`; new
  `normal_decision_range` (14).
* `Feasibility.lean`: new `strongly_polynomial_feasibility_price_range` (26).

Files under `Compression/` touched: **none edited**; `Compression/ServiceRange.lean` added.
It does not depend on the body of `onlineMinorBitFormula`, so it combines with a patch that
changes that formula.

## 4. Statement changes

**No existing statement changed, none deleted, none weakened.** Existing declarations whose
proof or body (not type) changed:

| declaration | change |
|---|---|
| `Recovery.PackedPCG.subspaceKernel_run` | proof now calls `subspaceKernel_run_of_consistent` |
| `Recovery.PackedPCG.subspaceTimePolynomial_bound` | proof is `subspaceTimeRange_bound p B B T …` |
| `NormalSubspace.joined_run` | proof is `joined_run_range … B B T …` with `S.magnitude_outputBits` |
| `NormalSubspace.fixedRationalSpecWithRestarts` (a `def : Spec`) | body is `fixedRationalSpecRange init serve p B B B T work Cr …`; its `program`, `clock`, `height` fields are still `decisionProgram (joined init serve p B T) subspaceGuard work`, `decisionTime …`, `scalarPolynomial B T (X+B+T+3) (X+B+T+3) Cr` by `rfl` (checked with a temporary file) |
| `NormalSubspace.normal_decision : Nonempty Spec` | proved from `normal_decision_range` |
| `strongly_polynomial_feasibility : StronglyPolynomialFeasibility` | proved from `normal_decision_range` |

`normal_decision_of_primitives` (abstract `OnlineMinorLogCompression`, coupled range) is
untouched and still proved; the top-level theorems no longer use it.
`strongly_polynomial_optimization` and `Optimization.lean` are untouched.

## 5. Recording theorems (verbatim)

`NormalSubspace/Main.lean`:

```lean
def PriceRange (β : Polynomial ℕ) (spec : Spec) : Prop :=
  ∃ (init serve : Program) (p : BitProgram) (learnerC learnerE Cr : ℕ) (B : Polynomial ℕ),
    let T := learnerBound β learnerC learnerE
    let work := joinedTimeRange p β B T Cr
    spec.program = decisionProgram (joined init serve p β T) subspaceGuard work ∧
    spec.clock = decisionTime (joined init serve p β T) subspaceGuard work ∧
    spec.height = scalarPolynomial (3+2*β) T (X+B+T+3) (X+B+T+3) Cr ∧
    (∀ n (i : Fin n) (f : Transcript → Word → Bool), p.ComputesWithin (fun h w => [f h w])
      (priceInput (2^(1+β.eval n)) i) (T.eval n) (pricePost (2^(1+β.eval n)) i)) ∧
    ∀ r s (D : Matrix (Fin r) (Fin (r+s)) ℚ) (E : Matrix (Fin s) (Fin (r+s)) ℚ),
      FixedServiceRange init serve B (3+2*β) β Cr D E

theorem normal_decision_of_primitives_range (marked : ExtremalSignRecovery) (β : Polynomial ℕ)
    (minor : OnlineMinorLogCompressionWithBits (fun n => β.eval n)) :
    ∃ spec : Spec, PriceRange β spec

theorem joined_reset_shape (init minor : Program) (p : BitProgram) (β T : Polynomial ℕ) :
    ∃ boot arm finish : RAM.Callable.Fragment,
      joined init minor p β T =
        .seq boot (.seq (.seq arm (.loop retryGuard
          (.seq (resetEpoch p β) (.seq (epochLoop p (priceHandler minor)) exposeWord)))) finish)
```

`NormalSubspace/Unconditional.lean`:

```lean
theorem normal_decision_range : ∃ spec : Spec, PriceRange Compression.onlineMinorBitPolynomial spec
```

`Feasibility.lean` (the top-level record):

```lean
theorem strongly_polynomial_feasibility_price_range :
    ∃ spec : NormalSubspace.Spec,
      NormalSubspace.PriceRange Compression.onlineMinorBitPolynomial spec ∧
      ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ k ≤ (Recovery.Principal.publicClock spec).eval (m+d), ∃ t : Fin (k+1) → RAM.State ℚ,
          RAM.Trace (Recovery.Principal.program spec) (RAM.start [m,d] (lpInput A b)) k t ∧
          (∀ i, RAM.scalarBound ((Recovery.Principal.publicHeight spec).eval (RAM.totalBits (lpInput A b))) (t i)) ∧
          FeasibilityOutput A b (t (Fin.last k))
```

What it says and what it does not:

* The exact relation is `β = onlineMinorBitPolynomial`, so the range exponent is
  `1 + onlineMinorBitPolynomial.eval n = 1 + onlineMinorBitFormula n`
  (`onlineMinorBitPolynomial_eval`), and the learner clock is
  `(learnerBound β c e).eval n = c*(n+β.eval n+3)^e` (`learnerBound_eval`).
* "Runs the learner with that range" is recorded in three parts: the program is literally
  `decisionProgram (joined init serve p β T) …`; `joined_reset_shape` shows that the body of
  its restart loop begins with `resetEpoch p β`; and the existing `resetEpoch_run`
  (`Recovery/EpochSetup.lean`) says that this block leaves the learner in
  `p.initial (priceInput (2^(1+β.eval n)) anchor)`. There is no single semantic theorem of the
  form "every learner invocation in the trace has range R"; the record is syntactic plus the
  existing block semantics.
* `strongly_polynomial_feasibility` is proved from the same `spec`
  (`Recovery.Principal.feasibility_of_subspace spec`), and the record states the conclusion
  of Theorem 1.1 for `Recovery.Principal.program spec` directly. Because the top-level
  statement is an existential `Prop`, "the program of the top-level theorem" has no meaning
  beyond this.
* `strongly_polynomial_optimization` is obtained from the feasibility `Prop` by
  `stronglyPolynomialOptimization_of_feasibility`, which quantifies over an arbitrary
  feasibility program. No separate record was made for it.

## 6. Range exponent before and after

Range `R = 2^e`.

* Before: `e = 1 + C*(n+1)^k`, `C = P.eval 1`, `k = P.natDegree` (section 1); `k ≥ 1260`
  (checked), `k ≥ 112 896` (delegated analysis), no exact value.
* After: `e = 1 + onlineMinorBitFormula n`, a polynomial of degree 15 with leading
  coefficient 168070 (sympy on the formula of `Compression/BitBudget.lean` 312-323).

`log2 e` (python, exact integer arithmetic for the "after" column; "before" columns are lower
bounds `k·log2(n+1)`, ignoring `C ≥ 1`):

| n | bits = onlineMinorBitFormula n | after: log2(1+bits) | before, k ≥ 1260 | before, k ≥ 112 896 |
|---|---|---|---|---|
| 4 | 3.35e14 | 48.25 | ≥ 2 926 | ≥ 262 136 |
| 16 | 2.01e23 | 77.41 | ≥ 5 150 | ≥ 461 458 |
| 64 | 2.08e32 | 107.36 | ≥ 7 588 | ≥ 679 901 |
| 256 | 2.23e41 | 137.36 | ≥ 10 087 | ≥ 903 803 |
| 1024 | 2.40e50 | 167.36 | ≥ 12 602 | ≥ 1 129 119 |

**Overall time polynomial.** Not exposed: `Spec.clock`, `Principal.publicClock` and the
constants of the top-level theorems are existential, and the learner constants `c, e` come
from the theorem `extremalSignRecovery`. By hand from the definitions (not a Lean statement;
assumes nonzero coefficients), with `k = deg B`, `e = learnerE`, label time of degree 9
(`Geometry/OracleBounds.lean` 14-15), the kernel budget `subspaceTimePolynomial` /
`subspaceTimeRange` (`timeShape`, `SubspaceBounds.lean`) has degree

* before: `3 + e·k + max(e·k+1, k+9)`,
* after: `3 + 15e + max(15e+1, k+9)` (plus the reset block, of degree about 15 instead of `k`).

The learner step count per epoch drops from degree `e·k` to `15e`; the total still contains
one factor of the service clock (`k`), because every price label makes minor calls at clock
`B`. The scalar-height polynomial still contains `B` (through `S.height` and the baseline
`X+B+T+3`); only its `T` and reply-length parts shrank. The buffer sizing
`numericInitialize init (T.eval 1) T.natDegree` also uses the smaller `T`.

## 7. Build and axioms

Final build (`range-build-final.log`, after the last edit):

    lake build OAI.Optimization.LinearProgramming.Optimization OAI.Optimization.LinearProgramming.Feasibility
    Build completed successfully (10785 jobs).

(10782 before, plus the three new modules.) `#print axioms` (`range-axioms.out`, temporary
file deleted): `[propext, Classical.choice, Quot.sound]` for each of
`strongly_polynomial_optimization`, `strongly_polynomial_feasibility`,
`strongly_polynomial_feasibility_price_range`, `NormalSubspace.normal_decision_range`,
`normal_decision_of_primitives_range`, `normal_decision_of_primitives`, `joined_reset_shape`,
`Compression.onlineMinorCompressionWithBits`, `OnlineMinorLogCompressionWithBits.toOnline`,
`MinorServiceRange.toMinorServiceWith`. No `sorry`, `axiom` or `native_decide` in the patch.

Patches: `range.patch` (9 files, `diff -uN` against `upstream-build-w8`, `a/OAI/…`/`b/OAI/…`
headers; applied with `patch -p1` to a copy of the reference `OAI` and compared with
`diff -r`: identical). Checkpoints: `range-checkpoint-1.patch` (first state building through
both targets), `range-checkpoint-2.patch` (= `range.patch`).

## 8. What remains

* The clock polynomial of the minor service is untouched: degree `k` as in section 1, and the
  total running time keeps a factor of it.
* Layers W and L of RANGE-PLAN (log width; non-polynomial range exponent) were not attempted.
  `β` is still a `Polynomial ℕ` evaluated by `AddressHorner`.
* `Service.outputBits` was not split; the two roles are separated by `Service.Magnitude`
  alongside the structure. A structural split would be a larger, statement-changing edit with
  no further gain in the range.
* No record for the optimization theorem, and no trace-level theorem about learner
  invocations (section 5).
* The exact value of `k` cannot be computed (`Classical.choice`); the figures beyond
  `k ≥ 1260` rest on the delegated script analysis.
