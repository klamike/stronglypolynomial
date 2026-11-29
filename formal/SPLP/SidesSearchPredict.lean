import SPLP.HybridSides
import SPLP.SidesSearch

/-!
# The recursive search from predicted prices decides sides

`SPLP/HybridSearch.lean` runs the arity-4 recursive search from an integral prediction `p⁰`
with a radius `B`, and `search_sides` (`SPLP/HybridSides.lean`) shows that with ideal labels
its result separates from `p⁰` every coordinate with a witness that `p⁰` balances within
`2 ^ (B - 1)`. `SPLP/SidesPredict.lean` shows that a prediction within `E` of prices balancing
the witness within `2 ^ k` gives `B = 2E + k + 1`. This file composes the two and puts the
query bound in closed form.

## Definitions

* `PlusNear C p E k i`: some `c ∈ C` with all entries `≥ 0` has `c i > 0`, and there are
  prices `pstar` (not necessarily integral) at which the scaled entries `c j * 2 ^ (-pstar j)`
  on the support of `c` are in ratio at most `2 ^ k`, with `|p j - pstar j| ≤ E` on the
  support. `MinusNear C p E k i`: the same in `orth C` with the scaled entries
  `u j * 2 ^ (pstar j)`. (For `pstar j = ⌊log₂ (c j)⌋ + b`, `k = 1`:
  `balanced_of_floor_demands`.)

## Results

* `sides_of_ideal_search_near`: let `x` be the result of `hybridSearch p⁰ (2E + k + 1)` on a
  branch all of whose answers are ideal label vectors of `C`. Then `x i ≥ p⁰ i + 1` for every
  `i` with `PlusNear C p⁰ E k i` and `x i ≤ p⁰ i - 1` for every `i` with `MinusNear C p⁰ E k i`.
* `sign_eq_side_of_ideal_search_near`: if every coordinate has one of the two, then
  `x i > p⁰ i` exactly on the `+` side and `x i < p⁰ i` exactly on the `-` side.
* `hybridSearch_height_le`: `hybridSearch p⁰ B` asks at most
  `2 (125801 + 91008 · ln (2N) + 50560 · ln (2B + 1)) (2N)^46` label vectors on every branch;
  with `B = 2E + k + 1` the dependence on the error `E` of the prediction is `ln (4E + 2k + 3)`.
  The circuit imbalance of `C` does not occur.
* `exists_sides_strategy_near`: the two together, as one statement.
* `sidesNear_witness`: `C = span {(1, 1)}`, `p⁰ = (E, -E)`, `k = 0`.

## What is assumed, and what this does not say

The labels are **assumed** ideal, the prediction is integral, and the counts are label
queries only: nothing about the cost of a label or of the market step of the search. The
side is read off the sign of `x i - p⁰ i`. A coordinate with no witness near the prediction
is not claimed to be decided, and nothing here checks whether a prediction is good; the
doubling scheme with a verifier is `hybridSides` in `SPLP/HybridSides.lean`. By
`prediction_needs_two_E` (`SPLP/SidesPredict.lean`) the radius `2E + k + 1` cannot be replaced
by `E + O(1)` for the half-step walk; no such lower bound is proved for the search.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- Coordinate `i` has a `+` witness that some prices within `E` of `p` balance within
`2 ^ k`. -/
def PlusNear (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (E k : ℕ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i ∧ ∃ pstar : ι → ℝ,
    (∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (-pstar j) ≤ 2 ^ k * (c l * (2 : ℝ) ^ (-pstar l))) ∧
    ∀ j, 0 < c j → |p j - pstar j| ≤ E

/-- Coordinate `i` has a `-` witness that some prices within `E` of `p` balance within
`2 ^ k`. -/
def MinusNear (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (E k : ℕ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i ∧ ∃ pstar : ι → ℝ,
    (∀ j l, 0 < u j → 0 < u l →
      u j * (2 : ℝ) ^ (pstar j) ≤ 2 ^ k * (u l * (2 : ℝ) ^ (pstar l))) ∧
    ∀ j, 0 < u j → |p j - pstar j| ≤ E

omit [Fintype ι] in
theorem PlusNear.plusWitnessAt {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {E k : ℕ} {i : ι}
    (h : PlusNear C p E k i) : PlusWitnessAt C p (2 * E + k + 1) i := by
  obtain ⟨c, hC, hc, hi, pstar, hbal, hE⟩ := h
  exact plusWitnessAt_of_near hC hc hi pstar p k E hbal hE

theorem MinusNear.minusWitnessAt {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {E k : ℕ} {i : ι}
    (h : MinusNear C p E k i) : MinusWitnessAt C p (2 * E + k + 1) i := by
  obtain ⟨u, hU, hu, hi, pstar, hbal, hE⟩ := h
  exact minusWitnessAt_of_near hU hu hi pstar p k E hbal hE

variable [DecidableEq ι] [Nonempty ι]

/-- **The search from a prediction asks at most
`2 (125801 + 91008 · ln (2N) + 50560 · ln (2B + 1)) (2N)^46` label vectors** on every
branch, whatever the prediction and the answers. -/
theorem hybridSearch_height_le (p : ι → ℤ) (B : ℕ) :
    ((hybridSearch p B).height : ℝ) ≤ 2 * (125801 + 91008 * Real.log (2 * Fintype.card ι)
      + 50560 * Real.log (2 * B + 1)) * (2 * (Fintype.card ι : ℝ)) ^ 46 := by
  have h1 : ((hybridSearch p B).height : ℝ)
      ≤ ((2 * hybridR₀ ι B * (2 * Fintype.card ι) ^ 46 : ℕ) : ℝ) := by
    exact_mod_cast hybridSearch_height p B
  have h2 := hybridR₀_le_log (ι := ι) B
  push_cast at h1
  refine h1.trans ?_
  gcongr

/-- **The search from a prediction within `E` of balancing prices, with ideal labels.** Let
`p⁰` be integral and let `x` be the result of `hybridSearch p⁰ (2E + k + 1)` on a branch all
of whose answers are ideal label vectors of `C` at the queried points. Then for every
coordinate `i`: `x i ≥ p⁰ i + 1` if `i` has a `+` witness balanced within `2 ^ k` by prices
within `E` of `p⁰`, and `x i ≤ p⁰ i - 1` if it has such a `-` witness. -/
theorem sides_of_ideal_search_near (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) (E k : ℕ)
    {x : ι → ℝ}
    (hx : (hybridSearch p (2 * E + k + 1)).Reaches (fun y z => IdealLabel C y z) x) :
    ∀ i, (PlusNear C (toReal p) E k i → toReal p i + 1 ≤ x i) ∧
      (MinusNear C (toReal p) E k i → x i ≤ toReal p i - 1) := by
  have h := search_sides C p (Nat.le_add_left 1 (2 * E + k)) hx
  exact fun i => ⟨fun hp => (h i).1 hp.plusWitnessAt, fun hm => (h i).2 hm.minusWitnessAt⟩

/-- **Signs relative to the prediction are sides**, when every coordinate has a `+` or a `-`
witness balanced within `2 ^ k` by prices within `E` of the integral prediction `p⁰`: on
every branch of `hybridSearch p⁰ (2E + k + 1)` with ideal answers, the result `x` has
`x i > p⁰ i` exactly on the `+` side and `x i < p⁰ i` exactly on the `-` side. -/
theorem sign_eq_side_of_ideal_search_near (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) (E k : ℕ)
    (hall : ∀ i, PlusNear C (toReal p) E k i ∨ MinusNear C (toReal p) E k i) {x : ι → ℝ}
    (hx : (hybridSearch p (2 * E + k + 1)).Reaches (fun y z => IdealLabel C y z) x) (i : ι) :
    (toReal p i < x i ↔ PlusSide C i) ∧ (x i < toReal p i ↔ MinusSide C i) :=
  (sideCert_of_sidesAt
    (fun i => (hall i).imp PlusNear.plusWitnessAt MinusNear.minusWitnessAt)
    (search_sides C p (Nat.le_add_left 1 (2 * E + k)) hx)).decides i

/-- **Summary: a number of label queries logarithmic in the error of the prediction.** For an
integral prediction `p⁰` and numbers `E`, `k` there is a strategy with at most
`2 (125801 + 91008 · ln (2N) + 50560 · ln (2 (2E + k + 1) + 1)) (2N)^46` label queries on
every branch such that for every subspace `C` in which every coordinate has a `+` or a `-`
witness balanced within `2 ^ k` by prices within `E` of `p⁰`: the strategy has a branch all
of whose answers are ideal label vectors of `C`, and on every such branch the result `x` has
`x i > p⁰ i` exactly on the `+` side and `x i < p⁰ i` exactly on the `-` side. The circuit
imbalance of `C` does not occur. -/
theorem exists_sides_strategy_near (p : ι → ℤ) (E k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      (S.height : ℝ) ≤ 2 * (125801 + 91008 * Real.log (2 * Fintype.card ι)
        + 50560 * Real.log (2 * (2 * E + k + 1 : ℕ) + 1)) * (2 * (Fintype.card ι : ℝ)) ^ 46 ∧
      ∀ C : Submodule ℝ (ι → ℝ),
        (∀ i, PlusNear C (toReal p) E k i ∨ MinusNear C (toReal p) E k i) →
        (∃ x, S.Reaches (fun y z => IdealLabel C y z) x) ∧
        ∀ x, S.Reaches (fun y z => IdealLabel C y z) x →
          ∀ i, (toReal p i < x i ↔ PlusSide C i) ∧ (x i < toReal p i ↔ MinusSide C i) :=
  ⟨hybridSearch p (2 * E + k + 1), hybridSearch_height_le p _, fun C hall =>
    ⟨exists_ideal_branch C _, fun _ hx i =>
      sign_eq_side_of_ideal_search_near C p E k hall hx i⟩⟩

/-! ### A witness -/

open SidesExample

/-- On `C = span {(1, 1)}` both coordinates have a `+` witness that the prices `0`, within `E`
of the prediction `(E, -E)`, balance exactly (`k = 0`). -/
theorem plusNear_span_one (E : ℕ) (i : Fin 2) :
    PlusNear (line 1) (toReal (skewPred E)) E 0 i := by
  refine ⟨vec 1, vec_mem_line 1, vec_nonneg one_pos, vec_pos one_pos i, fun _ => 0, ?_, ?_⟩
  · intro j l _ _
    fin_cases j <;> fin_cases l <;> simp [vec]
  · intro j _
    rw [toReal_skewPred]
    exact skewStart_near E j

/-- **The assumptions of `sign_eq_side_of_ideal_search_near` can hold.** On
`C = span {(1, 1)}` with the prediction `p⁰ = (E, -E)` and `k = 0`, the search
`hybridSearch p⁰ (2E + 1)` has a branch with ideal answers, and on every such branch
`x i > p⁰ i` for both coordinates. -/
theorem sidesNear_witness (E : ℕ) :
    (∃ x, (hybridSearch (skewPred E) (2 * E + 0 + 1)).Reaches
      (fun y z => IdealLabel (line 1) y z) x) ∧
    ∀ x, (hybridSearch (skewPred E) (2 * E + 0 + 1)).Reaches
      (fun y z => IdealLabel (line 1) y z) x → ∀ i, toReal (skewPred E) i < x i :=
  ⟨exists_ideal_branch _ _, fun _ hx i =>
    (sign_eq_side_of_ideal_search_near (line 1) (skewPred E) E 0
      (fun i => Or.inl (plusNear_span_one E i)) hx i).1.2 (plusSide_line one_pos i)⟩

end SPLP
