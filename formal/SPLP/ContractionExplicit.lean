import Mathlib
import SPLP.ContractionBounds
import SPLP.TwoDimFast
import SPLP.NestedSingle
import SPLP.NormalizedHalving

/-!
# Approximate fixed points of max-norm contractions: the newer strategies through the bridge

`SPLP/ContractionBounds.lean` plugs the strategies that existed on 29 November 2026 into the
bridge of `SPLP/Contraction.lean` (any strategy that is correct for integer demands in
`[-R, R]` finds an approximate fixed point of a max-norm contraction from the signs of
`f x - x`). This file does the same for the strategies added since:

* `two_dim_fast_strategy_intVal` (two coordinates, height at most `2k + 3` for `R ≤ 2 ^ k`,
  an explicit recursion),
* `nested_chain_strategy_intVal` (`n + 2` coordinates, height at most
  `(2k + 7) (k + 4) ⋯ (k + n + 3)`, an explicit recursion) and its case
  `three_dim_chain_strategy_intVal`,
* `normalized_halving_strategy_intVal` (`N` coordinates, height at most
  `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`; its query points are chosen by `Classical.epsilon`).

Throughout, `γ = 1 / 2 ^ b` is the contraction gap, `1 / 2 ^ k` the target accuracy, and a
count is a number of label vectors (one evaluation of the map each).

## Two sets of constants

* **The preprint's**: `δ = 1 / 2 ^ (b + k + 4)`, `R = 2 ^ (b + k + 5)`, labels right on the
  coordinates that move by more than `7 δ`. These are the hypotheses of `contraction_two_dim`
  and `contraction_halving`, word for word.
* **Smaller**: `δ = 1 / 2 ^ (b + k + 1)`, `R = 2 ^ (b + k + 2)`, labels right on the
  coordinates that move by more than `1 / 2 ^ (b + k + 2)`. These are the hypotheses of
  `contraction_halving_tight`.

## Results (label vectors on every branch)

| strategy | the preprint's constants | smaller constants |
| --- | --- | --- |
| two coordinates | `2 (b + k) + 13` (`contraction_two_dim_fast`) | `2 (b + k) + 7` (`contraction_two_dim_fast_tight`) |
| three coordinates | `(2 (b + k) + 17) (b + k + 9)` (`contraction_three_dim_chain`) | `(2 (b + k) + 11) (b + k + 6)` (`contraction_three_dim_chain_tight`) |
| `n + 2` coordinates | `(2 (b + k) + 17) ∏_{i < n} (b + k + i + 9)` (`contraction_nested_chain`) | `(2 (b + k) + 11) ∏_{i < n} (b + k + i + 6)` (`contraction_nested_chain_tight`) |
| `N` coordinates, not explicit | `(2N - 1)(b + k + 7) + ⌊log₂ N⌋ + 2` (`contraction_normalized_halving`) | `(2N - 1)(b + k + 4) + ⌊log₂ N⌋ + 2` (`contraction_normalized_halving_tight`) |

The general statements, for any strategy that is correct in the weak convention:
`contraction_of_correct`, `contraction_of_correct_tight`.

Nonexpansive self-maps of the cube `[-1, 1]^ι`, residual below `1 / 2 ^ k`
(`residual_of_correct`, `residual_of_correct_tight`, the form of `residual_halving`):

| strategy | the preprint's constants | smaller constants |
| --- | --- | --- |
| two coordinates | `4 k + 19` (`residual_two_dim_fast`) | `4 k + 13` (`residual_two_dim_fast_tight`) |
| `n + 2` coordinates | | `(4 k + 17) ∏_{i < n} (2 k + i + 9)` (`residual_nested_chain_tight`) |
| `N` coordinates, not explicit | `(2N - 1)(2 k + 10) + ⌊log₂ N⌋ + 2` (`residual_normalized_halving`) | `(2N - 1)(2 k + 7) + ⌊log₂ N⌋ + 2` (`residual_normalized_halving_tight`) |

`exMap_approx_fast`: the witness `exMap` of `SPLP/ContractionBounds.lean` (fixed point
`(2/3, 1/3)`, `b = 1`) with the two-coordinate strategy and the smaller constants: at most
`2 k + 9` label vectors.

## What is known (cited, not proved here)

For two coordinates, Shellman and Sikorski (*A two-dimensional bisection envelope algorithm
for fixed points*, J. Complexity 18 (2002), 641–659) give an algorithm that returns a point
with residual at most `ε` for a map with Lipschitz constant at most `1` in the max norm on
the unit square after at most `2 ⌈log₂ (1 / ε)⌉ + 1` evaluations of the map; it uses the
values of the map, not only the signs. In fixed dimension `d` the same authors (*A recursive
algorithm for the infinity-norm fixed point problem*, J. Complexity 19 (2003)) have a number
of evaluations of order `log^d (1 / ε)`, and Chen, Li and Yannakakis (*Computing a fixed point
of contraction maps in polynomial queries*, STOC 2024, arXiv:2403.19911) a number polynomial
in `d` and `log (1 / ε)` (order `d² log (1 / ε)` in the conference version, order
`d log (1 / ε)` in the revision of 2025), with query points that are not computed in
polynomial time. The counts above have the same shape: `2 (b + k) + O(1)` in two
coordinates, a polynomial of degree `N - 1` in `b + k` for the explicit nested strategy, and
order `N (b + k)` for a strategy whose query points are not computed. The statements here
differ in what is assumed and delivered: only signs are used, signs below a threshold may be
wrong, only contraction towards the fixed point is assumed, and the result is within
`1 / 2 ^ k` of the fixed point (for the residual, `b` drops out: the tables for nonexpansive
maps). No comparison of the constants is claimed, and nothing here is claimed to be new
relative to these papers.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Any correct strategy -/

/-- **Any strategy that is correct in the weak convention, the preprint's constants.** If some
strategy of height at most `h` is correct (`Hyp.ConsistentAtPos`) for integer demands in
`[-2 ^ (b + k + 5), 2 ^ (b + k + 5)]`, then some strategy of height at most `h` has the
property of `contraction_halving`: for every map `f` that contracts towards a point `v` of the
cube `[-1, 1]^ι` with factor `1 - 1 / 2 ^ b` in max norm, with `δ = 1 / 2 ^ (b + k + 4)`, the
result `x` of a branch on which every answer to a query `p` is a vector of signs of
`f (δ p) - δ p`, correct on the coordinates moving by more than `7 δ`, has
`dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_of_correct [Nonempty ι] [DecidableEq ι] (b k h : ℕ)
    (hex : ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ H : Hyp ι (Fin (2 * 2 ^ (b + k + 5) + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ (b + k + 5))) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ (b + k + 5)) (H.a s) ≤ sp x s) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := hex
  exact ⟨S, hS, fun f v hv hf x hx => contraction_consts_pos b k hv hf S hcorr hx⟩

/-- **Any strategy that is correct in the weak convention, smaller constants.** If some
strategy of height at most `h` is correct (`Hyp.ConsistentAtPos`) for integer demands in
`[-2 ^ (b + k + 2), 2 ^ (b + k + 2)]`, then some strategy of height at most `h` has the
property of `contraction_halving_tight`: for every map `f` that contracts towards a point `v`
of the cube `[-1, 1]^ι` with factor `1 - 1 / 2 ^ b` in max norm, with
`δ = 1 / 2 ^ (b + k + 1)`, the result `x` of a branch on which every answer to a query `p` is
a vector of signs of `f (δ p) - δ p`, correct on the coordinates moving by more than
`1 / 2 ^ (b + k + 2)`, has `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_of_correct_tight [Nonempty ι] [DecidableEq ι] (b k h : ℕ)
    (hex : ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ H : Hyp ι (Fin (2 * 2 ^ (b + k + 2) + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ (b + k + 2))) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ (b + k + 2)) (H.a s) ≤ sp x s) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := hex
  exact ⟨S, hS, fun f v hv hf x hx => contraction_consts_tight b k hv hf S
    (fun H x h => hcorr H x (h.mono (fun _ _ hz => hz.pos))) hx⟩

/-! ### Two coordinates -/

/-- **Two coordinates: `2 (b + k) + 13` label vectors (the preprint's constants).** There is
a strategy on two coordinates with at most `2 (b + k) + 13` queries on every branch such that,
for every map `f` that contracts towards a point `v` of the square `[-1, 1]²` with factor
`1 - 1 / 2 ^ b` in max norm, with `δ = 1 / 2 ^ (b + k + 4)`: the result `x` of a branch on
which every answer to a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the
coordinates moving by more than `7 δ`, has `dist (δ • x) v < 1 / 2 ^ k`. The hypotheses and
the conclusion are those of `contraction_two_dim` (`4 (b + k) + 27`); the strategy is that of
`two_dim_fast_strategy_intVal`. -/
theorem contraction_two_dim_fast (b k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + k) + 13 ∧
      ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  refine contraction_of_correct b k _ ?_
  obtain ⟨S, hS, hcorr⟩ := two_dim_fast_strategy_intVal (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  exact ⟨S, by omega, hcorr⟩

/-- **Two coordinates: `2 (b + k) + 7` label vectors (smaller constants).** There is a
strategy on two coordinates with at most `2 (b + k) + 7` queries on every branch such that,
for every map `f` that contracts towards a point `v` of the square `[-1, 1]²` with factor
`1 - 1 / 2 ^ b` in max norm, with `δ = 1 / 2 ^ (b + k + 1)`: the result `x` of a branch on
which every answer to a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the
coordinates moving by more than `1 / 2 ^ (b + k + 2)`, has `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_two_dim_fast_tight (b k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + k) + 7 ∧
      ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  refine contraction_of_correct_tight b k _ ?_
  obtain ⟨S, hS, hcorr⟩ := two_dim_fast_strategy_intVal (2 ^ (b + k + 2)) (b + k + 2) le_rfl
  exact ⟨S, by omega, hcorr⟩

/-! ### The nested explicit strategy -/

/-- **`n + 2` coordinates, explicit: `(2 (b + k) + 17) ∏_{i < n} (b + k + i + 9)` label
vectors (the preprint's constants).** There is a strategy on `n + 2` coordinates with at most
that many queries on every branch with the property of `contraction_halving`. The strategy is
that of `nested_chain_strategy_intVal`. -/
theorem contraction_nested_chain (n b k : ℕ) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (2 * (b + k) + 17) * ∏ i ∈ Finset.range n, (b + k + i + 9) ∧
      ∀ (f : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)) (v : Fin (n + 2) → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  refine contraction_of_correct b k _ ?_
  obtain ⟨S, hS, hcorr⟩ :=
    nested_chain_strategy_intVal n (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  have e1 : 2 * (b + k + 5) + 7 = 2 * (b + k) + 17 := by ring
  have e2 : ∏ i ∈ Finset.range n, (b + k + 5 + i + 4) = ∏ i ∈ Finset.range n, (b + k + i + 9) :=
    Finset.prod_congr rfl (fun i _ => by ring)
  rw [e1, e2] at hS
  exact ⟨S, hS, hcorr⟩

/-- **`n + 2` coordinates, explicit: `(2 (b + k) + 11) ∏_{i < n} (b + k + i + 6)` label
vectors (smaller constants).** There is a strategy on `n + 2` coordinates with at most that
many queries on every branch with the property of `contraction_halving_tight`. -/
theorem contraction_nested_chain_tight (n b k : ℕ) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (2 * (b + k) + 11) * ∏ i ∈ Finset.range n, (b + k + i + 6) ∧
      ∀ (f : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)) (v : Fin (n + 2) → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  refine contraction_of_correct_tight b k _ ?_
  obtain ⟨S, hS, hcorr⟩ :=
    nested_chain_strategy_intVal n (2 ^ (b + k + 2)) (b + k + 2) le_rfl
  have e1 : 2 * (b + k + 2) + 7 = 2 * (b + k) + 11 := by ring
  have e2 : ∏ i ∈ Finset.range n, (b + k + 2 + i + 4) = ∏ i ∈ Finset.range n, (b + k + i + 6) :=
    Finset.prod_congr rfl (fun i _ => by ring)
  rw [e1, e2] at hS
  exact ⟨S, hS, hcorr⟩

/-- **Three coordinates, explicit: `(2 (b + k) + 17) (b + k + 9)` label vectors (the
preprint's constants)**: `contraction_nested_chain` for `n = 1`. -/
theorem contraction_three_dim_chain (b k : ℕ) :
    ∃ S : Strat (Fin 3) (Fin 3 → ℝ), S.height ≤ (2 * (b + k) + 17) * (b + k + 9) ∧
      ∀ (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  have h := contraction_nested_chain 1 b k
  simpa using h

/-- **Three coordinates, explicit: `(2 (b + k) + 11) (b + k + 6)` label vectors (smaller
constants)**: `contraction_nested_chain_tight` for `n = 1`. -/
theorem contraction_three_dim_chain_tight (b k : ℕ) :
    ∃ S : Strat (Fin 3) (Fin 3 → ℝ), S.height ≤ (2 * (b + k) + 11) * (b + k + 6) ∧
      ∀ (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  have h := contraction_nested_chain_tight 1 b k
  simpa using h

/-! ### Normalized halving -/

/-- **`N` coordinates: `(2N - 1)(b + k + 7) + ⌊log₂ N⌋ + 2` label vectors (the preprint's
constants, normalized halving).** There is a strategy with at most that many queries on every
branch with the property of `contraction_halving` (which has `2 N (b + k + 8) + 1`). The
strategy is that of `normalized_halving_strategy_intVal`: its query points are not computed. -/
theorem contraction_normalized_halving [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (b + k + 7) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k :=
  contraction_of_correct b k _
    (normalized_halving_strategy_intVal (ι := ι) (2 ^ (b + k + 5)) (b + k + 5) le_rfl)

/-- **`N` coordinates: `(2N - 1)(b + k + 4) + ⌊log₂ N⌋ + 2` label vectors (smaller constants,
normalized halving).** There is a strategy with at most that many queries on every branch
with the property of `contraction_halving_tight` (which has `2 N (b + k + 5) + 1`). -/
theorem contraction_normalized_halving_tight [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (b + k + 4) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k :=
  contraction_of_correct_tight b k _
    (normalized_halving_strategy_intVal (ι := ι) (2 ^ (b + k + 2)) (b + k + 2) le_rfl)

/-! ### Nonexpansive maps: the residual -/

/-- **Residual, any correct strategy, the preprint's constants.** If some strategy of height
at most `h` is correct (`Hyp.ConsistentAtPos`) for integer demands in
`[-2 ^ (2 k + 8), 2 ^ (2 k + 8)]`, then some strategy of height at most `h` has the property
of `residual_halving`: for every nonexpansive (in max norm) self-map `f` of the cube
`[-1, 1]^ι`, with `θ = 1 / 2 ^ (k + 1)` and `δ = 1 / 2 ^ (2 k + 7)`, if `x` is the result of a
branch on which every answer to a query `p` is a vector of signs of
`(1 - θ) f (clip (δ p)) - δ p`, correct on the coordinates where this difference exceeds
`7 δ` in absolute value, then `y = clip (δ • x)` has `dist y (f y) < 1 / 2 ^ k`. -/
theorem residual_of_correct [Nonempty ι] [DecidableEq ι] (k h : ℕ)
    (hex : ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ H : Hyp ι (Fin (2 * 2 ^ (2 * k + 8) + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ (2 * k + 8))) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ (2 * k + 8)) (H.a s) ≤ sp x s) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ f : (ι → ℝ) → (ι → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (7 / 2 ^ (2 * k + 7)) ((1 / 2 ^ (2 * k + 7) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))) < 1 / 2 ^ k := by
  have e4 : k + 1 + (k + 2) + 4 = 2 * k + 7 := by ring
  have e5 : k + 1 + (k + 2) + 5 = 2 * k + 8 := by ring
  obtain ⟨S, hS, hcorr⟩ := hex
  refine ⟨S, hS, fun f hmaps hlip x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := consts_preprint (k + 1) (k + 2)
  rw [e4] at h2 h3
  rw [e4, e5] at h1
  have h := residual_of_strategy (2 ^ (2 * k + 8)) (one_div_two_pow_pos (k + 1))
    (one_div_two_pow_le_one (k + 1)) (one_div_two_pow_pos (k + 2)).le (one_div_two_pow_pos _)
    h1 h2 hmaps hlip S hcorr hx
  refine lt_of_lt_of_le h ?_
  have e : (1 / 2 ^ k : ℝ) = 2 * (1 / 2 ^ (k + 2)) + 1 / 2 ^ (k + 1) := by
    rw [pow_add, pow_add]
    field_simp
    norm_num
  rw [e]
  linarith

/-- **Residual, any correct strategy, smaller constants.** If some strategy of height at most
`h` is correct (`Hyp.ConsistentAtPos`) for integer demands in
`[-2 ^ (2 k + 5), 2 ^ (2 k + 5)]`, then some strategy of height at most `h` has the following
property: for every nonexpansive (in max norm) self-map `f` of the cube `[-1, 1]^ι`, with
`θ = 1 / 2 ^ (k + 1)` and `δ = 1 / 2 ^ (2 k + 4)`, if `x` is the result of a branch on which
every answer to a query `p` is a vector of signs of `(1 - θ) f (clip (δ p)) - δ p`, correct on
the coordinates where this difference exceeds `1 / 2 ^ (2 k + 5)` in absolute value, then
`y = clip (δ • x)` has `dist y (f y) < 1 / 2 ^ k`. -/
theorem residual_of_correct_tight [Nonempty ι] [DecidableEq ι] (k h : ℕ)
    (hex : ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ H : Hyp ι (Fin (2 * 2 ^ (2 * k + 5) + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ (2 * k + 5))) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ (2 * k + 5)) (H.a s) ≤ sp x s) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ h ∧
      ∀ f : (ι → ℝ) → (ι → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (1 / 2 ^ (2 * k + 5)) ((1 / 2 ^ (2 * k + 4) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))) < 1 / 2 ^ k := by
  have e1 : k + 1 + (k + 2) + 1 = 2 * k + 4 := by ring
  have e2 : k + 1 + (k + 2) + 2 = 2 * k + 5 := by ring
  obtain ⟨S, hS, hcorr⟩ := hex
  refine ⟨S, hS, fun f hmaps hlip x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := consts_tight (k + 1) (k + 2)
  rw [e1, e2] at h2
  rw [e1, e2] at h1
  rw [e1] at h3
  have h := residual_of_strategy (2 ^ (2 * k + 5)) (one_div_two_pow_pos (k + 1))
    (one_div_two_pow_le_one (k + 1)) h0 (one_div_two_pow_pos _)
    h1 h2 hmaps hlip S hcorr hx
  rw [h3] at h
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [pow_add, pow_add]
  field_simp
  norm_num

/-- **Two coordinates, nonexpansive maps: `4 k + 19` label vectors give residual below
`1 / 2 ^ k` (the preprint's constants).** The property of `residual_halving` for a strategy on
two coordinates with at most `4 k + 19` queries on every branch. -/
theorem residual_two_dim_fast (k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 19 ∧
      ∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (7 / 2 ^ (2 * k + 7)) ((1 / 2 ^ (2 * k + 7) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))) < 1 / 2 ^ k := by
  refine residual_of_correct k _ ?_
  obtain ⟨S, hS, hcorr⟩ := two_dim_fast_strategy_intVal (2 ^ (2 * k + 8)) (2 * k + 8) le_rfl
  exact ⟨S, by omega, hcorr⟩

/-- **Two coordinates, nonexpansive maps: `4 k + 13` label vectors give residual below
`1 / 2 ^ k` (smaller constants).** There is a strategy on two coordinates with at most
`4 k + 13` queries on every branch such that for every nonexpansive (in max norm) self-map
`f` of the square `[-1, 1]²`, with `θ = 1 / 2 ^ (k + 1)` and `δ = 1 / 2 ^ (2 k + 4)`: if `x`
is the result of a branch on which every answer to a query `p` is a vector of signs of
`(1 - θ) f (clip (δ p)) - δ p`, correct on the coordinates where this difference exceeds
`1 / 2 ^ (2 k + 5)` in absolute value, then `y = clip (δ • x)` has
`dist y (f y) < 1 / 2 ^ k`. -/
theorem residual_two_dim_fast_tight (k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 13 ∧
      ∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (1 / 2 ^ (2 * k + 5)) ((1 / 2 ^ (2 * k + 4) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))) < 1 / 2 ^ k := by
  refine residual_of_correct_tight k _ ?_
  obtain ⟨S, hS, hcorr⟩ := two_dim_fast_strategy_intVal (2 ^ (2 * k + 5)) (2 * k + 5) le_rfl
  exact ⟨S, by omega, hcorr⟩

/-- **`n + 2` coordinates, nonexpansive maps, explicit: `(4 k + 17) ∏_{i < n} (2 k + i + 9)`
label vectors give residual below `1 / 2 ^ k` (smaller constants).** The property of
`residual_two_dim_fast_tight` on `n + 2` coordinates, for the strategy of
`nested_chain_strategy_intVal`. -/
theorem residual_nested_chain_tight (n k : ℕ) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (4 * k + 17) * ∏ i ∈ Finset.range n, (2 * k + i + 9) ∧
      ∀ f : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (1 / 2 ^ (2 * k + 5)) ((1 / 2 ^ (2 * k + 4) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))) < 1 / 2 ^ k := by
  refine residual_of_correct_tight k _ ?_
  obtain ⟨S, hS, hcorr⟩ :=
    nested_chain_strategy_intVal n (2 ^ (2 * k + 5)) (2 * k + 5) le_rfl
  have e1 : 2 * (2 * k + 5) + 7 = 4 * k + 17 := by ring
  have e2 : ∏ i ∈ Finset.range n, (2 * k + 5 + i + 4) = ∏ i ∈ Finset.range n, (2 * k + i + 9) :=
    Finset.prod_congr rfl (fun i _ => by ring)
  rw [e1, e2] at hS
  exact ⟨S, hS, hcorr⟩

/-- **`N` coordinates, nonexpansive maps: `(2N - 1)(2 k + 10) + ⌊log₂ N⌋ + 2` label vectors
give residual below `1 / 2 ^ k` (the preprint's constants, normalized halving).** The
property of `residual_halving` (which has `2 N (2 k + 11) + 1`). -/
theorem residual_normalized_halving [Nonempty ι] [DecidableEq ι] (k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (2 * k + 10) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ f : (ι → ℝ) → (ι → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (7 / 2 ^ (2 * k + 7)) ((1 / 2 ^ (2 * k + 7) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 7) : ℝ) • x))) < 1 / 2 ^ k :=
  residual_of_correct k _
    (normalized_halving_strategy_intVal (ι := ι) (2 ^ (2 * k + 8)) (2 * k + 8) le_rfl)

/-- **`N` coordinates, nonexpansive maps: `(2N - 1)(2 k + 7) + ⌊log₂ N⌋ + 2` label vectors
give residual below `1 / 2 ^ k` (smaller constants, normalized halving).** The property of
`residual_two_dim_fast_tight` on `N` coordinates. -/
theorem residual_normalized_halving_tight [Nonempty ι] [DecidableEq ι] (k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (2 * k + 7) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ f : (ι → ℝ) → (ι → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel (fun y => (1 - 1 / 2 ^ (k + 1) : ℝ) • f (clip y))
              (1 / 2 ^ (2 * k + 5)) ((1 / 2 ^ (2 * k + 4) : ℝ) • p) z) x →
          dist (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))
            (f (clip ((1 / 2 ^ (2 * k + 4) : ℝ) • x))) < 1 / 2 ^ k :=
  residual_of_correct_tight k _
    (normalized_halving_strategy_intVal (ι := ι) (2 ^ (2 * k + 5)) (2 * k + 5) le_rfl)

/-! ### The witness -/

/-- **The assumptions can be met, with the explicit two-coordinate strategy.** For the
contraction `exMap` of the square (`b = 1`, fixed point `(2/3, 1/3)`) and every `k` there is
a strategy on two coordinates with at most `2 k + 9` queries on every branch that has a
branch answered by the exact signs of `exMap (δ p) - δ p`, `δ = 1 / 2 ^ (1 + k + 1)`, and on
every branch answered by signs that are correct on the coordinates moving by more than
`1 / 2 ^ (1 + k + 2)` the result `x` has `dist (δ • x) (2/3, 1/3) < 1 / 2 ^ k`. -/
theorem exMap_approx_fast (k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 9 ∧
      (∃ x, S.Reaches (fun p z => z = signRule exMap (1 / 2 ^ (1 + k + 1)) p) x) ∧
      ∀ x, S.Reaches (fun p z =>
          SignLabel exMap (1 / 2 ^ (1 + k + 2)) ((1 / 2 ^ (1 + k + 1) : ℝ) • p) z) x →
        dist ((1 / 2 ^ (1 + k + 1) : ℝ) • x) ![2 / 3, 1 / 3] < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := contraction_two_dim_fast_tight 1 k
  exact ⟨S, by omega, Strat.exists_reaches_of_rule S _,
    hcorr exMap _ exMap_fixed_abs (contractsTo_of_lipschitz exMap_lipschitz exMap_fixed)⟩

end SPLP
