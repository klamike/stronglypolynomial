import Mathlib
import SPLP.ContractionCube
import SPLP.HalvingRobustTree

/-!
# Approximate fixed points of max-norm contractions: explicit query bounds

`SPLP/Contraction.lean` and `SPLP/ContractionCube.lean` turn any strategy that is correct for
integer demands in `[-R, R]` into a search for the fixed point of a max-norm contraction.
This file fixes the constants and plugs in the strategies of the library. Throughout,
`γ = 1 / 2 ^ b` is the contraction gap, `1 / 2 ^ k` the target accuracy, `N` the number of
coordinates, and every count is a number of label vectors: one (inexact) evaluation of the map
for each.

## The preprint's constants

`ε = 1 / 2 ^ k`, `δ = γ ε / 16 = 1 / 2 ^ (b + k + 4)`, `R = 2 / δ = 2 ^ (b + k + 5)`
(`consts_preprint`). The labels need to be correct only on the coordinates that move by more
than `7 δ` (the preprint's oracle guarantees this for movements above `2 δ`, which is
stronger than needed: `SignLabel.mono`).

* `contraction_consts`, `contraction_consts_pos`: the bridge for any strategy correct for
  demands in `[-2 ^ (b + k + 5), 2 ^ (b + k + 5)]`: the result `x` of a branch with such labels
  has `dist (δ • x) v < 1 / 2 ^ k`.
* `contraction_halving`: **`2 N (b + k + 8) + 1` label vectors** (flat halving; its query
  points are chosen by `Classical.epsilon`, so this is a bound on queries, not an algorithm).
* `contraction_of_shrinks`: `5 N (b + k + 8) + 1` label vectors from any rule that removes a
  quarter of the hypotheses in play (`Shrinks … (3/4)`).
* `contraction_two_dim`: for `N = 2`, **`4 (b + k) + 27` label vectors**.
* `contraction_search`, `contraction_search_height`, `contraction_search_height_le`: the
  arity-4 recursive search (result 1 of the project, the preprint's Theorem 2 with explicit
  constants): at most `2 r₀ (2N)^46` label vectors with `r₀ = hybridR₀ ι (2 ^ (b + k + 5))`,
  and `2 (125801 + 91008 ln (2N) + 50560 (b + k + 7) ln 2) (2N)^46` in closed form.
* `theorem8_halving`: the statement in the form of the preprint's Theorem 8, for a self-map of
  the cube `[-1, 1]^ι` that is `(1 - 1 / 2 ^ b)`-Lipschitz on the cube: the fixed point
  exists, and the clipped result is within `1 / 2 ^ k` of it. `theorem8_halving_run`: the run
  on an inexact evaluation oracle, with its number of evaluations.
* `residual_halving`: for a nonexpansive self-map of the cube, **`2 N (2 k + 11) + 1` label
  vectors** give a point of the cube with residual `dist y (f y) < 1 / 2 ^ k`.

## Smaller constants

The constants of the preprint are not tight. With `δ = 1 / 2 ^ (b + k + 1)`,
`ε = (2 - 1 / 2 ^ b) / 2 ^ k`, `R = 2 ^ (b + k + 2)` and labels correct on the coordinates
moving by more than `δ / 2 = 1 / 2 ^ (b + k + 2)` (a weaker requirement than the preprint's
`2 / 2 ^ (b + k + 4)`), the same argument gives `dist (δ • x) v < 1 / 2 ^ k`
(`contraction_consts_tight`), and flat halving needs **`2 N (b + k + 5) + 1` label vectors**
(`contraction_halving_tight`).

## A witness

`exMap x = ((x₁ + 1) / 2, x₀ / 2)` on two coordinates is a self-map of the cube, Lipschitz
with constant `1 / 2` in max norm, with fixed point `(2/3, 1/3)`. `exMap_approx`: the
two-coordinate strategy with exact sign labels has a branch, and every such branch of at most
`4 k + 31` queries ends within `1 / 2 ^ k` of `(2/3, 1/3)`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Arithmetic of the constants -/

theorem pow_consts (b k : ℕ) :
    (1 / 2 ^ (b + k + 4) : ℝ) = 1 / 2 ^ b * (1 / 2 ^ k) / 16 ∧
      (1 / 2 ^ (b + k + 4) : ℝ) * ((2 ^ (b + k + 5) : ℕ) : ℝ) = 2 := by
  have hA : (0 : ℝ) < 2 ^ b := by positivity
  have hB : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rw [pow_add, pow_add]
    field_simp
    norm_num
  · push_cast
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp

theorem one_div_two_pow_pos (n : ℕ) : (0 : ℝ) < 1 / 2 ^ n := by positivity

theorem one_div_two_pow_le_one (n : ℕ) : (1 / 2 ^ n : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem delta_le (b k : ℕ) : (1 / 2 ^ (b + k + 4) : ℝ) ≤ 1 / 2 ^ k / 16 := by
  rw [(pow_consts b k).1]
  have hg1 := one_div_two_pow_le_one b
  have he0 := one_div_two_pow_pos k
  nlinarith

/-- **The preprint's constants satisfy the conditions of the main theorem**, with label
threshold `7 δ`: for `γ = 1 / 2 ^ b`, `ε = 1 / 2 ^ k`, `δ = 1 / 2 ^ (b + k + 4)`,
`R = 2 ^ (b + k + 5)`, `η = 7 δ`: `1 + ε/2 ≤ δ R`, `η + (1 - γ) δ < γ ε / 2`, and
`ε / 2 + δ ≤ ε`. -/
theorem consts_preprint (b k : ℕ) :
    1 + (1 / 2 ^ k : ℝ) / 2 ≤ 1 / 2 ^ (b + k + 4) * ((2 ^ (b + k + 5) : ℕ) : ℝ) ∧
    (7 / 2 ^ (b + k + 4) : ℝ) + (1 - 1 / 2 ^ b) * (1 / 2 ^ (b + k + 4))
      < 1 / 2 ^ b * (1 / 2 ^ k) / 2 ∧
    (1 / 2 ^ k : ℝ) / 2 + 1 / 2 ^ (b + k + 4) ≤ 1 / 2 ^ k := by
  obtain ⟨h1, h2⟩ := pow_consts b k
  have hg0 := one_div_two_pow_pos b
  have hg1 := one_div_two_pow_le_one b
  have he0 := one_div_two_pow_pos k
  have he1 := one_div_two_pow_le_one k
  have e7 : (7 / 2 ^ (b + k + 4) : ℝ) = 7 * (1 / 2 ^ (b + k + 4)) := by ring
  rw [e7, h2, h1]
  set g : ℝ := 1 / 2 ^ b
  set e : ℝ := 1 / 2 ^ k
  have hge : 0 < g * e := mul_pos hg0 he0
  have hgge : 0 < g * (g * e) := mul_pos hg0 hge
  have hge1 : g * e ≤ e := by nlinarith
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

theorem pow_consts_tight (b k : ℕ) :
    (1 / 2 ^ (b + k + 1) : ℝ) = 1 / 2 ^ b * (1 / 2 ^ k) / 2 ∧
      (1 / 2 ^ (b + k + 2) : ℝ) = 1 / 2 ^ b * (1 / 2 ^ k) / 4 ∧
      (1 / 2 ^ (b + k + 1) : ℝ) * ((2 ^ (b + k + 2) : ℕ) : ℝ) = 2 := by
  have hA : (0 : ℝ) < 2 ^ b := by positivity
  have hB : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add, pow_add]
    field_simp
  · rw [pow_add, pow_add]
    field_simp
    norm_num
  · push_cast
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp

/-- **Smaller constants satisfy the conditions of the main theorem**: for `γ = 1 / 2 ^ b`,
`ε = (2 - 1 / 2 ^ b) / 2 ^ k`, `δ = 1 / 2 ^ (b + k + 1)`, `R = 2 ^ (b + k + 2)`,
`η = 1 / 2 ^ (b + k + 2)`: `0 ≤ ε`, `1 + ε/2 ≤ δ R`, `η + (1 - γ) δ < γ ε / 2`, and
`ε / 2 + δ = 1 / 2 ^ k`. -/
theorem consts_tight (b k : ℕ) :
    (0 : ℝ) ≤ (2 - 1 / 2 ^ b) / 2 ^ k ∧
    1 + ((2 - 1 / 2 ^ b) / 2 ^ k : ℝ) / 2 ≤ 1 / 2 ^ (b + k + 1) * ((2 ^ (b + k + 2) : ℕ) : ℝ) ∧
    (1 / 2 ^ (b + k + 2) : ℝ) + (1 - 1 / 2 ^ b) * (1 / 2 ^ (b + k + 1))
      < 1 / 2 ^ b * ((2 - 1 / 2 ^ b) / 2 ^ k) / 2 ∧
    ((2 - 1 / 2 ^ b) / 2 ^ k : ℝ) / 2 + 1 / 2 ^ (b + k + 1) = 1 / 2 ^ k := by
  obtain ⟨h1, h2, h3⟩ := pow_consts_tight b k
  have hg0 := one_div_two_pow_pos b
  have hg1 := one_div_two_pow_le_one b
  have he0 := one_div_two_pow_pos k
  have he1 := one_div_two_pow_le_one k
  have e2 : ((2 - 1 / 2 ^ b) / 2 ^ k : ℝ) = (2 - 1 / 2 ^ b) * (1 / 2 ^ k) := by ring
  rw [e2, h3, h2, h1]
  set g : ℝ := 1 / 2 ^ b
  set e : ℝ := 1 / 2 ^ k
  have hge : 0 < g * e := mul_pos hg0 he0
  have hge1 : g * e ≤ e := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by ring⟩

/-! ### The bridge with the preprint's constants -/

/-- **Any price search, preprint's constants (preprint's convention).** Let `f` contract
towards `v` with factor `1 - 1 / 2 ^ b` in max norm, `|v i| ≤ 1` for all `i`, and put
`δ = 1 / 2 ^ (b + k + 4)`. Let `S` be a strategy correct (`Hyp.ConsistentAt`) for demands in
`[-2 ^ (b + k + 5), 2 ^ (b + k + 5)]`. If `x` is a result of `S` on a branch on which every
answer to a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the coordinates
moving by more than `7 δ`, then `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_consts [Nonempty ι] (b k : ℕ)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * 2 ^ (b + k + 5) + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal (2 ^ (b + k + 5))) p z) x →
      ∀ s ∈ H.S, intVal (2 ^ (b + k + 5)) (H.a s) ≤ sp x s)
    {x : ι → ℝ}
    (hx : S.Reaches (fun p z =>
      SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x) :
    dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨h1, h2, h3⟩ := consts_preprint b k
  exact lt_of_lt_of_le
    (contraction_of_strategy (2 ^ (b + k + 5)) (one_div_two_pow_pos b).le
      (one_div_two_pow_le_one b) (one_div_two_pow_pos k).le (one_div_two_pow_pos _) h1 h2 hv hf
      S hS hx) h3

/-- The same for a strategy whose correctness is stated with the weak convention
(`Hyp.ConsistentAtPos`). -/
theorem contraction_consts_pos [Nonempty ι] (b k : ℕ)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * 2 ^ (b + k + 5) + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ (b + k + 5))) p z) x →
      ∀ s ∈ H.S, intVal (2 ^ (b + k + 5)) (H.a s) ≤ sp x s)
    {x : ι → ℝ}
    (hx : S.Reaches (fun p z =>
      SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x) :
    dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k :=
  contraction_consts b k hv hf S (fun H x h => hS H x (h.mono (fun _ _ hz => hz.pos))) hx

/-- **Any price search, smaller constants.** Let `f` contract towards `v` with factor
`1 - 1 / 2 ^ b` in max norm, `|v i| ≤ 1` for all `i`, and put `δ = 1 / 2 ^ (b + k + 1)`. Let
`S` be a strategy correct (`Hyp.ConsistentAt`) for demands in
`[-2 ^ (b + k + 2), 2 ^ (b + k + 2)]`. If `x` is a result of `S` on a branch on which every
answer to a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the coordinates
moving by more than `1 / 2 ^ (b + k + 2)`, then `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_consts_tight [Nonempty ι] (b k : ℕ)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * 2 ^ (b + k + 2) + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal (2 ^ (b + k + 2))) p z) x →
      ∀ s ∈ H.S, intVal (2 ^ (b + k + 2)) (H.a s) ≤ sp x s)
    {x : ι → ℝ}
    (hx : S.Reaches (fun p z =>
      SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x) :
    dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨h0, h1, h2, h3⟩ := consts_tight b k
  have h := contraction_of_strategy (2 ^ (b + k + 2)) (one_div_two_pow_pos b).le
    (one_div_two_pow_le_one b) h0 (one_div_two_pow_pos _) h1 h2 hv hf S hS hx
  rwa [h3] at h

/-! ### Flat halving -/

/-- **`2 N (b + k + 8) + 1` label vectors (preprint's constants, flat halving).** There is a
strategy with at most `2 N (b + k + 8) + 1` queries on every branch such that, for every map
`f` that contracts towards a point `v` of the cube `[-1, 1]^ι` with factor `1 - 1 / 2 ^ b` in
max norm, with `δ = 1 / 2 ^ (b + k + 4)`: the result `x` of a branch on which every answer to
a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the coordinates moving by more
than `7 δ`, has `dist (δ • x) v < 1 / 2 ^ k`. The strategy is that of
`halving_strategy_intVal`: its query points are not computed. -/
theorem contraction_halving [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (b + k + 8) + 1 ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ :=
    halving_strategy_intVal (ι := ι) (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  exact ⟨S, hS, fun f v hv hf x hx => contraction_consts_pos b k hv hf S hcorr hx⟩

/-- **`2 N (b + k + 5) + 1` label vectors (smaller constants, flat halving).** There is a
strategy with at most `2 N (b + k + 5) + 1` queries on every branch such that, for every map
`f` that contracts towards a point `v` of the cube `[-1, 1]^ι` with factor `1 - 1 / 2 ^ b` in
max norm, with `δ = 1 / 2 ^ (b + k + 1)`: the result `x` of a branch on which every answer to
a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the coordinates moving by more
than `1 / 2 ^ (b + k + 2)`, has `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_halving_tight [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (b + k + 5) + 1 ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ :=
    halving_strategy_intVal (ι := ι) (2 ^ (b + k + 2)) (b + k + 2) le_rfl
  exact ⟨S, hS, fun f v hv hf x hx => contraction_consts_tight b k hv hf S
    (fun H x h => hcorr H x (h.mono (fun _ _ hz => hz.pos))) hx⟩

/-- **`5 N (b + k + 8) + 1` label vectors from any rule that removes a quarter (preprint's
constants).** Let `R = 2 ^ (b + k + 5)` and let `c` be a rule that shrinks by `3/4`
(`Shrinks`, `SPLP/HalvingRobustTree.lean`). There is a strategy with at most
`5 N (b + k + 8) + 1` queries on every branch with the property of `contraction_halving`. -/
theorem contraction_of_shrinks [Nonempty ι] [DecidableEq ι] (b k : ℕ)
    (c : Finset (Hyp ι (Fin (2 * 2 ^ (b + k + 5) + 1))) → ι → ℝ)
    (hc : Shrinks (intVal (2 ^ (b + k + 5))) (3 / 4) c) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 5 * Fintype.card ι * (b + k + 8) + 1 ∧
      ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ :=
    strategy_of_shrinks_intVal (ι := ι) (2 ^ (b + k + 5)) (b + k + 5) le_rfl c hc
  exact ⟨S, hS, fun f v hv hf x hx => contraction_consts_pos b k hv hf S hcorr hx⟩

/-! ### Two coordinates -/

/-- **Two coordinates: `4 (b + k) + 27` label vectors (preprint's constants).** There is a
strategy on two coordinates with at most `4 (b + k) + 27` queries on every branch with the
property of `contraction_halving`. -/
theorem contraction_two_dim (b k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * (b + k) + 27 ∧
      ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ), (∀ i, |v i| ≤ 1) →
        (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
        ∀ x, S.Reaches (fun p z =>
            SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
          dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := two_dim_strategy_intVal (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  exact ⟨S, by omega, fun f v hv hf x hx => contraction_consts_pos b k hv hf S hcorr hx⟩

/-! ### The recursive search (result 1) -/

section Search

variable [DecidableEq ι] [Nonempty ι]

/-- **The arity-4 recursive search finds the fixed point (preprint's constants).** Let `f`
contract towards `v` with factor `1 - 1 / 2 ^ b` in max norm, `|v i| ≤ 1` for all `i`,
`δ = 1 / 2 ^ (b + k + 4)`. If `x` is the result of the recursive search for the demand values
`-2 ^ (b + k + 5), …, 2 ^ (b + k + 5)` on a branch on which every answer to a query `p` is a
vector of signs of `f (δ p) - δ p`, correct on the coordinates moving by more than `7 δ`, then
`dist (δ • x) v < 1 / 2 ^ k`. -/
theorem contraction_search (b k : ℕ) {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ}
    (hv : ∀ i, |v i| ≤ 1) (hf : ∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) {x : ι → ℝ}
    (hx : (sideSearch ι (2 ^ (b + k + 5))).Reaches (fun p z =>
      SignLabel f (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x) :
    dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k :=
  contraction_consts b k hv hf _ (sideSearch_correct (2 ^ (b + k + 5))) hx

/-- The recursive search of `contraction_search` asks at most `2 r₀ (2N)^46` label vectors on
every branch, `r₀ = hybridR₀ ι (2 ^ (b + k + 5))` the root probe count for
`2 · 2 ^ (b + k + 5) + 1` demand values. -/
theorem contraction_search_height (b k : ℕ) :
    (sideSearch ι (2 ^ (b + k + 5))).height
      ≤ 2 * hybridR₀ ι (2 ^ (b + k + 5)) * (2 * Fintype.card ι) ^ 46 :=
  sideSearch_height _

/-- **The query bound of `contraction_search` in closed form:** at most
`2 (125801 + 91008 ln (2N) + 50560 (b + k + 7) ln 2) (2N)^46` label vectors on every
branch. -/
theorem contraction_search_height_le (b k : ℕ) :
    ((sideSearch ι (2 ^ (b + k + 5))).height : ℝ)
      ≤ 2 * (125801 + 91008 * Real.log (2 * Fintype.card ι)
        + 50560 * ((b + k + 7 : ℕ) * Real.log 2)) * (2 * (Fintype.card ι : ℝ)) ^ 46 := by
  refine (sideSearch_height_le (ι := ι) (2 ^ (b + k + 5))).trans ?_
  have hlog : Real.log (2 * ((2 ^ (b + k + 5) : ℕ) : ℝ) + 1)
      ≤ ((b + k + 7 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    have h1 : (1 : ℝ) ≤ 2 ^ (b + k + 5) := one_le_pow₀ (by norm_num)
    have e : (2 : ℝ) ^ (b + k + 7) = 4 * 2 ^ (b + k + 5) := by
      rw [show b + k + 7 = b + k + 5 + 2 by ring, pow_add]
      ring
    rw [e]
    linarith
  gcongr

end Search

/-! ### The form of the preprint's Theorem 8 -/

/-- **Theorem 8 of the preprint in the query model, flat halving: `2 N (b + k + 8) + 1` label
vectors.** There is a strategy with at most `2 N (b + k + 8) + 1` queries on every branch such
that for every self-map `f` of the cube `[-1, 1]^ι` that is `(1 - 1 / 2 ^ b)`-Lipschitz in max
norm on the cube there is a fixed point `v` of `f` in the cube (the only one, by
`exists_unique_fixedPoint_cube`; for `b = 0` the map is constant on the cube) with the
following property, where `δ = 1 / 2 ^ (b + k + 4)`: if `x` is the result of a branch on which
every answer to a query `p` is a vector of signs of `f (clip (δ p)) - δ p`, correct on the
coordinates where this difference exceeds `7 δ` in absolute value, then the point
`clip (δ • x)` of the cube is within `1 / 2 ^ k` of `v`, and so is every point `q` within
`δ / 2` of it (for instance the nearest point of the `δ`-grid, which is dyadic). -/
theorem theorem8_halving [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (b + k + 8) + 1 ∧
      ∀ f : (ι → ℝ) → (ι → ℝ),
        (∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1) →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
          dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) * dist x y) →
        ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ f v = v ∧
          ∀ x, S.Reaches (fun p z => SignLabel (fun y => f (clip y))
              (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
            dist (clip ((1 / 2 ^ (b + k + 4) : ℝ) • x)) v < 1 / 2 ^ k ∧
            ∀ q, dist q (clip ((1 / 2 ^ (b + k + 4) : ℝ) • x)) ≤ 1 / 2 ^ (b + k + 4) / 2 →
              dist q v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ :=
    halving_strategy_intVal (ι := ι) (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  refine ⟨S, hS, fun f hmaps hlip => ?_⟩
  obtain ⟨v, ⟨hv, hfix⟩, -⟩ := exists_unique_fixedPoint_cube (one_div_two_pow_pos b)
    (one_div_two_pow_le_one b) hmaps hlip
  refine ⟨v, hv, hfix, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := consts_preprint b k
  have h := contraction_of_strategy_pos (2 ^ (b + k + 5)) (one_div_two_pow_pos b).le
    (one_div_two_pow_le_one b) (one_div_two_pow_pos k).le (one_div_two_pow_pos _) h1 h2 hv
    (contractsTo_clip (one_div_two_pow_le_one b) hlip hv hfix) S hcorr hx
  have h4 := dist_clip_le ((1 / 2 ^ (b + k + 4) : ℝ) • x) v
  rw [clip_eq_self hv] at h4
  have h5 := delta_le b k
  have hk := one_div_two_pow_pos k
  refine ⟨by linarith, fun q hq => ?_⟩
  have h6 := dist_triangle q (clip ((1 / 2 ^ (b + k + 4) : ℝ) • x)) v
  linarith

/-- **Theorem 8 as a run on an inexact oracle: at most `2 N (b + k + 8) + 1` evaluations.**
There is a strategy `S` such that for every self-map `f` of the cube `[-1, 1]^ι` that is
`(1 - 1 / 2 ^ b)`-Lipschitz in max norm on the cube, with fixed point `v` in the cube, and
every map `g` with `dist (g y) (f (clip y)) ≤ 7 δ` for all `y`, `δ = 1 / 2 ^ (b + k + 4)`:
following `S` with the answer `signRule g δ p` to each query `p` (one evaluation of `g`) gives
a branch with at most `2 N (b + k + 8) + 1` queries whose result `x` has
`dist (clip (δ • x)) v < 1 / 2 ^ k`. -/
theorem theorem8_halving_run [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      ∀ (f g : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) → f v = v →
        (∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
          dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) * dist x y) →
        (∀ y, dist (g y) (f (clip y)) ≤ 7 / 2 ^ (b + k + 4)) →
        ∃ (tr : List ((ι → ℝ) × (ι → Bool))) (x : ι → ℝ), S.Trace tr x ∧
          (∀ q ∈ tr, q.2 = signRule g (1 / 2 ^ (b + k + 4)) q.1) ∧
          tr.length ≤ 2 * Fintype.card ι * (b + k + 8) + 1 ∧
          dist (clip ((1 / 2 ^ (b + k + 4) : ℝ) • x)) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ :=
    halving_strategy_intVal (ι := ι) (2 ^ (b + k + 5)) (b + k + 5) le_rfl
  refine ⟨S, fun f g v hv hfix hlip hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := consts_preprint b k
  obtain ⟨tr, x, ht, hrule, hlen, hd⟩ := contraction_run (2 ^ (b + k + 5))
    (one_div_two_pow_pos b).le (one_div_two_pow_le_one b) (one_div_two_pow_pos k).le
    (one_div_two_pow_pos _) h1 h2 hv
    (contractsTo_clip (one_div_two_pow_le_one b) hlip hv hfix) g hg S hcorr
  refine ⟨tr, x, ht, hrule, hlen.trans hS, ?_⟩
  have h4 := dist_clip_le ((1 / 2 ^ (b + k + 4) : ℝ) • x) v
  rw [clip_eq_self hv] at h4
  linarith

/-! ### Nonexpansive maps -/

/-- **Nonexpansive maps: `2 N (2 k + 11) + 1` label vectors give residual below
`1 / 2 ^ k`.** There is a strategy with at most `2 N (2 k + 11) + 1` queries on every branch
such that for every nonexpansive (in max norm) self-map `f` of the cube `[-1, 1]^ι`, with
`θ = 1 / 2 ^ (k + 1)` and `δ = 1 / 2 ^ (2 k + 7)`: if `x` is the result of a branch on which
every answer to a query `p` is a vector of signs of `(1 - θ) f (clip (δ p)) - δ p`, correct on
the coordinates where this difference exceeds `7 δ` in absolute value, then the point
`y = clip (δ • x)` of the cube has `dist y (f y) < 1 / 2 ^ k`. -/
theorem residual_halving [Nonempty ι] [DecidableEq ι] (k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (2 * k + 11) + 1 ∧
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
  obtain ⟨S, hS, hcorr⟩ :=
    halving_strategy_intVal (ι := ι) (2 ^ (2 * k + 8)) (2 * k + 8) le_rfl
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

/-! ### A witness -/

/-- An affine contraction of the square: `(x₀, x₁) ↦ ((x₁ + 1) / 2, x₀ / 2)`. -/
noncomputable def exMap (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![(x 1 + 1) / 2, x 0 / 2]

theorem exMap_maps (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ 1) : ∀ i, |exMap x i| ≤ 1 := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  intro i
  fin_cases i
  · simp only [exMap, Fin.zero_eta, Matrix.cons_val_zero]
    rw [abs_le]
    constructor <;> linarith
  · simp only [exMap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]
    constructor <;> linarith

/-- `exMap` is Lipschitz with constant `1 / 2 = 1 - 1 / 2 ^ 1` in max norm. -/
theorem exMap_lipschitz (x y : Fin 2 → ℝ) :
    dist (exMap x) (exMap y) ≤ (1 - 1 / 2 ^ 1) * dist x y := by
  have h0 : |x 0 - y 0| ≤ dist x y := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y 0
  have h1 : |x 1 - y 1| ≤ dist x y := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y 1
  rw [abs_le] at h0 h1
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro i
  fin_cases i
  · simp only [exMap, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · simp only [exMap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- The fixed point of `exMap` is `(2/3, 1/3)`. -/
theorem exMap_fixed : exMap ![2 / 3, 1 / 3] = ![2 / 3, 1 / 3] := by
  funext i
  fin_cases i
  · simp only [exMap, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [exMap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num

theorem exMap_fixed_abs : ∀ i : Fin 2, |(![2 / 3, 1 / 3] : Fin 2 → ℝ) i| ≤ 1 := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [abs_le]; constructor <;> norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]; constructor <;> norm_num

/-- **The assumptions can be met.** For the contraction `exMap` of the square (`b = 1`) and
every `k` there is a strategy on two coordinates with at most `4 k + 31` queries on every
branch that has a branch answered by the exact signs of `exMap (δ p) - δ p`,
`δ = 1 / 2 ^ (1 + k + 4)`, and on every branch answered by signs that are correct on the
coordinates moving by more than `7 δ` the result `x` has
`dist (δ • x) (2/3, 1/3) < 1 / 2 ^ k`. -/
theorem exMap_approx (k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 31 ∧
      (∃ x, S.Reaches (fun p z => z = signRule exMap (1 / 2 ^ (1 + k + 4)) p) x) ∧
      ∀ x, S.Reaches (fun p z =>
          SignLabel exMap (7 / 2 ^ (1 + k + 4)) ((1 / 2 ^ (1 + k + 4) : ℝ) • p) z) x →
        dist ((1 / 2 ^ (1 + k + 4) : ℝ) • x) ![2 / 3, 1 / 3] < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := contraction_two_dim 1 k
  exact ⟨S, by omega, Strat.exists_reaches_of_rule S _,
    hcorr exMap _ exMap_fixed_abs (contractsTo_of_lipschitz exMap_lipschitz exMap_fixed)⟩

end SPLP
