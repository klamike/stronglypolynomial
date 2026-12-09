import Mathlib
import SPLP.GameValueSearch
import SPLP.ContractionExplicit

/-!
# Discounted turn-based games: the value from the newer strategies

`game_value_halving_isValue` (`SPLP/GameValueSearch.lean`) approximates the value of a
discounted deterministic turn-based game with the flat halving strategy,
`2 N (b + k + 8) + 1` label vectors. Here the same statement is proved for any strategy that
finds approximate fixed points of max-norm contractions (`game_value_isValue_of_solver`), and
for the strategies of `SPLP/ContractionExplicit.lean`.

A game has the vertex set `ι`, discount factor `β = 1 - 1 / 2 ^ b` and rewards with
`|r i a| ≤ 1 / 2 ^ b`. Its value operator is `T = G.op β`. A label vector at the query `p` is
a vector of signs of `T (δ p) - δ p`, correct on the coordinates moving by more than `η`. In
every statement: the game has a value `v` in the sense of `DGame.IsValue`, it is the only
one, it lies in the cube `[-1, 1]^ι`, the result `x` of a branch answered by such label
vectors has `dist (δ • x) v < 1 / 2 ^ k`, and positional strategies that are greedy with
respect to `δ • x` secure `v` up to `2 ^ (b + 1) / 2 ^ k` against every play of the opponent.

| vertices | label vectors | `δ`, `η` | theorem |
| --- | --- | --- | --- |
| two | `2 (b + k) + 13` | `1 / 2 ^ (b + k + 4)`, `7 δ` | `game_value_two_isValue` |
| two | `2 (b + k) + 7` | `1 / 2 ^ (b + k + 1)`, `δ / 2` | `game_value_two_isValue_tight` |
| `n + 2`, explicit | `(2 (b + k) + 11) ∏_{i < n} (b + k + i + 6)` | `1 / 2 ^ (b + k + 1)`, `δ / 2` | `game_value_nested_isValue_tight` |
| `N`, not explicit | `(2N - 1)(b + k + 7) + ⌊log₂ N⌋ + 2` | `1 / 2 ^ (b + k + 4)`, `7 δ` | `game_value_normalized_isValue` |
| `N`, not explicit | `(2N - 1)(b + k + 4) + ⌊log₂ N⌋ + 2` | `1 / 2 ^ (b + k + 1)`, `δ / 2` | `game_value_normalized_isValue_tight` |

`exGame₂_search`: the game `exGame₂` (two vertices, discount `1/2`, value `(1/3, -1/3)`) as an
instance: at most `2 k + 9` label vectors, a branch answered by the exact signs exists, every
admissible branch ends within `1 / 2 ^ k` of `(1/3, -1/3)`, and greedy strategies for the
result secure the value up to `4 / 2 ^ k`.

Not proved here: the greedy strategies are shown to have the property, they are not
computed; the query points of the two-vertex and nested strategies are given by the
recursions of `SPLP/TwoDimFast.lean` and `SPLP/NestedSingle.lean` behind an existence
statement, and no list of the actual query points of a run is derived.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-- **From a search for fixed points of contractions to the value of a game.** Let `S` be a
strategy such that for every map `f` that contracts towards a point `v` of the cube
`[-1, 1]^ι` with factor `1 - 1 / 2 ^ b` in max norm, the result `x` of a branch on which every
answer to a query `p` is a vector of signs of `f (δ p) - δ p`, correct on the coordinates
moving by more than `η`, has `dist (δ • x) v < 1 / 2 ^ k`. Then for every deterministic
turn-based game on the vertex set `ι` with discount factor `β = 1 - 1 / 2 ^ b` and rewards
with `|r i a| ≤ 1 / 2 ^ b`: the game has a value `v` in the sense of `DGame.IsValue`, it is
the only value, it lies in the cube, the result `x` of a branch of `S` answered by such signs
of `T (δ p) - δ p` has `dist (δ • x) v < 1 / 2 ^ k`, every play that follows a strategy of
the maximizer that is greedy with respect to `δ • x` has payoff at least
`v (p 0) - 2 ^ (b + 1) / 2 ^ k`, and every play that follows a strategy of the minimizer that
is greedy with respect to `δ • x` has payoff at most `v (p 0) + 2 ^ (b + 1) / 2 ^ k`. -/
theorem game_value_isValue_of_solver.{u} [Fintype ι] (b k : ℕ) (δ η : ℝ)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ), (∀ i, |v i| ≤ 1) →
      (∀ x, dist (f x) v ≤ (1 - 1 / 2 ^ b) * dist x v) →
      ∀ x, S.Reaches (fun p z => SignLabel f η (δ • p) z) x → dist (δ • x) v < 1 / 2 ^ k)
    (A : Type u) (G : DGame ι A) (hr : ∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) :
    ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
      (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
      ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b)) η (δ • p) z) x →
        dist (δ • x) v < 1 / 2 ^ k ∧
        ∀ σ τ : ι → A,
          G.GreedyMax (1 - 1 / 2 ^ b) (δ • x) σ →
          G.GreedyMin (1 - 1 / 2 ^ b) (δ • x) τ →
          (∀ p a, G.IsPlay p a → G.Follows true σ p a →
            v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
          (∀ p a, G.IsPlay p a → G.Follows false τ p a →
            G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨v, hv, hfix, -⟩ := G.exists_unique_fixedPoint b hr
  have hβ0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by linarith [one_div_two_pow_le_one b]
  have hβ1 : (1 : ℝ) - 1 / 2 ^ b < 1 := by linarith [one_div_two_pow_pos b]
  have hval := G.isValue_of_fixedPoint hβ0 hβ1 hfix
  refine ⟨v, hv, hval, fun w hw => hw.unique hval, fun x hreach => ?_⟩
  have hd := hS _ v hv (contractsTo_of_lipschitz (fun x y => G.dist_op_le hβ0 x y) hfix) x hreach
  have hw : ∀ j, |(δ • x) j - v j| ≤ 1 / 2 ^ k := fun j => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans hd.le
  have hloss := greedy_loss_le b k
  refine ⟨hd, fun σ τ hσ hτ => ⟨fun p a hp hf => ?_, fun p a hp hf => ?_⟩⟩
  · have h := G.le_playPayoff_of_greedyMax hβ0 hβ1 hfix hw hσ hp hf
    linarith
  · have h := G.playPayoff_le_of_greedyMin hβ0 hβ1 hfix hw hτ hp hf
    linarith

/-! ### Two vertices -/

/-- **Two vertices: `2 (b + k) + 13` label vectors (the preprint's constants).** There is a
strategy on two coordinates with at most `2 (b + k) + 13` queries on every branch such that
for every deterministic turn-based game on two vertices with discount factor
`β = 1 - 1 / 2 ^ b` and rewards with `|r i a| ≤ 1 / 2 ^ b`: the game has a value `v`
(`DGame.IsValue`), the only one, in the square `[-1, 1]²`, and with
`δ = 1 / 2 ^ (b + k + 4)`: the result `x` of a branch on which every answer to a query `p` is
a vector of signs of `T (δ p) - δ p`, correct on the coordinates moving by more than `7 δ`,
has `dist (δ • x) v < 1 / 2 ^ k`, and strategies greedy with respect to `δ • x` secure `v` up
to `2 ^ (b + 1) / 2 ^ k`. The hypotheses and the conclusion are those of
`game_value_halving_isValue`, which has `4 (b + k + 8) + 1` for two vertices. -/
theorem game_value_two_isValue.{u} (b k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + k) + 13 ∧
      ∀ (A : Type u) (G : DGame (Fin 2) A), (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : Fin 2 → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
          (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k ∧
            ∀ σ τ : Fin 2 → A,
              G.GreedyMax (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 4) : ℝ) • x) σ →
              G.GreedyMin (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 4) : ℝ) • x) τ →
              (∀ p a, G.IsPlay p a → G.Follows true σ p a →
                v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
              (∀ p a, G.IsPlay p a → G.Follows false τ p a →
                G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := contraction_two_dim_fast b k
  exact ⟨S, hS, fun A G hr => game_value_isValue_of_solver b k _ _ S hcorr A G hr⟩

/-- **Two vertices: `2 (b + k) + 7` label vectors (smaller constants).** The statement of
`game_value_two_isValue` with `δ = 1 / 2 ^ (b + k + 1)` and labels correct on the coordinates
moving by more than `1 / 2 ^ (b + k + 2)`. -/
theorem game_value_two_isValue_tight.{u} (b k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + k) + 7 ∧
      ∀ (A : Type u) (G : DGame (Fin 2) A), (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : Fin 2 → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
          (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k ∧
            ∀ σ τ : Fin 2 → A,
              G.GreedyMax (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) σ →
              G.GreedyMin (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) τ →
              (∀ p a, G.IsPlay p a → G.Follows true σ p a →
                v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
              (∀ p a, G.IsPlay p a → G.Follows false τ p a →
                G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := contraction_two_dim_fast_tight b k
  exact ⟨S, hS, fun A G hr => game_value_isValue_of_solver b k _ _ S hcorr A G hr⟩

/-! ### More vertices -/

/-- **`n + 2` vertices, explicit: `(2 (b + k) + 11) ∏_{i < n} (b + k + i + 6)` label vectors
(smaller constants).** The statement of `game_value_two_isValue_tight` for games on `n + 2`
vertices, with the strategy of `nested_chain_strategy_intVal`. -/
theorem game_value_nested_isValue_tight.{u} (n b k : ℕ) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (2 * (b + k) + 11) * ∏ i ∈ Finset.range n, (b + k + i + 6) ∧
      ∀ (A : Type u) (G : DGame (Fin (n + 2)) A),
        (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : Fin (n + 2) → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
          (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k ∧
            ∀ σ τ : Fin (n + 2) → A,
              G.GreedyMax (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) σ →
              G.GreedyMin (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) τ →
              (∀ p a, G.IsPlay p a → G.Follows true σ p a →
                v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
              (∀ p a, G.IsPlay p a → G.Follows false τ p a →
                G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := contraction_nested_chain_tight n b k
  exact ⟨S, hS, fun A G hr => game_value_isValue_of_solver b k _ _ S hcorr A G hr⟩

/-- **`N` vertices: `(2N - 1)(b + k + 7) + ⌊log₂ N⌋ + 2` label vectors (the preprint's
constants, normalized halving).** The statement of `game_value_halving_isValue` (which has
`2 N (b + k + 8) + 1`) with the strategy of `normalized_halving_strategy_intVal`; its query
points are not computed. -/
theorem game_value_normalized_isValue.{u} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (b + k + 7) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ (A : Type u) (G : DGame ι A), (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
          (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k ∧
            ∀ σ τ : ι → A,
              G.GreedyMax (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 4) : ℝ) • x) σ →
              G.GreedyMin (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 4) : ℝ) • x) τ →
              (∀ p a, G.IsPlay p a → G.Follows true σ p a →
                v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
              (∀ p a, G.IsPlay p a → G.Follows false τ p a →
                G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := contraction_normalized_halving (ι := ι) b k
  exact ⟨S, hS, fun A G hr => game_value_isValue_of_solver b k _ _ S hcorr A G hr⟩

/-- **`N` vertices: `(2N - 1)(b + k + 4) + ⌊log₂ N⌋ + 2` label vectors (smaller constants,
normalized halving).** The statement of `game_value_normalized_isValue` with
`δ = 1 / 2 ^ (b + k + 1)` and labels correct on the coordinates moving by more than
`1 / 2 ^ (b + k + 2)`. -/
theorem game_value_normalized_isValue_tight.{u} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (b + k + 4) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ (A : Type u) (G : DGame ι A), (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ G.IsValue (1 - 1 / 2 ^ b) v ∧
          (∀ w, G.IsValue (1 - 1 / 2 ^ b) w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (1 / 2 ^ (b + k + 2)) ((1 / 2 ^ (b + k + 1) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 1) : ℝ) • x) v < 1 / 2 ^ k ∧
            ∀ σ τ : ι → A,
              G.GreedyMax (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) σ →
              G.GreedyMin (1 - 1 / 2 ^ b) ((1 / 2 ^ (b + k + 1) : ℝ) • x) τ →
              (∀ p a, G.IsPlay p a → G.Follows true σ p a →
                v (p 0) - 2 ^ (b + 1) / 2 ^ k ≤ G.playPayoff (1 - 1 / 2 ^ b) p a) ∧
              (∀ p a, G.IsPlay p a → G.Follows false τ p a →
                G.playPayoff (1 - 1 / 2 ^ b) p a ≤ v (p 0) + 2 ^ (b + 1) / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := contraction_normalized_halving_tight (ι := ι) b k
  exact ⟨S, hS, fun A G hr => game_value_isValue_of_solver b k _ _ S hcorr A G hr⟩

/-! ### A worked instance -/

/-- **The game `exGame₂` as an instance** (two vertices, discount factor `1/2`, the players
interact, value `(1/3, -1/3)`). For every `k` there is a strategy on two coordinates with at
most `2 k + 9` queries on every branch such that, with `δ = 1 / 2 ^ (1 + k + 1)` and `T` the
value operator of `exGame₂`: a branch answered by the exact signs of `T (δ p) - δ p` exists;
and on every branch answered by signs that are correct on the coordinates moving by more than
`1 / 2 ^ (1 + k + 2)`, the result `x` has `dist (δ • x) (1/3, -1/3) < 1 / 2 ^ k`, every play
that follows a strategy of the maximizer greedy with respect to `δ • x` pays at least the
value at its start minus `4 / 2 ^ k`, and every play that follows a strategy of the minimizer
greedy with respect to `δ • x` pays at most the value at its start plus `4 / 2 ^ k`. -/
theorem exGame₂_search (k : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 9 ∧
      (∃ x, S.Reaches (fun p z =>
        z = signRule (exGame₂.op (1 - 1 / 2 ^ 1)) (1 / 2 ^ (1 + k + 1)) p) x) ∧
      ∀ x, S.Reaches (fun p z => SignLabel (exGame₂.op (1 - 1 / 2 ^ 1))
          (1 / 2 ^ (1 + k + 2)) ((1 / 2 ^ (1 + k + 1) : ℝ) • p) z) x →
        dist ((1 / 2 ^ (1 + k + 1) : ℝ) • x) ![1 / 3, -1 / 3] < 1 / 2 ^ k ∧
        ∀ σ τ : Fin 2 → Bool,
          exGame₂.GreedyMax (1 - 1 / 2 ^ 1) ((1 / 2 ^ (1 + k + 1) : ℝ) • x) σ →
          exGame₂.GreedyMin (1 - 1 / 2 ^ 1) ((1 / 2 ^ (1 + k + 1) : ℝ) • x) τ →
          (∀ p a, exGame₂.IsPlay p a → exGame₂.Follows true σ p a →
            (![1 / 3, -1 / 3] : Fin 2 → ℝ) (p 0) - 4 / 2 ^ k
              ≤ exGame₂.playPayoff (1 - 1 / 2 ^ 1) p a) ∧
          (∀ p a, exGame₂.IsPlay p a → exGame₂.Follows false τ p a →
            exGame₂.playPayoff (1 - 1 / 2 ^ 1) p a
              ≤ (![1 / 3, -1 / 3] : Fin 2 → ℝ) (p 0) + 4 / 2 ^ k) := by
  obtain ⟨S, hS, hcorr⟩ := game_value_two_isValue_tight.{0} 1 k
  refine ⟨S, by omega, Strat.exists_reaches_of_rule S _, fun x hx => ?_⟩
  obtain ⟨v, -, hval, -, hres⟩ := hcorr Bool exGame₂ exGame₂_bound
  have hv : v = ![1 / 3, -1 / 3] := hval.unique exGame₂_isValue
  subst hv
  have h := hres x hx
  have e : ((2 : ℝ) ^ (1 + 1)) = 4 := by norm_num
  rw [e] at h
  exact h

end SPLP
