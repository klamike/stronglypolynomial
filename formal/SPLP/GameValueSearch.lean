import Mathlib
import SPLP.GameValuePlays

/-!
# Discounted turn-based games: history-dependent opponents, the search bound, and examples

* `DGame.run`, `DGame.runPayoff`, `DGame.joint`: the play generated from a start vertex by
  behaviours of the two players that may depend on the whole history, and its discounted
  payoff. `DGame.IsValue.history`, `DGame.exists_optimal_history`: **the value theorem
  against history-dependent strategies.** If `v` is the value (for instance the fixed point
  of the value operator, `0 ≤ β < 1`, finite vertex set), there are positional strategies
  `σs`, `τs` such that `σs` secures at least `v i` against every history-dependent strategy
  of the minimizer and `τs` secures at most `v i` against every history-dependent strategy
  of the maximizer, from every start vertex `i`.
* `game_value_halving_isValue`: **`game_value_halving` with the value defined through
  strategies.** The strategy of at most `2 N (b + k + 8) + 1` label vectors returns a point
  within `1 / 2 ^ k` of the unique vector `v` with `G.IsValue (1 - 1 / 2 ^ b) v`, and
  strategies greedy with respect to the returned point secure `v` up to
  `2 ^ (b + 1) / 2 ^ k` against every behaviour of the opponent.
* `exGame_isValue`, `exGame_payoff`: the value of `exGame` is `(1, -1)`.
* `exGame₂`, `exGame₂_isValue`, `exGame₂_payoff`, `exGame₂_payoff_dev`: a game on two
  vertices in which each player's result depends on the other's choice; its value is
  `(1/3, -1/3)`.
-/

namespace SPLP

open Finset

variable {ι A : Type*}

/-! ### History-dependent strategies -/

/-- The state after `t` moves from the start vertex `i` under the behaviour `s`: the history
(the list of the earlier vertex-action pairs, most recent first) and the current vertex.
`s h j` is the action taken at the current vertex `j` after the history `h`. -/
def DGame.run (G : DGame ι A) (s : List (ι × A) → ι → A) (i : ι) : ℕ → List (ι × A) × ι
  | 0 => ([], i)
  | t + 1 =>
    (((G.run s i t).2, s (G.run s i t).1 (G.run s i t).2) :: (G.run s i t).1,
      G.tgt (G.run s i t).2 (s (G.run s i t).1 (G.run s i t).2))

/-- The vertex of the run at time `t`. -/
def DGame.runVertex (G : DGame ι A) (s : List (ι × A) → ι → A) (i : ι) (t : ℕ) : ι :=
  (G.run s i t).2

/-- The action of the run at time `t`. -/
def DGame.runAction (G : DGame ι A) (s : List (ι × A) → ι → A) (i : ι) (t : ℕ) : A :=
  s (G.run s i t).1 (G.run s i t).2

/-- The discounted payoff of the run from `i` under the behaviour `s`. -/
noncomputable def DGame.runPayoff (G : DGame ι A) (β : ℝ) (s : List (ι × A) → ι → A)
    (i : ι) : ℝ :=
  G.playPayoff β (G.runVertex s i) (G.runAction s i)

/-- The joint behaviour of a history-dependent strategy `θ₁` of the maximizer and a
history-dependent strategy `θ₂` of the minimizer. A positional strategy `σ` is the
history-dependent strategy `fun _ => σ`. -/
def DGame.joint (G : DGame ι A) (θ₁ θ₂ : List (ι × A) → ι → A) : List (ι × A) → ι → A :=
  fun h j => if G.isMax j then θ₁ h j else θ₂ h j

theorem DGame.runVertex_zero (G : DGame ι A) (s : List (ι × A) → ι → A) (i : ι) :
    G.runVertex s i 0 = i := rfl

/-- The run of an available behaviour is a play. -/
theorem DGame.isPlay_run (G : DGame ι A) {s : List (ι × A) → ι → A}
    (hs : ∀ h j, s h j ∈ G.act j) (i : ι) : G.IsPlay (G.runVertex s i) (G.runAction s i) :=
  ⟨fun _ => hs _ _, fun _ => rfl⟩

theorem DGame.joint_mem (G : DGame ι A) {θ₁ θ₂ : List (ι × A) → ι → A}
    (h₁ : ∀ h j, G.isMax j = true → θ₁ h j ∈ G.act j)
    (h₂ : ∀ h j, G.isMax j = false → θ₂ h j ∈ G.act j) (h : List (ι × A)) (j : ι) :
    G.joint θ₁ θ₂ h j ∈ G.act j := by
  cases hm : G.isMax j
  · simpa [DGame.joint, hm] using h₂ h j hm
  · simpa [DGame.joint, hm] using h₁ h j hm

/-- **The value against history-dependent strategies.** If `v` is the value, there are
positional strategies `σs`, `τs`, available at every vertex, such that from every start
vertex `i`: for every history-dependent strategy `θ` of the minimizer the payoff of the run
of `(σs, θ)` is at least `v i`, and for every history-dependent strategy `θ` of the
maximizer the payoff of the run of `(θ, τs)` is at most `v i`. -/
theorem DGame.IsValue.history {G : DGame ι A} {β : ℝ} {v : ι → ℝ} (hv : G.IsValue β v) :
    ∃ σs τs : ι → A, (∀ i, σs i ∈ G.act i) ∧ (∀ i, τs i ∈ G.act i) ∧
      (∀ θ : List (ι × A) → ι → A, (∀ h j, G.isMax j = false → θ h j ∈ G.act j) →
        ∀ i, v i ≤ G.runPayoff β (G.joint (fun _ => σs) θ) i) ∧
      (∀ θ : List (ι × A) → ι → A, (∀ h j, G.isMax j = true → θ h j ∈ G.act j) →
        ∀ i, G.runPayoff β (G.joint θ (fun _ => τs)) i ≤ v i) := by
  obtain ⟨σs, τs, hσ, hτ, hlo, hhi⟩ := hv
  refine ⟨σs, τs, hσ, hτ, fun θ hθ i => ?_, fun θ hθ i => ?_⟩
  · refine hlo _ _ (G.isPlay_run (G.joint_mem (fun _ j _ => hσ j) hθ) i) (fun t hm => ?_)
    have hm' : G.isMax (G.run (G.joint (fun _ => σs) θ) i t).2 = true := hm
    simp only [DGame.runAction, DGame.joint, hm', ite_true]
    rfl
  · refine hhi _ _ (G.isPlay_run (G.joint_mem hθ (fun _ j _ => hτ j)) i) (fun t hm => ?_)
    have hm' : G.isMax (G.run (G.joint θ (fun _ => τs)) i t).2 = false := hm
    simp only [DGame.runAction, DGame.joint, hm', Bool.false_eq_true, ite_false]
    rfl

/-- **The value theorem against history-dependent strategies**, for the fixed point `v` of
the value operator, `0 ≤ β < 1`, on a finite vertex set: greedy positional strategies secure
`v` against every history-dependent strategy of the opponent. -/
theorem DGame.exists_optimal_history [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v : ι → ℝ} (hv : G.op β v = v) :
    ∃ σs τs : ι → A, (∀ i, σs i ∈ G.act i) ∧ (∀ i, τs i ∈ G.act i) ∧
      (∀ θ : List (ι × A) → ι → A, (∀ h j, G.isMax j = false → θ h j ∈ G.act j) →
        ∀ i, v i ≤ G.runPayoff β (G.joint (fun _ => σs) θ) i) ∧
      (∀ θ : List (ι × A) → ι → A, (∀ h j, G.isMax j = true → θ h j ∈ G.act j) →
        ∀ i, G.runPayoff β (G.joint θ (fun _ => τs)) i ≤ v i) :=
  (G.isValue_of_fixedPoint hβ0 hβ1 hv).history

/-! ### The search bound, with the value defined through strategies -/

/-- The loss `2 β ε / (1 - β)` for `β = 1 - 1 / 2 ^ b` and `ε = 1 / 2 ^ k` is at most
`2 ^ (b + 1) / 2 ^ k`. -/
theorem greedy_loss_le (b k : ℕ) :
    2 * (1 - 1 / 2 ^ b) * (1 / 2 ^ k) / (1 - (1 - 1 / 2 ^ b)) ≤ (2 : ℝ) ^ (b + 1) / 2 ^ k := by
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (1 - (1 - 1 / (2 : ℝ) ^ b)) = 1 / 2 ^ b := by ring
  have h2 : 2 * (1 - 1 / (2 : ℝ) ^ b) * (1 / 2 ^ k) / (1 / 2 ^ b) = (2 * 2 ^ b - 2) / 2 ^ k := by
    field_simp
  rw [h1, h2, pow_succ]
  apply div_le_div_of_nonneg_right _ hk.le
  linarith

/-- **Discounted turn-based games: `2 N (b + k + 8) + 1` label vectors approximate the value
and give near-optimal strategies.** There is a strategy with at most `2 N (b + k + 8) + 1`
queries on every branch such that for every deterministic turn-based game on the vertex set
`ι` with discount factor `β = 1 - 1 / 2 ^ b` and rewards with `|r i a| ≤ 1 / 2 ^ b`: the
game has a value `v` in the sense of `DGame.IsValue` (optimal positional strategies against
arbitrary behaviour of the opponent), it is the only value, it lies in the cube
`[-1, 1]^ι`, and with `δ = 1 / 2 ^ (b + k + 4)`: the result `x` of a branch on which every
answer to a query `p` is a vector of signs of `T (δ p) - δ p`, correct on the coordinates
moving by more than `7 δ`, has `dist (δ • x) v < 1 / 2 ^ k`; moreover every play that
follows a strategy of the maximizer that is greedy with respect to `δ • x` has payoff at
least `v (p 0) - 2 ^ (b + 1) / 2 ^ k`, and every play that follows a strategy of the
minimizer that is greedy with respect to `δ • x` has payoff at most
`v (p 0) + 2 ^ (b + 1) / 2 ^ k`. -/
theorem game_value_halving_isValue.{u} [Fintype ι] [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (b + k + 8) + 1 ∧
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
  obtain ⟨S, hS, hcorr⟩ := game_value_halving.{_, u} (ι := ι) b k
  refine ⟨S, hS, fun A G hr => ?_⟩
  obtain ⟨v, hv, hfix, -, hx⟩ := hcorr A G hr
  have hβ0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by linarith [one_div_two_pow_le_one b]
  have hβ1 : (1 : ℝ) - 1 / 2 ^ b < 1 := by linarith [one_div_two_pow_pos b]
  have hval := G.isValue_of_fixedPoint hβ0 hβ1 hfix
  refine ⟨v, hv, hval, fun w hw => hw.unique hval, fun x hreach => ?_⟩
  have hd := hx x hreach
  have hw : ∀ j, |((1 / 2 ^ (b + k + 4) : ℝ) • x) j - v j| ≤ 1 / 2 ^ k := fun j => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans hd.le
  have hloss := greedy_loss_le b k
  refine ⟨hd, fun σ τ hσ hτ => ⟨fun p a hp hf => ?_, fun p a hp hf => ?_⟩⟩
  · have h := G.le_playPayoff_of_greedyMax hβ0 hβ1 hfix hw hσ hp hf
    linarith
  · have h := G.playPayoff_le_of_greedyMin hβ0 hβ1 hfix hw hτ hp hf
    linarith

/-! ### Examples -/

/-- The vector `(1, -1)` is the fixed point of the value operator of `exGame` with discount
factor `1 - 1 / 2 ^ 1`. -/
theorem exGame_op : exGame.op (1 - 1 / 2 ^ 1) ![1, -1] = ![1, -1] := by
  funext i
  fin_cases i
  · simp [DGame.op, exGame]
    norm_num
  · simp [DGame.op, exGame]
    norm_num

/-- **The value of `exGame` is `(1, -1)`**, for the discount factor `1 - 1 / 2 ^ 1`. -/
theorem exGame_isValue : exGame.IsValue (1 - 1 / 2 ^ 1) ![1, -1] :=
  exGame.isValue_of_fixedPoint (by norm_num) (by norm_num) exGame_op

/-- In `exGame`, the positional choice "`true` at vertex `0`, `false` at vertex `1`" has the
payoff vector `(1, -1)`: it attains the value. -/
theorem exGame_payoff :
    exGame.payoff (1 - 1 / 2 ^ 1) (fun i => decide (i = 0)) = ![1, -1] := by
  refine (exGame.eq_payoff_of_op_pin (by norm_num) (by norm_num) ?_).symm
  funext i
  rw [DGame.op_pin]
  fin_cases i
  · simp [exGame]
  · simp [exGame]
    norm_num

/-- A game on two vertices in which the players interact: vertex `0` belongs to the
maximizer, vertex `1` to the minimizer. At vertex `0` the action `true` pays `1/2` and moves
to vertex `1`, the action `false` pays `0` and stays. At vertex `1` the action `true` pays
`-1/2` and moves to vertex `0`, the action `false` pays `0` and stays. -/
noncomputable def exGame₂ : DGame (Fin 2) Bool where
  act := fun _ => Finset.univ
  ne := fun _ => Finset.univ_nonempty
  r := fun i a => if a then (if i = 0 then 1 / 2 else -1 / 2) else 0
  tgt := fun i a => if a then (if i = 0 then 1 else 0) else i
  isMax := fun i => decide (i = 0)

/-- The rewards of `exGame₂` satisfy the assumption of `game_value_halving` with `b = 1`. -/
theorem exGame₂_bound : ∀ i, ∀ a ∈ exGame₂.act i, |exGame₂.r i a| ≤ 1 / 2 ^ 1 := by
  intro i a _
  fin_cases i <;> cases a <;> simp [exGame₂]
  all_goals (rw [abs_le]; constructor <;> norm_num)

/-- The vector `(1/3, -1/3)` is the fixed point of the value operator of `exGame₂` with
discount factor `1 - 1 / 2 ^ 1`. -/
theorem exGame₂_op : exGame₂.op (1 - 1 / 2 ^ 1) ![1 / 3, -1 / 3] = ![1 / 3, -1 / 3] := by
  funext i
  fin_cases i
  · simp [DGame.op, exGame₂]
    norm_num
  · simp [DGame.op, exGame₂]
    norm_num

/-- **The value of `exGame₂` is `(1/3, -1/3)`**, for the discount factor `1 - 1 / 2 ^ 1`. -/
theorem exGame₂_isValue : exGame₂.IsValue (1 - 1 / 2 ^ 1) ![1 / 3, -1 / 3] :=
  exGame₂.isValue_of_fixedPoint (by norm_num) (by norm_num) exGame₂_op

/-- In `exGame₂`, if both players always move (`true` everywhere), the payoff vector is the
value `(1/3, -1/3)`. -/
theorem exGame₂_payoff :
    exGame₂.payoff (1 - 1 / 2 ^ 1) (fun _ => true) = ![1 / 3, -1 / 3] := by
  refine (exGame₂.eq_payoff_of_op_pin (by norm_num) (by norm_num) ?_).symm
  funext i
  rw [DGame.op_pin]
  fin_cases i
  · simp [exGame₂]
    norm_num
  · simp [exGame₂]
    norm_num

/-- In `exGame₂`, if the maximizer moves and the minimizer stays, the payoff vector is
`(1/2, 0)` instead of `(1/3, -1/3)`: the minimizer's choice changes the result at both
vertices, and staying is worse for the minimizer than moving. -/
theorem exGame₂_payoff_dev :
    exGame₂.payoff (1 - 1 / 2 ^ 1) (fun i => decide (i = 0)) = ![1 / 2, 0] := by
  refine (exGame₂.eq_payoff_of_op_pin (by norm_num) (by norm_num) ?_).symm
  funext i
  rw [DGame.op_pin]
  fin_cases i
  · simp [exGame₂]
  · simp [exGame₂]

end SPLP
