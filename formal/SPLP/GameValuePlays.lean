import Mathlib
import SPLP.GameValue

/-!
# Discounted turn-based games: the fixed point of the value operator is the value

For a discounted deterministic turn-based game `G : DGame ι A` on a finite vertex set and a
discount factor `0 ≤ β < 1`, the fixed point of the value operator `G.op β` is the value of
the game in the sense of strategies and plays.

* `DGame.IsPlay G p a`: the vertices `p t` and actions `a t` form an infinite play: every
  action is available and leads to the next vertex. `DGame.playPayoff G β p a` is its
  discounted payoff `∑' t, β ^ t * r (p t) (a t)`; `DGame.IsPlay.summable`: the series
  converges.
* `DGame.Follows G m σ p a`: at the vertices of the maximizer (`m = true`) or of the
  minimizer (`m = false`) the play takes the action of the positional strategy `σ`. Nothing
  is assumed about the other vertices, so the opponent may play in any way, depending on
  the history or not.
* `DGame.GreedyMax G β w σ`, `DGame.GreedyMin G β w τ`: greedy with respect to a vector `w`;
  `DGame.exists_greedy`: greedy strategies exist.
* `DGame.le_playPayoff_of_greedyMax`, `DGame.playPayoff_le_of_greedyMin`: **the standard
  bound for approximate values.** If `v` is the fixed point of `G.op β` and
  `|w j - v j| ≤ ε` for all `j`, then every play that follows a strategy of the maximizer
  that is greedy for `w` has payoff at least `v (p 0) - 2 β ε / (1 - β)`, and every play that
  follows a strategy of the minimizer that is greedy for `w` has payoff at most
  `v (p 0) + 2 β ε / (1 - β)`.
* `DGame.IsValue G β v`: there are positional strategies `σ` of the maximizer and `τ` of the
  minimizer such that every play that follows `σ` has payoff at least `v` at its start
  vertex and every play that follows `τ` has payoff at most `v` at its start vertex.
* `DGame.IsValue.unique`: at most one vector is a value.
* `DGame.isValue_of_fixedPoint`, `DGame.exists_fixedPoint`, `DGame.isValue_iff_fixedPoint`,
  `DGame.existsUnique_isValue`: **`v` is the value if and only if `G.op β v = v`**, and
  exactly one such vector exists.
* `DGame.IsValue.saddle`, `DGame.exists_optimal_positional`: the statement for pairs of
  positional strategies and the payoff `DGame.payoff` of `SPLP/GameValue.lean`.
-/

namespace SPLP

open Finset

variable {ι A : Type*}

/-! ### Plays -/

/-- The vertices `p t` and the actions `a t` form an infinite play of the game: every action
is available at its vertex and leads to the next vertex. -/
structure DGame.IsPlay (G : DGame ι A) (p : ℕ → ι) (a : ℕ → A) : Prop where
  mem : ∀ t, a t ∈ G.act (p t)
  step : ∀ t, p (t + 1) = G.tgt (p t) (a t)

/-- The discounted payoff `∑' t, β ^ t * r (p t) (a t)` of a play. -/
noncomputable def DGame.playPayoff (G : DGame ι A) (β : ℝ) (p : ℕ → ι) (a : ℕ → A) : ℝ :=
  ∑' t, β ^ t * G.r (p t) (a t)

/-- The play follows the positional strategy `σ` at the vertices of the maximizer
(`m = true`) or of the minimizer (`m = false`). -/
def DGame.Follows (G : DGame ι A) (m : Bool) (σ : ι → A) (p : ℕ → ι) (a : ℕ → A) : Prop :=
  ∀ t, G.isMax (p t) = m → a t = σ (p t)

/-- The sum of the absolute rewards of all available actions. -/
noncomputable def DGame.rBound [Fintype ι] (G : DGame ι A) : ℝ :=
  ∑ i, ∑ a ∈ G.act i, |G.r i a|

theorem DGame.abs_r_le_rBound [Fintype ι] (G : DGame ι A) {i : ι} {a : A} (ha : a ∈ G.act i) :
    |G.r i a| ≤ G.rBound :=
  calc |G.r i a| ≤ ∑ a' ∈ G.act i, |G.r i a'| :=
        Finset.single_le_sum (f := fun a' => |G.r i a'|) (fun _ _ => abs_nonneg _) ha
    _ ≤ G.rBound :=
        Finset.single_le_sum (f := fun j => ∑ a' ∈ G.act j, |G.r j a'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)

/-- **The payoff series of a play converges** on a finite vertex set, for `0 ≤ β < 1`. -/
theorem DGame.IsPlay.summable [Fintype ι] {G : DGame ι A} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {p : ℕ → ι} {a : ℕ → A} (hp : G.IsPlay p a) :
    Summable (fun t => β ^ t * G.r (p t) (a t)) :=
  summable_pow_mul_of_abs_le hβ0 hβ1 (fun t => G.abs_r_le_rBound (hp.mem t))

/-- The positional play of an available choice is a play. -/
theorem DGame.isPlay_play (G : DGame ι A) {σ : ι → A} (hσ : ∀ i, σ i ∈ G.act i) (i : ι) :
    G.IsPlay (G.play σ i) (fun t => σ (G.play σ i t)) :=
  ⟨fun _ => hσ _, fun t => G.play_succ' σ i t⟩

/-- The payoff of the positional play is `DGame.payoff`. -/
theorem DGame.playPayoff_play (G : DGame ι A) (β : ℝ) (σ : ι → A) (i : ι) :
    G.playPayoff β (G.play σ i) (fun t => σ (G.play σ i t)) = G.payoff β σ i := rfl

/-! ### Greedy strategies -/

/-- `σ` is greedy for the maximizer with respect to `w`: at every vertex `i` of the
maximizer, `σ i` is available and maximizes `r i a + β w (tgt i a)` over the available
actions. -/
def DGame.GreedyMax (G : DGame ι A) (β : ℝ) (w : ι → ℝ) (σ : ι → A) : Prop :=
  ∀ i, G.isMax i = true → σ i ∈ G.act i ∧
    ∀ a ∈ G.act i, G.r i a + β * w (G.tgt i a) ≤ G.r i (σ i) + β * w (G.tgt i (σ i))

/-- `τ` is greedy for the minimizer with respect to `w`: at every vertex `i` of the
minimizer, `τ i` is available and minimizes `r i a + β w (tgt i a)` over the available
actions. -/
def DGame.GreedyMin (G : DGame ι A) (β : ℝ) (w : ι → ℝ) (τ : ι → A) : Prop :=
  ∀ i, G.isMax i = false → τ i ∈ G.act i ∧
    ∀ a ∈ G.act i, G.r i (τ i) + β * w (G.tgt i (τ i)) ≤ G.r i a + β * w (G.tgt i a)

/-- **Greedy strategies exist**, and can be taken available at every vertex. -/
theorem DGame.exists_greedy (G : DGame ι A) (β : ℝ) (w : ι → ℝ) :
    ∃ σ τ : ι → A, (∀ i, σ i ∈ G.act i) ∧ (∀ i, τ i ∈ G.act i) ∧
      G.GreedyMax β w σ ∧ G.GreedyMin β w τ := by
  choose σ hσ hσmax using fun i =>
    Finset.exists_max_image (G.act i) (fun a => G.r i a + β * w (G.tgt i a)) (G.ne i)
  choose τ hτ hτmin using fun i =>
    Finset.exists_min_image (G.act i) (fun a => G.r i a + β * w (G.tgt i a)) (G.ne i)
  exact ⟨σ, τ, hσ, hτ, fun i _ => ⟨hσ i, hσmax i⟩, fun i _ => ⟨hτ i, hτmin i⟩⟩

/-- One move against a greedy maximizer: if `v` is a fixed point of the value operator,
`|w j - v j| ≤ ε` for all `j`, and `σ` is greedy for the maximizer with respect to `w`, then
every available action `a` at `i` that is `σ i` in case `i` belongs to the maximizer has
`v i ≤ r i a + 2 β ε + β v (tgt i a)`. -/
theorem DGame.le_step_of_greedyMax (G : DGame ι A) {β ε : ℝ} (hβ0 : 0 ≤ β) {v w : ι → ℝ}
    (hv : G.op β v = v) (hw : ∀ j, |w j - v j| ≤ ε) {σ : ι → A} (hσ : G.GreedyMax β w σ)
    {i : ι} {a : A} (ha : a ∈ G.act i) (hfol : G.isMax i = true → a = σ i) :
    v i ≤ G.r i a + 2 * β * ε + β * v (G.tgt i a) := by
  have hε : 0 ≤ β * ε := mul_nonneg hβ0 ((abs_nonneg _).trans (hw i))
  have hvi := congrFun hv i
  have hup : ∀ j, β * v j ≤ β * w j + β * ε := fun j => by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hw j)).1 hβ0
    linarith
  have hdn : ∀ j, β * w j ≤ β * v j + β * ε := fun j => by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hw j)).2 hβ0
    linarith
  cases hm : G.isMax i
  · simp only [DGame.op, hm, Bool.false_eq_true, ite_false] at hvi
    have h := Finset.inf'_le (fun a => G.r i a + β * v (G.tgt i a)) ha
    linarith
  · simp only [DGame.op, hm, ite_true] at hvi
    obtain ⟨-, hmax⟩ := hσ i hm
    rw [hfol hm, ← hvi]
    refine Finset.sup'_le _ _ (fun a' ha' => ?_)
    linarith [hmax a' ha', hup (G.tgt i a'), hdn (G.tgt i (σ i))]

/-- One move against a greedy minimizer: if `v` is a fixed point of the value operator,
`|w j - v j| ≤ ε` for all `j`, and `τ` is greedy for the minimizer with respect to `w`, then
every available action `a` at `i` that is `τ i` in case `i` belongs to the minimizer has
`r i a + β v (tgt i a) ≤ v i + 2 β ε`. -/
theorem DGame.step_le_of_greedyMin (G : DGame ι A) {β ε : ℝ} (hβ0 : 0 ≤ β) {v w : ι → ℝ}
    (hv : G.op β v = v) (hw : ∀ j, |w j - v j| ≤ ε) {τ : ι → A} (hτ : G.GreedyMin β w τ)
    {i : ι} {a : A} (ha : a ∈ G.act i) (hfol : G.isMax i = false → a = τ i) :
    G.r i a + β * v (G.tgt i a) ≤ v i + 2 * β * ε := by
  have hε : 0 ≤ β * ε := mul_nonneg hβ0 ((abs_nonneg _).trans (hw i))
  have hvi := congrFun hv i
  have hup : ∀ j, β * v j ≤ β * w j + β * ε := fun j => by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hw j)).1 hβ0
    linarith
  have hdn : ∀ j, β * w j ≤ β * v j + β * ε := fun j => by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hw j)).2 hβ0
    linarith
  cases hm : G.isMax i
  · simp only [DGame.op, hm, Bool.false_eq_true, ite_false] at hvi
    obtain ⟨-, hmin⟩ := hτ i hm
    rw [hfol hm, ← hvi]
    have key : G.r i (τ i) + β * v (G.tgt i (τ i)) - 2 * β * ε ≤
        (G.act i).inf' (G.ne i) (fun a => G.r i a + β * v (G.tgt i a)) :=
      Finset.le_inf' _ _ (fun a' ha' => by
        linarith [hmin a' ha', hdn (G.tgt i a'), hup (G.tgt i (τ i))])
    linarith
  · simp only [DGame.op, hm, ite_true] at hvi
    have h := Finset.le_sup' (fun a => G.r i a + β * v (G.tgt i a)) ha
    linarith

/-! ### Approximately greedy strategies guarantee the fixed point up to `2 β ε / (1 - β)` -/

/-- **Every play against a greedy maximizer.** Let `v` be a fixed point of the value
operator, `0 ≤ β < 1`, `|w j - v j| ≤ ε` for all `j`, and let `σ` be greedy for the
maximizer with respect to `w`. Then every play that follows `σ` at the vertices of the
maximizer has payoff at least `v (p 0) - 2 β ε / (1 - β)`. -/
theorem DGame.le_playPayoff_of_greedyMax [Fintype ι] (G : DGame ι A) {β ε : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v w : ι → ℝ} (hv : G.op β v = v) (hw : ∀ j, |w j - v j| ≤ ε)
    {σ : ι → A} (hσ : G.GreedyMax β w σ) {p : ℕ → ι} {a : ℕ → A} (hp : G.IsPlay p a)
    (hfol : G.Follows true σ p a) :
    v (p 0) - 2 * β * ε / (1 - β) ≤ G.playPayoff β p a := by
  have key := le_tsum_add_of_le_add_mul hβ0 hβ1 (u := fun t => v (p t))
    (c := fun t => G.r (p t) (a t)) (e := 2 * β * ε)
    (fun _ => abs_le_sum_abs v _) (fun t => G.abs_r_le_rBound (hp.mem t))
    (fun t => by
      show v (p t) ≤ G.r (p t) (a t) + 2 * β * ε + β * v (p (t + 1))
      rw [hp.step t]
      exact G.le_step_of_greedyMax hβ0 hv hw hσ (hp.mem t) (hfol t))
  unfold DGame.playPayoff
  linarith

/-- **Every play against a greedy minimizer.** Let `v` be a fixed point of the value
operator, `0 ≤ β < 1`, `|w j - v j| ≤ ε` for all `j`, and let `τ` be greedy for the
minimizer with respect to `w`. Then every play that follows `τ` at the vertices of the
minimizer has payoff at most `v (p 0) + 2 β ε / (1 - β)`. -/
theorem DGame.playPayoff_le_of_greedyMin [Fintype ι] (G : DGame ι A) {β ε : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v w : ι → ℝ} (hv : G.op β v = v) (hw : ∀ j, |w j - v j| ≤ ε)
    {τ : ι → A} (hτ : G.GreedyMin β w τ) {p : ℕ → ι} {a : ℕ → A} (hp : G.IsPlay p a)
    (hfol : G.Follows false τ p a) :
    G.playPayoff β p a ≤ v (p 0) + 2 * β * ε / (1 - β) := by
  have key := tsum_le_add_of_add_mul_le hβ0 hβ1 (u := fun t => v (p t))
    (c := fun t => G.r (p t) (a t)) (e := 2 * β * ε)
    (fun _ => abs_le_sum_abs v _) (fun t => G.abs_r_le_rBound (hp.mem t))
    (fun t => by
      show G.r (p t) (a t) + β * v (p (t + 1)) ≤ v (p t) + 2 * β * ε
      rw [hp.step t]
      exact G.step_le_of_greedyMin hβ0 hv hw hτ (hp.mem t) (hfol t))
  unfold DGame.playPayoff
  linarith

/-! ### The value -/

/-- `v` is the value of the game with discount factor `β`: there are positional strategies
`σ` of the maximizer and `τ` of the minimizer, available at every vertex, such that every
play that follows `σ` at the vertices of the maximizer has discounted payoff at least
`v (p 0)`, and every play that follows `τ` at the vertices of the minimizer has discounted
payoff at most `v (p 0)`. The opponent's moves in these plays are arbitrary available
actions. -/
def DGame.IsValue (G : DGame ι A) (β : ℝ) (v : ι → ℝ) : Prop :=
  ∃ σ τ : ι → A, (∀ i, σ i ∈ G.act i) ∧ (∀ i, τ i ∈ G.act i) ∧
    (∀ p a, G.IsPlay p a → G.Follows true σ p a → v (p 0) ≤ G.playPayoff β p a) ∧
    (∀ p a, G.IsPlay p a → G.Follows false τ p a → G.playPayoff β p a ≤ v (p 0))

/-- The joint positional choice of a strategy `σ` of the maximizer and a strategy `τ` of the
minimizer. -/
def DGame.combine (G : DGame ι A) (σ τ : ι → A) : ι → A :=
  fun i => if G.isMax i then σ i else τ i

theorem DGame.combine_mem (G : DGame ι A) {σ τ : ι → A}
    (hσ : ∀ i, G.isMax i = true → σ i ∈ G.act i)
    (hτ : ∀ i, G.isMax i = false → τ i ∈ G.act i) (i : ι) : G.combine σ τ i ∈ G.act i := by
  cases hm : G.isMax i
  · simpa [DGame.combine, hm] using hτ i hm
  · simpa [DGame.combine, hm] using hσ i hm

theorem DGame.follows_combine_left (G : DGame ι A) (σ τ : ι → A) (i : ι) :
    G.Follows true σ (G.play (G.combine σ τ) i)
      (fun t => G.combine σ τ (G.play (G.combine σ τ) i t)) := by
  intro t hm
  simp [DGame.combine, hm]

theorem DGame.follows_combine_right (G : DGame ι A) (σ τ : ι → A) (i : ι) :
    G.Follows false τ (G.play (G.combine σ τ) i)
      (fun t => G.combine σ τ (G.play (G.combine σ τ) i t)) := by
  intro t hm
  simp [DGame.combine, hm]

/-- **A value, with its optimal strategies, is a saddle point over positional strategies.**
If `v` is the value, there are positional strategies `σs`, `τs` such that the payoff of
`(σs, τ)` is at least `v` for every positional strategy `τ` of the minimizer, the payoff of
`(σ, τs)` is at most `v` for every positional strategy `σ` of the maximizer, and the payoff
of `(σs, τs)` is `v`, from every start vertex. -/
theorem DGame.IsValue.saddle {G : DGame ι A} {β : ℝ} {v : ι → ℝ} (hv : G.IsValue β v) :
    ∃ σs τs : ι → A, (∀ i, σs i ∈ G.act i) ∧ (∀ i, τs i ∈ G.act i) ∧
      (∀ τ : ι → A, (∀ i, G.isMax i = false → τ i ∈ G.act i) →
        ∀ i, v i ≤ G.payoff β (G.combine σs τ) i) ∧
      (∀ σ : ι → A, (∀ i, G.isMax i = true → σ i ∈ G.act i) →
        ∀ i, G.payoff β (G.combine σ τs) i ≤ v i) ∧
      ∀ i, G.payoff β (G.combine σs τs) i = v i := by
  obtain ⟨σs, τs, hσ, hτ, hlo, hhi⟩ := hv
  have h1 : ∀ τ : ι → A, (∀ i, G.isMax i = false → τ i ∈ G.act i) →
      ∀ i, v i ≤ G.payoff β (G.combine σs τ) i := fun τ hτ' i =>
    hlo _ _ (G.isPlay_play (G.combine_mem (fun j _ => hσ j) hτ') i)
      (G.follows_combine_left σs τ i)
  have h2 : ∀ σ : ι → A, (∀ i, G.isMax i = true → σ i ∈ G.act i) →
      ∀ i, G.payoff β (G.combine σ τs) i ≤ v i := fun σ hσ' i =>
    hhi _ _ (G.isPlay_play (G.combine_mem hσ' (fun j _ => hτ j)) i)
      (G.follows_combine_right σ τs i)
  exact ⟨σs, τs, hσ, hτ, h1, h2, fun i =>
    le_antisymm (h2 σs (fun j _ => hσ j) i) (h1 τs (fun j _ => hτ j) i)⟩

/-- **The value is unique**: two vectors that are values of the same game are equal. -/
theorem DGame.IsValue.unique {G : DGame ι A} {β : ℝ} {v w : ι → ℝ} (hv : G.IsValue β v)
    (hw : G.IsValue β w) : v = w := by
  obtain ⟨σ, τ, hσ, hτ, hlo, hhi⟩ := hv
  obtain ⟨σ', τ', hσ', hτ', hlo', hhi'⟩ := hw
  funext i
  have h1 : v i ≤ w i :=
    (hlo _ _ (G.isPlay_play (G.combine_mem (fun j _ => hσ j) (fun j _ => hτ' j)) i)
      (G.follows_combine_left σ τ' i)).trans
    (hhi' _ _ (G.isPlay_play (G.combine_mem (fun j _ => hσ j) (fun j _ => hτ' j)) i)
      (G.follows_combine_right σ τ' i))
  have h2 : w i ≤ v i :=
    (hlo' _ _ (G.isPlay_play (G.combine_mem (fun j _ => hσ' j) (fun j _ => hτ j)) i)
      (G.follows_combine_left σ' τ i)).trans
    (hhi _ _ (G.isPlay_play (G.combine_mem (fun j _ => hσ' j) (fun j _ => hτ j)) i)
      (G.follows_combine_right σ' τ i))
  exact le_antisymm h1 h2

/-- **The fixed point of the value operator is the value of the game**, for `0 ≤ β < 1` on a
finite vertex set: strategies greedy with respect to the fixed point are optimal against
every behaviour of the opponent. -/
theorem DGame.isValue_of_fixedPoint [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v : ι → ℝ} (hv : G.op β v = v) : G.IsValue β v := by
  obtain ⟨σ, τ, hσ, hτ, hgσ, hgτ⟩ := G.exists_greedy β v
  have hw : ∀ j, |v j - v j| ≤ (0 : ℝ) := fun j => by simp
  refine ⟨σ, τ, hσ, hτ, fun p a hp hf => ?_, fun p a hp hf => ?_⟩
  · have h := G.le_playPayoff_of_greedyMax hβ0 hβ1 hv hw hgσ hp hf
    simpa using h
  · have h := G.playPayoff_le_of_greedyMin hβ0 hβ1 hv hw hgτ hp hf
    simpa using h

/-- The value operator has a fixed point, for `0 ≤ β < 1` on a finite vertex set (Banach's
fixed point theorem). -/
theorem DGame.exists_fixedPoint [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ∃ v : ι → ℝ, G.op β v = v := by
  have hc : ContractingWith ⟨β, hβ0⟩ (G.op β) :=
    ⟨NNReal.coe_lt_coe.1 hβ1, LipschitzWith.of_dist_le_mul (fun x y => G.dist_op_le hβ0 x y)⟩
  exact ⟨_, hc.fixedPoint_isFixedPt⟩

/-- **A vector is the value of the game if and only if it is a fixed point of the value
operator**, for `0 ≤ β < 1` on a finite vertex set. -/
theorem DGame.isValue_iff_fixedPoint [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (v : ι → ℝ) : G.IsValue β v ↔ G.op β v = v := by
  refine ⟨fun h => ?_, G.isValue_of_fixedPoint hβ0 hβ1⟩
  obtain ⟨w, hw⟩ := G.exists_fixedPoint hβ0 hβ1
  rw [h.unique (G.isValue_of_fixedPoint hβ0 hβ1 hw)]
  exact hw

/-- **Every discounted game on a finite vertex set has exactly one value**, for
`0 ≤ β < 1`. -/
theorem DGame.existsUnique_isValue [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ∃! v : ι → ℝ, G.IsValue β v := by
  obtain ⟨v, hv⟩ := G.exists_fixedPoint hβ0 hβ1
  have h := G.isValue_of_fixedPoint hβ0 hβ1 hv
  exact ⟨v, h, fun w hw => hw.unique h⟩

/-- **The value theorem for positional strategies.** Let `0 ≤ β < 1` and let `v` be a fixed
point of the value operator of a game on a finite vertex set. There are positional
strategies `σs` and `τs`, available at every vertex, such that from every start vertex `i`:
the payoff of `(σs, τ)` is at least `v i` for every positional strategy `τ` of the
minimizer, the payoff of `(σ, τs)` is at most `v i` for every positional strategy `σ` of the
maximizer, and the payoff of `(σs, τs)` is `v i`. -/
theorem DGame.exists_optimal_positional [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v : ι → ℝ} (hv : G.op β v = v) :
    ∃ σs τs : ι → A, (∀ i, σs i ∈ G.act i) ∧ (∀ i, τs i ∈ G.act i) ∧
      (∀ τ : ι → A, (∀ i, G.isMax i = false → τ i ∈ G.act i) →
        ∀ i, v i ≤ G.payoff β (G.combine σs τ) i) ∧
      (∀ σ : ι → A, (∀ i, G.isMax i = true → σ i ∈ G.act i) →
        ∀ i, G.payoff β (G.combine σ τs) i ≤ v i) ∧
      ∀ i, G.payoff β (G.combine σs τs) i = v i :=
  (G.isValue_of_fixedPoint hβ0 hβ1 hv).saddle

end SPLP
