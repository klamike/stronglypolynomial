import Mathlib
import SPLP.ContractionGame

/-!
# Discounted turn-based games: positional choices, plays and discounted payoffs

`SPLP/ContractionGame.lean` treats the value operator `DGame.op` of a discounted
deterministic turn-based game only as an operator. This file adds plays and payoffs for a
fixed positional choice; `SPLP/GameValuePlays.lean` uses it to show that the fixed point of
the operator is the value of the game.

* `le_tsum_of_le_add_mul`, `tsum_le_of_add_mul_le` and the versions with a slack
  (`le_tsum_add_of_le_add_mul`, `tsum_le_add_of_add_mul_le`): for `0 ≤ β < 1` and bounded
  sequences `u`, `c`, if `u t ≤ c t + e + β u (t + 1)` for all `t` then
  `u 0 ≤ ∑' t, β ^ t * c t + e / (1 - β)`, and the same with the inequalities reversed.
* `DGame.play G σ i t`: the vertex reached after `t` moves from `i` when the action `σ j` is
  taken at every vertex `j`. `DGame.payoff G β σ i = ∑' t, β ^ t * r (i_t) (σ i_t)`: the
  discounted payoff of that play.
* `DGame.summable_payoff`: on a finite vertex set and for `0 ≤ β < 1` the series converges.
* `DGame.pin G σ`: the game in which only the action `σ i` is available at `i`;
  `DGame.op_pin`: its value operator is `x ↦ (i ↦ r i (σ i) + β x (tgt i (σ i)))`.
* `DGame.op_pin_payoff`, `DGame.eq_payoff_of_op_pin`: **the payoff vector of a positional
  choice is the unique fixed point of its own one-action operator.**
* `DGame.le_payoff_of_le`, `DGame.payoff_le_of_le`: a vector that the one-action operator
  does not decrease (does not increase) is below (above) the payoff vector.
-/

namespace SPLP

open Finset Filter Topology

variable {ι A : Type*}

/-! ### Discounted sums along a sequence -/

/-- A bounded sequence has a summable discounted series, for `0 ≤ β < 1`. -/
theorem summable_pow_mul_of_abs_le {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : ℕ → ℝ}
    (hc : ∀ t, |c t| ≤ M) : Summable (fun t => β ^ t * c t) := by
  refine Summable.of_norm_bounded (g := fun t => M * β ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hc t) (pow_nonneg hβ0 t)

/-- The finite-horizon inequality: if `u t ≤ c t + β u (t + 1)` for all `t` then
`u 0 ≤ ∑_{t < n} β ^ t c t + β ^ n u n`. -/
theorem le_sum_add_of_le_add_mul {β : ℝ} (hβ0 : 0 ≤ β) {u c : ℕ → ℝ}
    (h : ∀ t, u t ≤ c t + β * u (t + 1)) (n : ℕ) :
    u 0 ≤ ∑ t ∈ range n, β ^ t * c t + β ^ n * u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hβ0 n)
    have h2 : β ^ n * (c n + β * u (n + 1)) = β ^ n * c n + β ^ n * β * u (n + 1) := by ring
    linarith

/-- **Discounted sums, lower bound.** For `0 ≤ β < 1` and bounded sequences `u`, `c`: if
`u t ≤ c t + β u (t + 1)` for all `t`, then `u 0 ≤ ∑' t, β ^ t * c t`. -/
theorem le_tsum_of_le_add_mul {β C M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u c : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ C) (hc : ∀ t, |c t| ≤ M) (h : ∀ t, u t ≤ c t + β * u (t + 1)) :
    u 0 ≤ ∑' t, β ^ t * c t := by
  have hs := summable_pow_mul_of_abs_le hβ0 hβ1 hc
  have h1 : Tendsto (fun n => ∑ t ∈ range n, β ^ t * c t) atTop (𝓝 (∑' t, β ^ t * c t)) :=
    hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => β ^ n * u n) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C
    rw [zero_mul] at hp
    refine squeeze_zero_norm (fun n => ?_) hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 n)]
    exact mul_le_mul_of_nonneg_left (hu n) (pow_nonneg hβ0 n)
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact ge_of_tendsto' h3 (le_sum_add_of_le_add_mul hβ0 h)

/-- **Discounted sums, upper bound.** For `0 ≤ β < 1` and bounded sequences `u`, `c`: if
`c t + β u (t + 1) ≤ u t` for all `t`, then `∑' t, β ^ t * c t ≤ u 0`. -/
theorem tsum_le_of_add_mul_le {β C M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u c : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ C) (hc : ∀ t, |c t| ≤ M) (h : ∀ t, c t + β * u (t + 1) ≤ u t) :
    ∑' t, β ^ t * c t ≤ u 0 := by
  have key := le_tsum_of_le_add_mul hβ0 hβ1 (u := fun t => -u t) (c := fun t => -c t)
    (C := C) (M := M) (fun t => by rw [abs_neg]; exact hu t)
    (fun t => by rw [abs_neg]; exact hc t) (fun t => by linarith [h t])
  simp only [mul_neg, tsum_neg] at key
  linarith

/-- The discounted sum of `c t + e` is the discounted sum of `c t` plus `e / (1 - β)`. -/
theorem tsum_pow_mul_add {β M e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : ℕ → ℝ}
    (hc : ∀ t, |c t| ≤ M) :
    ∑' t, β ^ t * (c t + e) = ∑' t, β ^ t * c t + e / (1 - β) := by
  have hs := summable_pow_mul_of_abs_le hβ0 hβ1 hc
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right e
  have h := (hs.hasSum.add hg).tsum_eq
  rw [div_eq_mul_inv, mul_comm e, ← h]
  exact tsum_congr (fun t => by ring)

/-- **Discounted sums with a slack, lower bound.** If `u t ≤ c t + e + β u (t + 1)` for all
`t`, then `u 0 ≤ ∑' t, β ^ t * c t + e / (1 - β)`. -/
theorem le_tsum_add_of_le_add_mul {β C M e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u c : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ C) (hc : ∀ t, |c t| ≤ M)
    (h : ∀ t, u t ≤ c t + e + β * u (t + 1)) :
    u 0 ≤ ∑' t, β ^ t * c t + e / (1 - β) := by
  rw [← tsum_pow_mul_add hβ0 hβ1 hc]
  exact le_tsum_of_le_add_mul hβ0 hβ1 (M := M + |e|) hu
    (fun t => (abs_add_le _ _).trans (by linarith [hc t])) h

/-- **Discounted sums with a slack, upper bound.** If `c t + β u (t + 1) ≤ u t + e` for all
`t`, then `∑' t, β ^ t * c t ≤ u 0 + e / (1 - β)`. -/
theorem tsum_le_add_of_add_mul_le {β C M e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u c : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ C) (hc : ∀ t, |c t| ≤ M)
    (h : ∀ t, c t + β * u (t + 1) ≤ u t + e) :
    ∑' t, β ^ t * c t ≤ u 0 + e / (1 - β) := by
  have key := tsum_le_of_add_mul_le hβ0 hβ1 (c := fun t => c t + -e) (M := M + |e|) hu
    (fun t => (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hc t]))
    (fun t => by linarith [h t])
  rw [tsum_pow_mul_add hβ0 hβ1 hc, neg_div] at key
  linarith

/-! ### The play and the payoff of a positional choice -/

/-- The vertex reached after `t` moves from `i` when the action `σ j` is taken at every
vertex `j`. -/
def DGame.play (G : DGame ι A) (σ : ι → A) (i : ι) (t : ℕ) : ι :=
  (fun j => G.tgt j (σ j))^[t] i

@[simp] theorem DGame.play_zero (G : DGame ι A) (σ : ι → A) (i : ι) : G.play σ i 0 = i := rfl

/-- The play from `i` after its first move is the play from the vertex that move leads to. -/
theorem DGame.play_succ (G : DGame ι A) (σ : ι → A) (i : ι) (t : ℕ) :
    G.play σ i (t + 1) = G.play σ (G.tgt i (σ i)) t :=
  Function.iterate_succ_apply _ _ _

/-- The play moves along the chosen actions. -/
theorem DGame.play_succ' (G : DGame ι A) (σ : ι → A) (i : ι) (t : ℕ) :
    G.play σ i (t + 1) = G.tgt (G.play σ i t) (σ (G.play σ i t)) :=
  Function.iterate_succ_apply' _ _ _

/-- The discounted payoff, from the start vertex `i`, of the play in which the action `σ j`
is taken at every vertex `j`: `∑' t, β ^ t * r (i_t) (σ i_t)`. -/
noncomputable def DGame.payoff (G : DGame ι A) (β : ℝ) (σ : ι → A) (i : ι) : ℝ :=
  ∑' t, β ^ t * G.r (G.play σ i t) (σ (G.play σ i t))

/-- Every reward collected along a positional play is at most the sum of the absolute
rewards of the chosen actions. -/
theorem DGame.abs_r_le_sum [Fintype ι] (G : DGame ι A) (σ : ι → A) (j : ι) :
    |G.r j (σ j)| ≤ ∑ i, |G.r i (σ i)| :=
  Finset.single_le_sum (f := fun i => |G.r i (σ i)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

/-- Every coordinate of a vector on a finite index set is bounded by the sum of the absolute
values. -/
theorem abs_le_sum_abs [Fintype ι] (x : ι → ℝ) (j : ι) : |x j| ≤ ∑ i, |x i| :=
  Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- **The payoff series converges** on a finite vertex set, for `0 ≤ β < 1`. -/
theorem DGame.summable_payoff [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : ι → A) (i : ι) :
    Summable (fun t => β ^ t * G.r (G.play σ i t) (σ (G.play σ i t))) :=
  summable_pow_mul_of_abs_le hβ0 hβ1 (fun _ => G.abs_r_le_sum σ _)

/-- **The payoff recursion.** The payoff from `i` is the reward of the first move plus `β`
times the payoff from the vertex it leads to. -/
theorem DGame.payoff_step [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : ι → A) (i : ι) :
    G.payoff β σ i = G.r i (σ i) + β * G.payoff β σ (G.tgt i (σ i)) := by
  unfold DGame.payoff
  rw [(G.summable_payoff hβ0 hβ1 σ i).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, DGame.play_zero, DGame.play_succ]
  congr 1
  exact tsum_congr (fun t => by ring)

/-! ### The one-action operator -/

/-- The game in which only the action `σ i` is available at each vertex `i`. -/
def DGame.pin (G : DGame ι A) (σ : ι → A) : DGame ι A where
  act := fun i => {σ i}
  ne := fun i => Finset.singleton_nonempty (σ i)
  r := G.r
  tgt := G.tgt
  isMax := G.isMax

/-- The value operator of the pinned game is the one-action operator of `σ`. -/
theorem DGame.op_pin (G : DGame ι A) (σ : ι → A) (β : ℝ) (x : ι → ℝ) (i : ι) :
    (G.pin σ).op β x i = G.r i (σ i) + β * x (G.tgt i (σ i)) := by
  cases h : G.isMax i <;> simp [DGame.op, DGame.pin, h]

/-- **A vector that the one-action operator does not decrease is below the payoff.** If
`x i ≤ r i (σ i) + β x (tgt i (σ i))` for all `i`, then `x i ≤ payoff β σ i` for all `i`. -/
theorem DGame.le_payoff_of_le [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {σ : ι → A} {x : ι → ℝ} (h : ∀ i, x i ≤ G.r i (σ i) + β * x (G.tgt i (σ i))) (i : ι) :
    x i ≤ G.payoff β σ i :=
  le_tsum_of_le_add_mul hβ0 hβ1 (u := fun t => x (G.play σ i t))
    (fun _ => abs_le_sum_abs x _) (fun _ => G.abs_r_le_sum σ _)
    (fun t => by rw [G.play_succ']; exact h _)

/-- **A vector that the one-action operator does not increase is above the payoff.** If
`r i (σ i) + β x (tgt i (σ i)) ≤ x i` for all `i`, then `payoff β σ i ≤ x i` for all `i`. -/
theorem DGame.payoff_le_of_le [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {σ : ι → A} {x : ι → ℝ} (h : ∀ i, G.r i (σ i) + β * x (G.tgt i (σ i)) ≤ x i) (i : ι) :
    G.payoff β σ i ≤ x i :=
  tsum_le_of_add_mul_le hβ0 hβ1 (u := fun t => x (G.play σ i t))
    (fun _ => abs_le_sum_abs x _) (fun _ => G.abs_r_le_sum σ _)
    (fun t => by rw [G.play_succ']; exact h _)

/-- **The payoff vector is a fixed point of its one-action operator**, for `0 ≤ β < 1` on a
finite vertex set. -/
theorem DGame.op_pin_payoff [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : ι → A) : (G.pin σ).op β (G.payoff β σ) = G.payoff β σ := by
  funext i
  rw [G.op_pin, ← G.payoff_step hβ0 hβ1]

/-- **The payoff vector is the only fixed point of its one-action operator**, for
`0 ≤ β < 1` on a finite vertex set. -/
theorem DGame.eq_payoff_of_op_pin [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {σ : ι → A} {x : ι → ℝ} (hx : (G.pin σ).op β x = x) :
    x = G.payoff β σ := by
  have hx' : ∀ i, G.r i (σ i) + β * x (G.tgt i (σ i)) = x i := fun i => by
    rw [← G.op_pin, hx]
  funext i
  exact le_antisymm (G.le_payoff_of_le hβ0 hβ1 (fun j => (hx' j).ge) i)
    (G.payoff_le_of_le hβ0 hβ1 (fun j => (hx' j).le) i)

end SPLP
