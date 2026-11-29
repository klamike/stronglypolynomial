import Mathlib
import SPLP.ContractionBounds

/-!
# Discounted turn-based games: the value operator is a max-norm contraction

A deterministic turn-based game with discount factor `β`: every vertex `i` belongs to the
maximizer or to the minimizer and has a nonempty finite set of actions; the action `a` at `i`
pays `r i a` and moves to the vertex `tgt i a`. Its value operator is

`(T x) i = max (or min) over the actions a at i of r i a + β x (tgt i a)`.

* `DGame.dist_op_le`: `T` is `β`-Lipschitz in max norm, for `β ≥ 0`.
* `DGame.abs_op_le`: if `0 ≤ β` and `|r i a| ≤ 1 - β` for all actions, `T` maps the cube
  `[-1, 1]^ι` to itself.
* `DGame.exists_unique_fixedPoint`: for `β = 1 - 1 / 2 ^ b` and `|r i a| ≤ 1 / 2 ^ b`, the
  operator has exactly one fixed point, and it lies in the cube.
* `game_value_halving`: so `contraction_halving` applies. There is a strategy with at most
  `2 N (b + k + 8) + 1` queries on every branch such that for every such game on the vertex
  set `ι`, the result `x` of a branch answered by the signs of `T (δ p) - δ p`,
  `δ = 1 / 2 ^ (b + k + 4)`, correct on the coordinates moving by more than `7 δ`, has
  `dist (δ • x) v < 1 / 2 ^ k` for the fixed point `v` of `T`.
* `exGame`, `exGame_bound`: a game on two vertices, one of each player, that satisfies the
  assumptions with `b = 1`.

**Not proved here:** that the fixed point of `T` is the value of the game in the sense of
strategies and plays. The statements are about the operator only. The count is a number of
label vectors, each obtained from one evaluation of `T`; the query points of the halving
strategy are not computed.
-/

namespace SPLP

open Finset

variable {ι A : Type*}

/-- A deterministic turn-based game on the vertex set `ι` with actions drawn from `A`. -/
structure DGame (ι A : Type*) where
  /-- The actions available at a vertex. -/
  act : ι → Finset A
  ne : ∀ i, (act i).Nonempty
  /-- The reward of an action. -/
  r : ι → A → ℝ
  /-- The vertex an action leads to. -/
  tgt : ι → A → ι
  /-- Whether the vertex belongs to the maximizer. -/
  isMax : ι → Bool

/-- The value operator with discount factor `β`. -/
noncomputable def DGame.op (G : DGame ι A) (β : ℝ) (x : ι → ℝ) : ι → ℝ := fun i =>
  if G.isMax i then (G.act i).sup' (G.ne i) (fun a => G.r i a + β * x (G.tgt i a))
  else (G.act i).inf' (G.ne i) (fun a => G.r i a + β * x (G.tgt i a))

theorem sup'_le_sup'_add {s : Finset A} (hs : s.Nonempty) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a ∈ s, f a ≤ g a + c) : s.sup' hs f ≤ s.sup' hs g + c :=
  Finset.sup'_le _ _ (fun a ha => (h a ha).trans (by linarith [Finset.le_sup' g ha]))

theorem inf'_le_inf'_add {s : Finset A} (hs : s.Nonempty) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a ∈ s, f a ≤ g a + c) : s.inf' hs f ≤ s.inf' hs g + c := by
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ (fun a ha => ?_)
  linarith [Finset.inf'_le f ha, h a ha]

/-- **The value operator is `β`-Lipschitz in max norm.** -/
theorem DGame.dist_op_le [Fintype ι] (G : DGame ι A) {β : ℝ} (hβ : 0 ≤ β) (x y : ι → ℝ) :
    dist (G.op β x) (G.op β y) ≤ β * dist x y := by
  rw [dist_pi_le_iff (mul_nonneg hβ dist_nonneg)]
  intro i
  have key : ∀ (u w : ι → ℝ) (a : A),
      G.r i a + β * u (G.tgt i a) ≤ G.r i a + β * w (G.tgt i a) + β * dist u w := by
    intro u w a
    have h : |u (G.tgt i a) - w (G.tgt i a)| ≤ dist u w := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist u w _
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hβ
    linarith
  rw [Real.dist_eq, abs_le]
  simp only [DGame.op]
  split_ifs
  · have h1 := sup'_le_sup'_add (G.ne i) _ _ _ (fun a _ => key x y a)
    have h2 := sup'_le_sup'_add (G.ne i) _ _ _ (fun a _ => key y x a)
    rw [dist_comm y x] at h2
    constructor <;> linarith
  · have h1 := inf'_le_inf'_add (G.ne i) _ _ _ (fun a _ => key x y a)
    have h2 := inf'_le_inf'_add (G.ne i) _ _ _ (fun a _ => key y x a)
    rw [dist_comm y x] at h2
    constructor <;> linarith

/-- **The value operator maps the cube to itself** when `0 ≤ β` and every reward has
`|r i a| ≤ 1 - β`. -/
theorem DGame.abs_op_le (G : DGame ι A) {β : ℝ} (hβ : 0 ≤ β)
    (hr : ∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 - β) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∀ i, |G.op β x i| ≤ 1 := by
  intro i
  have key : ∀ a ∈ G.act i, -1 ≤ G.r i a + β * x (G.tgt i a) ∧
      G.r i a + β * x (G.tgt i a) ≤ 1 := by
    intro a ha
    have h1 := abs_le.1 (hr i a ha)
    have h2 := abs_le.1 (hx (G.tgt i a))
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨a₀, ha₀⟩ := G.ne i
  rw [abs_le]
  simp only [DGame.op]
  split_ifs
  · exact ⟨(key a₀ ha₀).1.trans
        (Finset.le_sup' (fun a => G.r i a + β * x (G.tgt i a)) ha₀),
      Finset.sup'_le _ _ (fun a ha => (key a ha).2)⟩
  · exact ⟨Finset.le_inf' _ _ (fun a ha => (key a ha).1),
      (Finset.inf'_le (fun a => G.r i a + β * x (G.tgt i a)) ha₀).trans (key a₀ ha₀).2⟩

/-- **The fixed point of the value operator.** For the discount factor `1 - 1 / 2 ^ b` and
rewards with `|r i a| ≤ 1 / 2 ^ b`, the value operator has exactly one fixed point, and it
lies in the cube `[-1, 1]^ι`. -/
theorem DGame.exists_unique_fixedPoint [Fintype ι] (G : DGame ι A) (b : ℕ)
    (hr : ∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) :
    ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ G.op (1 - 1 / 2 ^ b) v = v ∧
      ∀ w, G.op (1 - 1 / 2 ^ b) w = w → w = v := by
  have hβ : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by linarith [one_div_two_pow_le_one b]
  have hr' : ∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 - (1 - 1 / 2 ^ b) := by
    intro i a ha
    linarith [hr i a ha]
  obtain ⟨v, ⟨hv, hfix⟩, -⟩ := exists_unique_fixedPoint_cube (one_div_two_pow_pos b)
    (one_div_two_pow_le_one b) (G.abs_op_le hβ hr')
    (fun x y _ _ => G.dist_op_le hβ x y)
  refine ⟨v, hv, hfix, fun w hw => ?_⟩
  have h := G.dist_op_le hβ w v
  rw [hw, hfix] at h
  have hpos := one_div_two_pow_pos b
  have hd : dist w v ≤ 0 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    nlinarith
  exact dist_le_zero.1 hd

/-- **Discounted turn-based games: `2 N (b + k + 8) + 1` label vectors.** There is a strategy
with at most `2 N (b + k + 8) + 1` queries on every branch such that for every deterministic
turn-based game on the vertex set `ι` with discount factor `1 - 1 / 2 ^ b` and rewards with
`|r i a| ≤ 1 / 2 ^ b`, the value operator `T` has a unique fixed point `v`, which lies in the
cube `[-1, 1]^ι`, and, with `δ = 1 / 2 ^ (b + k + 4)`: the result `x` of a branch on which
every answer to a query `p` is a vector of signs of `T (δ p) - δ p`, correct on the
coordinates moving by more than `7 δ`, has `dist (δ • x) v < 1 / 2 ^ k`. -/
theorem game_value_halving.{u} [Fintype ι] [Nonempty ι] [DecidableEq ι] (b k : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (b + k + 8) + 1 ∧
      ∀ (A : Type u) (G : DGame ι A), (∀ i, ∀ a ∈ G.act i, |G.r i a| ≤ 1 / 2 ^ b) →
        ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ G.op (1 - 1 / 2 ^ b) v = v ∧
          (∀ w, G.op (1 - 1 / 2 ^ b) w = w → w = v) ∧
          ∀ x, S.Reaches (fun p z => SignLabel (G.op (1 - 1 / 2 ^ b))
              (7 / 2 ^ (b + k + 4)) ((1 / 2 ^ (b + k + 4) : ℝ) • p) z) x →
            dist ((1 / 2 ^ (b + k + 4) : ℝ) • x) v < 1 / 2 ^ k := by
  obtain ⟨S, hS, hcorr⟩ := contraction_halving (ι := ι) b k
  refine ⟨S, hS, fun A G hr => ?_⟩
  obtain ⟨v, hv, hfix, huniq⟩ := G.exists_unique_fixedPoint b hr
  have hβ : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by linarith [one_div_two_pow_le_one b]
  exact ⟨v, hv, hfix, huniq, hcorr _ v hv
    (contractsTo_of_lipschitz (fun x y => G.dist_op_le hβ x y) hfix)⟩

/-! ### A witness -/

/-- A game on two vertices: vertex `0` belongs to the maximizer, vertex `1` to the minimizer;
at each vertex the action `true` pays `1/2` and leads to vertex `0`, the action `false` pays
`-1/2` and leads to vertex `1`. -/
noncomputable def exGame : DGame (Fin 2) Bool where
  act := fun _ => Finset.univ
  ne := fun _ => Finset.univ_nonempty
  r := fun _ a => if a then 1 / 2 else -1 / 2
  tgt := fun _ a => if a then 0 else 1
  isMax := fun i => decide (i = 0)

/-- The rewards of `exGame` satisfy the assumption of `game_value_halving` with `b = 1`. -/
theorem exGame_bound : ∀ i, ∀ a ∈ exGame.act i, |exGame.r i a| ≤ 1 / 2 ^ 1 := by
  intro i a _
  cases a <;> simp only [exGame, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [abs_le] <;> constructor <;> norm_num

end SPLP
