import Mathlib
import SPLP.Contraction

/-!
# Contractions of the cube `[-1, 1]^ι`: clipping, the fixed point, nonexpansive maps

The preprint's Theorem 8 is about a self-map `f` of the cube `C = [-1, 1]^n` that is
`(1 - γ)`-Lipschitz in max norm **on `C`**. Its proof extends `f` to `ℝ^n` by clipping every
input coordinate to `[-1, 1]`. This file does that step and the last paragraph of the proof
(nonexpansive maps). The cube is written `∀ i, |x i| ≤ 1`.

* `clip x`: every coordinate clipped to `[-1, 1]`. `abs_clip_le`, `clip_eq_self`,
  `dist_clip_le` (clipping is nonexpansive in max norm).
* `exists_unique_fixedPoint_cube`: a self-map of the cube that is `(1 - γ)`-Lipschitz on it,
  `0 < γ ≤ 1`, has exactly one fixed point in the cube (Banach's theorem for `f ∘ clip`).
* `signLabel_clip_of_rounded`: the preprint's label procedure (clip, round to within `δ / 2`,
  ask the oracle with error `δ`, subtract the original point) gives sign labels of `f ∘ clip`
  with threshold `3 δ / 2`.
* `contractsTo_clip`: `f ∘ clip` contracts towards a fixed point `v` of `f` in the cube with
  factor `1 - γ`, on all of `ι → ℝ`.
* `contraction_cube_of_strategy`: the main theorem of `SPLP/Contraction.lean` for such an `f`.
  The label at the price vector `p` is a sign label of `y ↦ f (clip y)` at `y = δ p` (clip,
  evaluate, subtract the original point: the preprint's procedure), and the conclusion is
  about the clipped result: `dist (clip (δ • x)) v < ε / 2 + δ`.
* `residual_of_strategy`: for a **nonexpansive** self-map `f` of the cube and `0 < θ ≤ 1`,
  running the search on `(1 - θ) f` gives a point `y = clip (δ • x)` of the cube with residual
  `dist y (f y) < 2 (ε / 2 + δ) + θ`.
-/

namespace SPLP

variable {ι : Type*}

/-- Clip every coordinate to `[-1, 1]`. -/
noncomputable def clip (x : ι → ℝ) : ι → ℝ := fun i => max (-1) (min 1 (x i))

theorem abs_clip_le (x : ι → ℝ) (i : ι) : |clip x i| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq_self {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) : clip x = x := by
  funext i
  have h := abs_le.1 (hx i)
  simp only [clip]
  rw [min_eq_right h.2, max_eq_right h.1]

/-- Clipping is nonexpansive in max norm. -/
theorem dist_clip_le [Fintype ι] (x y : ι → ℝ) : dist (clip x) (clip y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have h : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  rw [abs_le] at h
  rw [Real.dist_eq, abs_le]
  simp only [clip, max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- **The fixed point.** A self-map of the cube `[-1, 1]^ι` that is `(1 - γ)`-Lipschitz in
max norm on the cube, `0 < γ ≤ 1`, has exactly one fixed point in the cube. -/
theorem exists_unique_fixedPoint_cube [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hmaps : ∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1)
    (hlip : ∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      dist (f x) (f y) ≤ (1 - γ) * dist x y) :
    ∃! v : ι → ℝ, (∀ i, |v i| ≤ 1) ∧ f v = v := by
  have hK0 : (0 : ℝ) ≤ 1 - γ := by linarith
  have hc : ContractingWith (Real.toNNReal (1 - γ)) (fun x => f (clip x)) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    · rw [Real.toNNReal_lt_one]
      linarith
    · rw [Real.coe_toNNReal _ hK0]
      exact (hlip _ _ (abs_clip_le x) (abs_clip_le y)).trans
        (mul_le_mul_of_nonneg_left (dist_clip_le x y) hK0)
  have hfix : f (clip (ContractingWith.fixedPoint _ hc)) = ContractingWith.fixedPoint _ hc :=
    hc.fixedPoint_isFixedPt
  set v := ContractingWith.fixedPoint _ hc with hvdef
  have hv : ∀ i, |v i| ≤ 1 := by
    intro i
    rw [← hfix]
    exact hmaps _ (abs_clip_le v) i
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · have h := hfix
    rwa [clip_eq_self hv] at h
  · rintro w ⟨hw, hfw⟩
    refine hc.fixedPoint_unique ?_
    show f (clip w) = w
    rw [clip_eq_self hw, hfw]

/-- For a map that is `(1 - γ)`-Lipschitz on the cube, `γ ≤ 1`, with a fixed point `v` in the
cube, the clipped map `x ↦ f (clip x)` contracts towards `v` on all of `ι → ℝ`. -/
theorem contractsTo_clip [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ1 : γ ≤ 1)
    (hlip : ∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      dist (f x) (f y) ≤ (1 - γ) * dist x y)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (hfix : f v = v) :
    ∀ x, dist (f (clip x)) v ≤ (1 - γ) * dist x v := by
  intro x
  have h1 := hlip (clip x) v (abs_clip_le x) hv
  have h2 := dist_clip_le x v
  rw [clip_eq_self hv] at h2
  rw [hfix] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- **The preprint's label procedure on the cube.** Let `f` be nonexpansive in max norm on the
cube. Clip `x`, round the clipped point to a point `q` of the cube within `δ / 2`, obtain an
answer `o` within `δ` of `f q`, and report the signs of `o - x` (the original point; ties
arbitrary). The result is a sign label of `y ↦ f (clip y)` at `x` with threshold `3 δ / 2`. -/
theorem signLabel_clip_of_rounded [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    (hlip : ∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y)
    {δ : ℝ} {x q o : ι → ℝ} {z : ι → Bool} (hqc : ∀ i, |q i| ≤ 1)
    (hq : dist q (clip x) ≤ δ / 2) (ho : dist o (f q) ≤ δ)
    (hz : ∀ i, (x i < o i → z i = true) ∧ (o i < x i → z i = false)) :
    SignLabel (fun y => f (clip y)) (3 * δ / 2) x z := by
  refine signLabel_of_near ?_ hz
  have h1 := dist_triangle o (f q) (f (clip x))
  have h2 := hlip q (clip x) hqc (abs_clip_le x)
  linarith

/-- **The main theorem on the cube.** Let `f` be `(1 - γ)`-Lipschitz in max norm on the cube
`[-1, 1]^ι`, `0 ≤ γ ≤ 1`, with a fixed point `v` in the cube, and let `ε ≥ 0`, `δ > 0`, `R`,
`η` satisfy `1 + ε/2 ≤ δ R` and `η + (1 - γ) δ < γ ε / 2`. Let `S` be a strategy correct for
demands in `[-R, R]` (weak convention). If `x` is a result of `S` on a branch on which every
answer `z` to a query `p` is a vector of signs of `f (clip (δ p)) - δ p`, correct on the
coordinates where this difference exceeds `η` in absolute value, then the clipped point
`clip (δ • x)` satisfies `dist (clip (δ • x)) v < ε / 2 + δ`. -/
theorem contraction_cube_of_strategy [Fintype ι] [Nonempty ι] (R : ℕ) {γ ε δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (hfix : f v = v)
    (hlip : ∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      dist (f x) (f y) ≤ (1 - γ) * dist x y)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ}
    (hx : S.Reaches (fun p z => SignLabel (fun y => f (clip y)) η (δ • p) z) x) :
    dist (clip (δ • x)) v < ε / 2 + δ := by
  have h := contraction_of_strategy_pos R hγ0 hγ1 hε hδ hR hη hv
    (contractsTo_clip hγ1 hlip hv hfix) S hS hx
  have h2 := dist_clip_le (δ • x) v
  rw [clip_eq_self hv] at h2
  exact lt_of_le_of_lt h2 h

/-- **Nonexpansive maps: a small residual.** Let `f` be a nonexpansive self-map of the cube
`[-1, 1]^ι` in max norm, `0 < θ ≤ 1`, and let `ε ≥ 0`, `δ > 0`, `R`, `η` satisfy
`1 + ε/2 ≤ δ R` and `η + (1 - θ) δ < θ ε / 2`. Let `S` be a strategy correct for demands in
`[-R, R]` (weak convention). If `x` is a result of `S` on a branch on which every answer `z`
to a query `p` is a vector of signs of `(1 - θ) f (clip (δ p)) - δ p`, correct on the
coordinates where this difference exceeds `η` in absolute value, then the point
`y = clip (δ • x)` of the cube has `dist y (f y) < 2 (ε / 2 + δ) + θ`. -/
theorem residual_of_strategy [Fintype ι] [Nonempty ι] (R : ℕ) {θ ε δ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - θ) * δ < θ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : ∀ x, (∀ i, |x i| ≤ 1) → ∀ i, |f x i| ≤ 1)
    (hlip : ∀ x y, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → dist (f x) (f y) ≤ dist x y)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ}
    (hx : S.Reaches
      (fun p z => SignLabel (fun y => (1 - θ) • f (clip y)) η (δ • p) z) x) :
    dist (clip (δ • x)) (f (clip (δ • x))) < 2 * (ε / 2 + δ) + θ := by
  have hθ' : (0 : ℝ) ≤ 1 - θ := by linarith
  -- the contraction `g = (1 - θ) f`
  have gmaps : ∀ y, (∀ i, |y i| ≤ 1) → ∀ i, |((1 - θ) • f y) i| ≤ 1 := by
    intro y hy i
    have h := hmaps y hy i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ']
    nlinarith [abs_nonneg (f y i)]
  have glip : ∀ y y', (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
      dist ((1 - θ) • f y) ((1 - θ) • f y') ≤ (1 - θ) * dist y y' := by
    intro y y' hy hy'
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hθ']
    exact mul_le_mul_of_nonneg_left (hlip y y' hy hy') hθ'
  obtain ⟨w, ⟨hw, hgw⟩, -⟩ :=
    exists_unique_fixedPoint_cube (f := fun y => (1 - θ) • f y) hθ0 hθ1 gmaps glip
  have hmain := contraction_cube_of_strategy (f := fun y => (1 - θ) • f y) R hθ0.le hθ1 hε hδ
    hR hη hw hgw glip S hS hx
  set y := clip (δ • x) with hy
  have hycube : ∀ i, |y i| ≤ 1 := abs_clip_le _
  -- the residual at the fixed point of `g`
  have hres : dist w (f w) ≤ θ := by
    rw [dist_pi_le_iff hθ0.le]
    intro i
    have h1 : w i = (1 - θ) * f w i := by
      have := congrFun hgw i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    have h2 := hmaps w hw i
    rw [Real.dist_eq, h1]
    have e : (1 - θ) * f w i - f w i = -(θ * f w i) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hθ0]
    nlinarith [abs_nonneg (f w i)]
  have h1 := dist_triangle y w (f y)
  have h2 := dist_triangle w (f w) (f y)
  have h3 := hlip w y hw hycube
  rw [dist_comm w y] at h3
  linarith

end SPLP
