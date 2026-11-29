import Mathlib
import SPLP.SidesSearch

/-!
# Contractions in max norm: any price search finds an approximate fixed point

Section 8 of the preprint ("Contractions in max norm", Theorem 8) reduces the approximation of
the fixed point `v` of a max-norm contraction `f` to the price problem of its Theorem 2: at a
price vector `p` the point is `x = δ p`, and the label vector is the vector of signs of
`f x - x`. This file proves that reduction in the abstract query model of this library, for
an arbitrary strategy (`Strat`, `SPLP/Strategy.lean`) that is correct for integer demands in
`[-R, R]`. The metric on `ι → ℝ` is Mathlib's, which is the max norm.

## What is assumed about `f`

Only contraction **towards the point `v`**: `dist (f x) v ≤ (1 - γ) * dist x v` for all `x`,
with `0 ≤ γ ≤ 1`. A `(1 - γ)`-Lipschitz map with fixed point `v` satisfies this
(`contractsTo_of_lipschitz`), and so does `f ∘ clip` for a map that is `(1 - γ)`-Lipschitz on
the cube `[-1, 1]^ι` only (`SPLP/ContractionCube.lean`).

## What is assumed about the labels

`SignLabel f η x z`: for every coordinate `i`, `z i = true` if `f x i - x i > η` and
`z i = false` if `f x i - x i < -η`; nothing is required when `|f x i - x i| ≤ η`. This is the
only way the inexact oracle enters. `signLabel_of_approx`: the exact signs of `g x - x` for any
`g x` with `dist (g x) (f x) ≤ η` are such labels (ties broken arbitrarily).
`signLabel_of_rounded`: so are the signs of `o - x` when `o` is within `δ` of `f q` and `q` is
within `δ / 2` of `x`, with `η = 3 δ / 2`, for a nonexpansive `f` (the preprint's procedure:
round the input, ask the oracle, subtract the original point). Bits are not modelled.

## Results

* `fixHyp R ε δ v`: the hypothesis of the preprint's proof. Both slots at every coordinate,
  demand `⌊(h v_i - ε/2) / δ⌋` on the slot `(i, h)` (clipped to `[-R, R]`, which does nothing
  when `|v i| ≤ 1` and `1 + ε/2 ≤ δ R`: `intVal_fixHyp`).
* `fixHyp_consistentAt` (core lemma): if `η + (1 - γ) δ < γ ε / 2`, the hypothesis is
  consistent, in the preprint's sense `Hyp.ConsistentAt` (labels constrained when the maximum
  surplus is `≥ 0`), with every `SignLabel` vector at every price vector. Hence also in the
  weak sense `Hyp.ConsistentAtPos` (`fixHyp_consistentAtPos`).
* `dist_lt_of_meets_fixHyp`: at a price vector `x` that meets all demands of the hypothesis,
  `dist (δ • x) v < ε / 2 + δ`.
* `contraction_of_strategy` (main theorem), `contraction_of_strategy_pos`: for a strategy `S`
  correct for demands in `[-R, R]` (the conclusion of `halving_strategy_intVal`, in either
  convention), every result `x` of a branch all of whose answers are `SignLabel` vectors has
  `dist (δ • x) v < ε / 2 + δ`. `contraction_of_strategy_trace`: the branch has at most
  `S.height` queries.
* `signRule g δ`, `contraction_run`: following `S` with the labels `signRule g δ p` (the signs
  of `g (δ p) - δ p`, one evaluation of `g` for each query) for any `g` with
  `dist (g x) (f x) ≤ η` gives a branch with at most `S.height` queries whose result has
  `dist (δ • x) v < ε / 2 + δ`.

## What this does not say

Counts are numbers of label vectors, each obtained from one (inexact) evaluation of `f`.
Nothing is said about the cost of computing the next query, about bit lengths, or about
rounding the query points to a grid beyond `signLabel_of_rounded`.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-! ### Labels from an inexact evaluation -/

/-- `z` is a vector of signs of `f x - x`, correct on every coordinate where the movement
exceeds `η`: `true` if `f x i - x i > η`, `false` if `f x i - x i < -η`, arbitrary
otherwise. -/
def SignLabel (f : (ι → ℝ) → (ι → ℝ)) (η : ℝ) (x : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, (η < f x i - x i → z i = true) ∧ (f x i - x i < -η → z i = false)

/-- A sign label reports the sign `h` on every coordinate that moves by more than `η` in the
direction `h`. -/
theorem SignLabel.eq_of_lt {f : (ι → ℝ) → (ι → ℝ)} {η : ℝ} {x : ι → ℝ} {z : ι → Bool}
    (hz : SignLabel f η x z) (i : ι) (h : Bool) (hlt : η < sgn h * (f x i - x i)) :
    z i = h := by
  cases h
  · refine (hz i).2 ?_
    simp only [sgn, Bool.false_eq_true, ite_false] at hlt
    linarith
  · refine (hz i).1 ?_
    simpa [sgn] using hlt

/-- A larger threshold asks less of the labels. -/
theorem SignLabel.mono {f : (ι → ℝ) → (ι → ℝ)} {η η' : ℝ} {x : ι → ℝ} {z : ι → Bool}
    (hz : SignLabel f η x z) (hη : η ≤ η') : SignLabel f η' x z :=
  fun i => ⟨fun h => (hz i).1 (by linarith), fun h => (hz i).2 (by linarith)⟩

/-- **Labels from an approximate value.** If `y` is within `η` of `f x` in max norm, any
vector of signs of `y - x` (ties arbitrary) is a sign label of `f` at `x` with threshold
`η`. -/
theorem signLabel_of_near [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {η : ℝ} {x y : ι → ℝ}
    {z : ι → Bool} (hy : dist y (f x) ≤ η)
    (hz : ∀ i, (x i < y i → z i = true) ∧ (y i < x i → z i = false)) :
    SignLabel f η x z := by
  intro i
  have h1 : |y i - f x i| ≤ η := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y (f x) i).trans hy
  rw [abs_le] at h1
  exact ⟨fun h => (hz i).1 (by linarith), fun h => (hz i).2 (by linarith)⟩

/-- **Labels from an approximate map.** If `g x` is within `η` of `f x`, the exact sign labels
of `g` at `x` are sign labels of `f` at `x` with threshold `η`. -/
theorem signLabel_of_approx [Fintype ι] {f g : (ι → ℝ) → (ι → ℝ)} {η : ℝ} {x : ι → ℝ}
    {z : ι → Bool} (hg : dist (g x) (f x) ≤ η) (hz : SignLabel g 0 x z) :
    SignLabel f η x z :=
  signLabel_of_near hg
    (fun i => ⟨fun h => (hz i).1 (by linarith), fun h => (hz i).2 (by linarith)⟩)

/-- **The preprint's label procedure.** Let `f` be nonexpansive in max norm. Round `x` to a
point `q` within `δ / 2`, obtain an answer `o` within `δ` of `f q`, and report the signs of
`o - x` (ties arbitrary). The result is a sign label of `f` at `x` with threshold
`3 δ / 2`. -/
theorem signLabel_of_rounded [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) {δ : ℝ} {x q o : ι → ℝ} {z : ι → Bool}
    (hq : dist q x ≤ δ / 2) (ho : dist o (f q) ≤ δ)
    (hz : ∀ i, (x i < o i → z i = true) ∧ (o i < x i → z i = false)) :
    SignLabel f (3 * δ / 2) x z := by
  refine signLabel_of_near ?_ hz
  have h1 := dist_triangle o (f q) (f x)
  have h2 := hf q x
  linarith

/-- The labels computed from the map `g` at the price vector `p` with scale `δ`: on every
coordinate, whether `g (δ p) i > δ p i`. -/
noncomputable def signRule (g : (ι → ℝ) → (ι → ℝ)) (δ : ℝ) (p : ι → ℝ) : ι → Bool :=
  fun i => decide ((δ • p) i < g (δ • p) i)

theorem signRule_signLabel (g : (ι → ℝ) → (ι → ℝ)) (δ : ℝ) (p : ι → ℝ) :
    SignLabel g 0 (δ • p) (signRule g δ p) := by
  intro i
  constructor
  · intro h
    simp only [signRule, decide_eq_true_eq]
    linarith
  · intro h
    simp only [signRule, decide_eq_false_iff_not, not_lt]
    linarith

/-! ### Contraction towards a point -/

/-- A map that is `(1 - γ)`-Lipschitz in max norm contracts towards its fixed point. -/
theorem contractsTo_of_lipschitz [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {v : ι → ℝ} (hv : f v = v) :
    ∀ x, dist (f x) v ≤ (1 - γ) * dist x v := by
  intro x
  have h := hf x v
  rwa [hv] at h

/-! ### The hypothesis defined by the fixed point -/

/-- The demand of the preprint's proof on the slot `s = (i, h)`: `⌊(h v_i - ε/2) / δ⌋`. -/
noncomputable def fixDemand (ε δ : ℝ) (v : ι → ℝ) (s : Slot ι) : ℤ :=
  ⌊(sp v s - ε / 2) / δ⌋

/-- The hypothesis defined by the point `v`: both slots at every coordinate, with the demands
`fixDemand`, clipped to `[-R, R]`. -/
noncomputable def fixHyp [Fintype ι] [Nonempty ι] (R : ℕ) (ε δ : ℝ) (v : ι → ℝ) :
    Hyp ι (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => clipFin R (fixDemand ε δ v s)

theorem abs_sp_le {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (s : Slot ι) : |sp v s| ≤ 1 := by
  obtain ⟨i, h⟩ := s
  have := hv i
  cases h <;> simpa [sp, sgn] using this

/-- **The demands lie in `[-R, R]`** when `|v i| ≤ 1` for all `i` and `1 + ε/2 ≤ δ R`: the
clipping in `fixHyp` does nothing. -/
theorem intVal_fixHyp [Fintype ι] [Nonempty ι] (R : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR : 1 + ε / 2 ≤ δ * R) {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (s : Slot ι) :
    intVal R ((fixHyp R ε δ v).a s) = fixDemand ε δ v s := by
  have hs := abs_le.1 (abs_sp_le hv s)
  have hlo : (-(R : ℤ)) ≤ fixDemand ε δ v s := by
    rw [fixDemand, Int.le_floor, le_div_iff₀ hδ]
    push_cast
    nlinarith [hs.1]
  have hhi : fixDemand ε δ v s ≤ (R : ℤ) := by
    have h1 : ((fixDemand ε δ v s : ℤ) : ℝ) ≤ (sp v s - ε / 2) / δ := Int.floor_le _
    have h2 : (sp v s - ε / 2) / δ ≤ (R : ℝ) := by
      rw [div_le_iff₀ hδ]
      nlinarith [hs.2]
    exact_mod_cast h1.trans h2
  have hlo' : (-(R : ℝ)) ≤ (fixDemand ε δ v s : ℝ) := by exact_mod_cast hlo
  have hhi' : (fixDemand ε δ v s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hhi
  show intVal R (clipFin R (fixDemand ε δ v s)) = _
  rw [intVal_clipFin, min_eq_left hhi', max_eq_left hlo']

theorem sp_smul (δ : ℝ) (p : ι → ℝ) (s : Slot ι) : sp (δ • p) s = δ * sp p s := by
  simp only [sp, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two bounds of the preprint's proof relating the surplus `d` of a slot at the price
vector `p` to the signed error of `x = δ p`:
`δ d + ε/2 ≤ h (v_i - x_i) < δ d + ε/2 + δ`. -/
theorem fixHyp_surplus_bounds [Fintype ι] [Nonempty ι] (R : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R) {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (p : ι → ℝ)
    (s : Slot ι) :
    δ * (fixHyp R ε δ v).surplus (intVal R) p s + ε / 2 ≤ sp v s - sp (δ • p) s ∧
      sp v s - sp (δ • p) s < δ * (fixHyp R ε δ v).surplus (intVal R) p s + ε / 2 + δ := by
  have h1 : ((fixDemand ε δ v s : ℤ) : ℝ) ≤ (sp v s - ε / 2) / δ := Int.floor_le _
  have h2 : (sp v s - ε / 2) / δ < ((fixDemand ε δ v s : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at h1
  rw [div_lt_iff₀ hδ] at h2
  simp only [Hyp.surplus, intVal_fixHyp R hε hδ hR hv s, sp_smul]
  constructor <;> nlinarith

/-- The signed error of a slot is at most the max-norm distance. -/
theorem sp_sub_le_dist [Fintype ι] (v x : ι → ℝ) (s : Slot ι) :
    sp v s - sp x s ≤ dist x v := by
  obtain ⟨i, h⟩ := s
  have h1 : |x i - v i| ≤ dist x v := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x v i
  rw [abs_le] at h1
  cases h <;> simp only [sp, sgn, Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- If every signed error is at most `r`, so is the max-norm distance. -/
theorem dist_le_of_sp [Fintype ι] {v x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : Slot ι, sp v s - sp x s ≤ r) : dist x v ≤ r := by
  rw [dist_pi_le_iff hr]
  intro i
  have h1 := h (i, true)
  have h2 := h (i, false)
  simp only [sp, sgn, Bool.false_eq_true, ite_false, ite_true] at h1 h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- If every signed error is less than `r`, so is the max-norm distance. -/
theorem dist_lt_of_sp [Fintype ι] {v x : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s : Slot ι, sp v s - sp x s < r) : dist x v < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  have h1 := h (i, true)
  have h2 := h (i, false)
  simp only [sp, sgn, Bool.false_eq_true, ite_false, ite_true] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### The core lemma -/

/-- **The fixed-point hypothesis agrees with every sign label (preprint's convention).** Let
`f` contract towards `v` with factor `1 - γ`, `0 ≤ γ ≤ 1`, in max norm, let `|v i| ≤ 1` for
all `i`, and let `ε ≥ 0`, `δ > 0`, `R` and `η` satisfy `1 + ε/2 ≤ δ R` and
`η + (1 - γ) δ < γ ε / 2`. Then at every price vector `p`, every vector `z` of signs of
`f (δ p) - δ p` that is correct on the coordinates moving by more than `η` is consistent with
`fixHyp R ε δ v` in the sense of `Hyp.ConsistentAt`: every slot of maximum surplus, when that
maximum is nonnegative, carries its own sign as label. -/
theorem fixHyp_consistentAt [Fintype ι] [Nonempty ι] (R : ℕ) {γ ε δ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (p : ι → ℝ) (z : ι → Bool) (hz : SignLabel f η (δ • p) z) :
    (fixHyp R ε δ v).ConsistentAt (intVal R) p z := by
  intro s _ hmax hnn
  set H := fixHyp R ε δ v with hH
  set x : ι → ℝ := δ • p with hx
  set u : ℝ := sp v s - sp x s with hu
  have hbs := fixHyp_surplus_bounds R hε hδ hR hv p s
  -- `u ≥ ε / 2`
  have hu1 : ε / 2 ≤ u := by
    have : 0 ≤ δ * H.surplus (intVal R) p s := mul_nonneg hδ.le hnn
    linarith [hbs.1]
  -- every signed error is at most `u + δ`
  have hall : ∀ t : Slot ι, sp v t - sp x t ≤ u + δ := by
    intro t
    have hbt := fixHyp_surplus_bounds R hε hδ hR hv p t
    have hle : δ * H.surplus (intVal R) p t ≤ δ * H.surplus (intVal R) p s :=
      mul_le_mul_of_nonneg_left (hmax t (Finset.mem_univ t)) hδ.le
    linarith [hbt.2, hbs.1]
  have hdist : dist x v ≤ u + δ := dist_le_of_sp (by linarith) hall
  -- the movement of the coordinate of `s`
  have hmove : sp (f x) s - sp v s ≥ -((1 - γ) * (u + δ)) := by
    have h1 := sp_sub_le_dist v (f x) s
    have h2 := hf x
    have h3 : (1 - γ) * dist x v ≤ (1 - γ) * (u + δ) :=
      mul_le_mul_of_nonneg_left hdist (by linarith)
    linarith
  have hgu : γ * (ε / 2) ≤ γ * u := mul_le_mul_of_nonneg_left hu1 hγ0
  have hlt : η < sp (f x) s - sp x s := by
    have e : sp (f x) s - sp x s = (sp (f x) s - sp v s) + u := by rw [hu]; ring
    rw [e]
    nlinarith
  obtain ⟨i, h⟩ := s
  refine hz.eq_of_lt i h ?_
  simp only [sp] at hlt
  rw [mul_sub]
  exact hlt

/-- **The same for the weak convention** (`Hyp.ConsistentAtPos`: labels constrained only when
the maximum surplus is positive), which is implied. -/
theorem fixHyp_consistentAtPos [Fintype ι] [Nonempty ι] (R : ℕ) {γ ε δ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (p : ι → ℝ) (z : ι → Bool) (hz : SignLabel f η (δ • p) z) :
    (fixHyp R ε δ v).ConsistentAtPos (intVal R) p z :=
  (fixHyp_consistentAt R hγ0 hγ1 hε hδ hR hη hv hf p z hz).pos

/-- **A price vector that meets the demands is close to `v`.** If `|v i| ≤ 1` for all `i`,
`ε ≥ 0`, `δ > 0`, `1 + ε/2 ≤ δ R`, and `x` meets every demand of `fixHyp R ε δ v`, then
`dist (δ • x) v < ε / 2 + δ` in max norm. -/
theorem dist_lt_of_meets_fixHyp [Fintype ι] [Nonempty ι] (R : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R) {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) {x : ι → ℝ}
    (hx : ∀ s ∈ (fixHyp R ε δ v).S, intVal R ((fixHyp R ε δ v).a s) ≤ sp x s) :
    dist (δ • x) v < ε / 2 + δ := by
  refine dist_lt_of_sp (by linarith) (fun s => ?_)
  have hb := (fixHyp_surplus_bounds R hε hδ hR hv x s).2
  have hs : (fixHyp R ε δ v).surplus (intVal R) x s ≤ 0 := by
    have := hx s (Finset.mem_univ s)
    simp only [Hyp.surplus]
    linarith
  have : δ * (fixHyp R ε δ v).surplus (intVal R) x s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hδ.le hs
  linarith

/-! ### The main theorem -/

/-- **Any price search finds an approximate fixed point of a max-norm contraction
(preprint's convention).** Let `f` contract towards `v` with factor `1 - γ`, `0 ≤ γ ≤ 1`, in
max norm, `|v i| ≤ 1` for all `i`, and let `ε ≥ 0`, `δ > 0`, `R`, `η` satisfy
`1 + ε/2 ≤ δ R` and `η + (1 - γ) δ < γ ε / 2`. Let `S` be a strategy such that every result
reached under answers consistent (`Hyp.ConsistentAt`) with a hypothesis `H` with demand
values in `Fin (2R+1)`, read through `intVal R`, meets all demands of `H`. If `x` is a result
of `S` on a branch on which every answer `z` to a query `p` is a vector of signs of
`f (δ p) - δ p`, correct on the coordinates moving by more than `η`, then
`dist (δ • x) v < ε / 2 + δ`. -/
theorem contraction_of_strategy [Fintype ι] [Nonempty ι] (R : ℕ) {γ ε δ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => SignLabel f η (δ • p) z) x) :
    dist (δ • x) v < ε / 2 + δ :=
  dist_lt_of_meets_fixHyp R hε hδ hR hv
    (hS (fixHyp R ε δ v) x
      (hx.mono (fun p z hz => fixHyp_consistentAt R hγ0 hγ1 hε hδ hR hη hv hf p z hz)))

/-- **The main theorem for a strategy stated with the weak convention.** The same as
`contraction_of_strategy` when the correctness of `S` is known on the larger set of branches
whose answers agree with `H` wherever its maximum surplus is positive
(`Hyp.ConsistentAtPos`); this is the form of `halving_strategy_intVal`. -/
theorem contraction_of_strategy_pos [Fintype ι] [Nonempty ι] (R : ℕ) {γ ε δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 1 + ε / 2 ≤ δ * R)
    (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => SignLabel f η (δ • p) z) x) :
    dist (δ • x) v < ε / 2 + δ :=
  contraction_of_strategy R hγ0 hγ1 hε hδ hR hη hv hf S
    (fun H x h => hS H x (h.mono (fun _ _ hz => hz.pos))) hx

/-- **The main theorem, with the branch written out.** Let `tr` be the list of the queries and
answers of a branch of `S` ending with the result `x`. The branch has at most `S.height`
queries, and if every answer on it is a sign label of `f` at `δ` times its query, then
`dist (δ • x) v < ε / 2 + δ`. -/
theorem contraction_of_strategy_trace [Fintype ι] [Nonempty ι] [DecidableEq ι] (R : ℕ)
    {γ ε δ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR : 1 + ε / 2 ≤ δ * R) (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {tr : List ((ι → ℝ) × (ι → Bool))} {x : ι → ℝ} (ht : S.Trace tr x)
    (hlab : ∀ q ∈ tr, SignLabel f η (δ • q.1) q.2) :
    tr.length ≤ S.height ∧ dist (δ • x) v < ε / 2 + δ :=
  ⟨ht.length_le_height,
    contraction_of_strategy_pos R hγ0 hγ1 hε hδ hR hη hv hf S hS
      (Strat.reaches_iff_trace.2 ⟨tr, ht, hlab⟩)⟩

/-- **Running a price search on an inexact evaluation oracle.** Under the assumptions of
`contraction_of_strategy_pos`, let `g` be any map with `dist (g y) (f y) ≤ η` for all `y`.
Following `S` with the answer `signRule g δ p` to each query `p` (the signs of
`g (δ p) - δ p`: one evaluation of `g` for each query) gives a branch with at most `S.height`
queries, and its result `x` has `dist (δ • x) v < ε / 2 + δ`. -/
theorem contraction_run [Fintype ι] [Nonempty ι] [DecidableEq ι] (R : ℕ)
    {γ ε δ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR : 1 + ε / 2 ≤ δ * R) (hη : η + (1 - γ) * δ < γ * ε / 2)
    {f : (ι → ℝ) → (ι → ℝ)} {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (hf : ∀ x, dist (f x) v ≤ (1 - γ) * dist x v)
    (g : (ι → ℝ) → (ι → ℝ)) (hg : ∀ y, dist (g y) (f y) ≤ η)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) :
    ∃ (tr : List ((ι → ℝ) × (ι → Bool))) (x : ι → ℝ), S.Trace tr x ∧
      (∀ q ∈ tr, q.2 = signRule g δ q.1) ∧ tr.length ≤ S.height ∧
      dist (δ • x) v < ε / 2 + δ := by
  obtain ⟨x, hx⟩ := Strat.exists_reaches_of_rule S (signRule g δ)
  obtain ⟨tr, ht, hrule⟩ := Strat.reaches_iff_trace.1 hx
  refine ⟨tr, x, ht, hrule, ?_⟩
  refine contraction_of_strategy_trace R hγ0 hγ1 hε hδ hR hη hv hf S hS ht ?_
  intro q hq
  rw [hrule q hq]
  exact signLabel_of_approx (hg _) (signRule_signLabel g δ q.1)

end SPLP
