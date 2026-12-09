import Mathlib
import SPLP.ContractionTransfer
import SPLP.TwoDimUniform

/-!
# Two coordinates: sign queries that every algorithm needs on some contraction

A tree `S : Strat (Fin 2) (Fin 2 → ℝ)` is an algorithm that asks, at points of its choice, for
the signs of `f p - p` in both coordinates and returns a point. This file gives maps `f` that
are Lipschitz with a constant below `1` in the max norm on all of `ℝ²` on which a tree with
few queries returns a point far from the fixed point. Centres are the points
`TwoDimSplit.ctr (s, d) = ((s + d) / 2, (s - d) / 2)` for integers `s, d`; two different
centres are at distance at least `1/2`, so "far" is "at distance at least `1/4`": the tree has
not told the centre apart from another one.

* `two_dim_contraction_fails` (**from the lower bound for pinned hypotheses, result 24**): for
  `k ≥ 2` and every tree of height at most `2k + 1` there are `γ` with `0 < γ ≤ 1` and a map
  that is `(1 - γ)`-Lipschitz, with fixed point `v`, `|v i| ≤ 2^k`, on which the tree,
  answered by the strict signs, returns a point at distance at least `1/4` from `v`.
  **`γ` depends on the tree** (`exists_margin`). The proof is the transfer of
  `SPLP/ContractionTransfer.lean` applied to the adversary of `SPLP/TwoDimUniform.lean`
  (`TwoDimSplit.dsurv_dia_even`); one query is lost because a tree for the price search has
  to query the centre itself.
* `two_dim_contraction_fails_uniform` (**a factor fixed in advance**): for every `j`, every
  `γ ≥ 0` with `8 γ 2^j < 1` (for instance `γ = 1 / 2 ^ (j + 4)`) and every tree of height at
  most `2j + 1` there is a map that is `(1 - γ)`-Lipschitz, with fixed point `v`,
  `|v i| ≤ 2^j`, on which the tree, answered by the strict signs, returns a point at distance
  at least `1/4` from `v`. Here the adversary is built for the label rule `RightFor γ` of
  contractions with that factor, which asks more than the pinned rule (`le_of_apart`):
  `TwoDimSplit.GSurv`, `gsurv_step` (a line between two sets of centres still splits them:
  a query whose coordinates have absolute value at most `3 · 2^j` is answered with margin
  `1/2` on one side of the line (`rightFor_two`), and every other query has an answer that
  is right for every centre (`rightFor_far`)), `gsurv_rect` (a rectangle of `2^a` by `2^b`
  centres survives `a + b` queries).

In both statements the map is defined on all of `ℝ²` and need not map a square to itself.

What the statements do not say. They are about trees that see only the signs of `f p - p`,
not the values; the centres lie on a grid, so they bound the number of queries needed to
locate the fixed point within less than `1/4` of the grid spacing `1/2`, not the residual;
and the second statement is for `γ < 1 / (8 · 2^j)` only, so it says nothing about how the
number of queries grows with `1/γ` at a fixed accuracy.
-/

namespace SPLP

open Finset

namespace TwoDimSplit

open DimLogLower MidLower

/-! ### Centres -/

/-- Two centres at distance less than `1/2` coincide. -/
theorem ctr_eq_of_dist_lt (x x' : ℤ × ℤ) (h : dist (ctr x) (ctr x') < 2 * (1 / 4)) :
    ctr x = ctr x' := by
  funext i
  have h1 : |ctr x i - ctr x' i| ≤ dist (ctr x) (ctr x') := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist (ctr x) (ctr x') i
  have h2 : |((dbl x i - dbl x' i : ℤ) : ℝ)| < 1 := by
    have e : ((dbl x i - dbl x' i : ℤ) : ℝ) = 2 * (ctr x i - ctr x' i) := by
      simp only [ctr]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h3 : |dbl x i - dbl x' i| < 1 := by exact_mod_cast h2
  have h4 : dbl x i - dbl x' i = 0 := Int.abs_lt_one_iff.1 h3
  have h5 : dbl x i = dbl x' i := by omega
  simp only [ctr, h5]

/-- The centres of the diamond `|s| + |d| ≤ r` have coordinates of absolute value at most
`r / 2`. -/
theorem abs_ctr_le_of_inDia {r : ℤ} {x : ℤ × ℤ} (hx : InDia r x) (i : Fin 2) :
    |ctr x i| ≤ (r : ℝ) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hd : -r ≤ dbl x i ∧ dbl x i ≤ r := by
    unfold dbl
    split_ifs <;> constructor <;> omega
  have hl : (-(r : ℝ)) ≤ (dbl x i : ℝ) := by exact_mod_cast hd.1
  have hu : (dbl x i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd.2
  simp only [ctr]
  rw [abs_le]
  constructor <;> linarith

/-! ### An adversary for the label rule of contractions with a given factor -/

/-- **An answer with margin is admissible.** If `σ₀ (m₀ - p₀) + σ₁ (m₁ - p₁) ≥ 1/2` and
`γ dist p m < 1/2`, the answer `(σ₀, σ₁)` at `p` is admissible for the centre `m` and the
factor `1 - γ`. -/
theorem rightFor_two {γ : ℝ} (m p : Fin 2 → ℝ) (z : Fin 2 → Bool)
    (h : 1 / 2 ≤ sg (z 0) * (m 0 - p 0) + sg (z 1) * (m 1 - p 1))
    (hγ : γ * dist p m < 1 / 2) : RightFor γ m p z := by
  have a0 := sg_mul_le_abs (z 0) (m 0 - p 0)
  have a1 := sg_mul_le_abs (z 1) (m 1 - p 1)
  have d : ∀ i, |m i - p i| ≤ dist p m := fun i => by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact dist_le_pi_dist p m i
  have d0 := d 0
  have d1 := d 1
  have key : ∀ i, 1 / 2 - dist p m ≤ sg (z i) * (m i - p i) := by
    intro i
    rcases TwoDim.fin2_cases i with rfl | rfl <;> linarith
  intro i
  have hk := key i
  constructor
  · intro hz ha
    unfold Apart at ha
    rw [hz] at hk
    simp only [sg, ite_true, one_mul] at hk
    nlinarith
  · intro hz ha
    unfold Apart at ha
    rw [dist_comm] at ha
    rw [hz] at hk
    simp only [sg, Bool.false_eq_true, ite_false] at hk
    nlinarith

/-- **A query far from all centres has an answer that is right for all of them.** If
`γ ≤ 1/2`, `|m i| ≤ B` for both coordinates and `dist p m > 2 B`, the answer "`+` exactly in
the coordinates with `p i < 0`" at `p` is admissible for the centre `m` and the factor
`1 - γ`. -/
theorem rightFor_far {γ B : ℝ} (hγ : γ ≤ 1 / 2) (m p : Fin 2 → ℝ) (hm : ∀ i, |m i| ≤ B)
    (hfar : 2 * B < dist p m) : RightFor γ m p (fun i => decide (p i < 0)) := by
  have hhalf : 1 / 2 * dist p m ≤ (1 - γ) * dist p m :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  intro i
  have hi := abs_le.1 (hm i)
  constructor
  · intro hz ha
    have hp : p i < 0 := by simpa using hz
    unfold Apart at ha
    linarith [hi.1]
  · intro hz ha
    have hp : ¬ p i < 0 := by simpa using hz
    unfold Apart at ha
    rw [dist_comm] at ha
    linarith [hi.2, not_lt.1 hp]

/-- `GSurv γ α q A`: every decision tree of height at most `q` (with results in `α`) has a
branch on which every answer is admissible, for the factor `1 - γ`, for one centre of `A`. -/
def GSurv (γ : ℝ) (α : Type*) (q : ℕ) (A : Set (ℤ × ℤ)) : Prop :=
  ∀ T : Strat (Fin 2) α, T.height ≤ q →
    ∃ x ∈ A, ∃ r, T.Reaches (fun p z => RightFor γ (ctr x) p z) r

theorem GSurv.mono {γ : ℝ} {α : Type*} {q : ℕ} {A A' : Set (ℤ × ℤ)} (h : GSurv γ α q A)
    (hA : A ⊆ A') : GSurv γ α q A' := fun T hT => by
  obtain ⟨x, hx, r, hr⟩ := h T hT
  exact ⟨x, hA hx, r, hr⟩

theorem gsurv_zero {γ : ℝ} {α : Type*} {A : Set (ℤ × ℤ)} (hA : A.Nonempty) :
    GSurv γ α 0 A := by
  intro T hT
  obtain ⟨x, hx⟩ := hA
  cases T with
  | done r => exact ⟨x, hx, r, .done r⟩
  | ask p next => simp [Strat.height] at hT

/-- **One query.** Let `0 ≤ γ ≤ 1/2`, `8 γ B < 1`, and let the centres of `A₁ ∪ A₂` have
coordinates of absolute value at most `B`. Suppose that for every query `p` some answer `z`
has `σ₀ (m₀ - p₀) + σ₁ (m₁ - p₁) ≥ 1/2` for all centres `m` of `A₁` or for all centres of
`A₂`. If `A₁` and `A₂` survive `q` queries, `A₁ ∪ A₂` survives `q + 1`. -/
theorem gsurv_step {γ B : ℝ} {α : Type*} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hB : 8 * γ * B < 1)
    {q : ℕ} {A₁ A₂ : Set (ℤ × ℤ)} (hbox : ∀ x ∈ A₁ ∪ A₂, ∀ i, |ctr x i| ≤ B)
    (hstep : ∀ p : Fin 2 → ℝ, ∃ z : Fin 2 → Bool,
      (∀ x ∈ A₁, 1 / 2 ≤ sg (z 0) * (ctr x 0 - p 0) + sg (z 1) * (ctr x 1 - p 1)) ∨
      (∀ x ∈ A₂, 1 / 2 ≤ sg (z 0) * (ctr x 0 - p 0) + sg (z 1) * (ctr x 1 - p 1)))
    (h₁ : GSurv γ α q A₁) (h₂ : GSurv γ α q A₂) : GSurv γ α (q + 1) (A₁ ∪ A₂) := by
  intro T hT
  cases T with
  | done r =>
    obtain ⟨x, hx, r', hr⟩ := h₁ (.done r) (by simp [Strat.height])
    exact ⟨x, Or.inl hx, r', hr⟩
  | ask p next =>
    have hnext : ∀ z, (next z).height ≤ q := fun z => by
      have := Strat.height_next_lt p next z
      omega
    by_cases hfar : ∃ j, 3 * B < |p j|
    · obtain ⟨j, hj⟩ := hfar
      obtain ⟨x, hx, r, hr⟩ := h₁ (next (fun i => decide (p i < 0))) (hnext _)
      refine ⟨x, Or.inl hx, r, .ask (rightFor_far hγ _ p (hbox x (Or.inl hx)) ?_) hr⟩
      have h1 : |p j - ctr x j| ≤ dist p (ctr x) := by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist _ _ j
      have h2 := abs_le.1 (hbox x (Or.inl hx) j)
      have h3 := le_abs_self (p j - ctr x j)
      have h4 := neg_abs_le (p j - ctr x j)
      rcases lt_abs.1 hj with h5 | h5 <;> linarith [h2.1, h2.2]
    · simp only [not_exists, not_lt] at hfar
      have hB0 : 0 ≤ B := by
        have h1 := hfar 0
        have h2 := abs_nonneg (p 0)
        linarith
      have hnear : ∀ x ∈ A₁ ∪ A₂, γ * dist p (ctr x) < 1 / 2 := by
        intro x hx
        have hd : dist p (ctr x) ≤ 4 * B := by
          rw [dist_pi_le_iff (by linarith)]
          intro i
          have h1 := abs_le.1 (hfar i)
          have h2 := abs_le.1 (hbox x hx i)
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have := mul_le_mul_of_nonneg_left hd hγ0
        linarith
      obtain ⟨z, hz | hz⟩ := hstep p
      · obtain ⟨x, hx, r, hr⟩ := h₁ (next z) (hnext z)
        exact ⟨x, Or.inl hx, r,
          .ask (rightFor_two _ p z (hz x hx) (hnear x (Or.inl hx))) hr⟩
      · obtain ⟨x, hx, r, hr⟩ := h₂ (next z) (hnext z)
        exact ⟨x, Or.inr hx, r,
          .ask (rightFor_two _ p z (hz x hx) (hnear x (Or.inr hx))) hr⟩

/-- **The split rule for the sum.** `A₁` in `s ≤ c`, `A₂` in `s ≥ c + 1`, both surviving `q`
queries: the union survives `q + 1`. -/
theorem gsurv_split_fst {γ B : ℝ} {α : Type*} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hB : 8 * γ * B < 1) {q : ℕ} {A₁ A₂ : Set (ℤ × ℤ)}
    (hbox : ∀ x ∈ A₁ ∪ A₂, ∀ i, |ctr x i| ≤ B) (c : ℤ) (h₁ : GSurv γ α q A₁)
    (h₂ : GSurv γ α q A₂) (hA₁ : ∀ x ∈ A₁, x.1 ≤ c) (hA₂ : ∀ x ∈ A₂, c + 1 ≤ x.1) :
    GSurv γ α (q + 1) (A₁ ∪ A₂) := by
  refine gsurv_step hγ0 hγ hB hbox (fun p => ?_) h₁ h₂
  by_cases ha : p 0 + p 1 ≤ (c : ℝ) + 1 / 2
  · refine ⟨![true, true], Or.inr fun x hx => ?_⟩
    have h1 : ((c + 1 : ℤ) : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hA₂ x hx
    push_cast at h1
    have h2 := ctr_add x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, ite_true]
    linarith
  · refine ⟨![false, false], Or.inl fun x hx => ?_⟩
    have h1 : (x.1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hA₁ x hx
    have h2 := ctr_add x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false]
    linarith

/-- **The split rule for the difference.** -/
theorem gsurv_split_snd {γ B : ℝ} {α : Type*} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hB : 8 * γ * B < 1) {q : ℕ} {A₁ A₂ : Set (ℤ × ℤ)}
    (hbox : ∀ x ∈ A₁ ∪ A₂, ∀ i, |ctr x i| ≤ B) (c : ℤ) (h₁ : GSurv γ α q A₁)
    (h₂ : GSurv γ α q A₂) (hA₁ : ∀ x ∈ A₁, x.2 ≤ c) (hA₂ : ∀ x ∈ A₂, c + 1 ≤ x.2) :
    GSurv γ α (q + 1) (A₁ ∪ A₂) := by
  refine gsurv_step hγ0 hγ hB hbox (fun p => ?_) h₁ h₂
  by_cases hb : p 0 - p 1 ≤ (c : ℝ) + 1 / 2
  · refine ⟨![true, false], Or.inr fun x hx => ?_⟩
    have h1 : ((c + 1 : ℤ) : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hA₂ x hx
    push_cast at h1
    have h2 := ctr_sub x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false,
      ite_true]
    linarith
  · refine ⟨![false, true], Or.inl fun x hx => ?_⟩
    have h1 : (x.2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hA₁ x hx
    have h2 := ctr_sub x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false,
      ite_true]
    linarith

/-- A column of `2^b` centres inside the box survives `b` queries. -/
theorem gsurv_col {γ B : ℝ} {α : Type*} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hB : 8 * γ * B < 1)
    (b : ℕ) : ∀ p : ℤ × ℤ, (∀ x ∈ Rect p 1 (2 ^ b), ∀ i, |ctr x i| ≤ B) →
      GSurv γ α b (Rect p 1 (2 ^ b)) := by
  induction b with
  | zero => exact fun p _ => gsurv_zero ⟨p, by simp [Rect]⟩
  | succ b ih =>
    intro p hbox
    have hp : (0 : ℤ) < 2 ^ b := by positivity
    have e : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    have hsub : Rect p 1 (2 ^ b) ∪ Rect (p.1, p.2 + 2 ^ b) 1 (2 ^ b)
        ⊆ Rect p 1 (2 ^ (b + 1)) := by
      rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only at h1 h2 h3 h4
        exact ⟨by omega, by omega, by omega, by omega⟩
    have h := gsurv_split_snd (α := α) hγ0 hγ hB (fun x hx => hbox x (hsub hx))
      (p.2 + 2 ^ b - 1)
      (ih p (fun x hx => hbox x (hsub (Or.inl hx))))
      (ih (p.1, p.2 + 2 ^ b) (fun x hx => hbox x (hsub (Or.inr hx))))
      (fun x hx => by obtain ⟨-, -, -, h4⟩ := hx; omega)
      (fun x hx => by obtain ⟨-, -, h3, -⟩ := hx; dsimp only at h3; omega)
    exact h.mono hsub

/-- **A rectangle of `2^a` by `2^b` centres inside the box survives `a + b` queries**, for
the label rule of the factor `1 - γ`, when `0 ≤ γ ≤ 1/2` and `8 γ B < 1`. -/
theorem gsurv_rect {γ B : ℝ} {α : Type*} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hB : 8 * γ * B < 1)
    (a b : ℕ) : ∀ p : ℤ × ℤ, (∀ x ∈ Rect p (2 ^ a) (2 ^ b), ∀ i, |ctr x i| ≤ B) →
      GSurv γ α (a + b) (Rect p (2 ^ a) (2 ^ b)) := by
  induction a with
  | zero =>
    intro p hbox
    rw [Nat.zero_add]
    rw [pow_zero] at hbox ⊢
    exact gsurv_col hγ0 hγ hB b p hbox
  | succ a ih =>
    intro p hbox
    have hp : (0 : ℤ) < 2 ^ a := by positivity
    have e : (2 : ℤ) ^ (a + 1) = 2 * 2 ^ a := by ring
    have hq : a + 1 + b = (a + b) + 1 := by omega
    rw [hq]
    have hsub : Rect p (2 ^ a) (2 ^ b) ∪ Rect (p.1 + 2 ^ a, p.2) (2 ^ a) (2 ^ b)
        ⊆ Rect p (2 ^ (a + 1)) (2 ^ b) := by
      rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only at h1 h2 h3 h4
        exact ⟨by omega, by omega, by omega, by omega⟩
    have h := gsurv_split_fst (α := α) hγ0 hγ hB (fun x hx => hbox x (hsub hx))
      (p.1 + 2 ^ a - 1)
      (ih p (fun x hx => hbox x (hsub (Or.inl hx))))
      (ih (p.1 + 2 ^ a, p.2) (fun x hx => hbox x (hsub (Or.inr hx))))
      (fun x hx => by obtain ⟨-, h2, -, -⟩ := hx; omega)
      (fun x hx => by obtain ⟨h1, -, -, -⟩ := hx; dsimp only at h1; omega)
    exact h.mono hsub

end TwoDimSplit

open TwoDimSplit

/-! ### The two statements -/

/-- **Two coordinates: with at most `2k + 1` sign queries every algorithm fails on some
contraction (factor depending on the algorithm).** Let `k ≥ 2`. For every decision tree `S`
on two coordinates of height at most `2k + 1` whose results are points there are `γ` with
`0 < γ ≤ 1`, a map `f` with `dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max
norm, and a point `v` with `f v = v` and `|v i| ≤ 2 ^ k`, such that `S`, on a branch on which
every query `p` is answered by the strict signs of `f p - p`, returns a point `r` with
`dist r v ≥ 1/4`. -/
theorem two_dim_contraction_fails (k : ℕ) (hk : 2 ≤ k) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 2 * k + 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f v = v ∧ (∀ i, |v i| ≤ 2 ^ k) ∧
      ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ 1 / 4 ≤ dist r v := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ k := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ k = (P : ℤ) := by rw [hP]; push_cast; rfl
  have hP4 : 4 ≤ P := by
    rw [hP]
    exact (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by norm_num) hk)
  have hj := jac_three k
  have hsurv := dsurv_dia_even k (2 * (P : ℤ) - 1) (by omega)
  obtain ⟨γ, g0, g1, v, ⟨x, hx, rfl⟩, f, hf, hv, r, hr, hd⟩ :=
    contraction_fails_of_points {c | ∃ x : ℤ × ℤ, InDia (2 * (P : ℤ) - 1) x ∧ c = ctr x}
      (1 / 4)
      (by
        rintro c ⟨x, -, rfl⟩ c' ⟨x', -, rfl⟩ h
        exact ctr_eq_of_dist_lt x x' h)
      (2 * k + 1)
      (fun T hT => by
        obtain ⟨x, hx, r, hr⟩ := reaches_of_dsurv (2 * k + 2) _ hsurv T hT
        exact ⟨ctr x, ⟨x, hx, rfl⟩, r, hr⟩)
      S hS
  refine ⟨γ, g0, g1, f, ctr x, hf, hv, fun i => ?_, r, hr, hd⟩
  have h1 := abs_ctr_le_of_inDia hx i
  have h2 : ((2 : ℝ) ^ k) = (P : ℝ) := by rw [hP]; push_cast; rfl
  rw [h2]
  push_cast at h1
  linarith

/-- **Two coordinates: with at most `2j + 1` sign queries every algorithm fails on some
contraction with a factor fixed in advance.** Let `γ ≥ 0` with `8 γ 2^j < 1` (for instance
`γ = 1 / 2 ^ (j + 4)`). For every decision tree `S` on two coordinates of height at most
`2j + 1` whose results are points there are a map `f` with
`dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm and a point `v` with
`f v = v` and `|v i| ≤ 2 ^ j`, such that `S`, on a branch on which every query `p` is
answered by the strict signs of `f p - p`, returns a point `r` with `dist r v ≥ 1/4`. -/
theorem two_dim_contraction_fails_uniform (j : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : 8 * γ * 2 ^ j < 1) (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height ≤ 2 * j + 1) :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f v = v ∧ (∀ i, |v i| ≤ 2 ^ j) ∧
      ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ 1 / 4 ≤ dist r v := by
  have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hγ2 : γ ≤ 1 / 2 := by nlinarith
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ j := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ j = (P : ℤ) := by rw [hP]; push_cast; rfl
  have hPr : ((2 : ℝ) ^ j) = (P : ℝ) := by rw [hP]; push_cast; rfl
  have e2 : (2 : ℤ) ^ (j + 1) = 2 * (P : ℤ) := by rw [pow_succ, hPz]; ring
  -- the box
  have hbox : ∀ x ∈ Rect (-(P : ℤ), -(P : ℤ)) (2 ^ (j + 1)) (2 ^ (j + 1)),
      ∀ i, |ctr x i| ≤ (2 : ℝ) ^ j := by
    rintro x ⟨h1, h2, h3, h4⟩ i
    dsimp only at h1 h2 h3 h4
    rw [e2] at h2 h4
    have hd : -(2 * (P : ℤ)) ≤ dbl x i ∧ dbl x i ≤ 2 * (P : ℤ) := by
      unfold dbl
      split_ifs <;> constructor <;> omega
    have hl : (-(2 * (P : ℝ))) ≤ (dbl x i : ℝ) := by exact_mod_cast hd.1
    have hu : (dbl x i : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hd.2
    simp only [ctr]
    rw [hPr, abs_le]
    constructor <;> linarith
  have hsurv := gsurv_rect (α := Fin 2 → ℝ) hγ0 hγ2 hγ (j + 1) (j + 1) _ hbox
  obtain ⟨v, ⟨x, hx, rfl⟩, f, hf, hv, r, hr, hd⟩ :=
    contraction_fails_of_survives (by linarith : γ ≤ 1)
      {c | ∃ x ∈ Rect (-(P : ℤ), -(P : ℤ)) (2 ^ (j + 1)) (2 ^ (j + 1)), c = ctr x} (1 / 4)
      (by
        rintro c ⟨x, -, rfl⟩ c' ⟨x', -, rfl⟩ h
        exact ctr_eq_of_dist_lt x x' h)
      (2 * j + 1)
      (fun T hT => by
        obtain ⟨x, hx, r, hr⟩ := hsurv T (by omega)
        exact ⟨ctr x, ⟨x, hx, rfl⟩, r, hr⟩)
      S hS
  exact ⟨f, ctr x, hf, hv, hbox x hx, r, hr, hd⟩

/-- `two_dim_contraction_fails_uniform` for `γ = 1 / 2 ^ (j + 4)`. -/
theorem two_dim_contraction_fails_pow (j : ℕ) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 2 * j + 1) :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - 1 / 2 ^ (j + 4)) * dist x y) ∧ f v = v ∧
      (∀ i, |v i| ≤ 2 ^ j) ∧
      ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ 1 / 4 ≤ dist r v := by
  refine two_dim_contraction_fails_uniform j (by positivity) ?_ S hS
  have h : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_add]
  field_simp
  norm_num

end SPLP
