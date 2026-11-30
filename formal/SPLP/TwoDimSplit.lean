import Mathlib
import SPLP.PlanarSurvive

/-!
# Two coordinates: an adversary that splits a diamond of centres by lines

Two coordinates, integer demands in `[-R, R]`. The lower bounds of `SPLP/PlanarSurvive.lean`
use the pinned hypotheses `x_i ≥ l_i`, `x_i ≤ l_i - 1`, whose centres have half-integer
coordinates. Here the hypotheses `x_i ≥ l_i + 1`, `x_i ≤ l_i - 1` (integer centres) are used as
well. A centre is named by the pair `(s, d)` of the sum and the difference of its two
coordinates: the centre of `(s, d)` is `((s + d) / 2, (s - d) / 2)`, both coordinates integers
when `s + d` is even and half-integers when it is odd. The demands are within `[-R, R]` exactly
when `|s| + |d| ≤ 2R - 1` (`TwoDimSplit.InDia`), a diamond with `(2R - 1)² + (2R)²` points.

* `TwoDimSplit.diaHyp R x`: the hypothesis with centre `x = (s, d)`; it is infeasible
  (`diaHyp_infeasible`) and its demands are the integers `dem x` (`diaHyp_val`).
* `TwoDimSplit.DSurv q A`: the set `A` of pairs `(s, d)` survives `q` queries of the game in
  which a query is a pair of real thresholds `(a, b)` and the answer keeps the pairs with
  `s > a`, with `s < a`, with `d > b` or with `d < b`. These are the four answers at the point
  with sum `a` and difference `b` (`points_two`).
* `TwoDimSplit.dsurv_split_fst`, `dsurv_split_snd`: **the split rule.** If `A₁` lies in
  `s ≤ c` and `A₂` in `s ≥ c + 1` and both survive `q` queries, `A₁ ∪ A₂` survives `q + 1`
  (the threshold `a` of the query is on one side of the line between them, whatever `b` is);
  the same for `d`.
* `TwoDimSplit.GTree`, `GTree.ok`, `GTree.ok_sound`: a binary tree of such splits with one pair
  at each leaf, a Boolean test that it is a correct tree of depth `q` inside a rectangle and a
  diamond, and the proof that the leaves of a tree that passes survive `q` queries.
* `TwoDimSplit.misses_of_dsurv`: if a set of pairs of the diamond `|s| + |d| ≤ 2R - 1`
  survives `q` queries, every decision tree of height at most `q` on two coordinates has a
  branch all of whose answers agree (preprint's convention, hence also the weak one) with a
  hypothesis one of whose demands its result misses.

The instances (exact numbers of queries for `R = 3, 4` and lower bounds for larger `R`) are in
`SPLP/TwoDimExact.lean`.
-/

namespace SPLP

open Finset

namespace TwoDimSplit

open DimLogLower MidLower

/-! ### The hypotheses -/

/-- The diamond `|s| + |d| ≤ r`, written with four linear inequalities. -/
def InDia (r : ℤ) (x : ℤ × ℤ) : Prop :=
  -r ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ r ∧ -r ≤ x.1 - x.2 ∧ x.1 - x.2 ≤ r

instance (r : ℤ) (x : ℤ × ℤ) : Decidable (InDia r x) := by unfold InDia; infer_instance

theorem inDia_iff_abs (r : ℤ) (x : ℤ × ℤ) : InDia r x ↔ |x.1| + |x.2| ≤ r := by
  unfold InDia
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases abs_cases x.1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases x.2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      omega
  · intro h
    have a1 := neg_abs_le x.1
    have a2 := le_abs_self x.1
    have a3 := neg_abs_le x.2
    have a4 := le_abs_self x.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Twice coordinate `i` of the centre named by `x = (s, d)`: `s + d` and `s - d`. -/
def dbl (x : ℤ × ℤ) (i : Fin 2) : ℤ := if i = 0 then x.1 + x.2 else x.1 - x.2

/-- The centre named by `x = (s, d)`. -/
noncomputable def ctr (x : ℤ × ℤ) (i : Fin 2) : ℝ := (dbl x i : ℝ) / 2

/-- Half the width of the gap of the hypothesis: `1` at an integer centre, `1/2` at a
half-integer centre. -/
noncomputable def gap (x : ℤ × ℤ) : ℝ := if (x.1 + x.2) % 2 = 0 then 1 else 1 / 2

/-- The demand on a slot: `gap + centre` on `(i, +)` and `gap - centre` on `(i, -)`, an
integer. -/
def dem (x : ℤ × ℤ) (s : Slot (Fin 2)) : ℤ := (if s.2 then dbl x s.1 else -dbl x s.1) / 2 + 1

/-- The hypothesis with centre `x`: all four slots, demands `dem x`. -/
def diaHyp (R : ℕ) (x : ℤ × ℤ) : Hyp (Fin 2) (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => ⟨(dem x s + R).toNat % (2 * R + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem half_add_one (C : ℤ) :
    ((C / 2 + 1 : ℤ) : ℝ) = (if C % 2 = 0 then (1 : ℝ) else 1 / 2) + (C : ℝ) / 2 := by
  rcases Int.emod_two_eq_zero_or_one C with h | h
  · have e : C = 2 * (C / 2) := by omega
    have e' : (C : ℝ) = 2 * ((C / 2 : ℤ) : ℝ) := by exact_mod_cast e
    simp only [h, ↓reduceIte]
    push_cast
    linarith
  · have e : C = 2 * (C / 2) + 1 := by omega
    have e' : (C : ℝ) = 2 * ((C / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast e
    have hn : ¬ C % 2 = 0 := by omega
    simp only [hn, ↓reduceIte]
    push_cast
    linarith

theorem dbl_parity (x : ℤ × ℤ) (i : Fin 2) : dbl x i % 2 = (x.1 + x.2) % 2 := by
  unfold dbl
  split_ifs <;> omega

theorem dem_true (x : ℤ × ℤ) (i : Fin 2) : (dem x (i, true) : ℝ) = gap x + ctr x i := by
  have h := half_add_one (dbl x i)
  have hp := dbl_parity x i
  simp only [dem, ite_true, gap, ctr]
  rw [h]
  by_cases hc : (x.1 + x.2) % 2 = 0
  · have hc' : dbl x i % 2 = 0 := by omega
    simp only [hc, hc', ↓reduceIte]
  · have hc' : ¬ dbl x i % 2 = 0 := by omega
    simp only [hc, hc', ↓reduceIte]

theorem dem_false (x : ℤ × ℤ) (i : Fin 2) : (dem x (i, false) : ℝ) = gap x - ctr x i := by
  have h := half_add_one (-dbl x i)
  have hp := dbl_parity x i
  simp only [dem, Bool.false_eq_true, ite_false, gap, ctr]
  rw [h]
  push_cast
  by_cases hc : (x.1 + x.2) % 2 = 0
  · have hc' : -dbl x i % 2 = 0 := by omega
    simp only [hc, hc', ↓reduceIte]
    ring
  · have hc' : ¬ -dbl x i % 2 = 0 := by omega
    simp only [hc, hc', ↓reduceIte]
    ring

theorem dem_range (R : ℕ) (x : ℤ × ℤ) (hx : InDia (2 * R - 1) x) (s : Slot (Fin 2)) :
    -(R : ℤ) ≤ dem x s ∧ dem x s ≤ R := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨i, b⟩ := s
  unfold dem dbl
  dsimp only
  split_ifs <;> omega

/-- The demands of `diaHyp R x` are the integers `dem x` when `x` lies in the diamond
`|s| + |d| ≤ 2R - 1`. -/
theorem diaHyp_val (R : ℕ) (x : ℤ × ℤ) (hx : InDia (2 * R - 1) x) (s : Slot (Fin 2)) :
    intVal R ((diaHyp R x).a s) = dem x s := by
  obtain ⟨h1, h2⟩ := dem_range R x hx s
  have hlt : (dem x s + R).toNat < 2 * R + 1 := by omega
  have hc : (((dem x s + R).toNat : ℕ) : ℤ) = dem x s + R := Int.toNat_of_nonneg (by omega)
  have hc' : (((dem x s + R).toNat : ℕ) : ℝ) = (dem x s : ℝ) + R := by exact_mod_cast hc
  simp only [intVal, diaHyp, Nat.mod_eq_of_lt hlt]
  rw [hc']
  ring

theorem gap_pos (x : ℤ × ℤ) : 0 < gap x := by
  unfold gap
  split_ifs <;> norm_num

theorem diaHyp_infeasible (R : ℕ) (x : ℤ × ℤ) (hx : InDia (2 * R - 1) x) :
    ¬ (diaHyp R x).Feasible (intVal R) := by
  intro hfeas
  have h := hfeas 0 (Finset.mem_univ _) (Finset.mem_univ _)
  rw [diaHyp_val R x hx, diaHyp_val R x hx, dem_true, dem_false] at h
  have := gap_pos x
  linarith

/-! ### The four answers at a point -/

/-- **The two questions on two coordinates.** If `σ₀ (m₀ - p₀) + σ₁ (m₁ - p₁) > 0`, the answer
`(σ₀, σ₁)` at `p` is right in the farthest coordinates of the centre `m`. -/
theorem points_two (m p : Fin 2 → ℝ) (z : Fin 2 → Bool)
    (h : 0 < sg (z 0) * (m 0 - p 0) + sg (z 1) * (m 1 - p 1)) : Points m p z := by
  intro i hi
  have a0 := sg_mul_le_abs (z 0) (m 0 - p 0)
  have a1 := sg_mul_le_abs (z 1) (m 1 - p 1)
  rcases TwoDim.fin2_cases i with rfl | rfl
  · refine side_of_sg_pos (z 0) _ _ ?_
    by_contra hc
    have h3 := abs_eq_neg_sg (z 0) _ (not_lt.1 hc)
    have h4 := hi 1
    linarith
  · refine side_of_sg_pos (z 1) _ _ ?_
    by_contra hc
    have h3 := abs_eq_neg_sg (z 1) _ (not_lt.1 hc)
    have h4 := hi 0
    linarith

theorem ctr_add (x : ℤ × ℤ) : ctr x 0 + ctr x 1 = x.1 := by
  simp only [ctr, dbl, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  push_cast
  ring

theorem ctr_sub (x : ℤ × ℤ) : ctr x 0 - ctr x 1 = x.2 := by
  simp only [ctr, dbl, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  push_cast
  ring

/-! ### The game on sums and differences -/

/-- **The game.** `DSurv q A`: the set `A` of pairs `(s, d)` survives `q` queries when a query
is a pair of real thresholds `(a, b)` and an answer keeps pairs with `s > a`, or pairs with
`s < a`, or pairs with `d > b`, or pairs with `d < b`. -/
def DSurv : ℕ → Set (ℤ × ℤ) → Prop
  | 0, A => A.Nonempty
  | q + 1, A => ∀ a b : ℝ, ∃ A' : Set (ℤ × ℤ), A' ⊆ A ∧ DSurv q A' ∧
      ((∀ x ∈ A', a < (x.1 : ℝ)) ∨ (∀ x ∈ A', (x.1 : ℝ) < a) ∨
        (∀ x ∈ A', b < (x.2 : ℝ)) ∨ (∀ x ∈ A', (x.2 : ℝ) < b))

theorem DSurv.nonempty : ∀ {q : ℕ} {A : Set (ℤ × ℤ)}, DSurv q A → A.Nonempty
  | 0, _, h => h
  | _ + 1, _, h => by
    obtain ⟨A', hsub, hs, -⟩ := h 0 0
    exact hs.nonempty.mono hsub

theorem DSurv.mono {q : ℕ} {A B : Set (ℤ × ℤ)} (h : DSurv q A) (hAB : A ⊆ B) : DSurv q B := by
  cases q with
  | zero => exact Set.Nonempty.mono hAB h
  | succ q =>
    intro a b
    obtain ⟨A', hsub, hs, hside⟩ := h a b
    exact ⟨A', hsub.trans hAB, hs, hside⟩

/-- **The split rule for the sum.** `A₁` in `s ≤ c`, `A₂` in `s ≥ c + 1`, both surviving `q`
queries: the union survives `q + 1`. -/
theorem dsurv_split_fst {q : ℕ} {A₁ A₂ : Set (ℤ × ℤ)} (c : ℤ) (h₁ : DSurv q A₁)
    (h₂ : DSurv q A₂) (hA₁ : ∀ x ∈ A₁, x.1 ≤ c) (hA₂ : ∀ x ∈ A₂, c + 1 ≤ x.1) :
    DSurv (q + 1) (A₁ ∪ A₂) := by
  intro a b
  by_cases ha : a < (c : ℝ) + 1
  · refine ⟨A₂, Set.subset_union_right, h₂, Or.inl fun x hx => ?_⟩
    have : ((c + 1 : ℤ) : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hA₂ x hx
    push_cast at this
    linarith
  · refine ⟨A₁, Set.subset_union_left, h₁, Or.inr (Or.inl fun x hx => ?_)⟩
    have : (x.1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hA₁ x hx
    linarith

/-- **The split rule for the difference.** -/
theorem dsurv_split_snd {q : ℕ} {A₁ A₂ : Set (ℤ × ℤ)} (c : ℤ) (h₁ : DSurv q A₁)
    (h₂ : DSurv q A₂) (hA₁ : ∀ x ∈ A₁, x.2 ≤ c) (hA₂ : ∀ x ∈ A₂, c + 1 ≤ x.2) :
    DSurv (q + 1) (A₁ ∪ A₂) := by
  intro a b
  by_cases hb : b < (c : ℝ) + 1
  · refine ⟨A₂, Set.subset_union_right, h₂, Or.inr (Or.inr (Or.inl fun x hx => ?_))⟩
    have : ((c + 1 : ℤ) : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hA₂ x hx
    push_cast at this
    linarith
  · refine ⟨A₁, Set.subset_union_left, h₁, Or.inr (Or.inr (Or.inr fun x hx => ?_))⟩
    have : (x.2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hA₁ x hx
    linarith

/-! ### Trees of splits -/

/-- A tree of splits: a pair at each leaf, a threshold on the sum (`cutS`) or on the
difference (`cutD`) at each inner node, the left subtree on the side `≤ c`. -/
inductive GTree where
  | leaf (s d : ℤ) : GTree
  | cutS (c : ℤ) (l r : GTree) : GTree
  | cutD (c : ℤ) (l r : GTree) : GTree

/-- The pairs at the leaves. -/
def GTree.leaves : GTree → List (ℤ × ℤ)
  | .leaf s d => [(s, d)]
  | .cutS _ l r => l.leaves ++ r.leaves
  | .cutD _ l r => l.leaves ++ r.leaves

/-- The test: every branch has exactly `q` splits, every leaf lies in the diamond of radius
`ρ` and in the rectangle `[s₁, s₂] × [d₁, d₂]`, and a split at `c` passes the rectangle with
`≤ c` to the left subtree and the rectangle with `≥ c + 1` to the right one. -/
def GTree.ok (ρ : ℤ) : ℕ → GTree → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, .leaf s d, s₁, s₂, d₁, d₂ =>
    decide (s₁ ≤ s ∧ s ≤ s₂ ∧ d₁ ≤ d ∧ d ≤ d₂ ∧ InDia ρ (s, d))
  | q + 1, .cutS c l r, s₁, s₂, d₁, d₂ => l.ok ρ q s₁ c d₁ d₂ && r.ok ρ q (c + 1) s₂ d₁ d₂
  | q + 1, .cutD c l r, s₁, s₂, d₁, d₂ => l.ok ρ q s₁ s₂ d₁ c && r.ok ρ q s₁ s₂ (c + 1) d₂
  | _, _, _, _, _, _ => false

/-- **A tree that passes the test is an adversary.** Its leaves survive `q` queries and lie in
the rectangle and in the diamond. -/
theorem GTree.ok_sound (ρ : ℤ) : ∀ (q : ℕ) (t : GTree) (s₁ s₂ d₁ d₂ : ℤ),
    t.ok ρ q s₁ s₂ d₁ d₂ = true →
      DSurv q {x | x ∈ t.leaves} ∧
        ∀ x ∈ t.leaves, s₁ ≤ x.1 ∧ x.1 ≤ s₂ ∧ d₁ ≤ x.2 ∧ x.2 ≤ d₂ ∧ InDia ρ x := by
  intro q
  induction q with
  | zero =>
    intro t s₁ s₂ d₁ d₂ h
    cases t with
    | leaf s d =>
      simp only [GTree.ok, decide_eq_true_eq] at h
      refine ⟨⟨(s, d), by simp [GTree.leaves]⟩, fun x hx => ?_⟩
      simp only [GTree.leaves, List.mem_singleton] at hx
      subst hx
      exact h
    | cutS c l r => simp [GTree.ok] at h
    | cutD c l r => simp [GTree.ok] at h
  | succ q ih =>
    intro t s₁ s₂ d₁ d₂ h
    cases t with
    | leaf s d => simp [GTree.ok] at h
    | cutS c l r =>
      simp only [GTree.ok, Bool.and_eq_true] at h
      obtain ⟨hl, hl'⟩ := ih l _ _ _ _ h.1
      obtain ⟨hr, hr'⟩ := ih r _ _ _ _ h.2
      constructor
      · have hu : {x | x ∈ (GTree.cutS c l r).leaves}
            = {x | x ∈ l.leaves} ∪ {x | x ∈ r.leaves} := by
          ext x
          simp [GTree.leaves]
        rw [hu]
        exact dsurv_split_fst c hl hr (fun x hx => (hl' x hx).2.1) (fun x hx => (hr' x hx).1)
      · obtain ⟨yl, hyl⟩ := hl.nonempty
        obtain ⟨yr, hyr⟩ := hr.nonempty
        have bl := hl' yl hyl
        have br := hr' yr hyr
        intro x hx
        simp only [GTree.leaves, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hl' x hx
          exact ⟨a1, by omega, a3, a4, a5⟩
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hr' x hx
          exact ⟨by omega, a2, a3, a4, a5⟩
    | cutD c l r =>
      simp only [GTree.ok, Bool.and_eq_true] at h
      obtain ⟨hl, hl'⟩ := ih l _ _ _ _ h.1
      obtain ⟨hr, hr'⟩ := ih r _ _ _ _ h.2
      constructor
      · have hu : {x | x ∈ (GTree.cutD c l r).leaves}
            = {x | x ∈ l.leaves} ∪ {x | x ∈ r.leaves} := by
          ext x
          simp [GTree.leaves]
        rw [hu]
        exact dsurv_split_snd c hl hr (fun x hx => (hl' x hx).2.2.2.1)
          (fun x hx => (hr' x hx).2.2.1)
      · obtain ⟨yl, hyl⟩ := hl.nonempty
        obtain ⟨yr, hyr⟩ := hr.nonempty
        have bl := hl' yl hyl
        have br := hr' yr hyr
        intro x hx
        simp only [GTree.leaves, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hl' x hx
          exact ⟨a1, a2, a3, by omega, a5⟩
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hr' x hx
          exact ⟨a1, a2, by omega, a4, a5⟩

/-! ### From the game to decision trees -/

/-- If `A` survives `q` queries of the game, every decision tree of height at most `q` has a
branch on which every answer is right in the farthest coordinates of one centre of `A`. -/
theorem reaches_of_dsurv {α : Type*} : ∀ (q : ℕ) (A : Set (ℤ × ℤ)), DSurv q A →
    ∀ S : Strat (Fin 2) α, S.height ≤ q →
      ∃ x ∈ A, ∃ r, S.Reaches (fun p z => Points (ctr x) p z) r := by
  intro q
  induction q with
  | zero =>
    intro A h S hS
    obtain ⟨x, hx⟩ := h
    cases S with
    | done r => exact ⟨x, hx, r, .done r⟩
    | ask p next => simp [Strat.height] at hS
  | succ q ih =>
    intro A h S hS
    cases S with
    | done r =>
      obtain ⟨x, hx⟩ := h.nonempty
      exact ⟨x, hx, r, .done r⟩
    | ask p next =>
      obtain ⟨A', hsub, hs, hside⟩ := h (p 0 + p 1) (p 0 - p 1)
      have hnext : ∀ z, (next z).height ≤ q := fun z => by
        have := Strat.height_next_lt p next z
        omega
      have key : ∀ z : Fin 2 → Bool,
          (∀ x ∈ A', 0 < sg (z 0) * (ctr x 0 - p 0) + sg (z 1) * (ctr x 1 - p 1)) →
          ∃ x ∈ A, ∃ r, (Strat.ask p next).Reaches (fun p z => Points (ctr x) p z) r := by
        intro z hz
        obtain ⟨x, hx, r, hr⟩ := ih A' hs (next z) (hnext z)
        exact ⟨x, hsub hx, r, .ask (points_two _ _ _ (hz x hx)) hr⟩
      rcases hside with hside | hside | hside | hside
      · refine key ![true, true] fun x hx => ?_
        have h1 := hside x hx
        have h2 := ctr_add x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, ite_true]
        linarith
      · refine key ![false, false] fun x hx => ?_
        have h1 := hside x hx
        have h2 := ctr_add x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false]
        linarith
      · refine key ![true, false] fun x hx => ?_
        have h1 := hside x hx
        have h2 := ctr_sub x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false,
          ite_true]
        linarith
      · refine key ![false, true] fun x hx => ?_
        have h1 := hside x hx
        have h2 := ctr_sub x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg, Bool.false_eq_true, ite_false,
          ite_true]
        linarith

/-- **From the game to the price problem, preprint's convention.** If a set of pairs of the
diamond `|s| + |d| ≤ 2R - 1` survives `q` queries of the game, every decision tree of height at
most `q` on two coordinates has a branch all of whose answers agree, in the convention
`Hyp.ConsistentAt`, with a hypothesis with integer demands in `[-R, R]` one of whose demands
the result of the branch misses. -/
theorem misses_of_dsurv_nonneg (R q : ℕ) (A : Set (ℤ × ℤ))
    (hA : ∀ x ∈ A, InDia (2 * R - 1) x) (h : DSurv q A) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ q) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨c, hc, r, hr⟩ := reaches_of_dsurv q A h S hS
  refine ⟨diaHyp R c, r, Strat.Reaches.weaken (fun p z hp => ?_) hr,
    not_meets_of_infeasible (intVal R) _ (diaHyp_infeasible R c (hA c hc)) r⟩
  exact cons_of_max (intVal R) (diaHyp R c) (ctr c) (gap c)
    (fun i => by rw [diaHyp_val R c (hA c hc), dem_true])
    (fun i => by rw [diaHyp_val R c (hA c hc), dem_false])
    (fun _ => Finset.mem_univ _) p z hp

/-- `misses_of_dsurv_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem misses_of_dsurv (R q : ℕ) (A : Set (ℤ × ℤ))
    (hA : ∀ x ∈ A, InDia (2 * R - 1) x) (h : DSurv q A) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ q) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := misses_of_dsurv_nonneg R q A hA h S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

/-- A tree that passes the test with radius `ρ ≤ 2R - 1` gives the lower bound: every decision
tree of height at most `q` fails (preprint's convention). -/
theorem misses_of_tree_nonneg (R q : ℕ) (ρ : ℤ) (hρ : ρ ≤ 2 * R - 1) (t : GTree)
    (s₁ s₂ d₁ d₂ : ℤ) (ht : t.ok ρ q s₁ s₂ d₁ d₂ = true) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ q) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨hs, hl⟩ := GTree.ok_sound ρ q t s₁ s₂ d₁ d₂ ht
  refine misses_of_dsurv_nonneg R q _ (fun x hx => ?_) hs S hS
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := hl x hx
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- `misses_of_tree_nonneg` in the weak convention. -/
theorem misses_of_tree (R q : ℕ) (ρ : ℤ) (hρ : ρ ≤ 2 * R - 1) (t : GTree)
    (s₁ s₂ d₁ d₂ : ℤ) (ht : t.ok ρ q s₁ s₂ d₁ d₂ = true) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ q) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := misses_of_tree_nonneg R q ρ hρ t s₁ s₂ d₁ d₂ ht S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

end TwoDimSplit

end SPLP
