import Mathlib
import SPLP.FullHyp

/-!
# The nested lift for any number of coordinates

`SPLP/ThreeDimNested.lean` lifts a tree on two coordinates to three by a bisection on the third
coordinate in front of every query. This file states the lift for an arbitrary finite set of
coordinates `ι`: a tree whose answers are judged on a set `A` of coordinates becomes a tree
whose answers are judged on `insert j A`.

Everything lives on one index type. Agreement is restricted to a set of coordinates instead of
changing the type:

* `Nested.sur D p s`: the surplus of the slot `s` of the full integer hypothesis `D` at `p`.
* `Nested.ConsOn A D p z`: every slot of a coordinate in `A` that has the largest surplus
  among the slots of `A`, and positive surplus, carries its own sign as label (weak
  convention). `Nested.consOn_univ` identifies `ConsOn univ` with `Full.Cons`.
* `Nested.Above A D θ p`: some slot of `A` has surplus greater than `θ` at `p`.
* `Nested.Ok A D pos θ p z`: `ConsOn A D p z`, and `Above A D θ p` when the flag `pos` holds.
  With `pos = False` this is agreement; with `pos = True`, `θ = 0` it is agreement at a point
  that is not feasible for the slots of `A`.
* `Nested.OnGrid A g x`: the coordinates of `x` in `A` are multiples of `1 / 2 ^ g`.

The lift `Nested.liftAt j g k T` replaces every query `x` of `T` by a bisection of the
coordinate `j` over `c / 2 ^ (g + 1)`, `c ∈ (-2 ^ (k + g + 1), 2 ^ (k + g + 1))`, that reads
only the label of `j` (`k + g + 2` queries on the line through `x`), followed by one query at
the end `t*` that is a multiple of `1 / 2 ^ g`; the answer to that query is passed to `T`.

* `Nested.endpoint`: the integer arithmetic at the end of the bisection (the lemma
  `ThreeDim.endpoint` with `2 ^ (g + 1)` in place of `4`).
* `Nested.inner_step`, `Nested.outer_step`: what one answer of the bisection says, and that
  the labels at `(x, t*)` satisfy `Ok A` when they satisfy `Ok (insert j A)`.
* `Nested.lift_reaches`: **a branch of the lift gives a branch of the lifted tree**: if the
  queries of `T` are on the grid `1 / 2 ^ g` in the coordinates of `A`, `j ∉ A`, and the
  demands of `j` are at most `R ≤ 2 ^ k`, then a branch of `liftAt j g k T` all of whose
  answers satisfy `Ok (insert j A) D pos θ` gives a branch of `T` all of whose answers satisfy
  `Ok A D pos θ`. No assumption on feasibility.
* `Nested.lift_height`: the lift asks `k + g + 3` queries for every query of `T`.
* `Nested.lift_grid`: the queries of the lift are on the grid `1 / 2 ^ (g + 1)` in the
  coordinates of `insert j A`.
-/

namespace SPLP

open Finset

namespace Nested

variable {ι : Type*} [DecidableEq ι]

/-! ### Agreement on a set of coordinates -/

/-- The surplus of the slot `s` of the full integer hypothesis `D` at the point `p`. -/
def sur (D : Slot ι → ℤ) (p : ι → ℝ) (s : Slot ι) : ℝ :=
  (D s : ℝ) - (if s.2 then p s.1 else -p s.1)

/-- Agreement of `D` with the labels `z` at `p`, judged on the slots of the coordinates in `A`
only (weak convention). -/
def ConsOn (A : Finset ι) (D : Slot ι → ℤ) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i ∈ A, ∀ b, (∀ m ∈ A, ∀ c, sur D p (m, c) ≤ sur D p (i, b)) → 0 < sur D p (i, b) → z i = b

/-- Some slot of a coordinate in `A` has surplus greater than `θ` at `p`. -/
def Above (A : Finset ι) (D : Slot ι → ℤ) (θ : ℝ) (p : ι → ℝ) : Prop :=
  ∃ i ∈ A, ∃ b, θ < sur D p (i, b)

/-- Agreement on `A`, together with a slot of `A` of surplus greater than `θ` when the flag
`pos` holds. -/
def Ok (A : Finset ι) (D : Slot ι → ℤ) (pos : Prop) (θ : ℝ) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ConsOn A D p z ∧ (pos → Above A D θ p)

/-- The coordinates of `x` in `A` are multiples of `1 / 2 ^ g`. -/
def OnGrid (A : Finset ι) (g : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i ∈ A, ∃ X : ℤ, (2 : ℝ) ^ g * x i = X

theorem consOn_univ [Fintype ι] [Nonempty ι] (D : Slot ι → ℤ) (p : ι → ℝ) (z : ι → Bool) :
    ConsOn Finset.univ D p z ↔ Full.Cons D p z := by
  have key : ∀ s : Slot ι, (Full.hyp D).surplus TwoDim.icast p s = sur D p s := by
    rintro ⟨i, b⟩
    rw [Full.surplus_hyp]
    rfl
  constructor
  · intro h s _ hmax hpos
    obtain ⟨i, b⟩ := s
    refine h i (Finset.mem_univ _) b (fun m _ c => ?_) ?_
    · rw [← key, ← key]
      exact hmax (m, c) (Finset.mem_univ _)
    · rw [← key]
      exact hpos
  · intro h i _ b hmax hpos
    refine h (i, b) (Finset.mem_univ _) (fun u _ => ?_) ?_
    · rw [key, key]
      exact hmax u.1 (Finset.mem_univ _) u.2
    · rw [key]
      exact hpos

/-! ### The inner bisection -/

/-- Bisection of the integer interval `(lo, lo + 2 ^ n)` on the label of coordinate `j`: ask
at `q c` for the midpoint `c` and keep the upper half when the label is `+`. When the interval
has length one, continue with `cont lo`. -/
def inner {α : Type*} (q : ℤ → ι → ℝ) (j : ι) (cont : ℤ → Strat ι α) : ℕ → ℤ → Strat ι α
  | 0, lo => cont lo
  | n + 1, lo => .ask (q (lo + 2 ^ n))
      (fun z => if z j then inner q j cont n (lo + 2 ^ n) else inner q j cont n lo)

theorem inner_height [Fintype ι] {α : Type*} (q : ℤ → ι → ℝ) (j : ι) (cont : ℤ → Strat ι α)
    (m : ℕ) (hc : ∀ lo, (cont lo).height ≤ m) :
    ∀ n lo, (inner q j cont n lo).height ≤ n + m := by
  intro n
  induction n with
  | zero => intro lo; simpa [inner] using hc lo
  | succ n ih =>
    intro lo
    rw [inner]
    refine (Strat.height_ask_le (m := n + m) fun z => ?_).trans (by omega)
    split_ifs
    · exact ih _
    · exact ih _

omit [DecidableEq ι] in
theorem inner_forall {α : Type*} {P : (ι → ℝ) → Prop} {Q : α → Prop} (q : ℤ → ι → ℝ) (j : ι)
    (cont : ℤ → Strat ι α) (hq : ∀ c, P (q c)) (hc : ∀ lo, (cont lo).Forall P Q) :
    ∀ n lo, (inner q j cont n lo).Forall P Q := by
  intro n
  induction n with
  | zero => intro lo; simpa [inner] using hc lo
  | succ n ih =>
    intro lo
    rw [inner]
    refine .ask (hq _) (fun z => ?_)
    split_ifs
    · exact ih _
    · exact ih _

omit [DecidableEq ι] in
/-- A branch through the inner bisection keeps the statement `L` at the lower end and `H` at
the upper end, and continues into `cont` at the final lower end. -/
theorem inner_reaches {α : Type*} {ok : (ι → ℝ) → (ι → Bool) → Prop}
    (q : ℤ → ι → ℝ) (j : ι) (cont : ℤ → Strat ι α) (L H : ℤ → Prop)
    (hstep : ∀ (c : ℤ) z, ok (q c) z → (z j = true → L c) ∧ (z j = false → H c)) :
    ∀ n lo a, L lo → H (lo + 2 ^ n) → (inner q j cont n lo).Reaches ok a →
      ∃ lo', L lo' ∧ H (lo' + 1) ∧ (cont lo').Reaches ok a := by
  intro n
  induction n with
  | zero =>
    intro lo a hL hH h
    exact ⟨lo, hL, by simpa using hH, by simpa [inner] using h⟩
  | succ n ih =>
    intro lo a hL hH h
    rw [inner] at h
    have hp : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases h with
    | @ask x next z a hok rest =>
      obtain ⟨k1, k2⟩ := hstep _ _ hok
      cases hz : z j
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at rest
        exact ih _ _ hL (k2 hz) rest
      · simp only [hz, ↓reduceIte] at rest
        refine ih _ _ (k1 hz) ?_ rest
        rw [add_assoc, ← hp]
        exact hH

/-! ### Points of the line through a query -/

/-- The point with coordinate `j` equal to `c / 2 ^ (g + 1)` and the other coordinates those of
`x`. -/
noncomputable def line (x : ι → ℝ) (j : ι) (g : ℕ) (c : ℤ) : ι → ℝ :=
  Function.update x j ((c : ℝ) / 2 ^ (g + 1))

theorem sur_line_ne (D : Slot ι → ℤ) (x : ι → ℝ) {j m : ι} (g : ℕ) (c : ℤ) (h : m ≠ j)
    (e : Bool) : sur D (line x j g c) (m, e) = sur D x (m, e) := by
  simp [sur, line, Function.update_of_ne h]

theorem sur_line_true (D : Slot ι → ℤ) (x : ι → ℝ) (j : ι) (g : ℕ) (c : ℤ) :
    sur D (line x j g c) (j, true)
      = ((2 * (2 ^ g * D (j, true)) - c : ℤ) : ℝ) / 2 ^ (g + 1) := by
  simp only [sur, line, Function.update_self, ↓reduceIte]
  push_cast
  field_simp
  ring

theorem sur_line_false (D : Slot ι → ℤ) (x : ι → ℝ) (j : ι) (g : ℕ) (c : ℤ) :
    sur D (line x j g c) (j, false)
      = ((2 * (2 ^ g * D (j, false)) + c : ℤ) : ℝ) / 2 ^ (g + 1) := by
  simp only [sur, line, Function.update_self, Bool.false_eq_true, ↓reduceIte]
  push_cast
  field_simp
  ring

/-- What a label `+` of coordinate `j` at `c / 2 ^ (g + 1)` says: the slot `(j, -)` is not on
top with positive surplus. With `B = 2 ^ (g + 1) * D (j, -)` and `L = 2 ^ (g + 1) * D (j, +)`:
`B + c ≤ 0`, or `B + c` is below `2 ^ (g + 1)` times the surplus of a slot of `A`, or
`B + c < L - c`. -/
def PL (A : Finset ι) (j : ι) (D : Slot ι → ℤ) (x : ι → ℝ) (g : ℕ) (c : ℤ) : Prop :=
  2 * (2 ^ g * D (j, false)) + c ≤ 0 ∨
    (∃ i ∈ A, ∃ b, ((2 * (2 ^ g * D (j, false)) + c : ℤ) : ℝ) < 2 ^ (g + 1) * sur D x (i, b)) ∨
    2 * (2 ^ g * D (j, false)) + c < 2 * (2 ^ g * D (j, true)) - c

/-- What a label `-` of coordinate `j` at `c / 2 ^ (g + 1)` says. -/
def PH (A : Finset ι) (j : ι) (D : Slot ι → ℤ) (x : ι → ℝ) (g : ℕ) (c : ℤ) : Prop :=
  2 * (2 ^ g * D (j, true)) - c ≤ 0 ∨
    (∃ i ∈ A, ∃ b, ((2 * (2 ^ g * D (j, true)) - c : ℤ) : ℝ) < 2 ^ (g + 1) * sur D x (i, b)) ∨
    2 * (2 ^ g * D (j, true)) - c < 2 * (2 ^ g * D (j, false)) + c

/-- **One answer of the inner bisection.** -/
theorem inner_step {A : Finset ι} {j : ι} (hj : j ∉ A) (D : Slot ι → ℤ) (x : ι → ℝ) (g : ℕ)
    (c : ℤ) (z : ι → Bool) (h : ConsOn (insert j A) D (line x j g c) z) :
    (z j = true → PL A j D x g c) ∧ (z j = false → PH A j D x g c) := by
  have hU : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hne : ∀ m ∈ A, m ≠ j := fun m hm hmj => hj (hmj ▸ hm)
  constructor
  · intro hz
    by_contra hn
    unfold PL at hn
    push Not at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have := h j (Finset.mem_insert_self _ _) false (fun m hm e => ?_) ?_
    · simp [hz] at this
    · rw [sur_line_false]
      rcases Finset.mem_insert.1 hm with rfl | hm
      · cases e
        · rw [sur_line_false]
        · rw [sur_line_true]
          gcongr
      · rw [sur_line_ne D x g c (hne m hm), le_div_iff₀ hU, mul_comm]
        exact n2 m hm e
    · rw [sur_line_false]
      have : (0 : ℝ) < ((2 * (2 ^ g * D (j, false)) + c : ℤ) : ℝ) := by exact_mod_cast n1
      positivity
  · intro hz
    by_contra hn
    unfold PH at hn
    push Not at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have := h j (Finset.mem_insert_self _ _) true (fun m hm e => ?_) ?_
    · simp [hz] at this
    · rw [sur_line_true]
      rcases Finset.mem_insert.1 hm with rfl | hm
      · cases e
        · rw [sur_line_false]
          gcongr
        · rw [sur_line_true]
      · rw [sur_line_ne D x g c (hne m hm), le_div_iff₀ hU, mul_comm]
        exact n2 m hm e
    · rw [sur_line_true]
      have : (0 : ℝ) < ((2 * (2 ^ g * D (j, true)) - c : ℤ) : ℝ) := by exact_mod_cast n1
      positivity

/-! ### The end of the bisection -/

/-- The end of the two ends `lo`, `lo + 1` that is even. -/
def tstar (lo : ℤ) : ℤ := if 2 ∣ lo then lo else lo + 1

/-- **The end of the inner bisection**, in integers: `l`, `b` are `2 ^ g` times the two demands
of the coordinate `j` and `K` is `2 ^ g` times the largest surplus of the other coordinates.
At the even end both surpluses of `j` are at most `max K 0` (all times `2 ^ (g + 1)`). -/
theorem endpoint (l b K a : ℤ)
    (hL : 2 * b + a ≤ 0 ∨ 2 * b + a < 2 * K ∨ 2 * b + a < 2 * l - a)
    (hH : 2 * l - (a + 1) ≤ 0 ∨ 2 * l - (a + 1) < 2 * K ∨ 2 * l - (a + 1) < 2 * b + (a + 1)) :
    2 * l - tstar a ≤ max (2 * K) 0 ∧ 2 * b + tstar a ≤ max (2 * K) 0 := by
  unfold tstar
  split_ifs with h <;> omega

/-- The end of the bisection when a slot `(i, b)` of `A` has the largest surplus among the
slots of `A` at the grid point `x`: both surpluses of `j` at `(x, t*)` are at most the larger
of that surplus and `0`. -/
theorem endpoint_top {A : Finset ι} {j : ι} (D : Slot ι → ℤ) (x : ι → ℝ) (g : ℕ)
    (hx : OnGrid A g x) (a : ℤ) (hL : PL A j D x g a) (hH : PH A j D x g (a + 1))
    {i : ι} (hi : i ∈ A) (b : Bool) (hmax : ∀ m ∈ A, ∀ c, sur D x (m, c) ≤ sur D x (i, b))
    (e : Bool) : sur D (line x j g (tstar a)) (j, e) ≤ max (sur D x (i, b)) 0 := by
  have hU : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  obtain ⟨X, hX⟩ := hx i hi
  -- `2 ^ g` times the top surplus is an integer
  obtain ⟨K, hK⟩ : ∃ K : ℤ, (2 : ℝ) ^ g * sur D x (i, b) = K := by
    refine ⟨2 ^ g * D (i, b) - (if b then X else -X), ?_⟩
    cases b <;> simp only [sur, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> linarith
  have hK2 : (2 : ℝ) ^ (g + 1) * sur D x (i, b) = ((2 * K : ℤ) : ℝ) := by
    push_cast
    rw [← hK]
    ring
  have hle : ∀ m ∈ A, ∀ c, (2 : ℝ) ^ (g + 1) * sur D x (m, c) ≤ ((2 * K : ℤ) : ℝ) := by
    intro m hm c
    rw [← hK2]
    exact mul_le_mul_of_nonneg_left (hmax m hm c) hU.le
  have hL' : 2 * (2 ^ g * D (j, false)) + a ≤ 0 ∨ 2 * (2 ^ g * D (j, false)) + a < 2 * K ∨
      2 * (2 ^ g * D (j, false)) + a < 2 * (2 ^ g * D (j, true)) - a := by
    rcases hL with h | ⟨m, hm, c, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by exact_mod_cast lt_of_lt_of_le h (hle m hm c)))
    · exact Or.inr (Or.inr h)
  have hH' : 2 * (2 ^ g * D (j, true)) - (a + 1) ≤ 0 ∨
      2 * (2 ^ g * D (j, true)) - (a + 1) < 2 * K ∨
      2 * (2 ^ g * D (j, true)) - (a + 1) < 2 * (2 ^ g * D (j, false)) + (a + 1) := by
    rcases hH with h | ⟨m, hm, c, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by exact_mod_cast lt_of_lt_of_le h (hle m hm c)))
    · exact Or.inr (Or.inr h)
  obtain ⟨e1, e2⟩ := endpoint _ _ K a hL' hH'
  have hmaxK : ((max (2 * K) 0 : ℤ) : ℝ) / 2 ^ (g + 1) = max (sur D x (i, b)) 0 := by
    have h0 : sur D x (i, b) = ((2 * K : ℤ) : ℝ) / 2 ^ (g + 1) := by
      rw [← hK2]
      field_simp
    rw [h0]
    push_cast
    rw [← max_div_div_right hU.le, zero_div]
  rw [← hmaxK]
  cases e
  · rw [sur_line_false]
    gcongr
  · rw [sur_line_true]
    gcongr

/-- The end of the bisection when `A` is empty: both surpluses of `j` at `t*` are at most
`0`. -/
theorem endpoint_empty {j : ι} (D : Slot ι → ℤ) (x : ι → ℝ) (g : ℕ) (a : ℤ)
    (hL : PL ∅ j D x g a) (hH : PH ∅ j D x g (a + 1)) (e : Bool) :
    sur D (line x j g (tstar a)) (j, e) ≤ 0 := by
  have hL' : 2 * (2 ^ g * D (j, false)) + a ≤ 0 ∨ 2 * (2 ^ g * D (j, false)) + a < 2 * 0 ∨
      2 * (2 ^ g * D (j, false)) + a < 2 * (2 ^ g * D (j, true)) - a := by
    rcases hL with h | ⟨m, hm, -⟩ | h
    · exact Or.inl h
    · exact absurd hm (Finset.notMem_empty m)
    · exact Or.inr (Or.inr h)
  have hH' : 2 * (2 ^ g * D (j, true)) - (a + 1) ≤ 0 ∨
      2 * (2 ^ g * D (j, true)) - (a + 1) < 2 * 0 ∨
      2 * (2 ^ g * D (j, true)) - (a + 1) < 2 * (2 ^ g * D (j, false)) + (a + 1) := by
    rcases hH with h | ⟨m, hm, -⟩ | h
    · exact Or.inl h
    · exact absurd hm (Finset.notMem_empty m)
    · exact Or.inr (Or.inr h)
  obtain ⟨e1, e2⟩ := endpoint _ _ 0 a hL' hH'
  simp only [mul_zero, max_self] at e1 e2
  cases e
  · rw [sur_line_false]
    have : ((2 * (2 ^ g * D (j, false)) + tstar a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast e2
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
  · rw [sur_line_true]
    have : ((2 * (2 ^ g * D (j, true)) - tstar a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast e1
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)

/-- **The outer query.** At `(x, t*)` an answer that satisfies `Ok (insert j A)` satisfies
`Ok A` at `x`. -/
theorem outer_step {A : Finset ι} {j : ι} (hj : j ∉ A) (D : Slot ι → ℤ) (pos : Prop) {θ : ℝ}
    (hθ : 0 ≤ θ) (x : ι → ℝ) (g : ℕ) (hx : OnGrid A g x) (a : ℤ) (hL : PL A j D x g a)
    (hH : PH A j D x g (a + 1)) (z : ι → Bool)
    (h : Ok (insert j A) D pos θ (line x j g (tstar a)) z) : Ok A D pos θ x z := by
  have hne : ∀ m ∈ A, m ≠ j := fun m hm hmj => hj (hmj ▸ hm)
  refine ⟨fun i hi b hmax hpos => ?_, fun hp => ?_⟩
  · refine h.1 i (Finset.mem_insert_of_mem hi) b (fun m hm e => ?_) ?_
    · rw [sur_line_ne D x g _ (hne i hi)]
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact (endpoint_top D x g hx a hL hH hi b hmax e).trans (by rw [max_eq_left hpos.le])
      · rw [sur_line_ne D x g _ (hne m hm)]
        exact hmax m hm e
    · rw [sur_line_ne D x g _ (hne i hi)]
      exact hpos
  · obtain ⟨m, hm, e, hme⟩ := h.2 hp
    rcases Finset.mem_insert.1 hm with rfl | hm
    · rcases A.eq_empty_or_nonempty with rfl | hA
      · exact absurd (endpoint_empty D x g a hL hH e) (not_le.2 (lt_of_le_of_lt hθ hme))
      · obtain ⟨⟨i, b⟩, his, hmax⟩ := Finset.exists_max_image (A ×ˢ (Finset.univ : Finset Bool))
          (fun s => sur D x s) (hA.product Finset.univ_nonempty)
        have hi : i ∈ A := (Finset.mem_product.1 his).1
        have hmax' : ∀ m ∈ A, ∀ c, sur D x (m, c) ≤ sur D x (i, b) := fun m hm c =>
          hmax (m, c) (Finset.mem_product.2 ⟨hm, Finset.mem_univ _⟩)
        have h1 := endpoint_top D x g hx a hL hH hi b hmax' e
        refine ⟨i, hi, b, ?_⟩
        rcases le_max_iff.1 h1 with h2 | h2
        · exact lt_of_lt_of_le hme h2
        · exact absurd h2 (not_le.2 (lt_of_le_of_lt hθ hme))
    · exact ⟨m, hm, e, by rwa [sur_line_ne D x g _ (hne m hm)] at hme⟩

/-! ### The lift -/

/-- Lift a tree to the coordinate `j`: in front of every query `x` run the bisection of the
coordinate `j` along the line through `x` (`k + g + 2` queries), then ask at `(x, t*)` and pass
the answer on. -/
noncomputable def liftAt (j : ι) (g k : ℕ) : Strat ι Unit → Strat ι Unit
  | .done u => .done u
  | .ask x next =>
    inner (line x j g) j
      (fun lo => .ask (line x j g (tstar lo)) (fun z => liftAt j g k (next z)))
      (k + g + 2) (-2 ^ (k + g + 1))

/-- The lift asks `k + g + 3` queries for every query of the tree it lifts. -/
theorem lift_height [Fintype ι] (j : ι) (g k : ℕ) :
    ∀ T : Strat ι Unit, (liftAt j g k T).height ≤ T.height * (k + g + 3) := by
  intro T
  induction T with
  | done a => simp [liftAt, Strat.height]
  | ask x next ih =>
    rw [liftAt]
    have hsup : ∀ z2, (next z2).height ≤ Finset.univ.sup fun z => (next z).height :=
      fun z2 => Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z2)
    refine (inner_height _ _ _
      ((Finset.univ.sup fun z => (next z).height) * (k + g + 3) + 1) (fun lo => ?_)
      _ _).trans ?_
    · refine Strat.height_ask_le fun z => (ih _).trans ?_
      exact Nat.mul_le_mul_right _ (hsup _)
    · simp only [Strat.height]
      ring_nf
      omega

theorem onGrid_line {A : Finset ι} {j : ι} (g : ℕ) {x : ι → ℝ} (hx : OnGrid A g x) (c : ℤ) :
    OnGrid (insert j A) (g + 1) (line x j g c) := by
  intro i hi
  by_cases hij : i = j
  · subst hij
    refine ⟨c, ?_⟩
    simp only [line, Function.update_self]
    field_simp
  · obtain ⟨X, hX⟩ := hx i ((Finset.mem_insert.1 hi).resolve_left hij)
    refine ⟨2 * X, ?_⟩
    simp only [line, Function.update_of_ne hij]
    push_cast
    rw [← hX]
    ring

/-- The queries of the lift are on the grid `1 / 2 ^ (g + 1)` in the coordinates of
`insert j A`. -/
theorem lift_grid {A : Finset ι} (j : ι) (g k : ℕ) :
    ∀ T : Strat ι Unit, T.Forall (OnGrid A g) (fun _ => True) →
      (liftAt j g k T).Forall (OnGrid (insert j A) (g + 1)) (fun _ => True) := by
  intro T
  induction T with
  | done a => intro _; exact .done trivial
  | ask x next ih =>
    intro hF
    rw [Strat.forall_ask_iff] at hF
    rw [liftAt]
    exact inner_forall _ _ _ (fun c => onGrid_line g hF.1 c)
      (fun lo => .ask (onGrid_line g hF.1 _) (fun z => ih z (hF.2 z))) _ _

/-- **A branch of the lift gives a branch of the lifted tree.** Let `D` be a full integer
hypothesis whose two demands on the coordinate `j ∉ A` are at most `R ≤ 2 ^ k`, and `T` a tree
whose queries are on the grid `1 / 2 ^ g` in the coordinates of `A`. If every answer on a
branch of `liftAt j g k T` satisfies `Ok (insert j A) D pos θ`, then every answer on a branch
of `T` with the same result satisfies `Ok A D pos θ`. -/
theorem lift_reaches {A : Finset ι} {j : ι} (hj : j ∉ A) (R k : ℕ) (hR : R ≤ 2 ^ k)
    (D : Slot ι → ℤ) (hD : ∀ e, D (j, e) ≤ R) (pos : Prop) {θ : ℝ} (hθ : 0 ≤ θ) (g : ℕ) :
    ∀ T : Strat ι Unit, T.Forall (OnGrid A g) (fun _ => True) →
      ∀ a, (liftAt j g k T).Reaches (Ok (insert j A) D pos θ) a →
        T.Reaches (Ok A D pos θ) a := by
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp1 : (2 : ℤ) ^ (k + g + 1) = 2 * (2 ^ g * 2 ^ k) := by ring
  have hp2 : (2 : ℤ) ^ (k + g + 2) = 4 * (2 ^ g * 2 ^ k) := by ring
  have hmul : ∀ e, 2 ^ g * D (j, e) ≤ 2 ^ g * (2 : ℤ) ^ k := fun e =>
    mul_le_mul_of_nonneg_left ((hD e).trans hR') (by positivity)
  intro T
  induction T with
  | done u =>
    intro _ a h
    cases h
    exact .done _
  | ask x next ih =>
    intro hF a h
    rw [Strat.forall_ask_iff] at hF
    obtain ⟨hx, hFn⟩ := hF
    rw [liftAt] at h
    have d1 := hmul true
    have d2 := hmul false
    obtain ⟨lo', hL, hH, hc⟩ := inner_reaches (line x j g) j _ (PL A j D x g) (PH A j D x g)
      (fun c z hok => inner_step hj D x g c z hok.1)
      (k + g + 2) (-2 ^ (k + g + 1)) a (Or.inl (by omega)) (Or.inl (by omega)) h
    cases hc with
    | @ask x' next' z a hok rest =>
      exact .ask (outer_step hj D pos hθ x g hx lo' hL hH z hok) (ih _ (hFn _) a rest)

end Nested

end SPLP
