import Mathlib
import SPLP.FullHyp
import SPLP.TwoDimFast

/-!
# Three coordinates: the two steps of the nested strategy

Preparation for `SPLP/ThreeDimNested.lean`, which lifts the two-coordinate tree
`TwoDim.fastRefuter` to three coordinates by a bisection on the third coordinate in front of
every query. Notation: `i0`, `i1` are the two coordinates of the lifted tree, `j` the third;
`emb i1 j x t` is the point with coordinates `x` on `i0`, `i1` and `t` on `j`.

* `ThreeDim.fastRefuter_half`: every query of `TwoDim.fastRefuter k` has half-integer
  coordinates. So twice the largest surplus `κ` of the slots of `i0`, `i1` at a query `x` is an
  integer (`ThreeDim.Ktop`).
* `ThreeDim.cons_int`: agreement of a full integer hypothesis with a label vector at a point
  with coordinates in `(1/4)ℤ`, in terms of the integers `ThreeDim.sig` (four times the
  surpluses).
* `ThreeDim.inner_step`: a label `+` of `j` at `(x, c / 4)` gives `ThreeDim.PL` (the slot
  `(j, -)` has surplus `≤ 0`, or `< κ`, or less than that of `(j, +)`); a label `-` gives the
  mirror statement `ThreeDim.PH`.
* `ThreeDim.endpoint`: from `PL` at `a / 4` and `PH` at `(a + 1) / 4`, both surpluses of `j` at
  the half-integer one of the two points are at most `max κ 0`. Integer arithmetic.
* `ThreeDim.outer_step`: hence at `(x, t*)` the labels of `i0`, `i1` agree with the restriction
  `ThreeDim.res i0 i1 D` of the hypothesis to these two coordinates.
-/

namespace SPLP

open Finset

namespace ThreeDim

/-! ### The two-coordinate tree asks at half-integer points -/

/-- Both coordinates of the point are half-integers. -/
def HalfPt (x : Fin 2 → ℝ) : Prop := ∃ X0 X1 : ℤ, 2 * x 0 = X0 ∧ 2 * x 1 = X1

theorem bis1_half (q : ℤ → Fin 2 → ℝ) (hq : ∀ c, HalfPt (q c)) (j : Fin 2)
    (cont : Strat (Fin 2) Unit) (hc : cont.Forall HalfPt (fun _ => True)) :
    ∀ n lo, (TwoDim.bis1 q j cont n lo).Forall HalfPt (fun _ => True) := by
  intro n
  induction n with
  | zero => intro lo; simpa [TwoDim.bis1] using hc
  | succ n ih =>
    intro lo
    rw [TwoDim.bis1]
    refine .ask (hq _) (fun z => ?_)
    split_ifs
    · exact ih _
    · exact ih _

theorem qUa_half (a c : ℤ) : HalfPt (TwoDim.qUa a c) :=
  ⟨2 * a + 1 - c, c, by simp only [TwoDim.qUa, TwoDim.pt_zero]; push_cast; ring,
    by simp only [TwoDim.qUa, TwoDim.pt_one]; ring⟩

theorem qUb_half (a c : ℤ) : HalfPt (TwoDim.qUb a c) :=
  ⟨c, 2 * a + 1 - c, by simp only [TwoDim.qUb, TwoDim.pt_zero]; ring,
    by simp only [TwoDim.qUb, TwoDim.pt_one]; push_cast; ring⟩

theorem qVa_half (a c : ℤ) : HalfPt (TwoDim.qVa a c) :=
  ⟨2 * a + 1 + c, c, by simp only [TwoDim.qVa, TwoDim.pt_zero]; push_cast; ring,
    by simp only [TwoDim.qVa, TwoDim.pt_one]; ring⟩

theorem qVb_half (a c : ℤ) : HalfPt (TwoDim.qVb a c) :=
  ⟨c, c - 2 * a - 1, by simp only [TwoDim.qVb, TwoDim.pt_zero]; ring,
    by simp only [TwoDim.qVb, TwoDim.pt_one]; push_cast; ring⟩

theorem fast_half :
    ∀ m nu nv lu lv δ₁ δ₂ σ₁ σ₂, nu + nv = m →
      (TwoDim.fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).Forall HalfPt (fun _ => True) := by
  have hd : (Strat.done () : Strat (Fin 2) Unit).Forall HalfPt (fun _ => True) := .done trivial
  have baseS : ∀ nv lu lv δ₁ δ₂ σ₁ σ₂,
      (TwoDim.fast 0 nv lu lv δ₁ δ₂ σ₁ σ₂).Forall HalfPt (fun _ => True) := by
    intro nv lu lv δ₁ δ₂ σ₁ σ₂
    rw [TwoDim.fast]
    split_ifs
    · exact bis1_half _ (qUb_half _) _ _ hd _ _
    · exact bis1_half _ (qUa_half _) _ _ hd _ _
  intro m
  induction m with
  | zero =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ hm
    obtain rfl : nu = 0 := by omega
    exact baseS _ _ _ _ _ _ _
  | succ m ih =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ hm
    cases nu with
    | zero => exact baseS _ _ _ _ _ _ _
    | succ nu =>
      cases nv with
      | zero =>
        rw [TwoDim.fast]
        split_ifs
        · exact bis1_half _ (qVb_half _) _ _ hd _ _
        · exact bis1_half _ (qVa_half _) _ _ hd _ _
      | succ nv =>
        rw [TwoDim.fast]
        refine .ask ⟨(lu + 2 ^ nu) + (lv + 2 ^ nv), (lu + 2 ^ nu) - (lv + 2 ^ nv), ?_, ?_⟩
          (fun z => ?_)
        · simp only [TwoDim.pt_zero]; push_cast; ring
        · simp only [TwoDim.pt_one]; push_cast; ring
        · split_ifs
          · exact ih _ _ _ _ _ _ _ _ (by omega)
          · exact ih _ _ _ _ _ _ _ _ (by omega)
          · exact ih _ _ _ _ _ _ _ _ (by omega)
          · exact ih _ _ _ _ _ _ _ _ (by omega)

/-- Every query of `TwoDim.fastRefuter k` has half-integer coordinates. -/
theorem fastRefuter_half (k : ℕ) : (TwoDim.fastRefuter k).Forall HalfPt (fun _ => True) :=
  fast_half _ _ _ _ _ _ _ _ _ rfl

/-! ### Points, restrictions, scaled surpluses -/

/-- The point with coordinate `j` equal to `t`, coordinate `i1` equal to `x 1` and the
remaining coordinate equal to `x 0`. -/
def emb (i1 j : Fin 3) (x : Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun m => if m = j then t else if m = i1 then x 1 else x 0

/-- The demands of the coordinates `i0`, `i1`, as a hypothesis on two coordinates. -/
def res (i0 i1 : Fin 3) (D : Slot (Fin 3) → ℤ) : Slot (Fin 2) → ℤ :=
  fun s => D (if s.1 = 0 then i0 else i1, s.2)

/-- Four times the coordinates of `emb i1 j x (c / 4)` when `2 * x = (X0, X1)`. -/
def Pt (i1 j : Fin 3) (X0 X1 c : ℤ) : Fin 3 → ℤ :=
  fun m => if m = j then c else if m = i1 then 2 * X1 else 2 * X0

/-- Four times the surplus of a slot at a point with four times the coordinates `P`. -/
def sig (D : Slot (Fin 3) → ℤ) (P : Fin 3 → ℤ) (s : Slot (Fin 3)) : ℤ :=
  4 * D s - (if s.2 then P s.1 else -P s.1)

theorem emb_Pt (i1 j : Fin 3) (x : Fin 2 → ℝ) (X0 X1 c : ℤ) (hX0 : 2 * x 0 = X0)
    (hX1 : 2 * x 1 = X1) (m : Fin 3) : 4 * emb i1 j x ((c : ℝ) / 4) m = Pt i1 j X0 X1 c m := by
  unfold emb Pt
  split_ifs <;> push_cast <;> linarith

/-- Agreement at a point with coordinates in `(1/4)ℤ`, in integers. -/
theorem cons_int {D : Slot (Fin 3) → ℤ} {p : Fin 3 → ℝ} {z : Fin 3 → Bool} (P : Fin 3 → ℤ)
    (hP : ∀ m, 4 * p m = P m) (h : Full.Cons D p z) (s : Slot (Fin 3))
    (hmax : ∀ u, sig D P u ≤ sig D P s) (hpos : 0 < sig D P s) : z s.1 = s.2 := by
  have key : ∀ u : Slot (Fin 3),
      (Full.hyp D).surplus TwoDim.icast p u = (sig D P u : ℝ) / 4 := by
    rintro ⟨m, b⟩
    rw [Full.surplus_hyp]
    have := hP m
    cases b <;> simp only [sig, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> linarith
  refine h s (Finset.mem_univ _) (fun u _ => ?_) ?_
  · rw [key, key]
    have : (sig D P u : ℝ) ≤ sig D P s := by exact_mod_cast hmax u
    linarith
  · rw [key]
    have : (0 : ℝ) < sig D P s := by exact_mod_cast hpos
    positivity

theorem cover {i0 i1 j : Fin 3} (h01 : i0 ≠ i1) (h0j : i0 ≠ j) (h1j : i1 ≠ j) (m : Fin 3) :
    m = i0 ∨ m = i1 ∨ m = j := by
  revert i0 i1 j m
  decide

/-- A property of all six slots, checked slot by slot. -/
theorem forall_slot {i0 i1 j : Fin 3} (h01 : i0 ≠ i1) (h0j : i0 ≠ j) (h1j : i1 ≠ j)
    (Q : Slot (Fin 3) → Prop) (a1 : Q (i0, true)) (a2 : Q (i0, false)) (a3 : Q (i1, true))
    (a4 : Q (i1, false)) (a5 : Q (j, true)) (a6 : Q (j, false)) : ∀ u, Q u := by
  rintro ⟨m, b⟩
  rcases cover h01 h0j h1j m with rfl | rfl | rfl <;> cases b <;> assumption

/-- Twice the largest surplus of the four slots of `i0`, `i1` at a point with
`2 * x = (X0, X1)`. -/
def Ktop (i0 i1 : Fin 3) (D : Slot (Fin 3) → ℤ) (X0 X1 : ℤ) : ℤ :=
  max (max (2 * D (i0, true) - X0) (2 * D (i0, false) + X0))
    (max (2 * D (i1, true) - X1) (2 * D (i1, false) + X1))

/-- What a label `+` of coordinate `j` at `t = c / 4` says: the slot `(j, -)` is not on top
with positive surplus. `K` is twice the largest surplus of the other four slots. -/
def PL (j : Fin 3) (D : Slot (Fin 3) → ℤ) (K c : ℤ) : Prop :=
  4 * D (j, false) + c ≤ 0 ∨ 4 * D (j, false) + c < 2 * K ∨
    4 * D (j, false) + c < 4 * D (j, true) - c

/-- What a label `-` of coordinate `j` at `t = c / 4` says. -/
def PH (j : Fin 3) (D : Slot (Fin 3) → ℤ) (K c : ℤ) : Prop :=
  4 * D (j, true) - c ≤ 0 ∨ 4 * D (j, true) - c < 2 * K ∨
    4 * D (j, true) - c < 4 * D (j, false) + c

/-- **One answer of the inner bisection.** -/
theorem inner_step {i0 i1 j : Fin 3} (h01 : i0 ≠ i1) (h0j : i0 ≠ j) (h1j : i1 ≠ j)
    (D : Slot (Fin 3) → ℤ) (x : Fin 2 → ℝ) (X0 X1 : ℤ) (hX0 : 2 * x 0 = X0)
    (hX1 : 2 * x 1 = X1) (c : ℤ) (z : Fin 3 → Bool)
    (h : Full.Cons D (emb i1 j x ((c : ℝ) / 4)) z) :
    (z j = true → PL j D (Ktop i0 i1 D X0 X1) c) ∧
      (z j = false → PH j D (Ktop i0 i1 D X0 X1) c) := by
  have hP := emb_Pt i1 j x X0 X1 c hX0 hX1
  have e1 : sig D (Pt i1 j X0 X1 c) (i0, true) = 4 * D (i0, true) - 2 * X0 := by
    simp [sig, Pt, h0j, h01]
  have e2 : sig D (Pt i1 j X0 X1 c) (i0, false) = 4 * D (i0, false) + 2 * X0 := by
    simp [sig, Pt, h0j, h01]
  have e3 : sig D (Pt i1 j X0 X1 c) (i1, true) = 4 * D (i1, true) - 2 * X1 := by
    simp [sig, Pt, h1j]
  have e4 : sig D (Pt i1 j X0 X1 c) (i1, false) = 4 * D (i1, false) + 2 * X1 := by
    simp [sig, Pt, h1j]
  have e5 : sig D (Pt i1 j X0 X1 c) (j, true) = 4 * D (j, true) - c := by
    simp [sig, Pt]
  have e6 : sig D (Pt i1 j X0 X1 c) (j, false) = 4 * D (j, false) + c := by
    simp [sig, Pt]
  constructor
  · intro hz
    by_contra hn
    unfold PL Ktop at hn
    have := cons_int _ hP h (j, false)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simp [hz] at this
  · intro hz
    by_contra hn
    unfold PH Ktop at hn
    have := cons_int _ hP h (j, true)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simp [hz] at this

/-- The half-integer one of the two ends `lo / 4`, `(lo + 1) / 4`, times four. -/
def tstar (lo : ℤ) : ℤ := if 2 ∣ lo then lo else lo + 1

/-- **The end of the inner bisection.** When the two ends are a quarter apart, both surpluses
of the coordinate `j` at the half-integer end are at most `max κ 0`. Integer arithmetic. -/
theorem endpoint (l b K a : ℤ)
    (hL : 4 * b + a ≤ 0 ∨ 4 * b + a < 2 * K ∨ 4 * b + a < 4 * l - a)
    (hH : 4 * l - (a + 1) ≤ 0 ∨ 4 * l - (a + 1) < 2 * K ∨ 4 * l - (a + 1) < 4 * b + (a + 1)) :
    4 * l - tstar a ≤ max (2 * K) 0 ∧ 4 * b + tstar a ≤ max (2 * K) 0 := by
  unfold tstar
  split_ifs with h <;> omega

/-- **The outer query.** At `(x, t*)` the labels of `i0`, `i1` agree with the restriction of
the hypothesis to these two coordinates. -/
theorem outer_step {i0 i1 j : Fin 3} (h01 : i0 ≠ i1) (h0j : i0 ≠ j) (h1j : i1 ≠ j)
    (D : Slot (Fin 3) → ℤ) (x : Fin 2 → ℝ) (X0 X1 : ℤ) (hX0 : 2 * x 0 = X0)
    (hX1 : 2 * x 1 = X1) (a : ℤ) (hL : PL j D (Ktop i0 i1 D X0 X1) a)
    (hH : PH j D (Ktop i0 i1 D X0 X1) (a + 1)) (z : Fin 3 → Bool)
    (h : Full.Cons D (emb i1 j x (((tstar a : ℤ) : ℝ) / 4)) z) :
    TwoDim.Cons (res i0 i1 D) x ![z i0, z i1] := by
  have hP := emb_Pt i1 j x X0 X1 (tstar a) hX0 hX1
  have e1 : sig D (Pt i1 j X0 X1 (tstar a)) (i0, true) = 4 * D (i0, true) - 2 * X0 := by
    simp [sig, Pt, h0j, h01]
  have e2 : sig D (Pt i1 j X0 X1 (tstar a)) (i0, false) = 4 * D (i0, false) + 2 * X0 := by
    simp [sig, Pt, h0j, h01]
  have e3 : sig D (Pt i1 j X0 X1 (tstar a)) (i1, true) = 4 * D (i1, true) - 2 * X1 := by
    simp [sig, Pt, h1j]
  have e4 : sig D (Pt i1 j X0 X1 (tstar a)) (i1, false) = 4 * D (i1, false) + 2 * X1 := by
    simp [sig, Pt, h1j]
  have e5 : sig D (Pt i1 j X0 X1 (tstar a)) (j, true) = 4 * D (j, true) - tstar a := by
    simp [sig, Pt]
  have e6 : sig D (Pt i1 j X0 X1 (tstar a)) (j, false) = 4 * D (j, false) + tstar a := by
    simp [sig, Pt]
  obtain ⟨hl, hb⟩ := endpoint (D (j, true)) (D (j, false)) (Ktop i0 i1 D X0 X1) a hL hH
  unfold Ktop at hl hb
  -- the four surpluses of the restriction, doubled, as integers
  have s1 := TwoDim.surplus_full (res i0 i1 D) x 0 true
  have s2 := TwoDim.surplus_full (res i0 i1 D) x 0 false
  have s3 := TwoDim.surplus_full (res i0 i1 D) x 1 true
  have s4 := TwoDim.surplus_full (res i0 i1 D) x 1 false
  simp only [res, ↓reduceIte, Bool.false_eq_true, one_ne_zero] at s1 s2 s3 s4
  have r1 : (TwoDim.full (res i0 i1 D)).surplus TwoDim.icast x (0, true)
      = ((2 * D (i0, true) - X0 : ℤ) : ℝ) / 2 := by rw [s1]; push_cast; linarith
  have r2 : (TwoDim.full (res i0 i1 D)).surplus TwoDim.icast x (0, false)
      = ((2 * D (i0, false) + X0 : ℤ) : ℝ) / 2 := by rw [s2]; push_cast; linarith
  have r3 : (TwoDim.full (res i0 i1 D)).surplus TwoDim.icast x (1, true)
      = ((2 * D (i1, true) - X1 : ℤ) : ℝ) / 2 := by rw [s3]; push_cast; linarith
  have r4 : (TwoDim.full (res i0 i1 D)).surplus TwoDim.icast x (1, false)
      = ((2 * D (i1, false) + X1 : ℤ) : ℝ) / 2 := by rw [s4]; push_cast; linarith
  intro s _ hmax hpos
  have m1 := hmax (0, true) (Finset.mem_univ _)
  have m2 := hmax (0, false) (Finset.mem_univ _)
  have m3 := hmax (1, true) (Finset.mem_univ _)
  have m4 := hmax (1, false) (Finset.mem_univ _)
  rw [r1] at m1
  rw [r2] at m2
  rw [r3] at m3
  rw [r4] at m4
  obtain ⟨n, b⟩ := s
  have hn : n = 0 ∨ n = 1 := TwoDim.fin2_cases n
  rcases hn with rfl | rfl <;> cases b
  · -- slot `(i0, -)`
    rw [r2] at m1 m2 m3 m4 hpos
    have q1 : 2 * D (i0, true) - X0 ≤ 2 * D (i0, false) + X0 := by
      have : ((2 * D (i0, true) - X0 : ℤ) : ℝ) ≤ ((2 * D (i0, false) + X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q3 : 2 * D (i1, true) - X1 ≤ 2 * D (i0, false) + X0 := by
      have : ((2 * D (i1, true) - X1 : ℤ) : ℝ) ≤ ((2 * D (i0, false) + X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q4 : 2 * D (i1, false) + X1 ≤ 2 * D (i0, false) + X0 := by
      have : ((2 * D (i1, false) + X1 : ℤ) : ℝ) ≤ ((2 * D (i0, false) + X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q0 : 0 < 2 * D (i0, false) + X0 := by
      have : (0 : ℝ) < ((2 * D (i0, false) + X0 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have := cons_int _ hP h (i0, false)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simpa using this
  · -- slot `(i0, +)`
    rw [r1] at m1 m2 m3 m4 hpos
    have q2 : 2 * D (i0, false) + X0 ≤ 2 * D (i0, true) - X0 := by
      have : ((2 * D (i0, false) + X0 : ℤ) : ℝ) ≤ ((2 * D (i0, true) - X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q3 : 2 * D (i1, true) - X1 ≤ 2 * D (i0, true) - X0 := by
      have : ((2 * D (i1, true) - X1 : ℤ) : ℝ) ≤ ((2 * D (i0, true) - X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q4 : 2 * D (i1, false) + X1 ≤ 2 * D (i0, true) - X0 := by
      have : ((2 * D (i1, false) + X1 : ℤ) : ℝ) ≤ ((2 * D (i0, true) - X0 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q0 : 0 < 2 * D (i0, true) - X0 := by
      have : (0 : ℝ) < ((2 * D (i0, true) - X0 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have := cons_int _ hP h (i0, true)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simpa using this
  · -- slot `(i1, -)`
    rw [r4] at m1 m2 m3 m4 hpos
    have q1 : 2 * D (i0, true) - X0 ≤ 2 * D (i1, false) + X1 := by
      have : ((2 * D (i0, true) - X0 : ℤ) : ℝ) ≤ ((2 * D (i1, false) + X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q2 : 2 * D (i0, false) + X0 ≤ 2 * D (i1, false) + X1 := by
      have : ((2 * D (i0, false) + X0 : ℤ) : ℝ) ≤ ((2 * D (i1, false) + X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q3 : 2 * D (i1, true) - X1 ≤ 2 * D (i1, false) + X1 := by
      have : ((2 * D (i1, true) - X1 : ℤ) : ℝ) ≤ ((2 * D (i1, false) + X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q0 : 0 < 2 * D (i1, false) + X1 := by
      have : (0 : ℝ) < ((2 * D (i1, false) + X1 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have := cons_int _ hP h (i1, false)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simpa using this
  · -- slot `(i1, +)`
    rw [r3] at m1 m2 m3 m4 hpos
    have q1 : 2 * D (i0, true) - X0 ≤ 2 * D (i1, true) - X1 := by
      have : ((2 * D (i0, true) - X0 : ℤ) : ℝ) ≤ ((2 * D (i1, true) - X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q2 : 2 * D (i0, false) + X0 ≤ 2 * D (i1, true) - X1 := by
      have : ((2 * D (i0, false) + X0 : ℤ) : ℝ) ≤ ((2 * D (i1, true) - X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q4 : 2 * D (i1, false) + X1 ≤ 2 * D (i1, true) - X1 := by
      have : ((2 * D (i1, false) + X1 : ℤ) : ℝ) ≤ ((2 * D (i1, true) - X1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    have q0 : 0 < 2 * D (i1, true) - X1 := by
      have : (0 : ℝ) < ((2 * D (i1, true) - X1 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have := cons_int _ hP h (i1, true)
      (forall_slot h01 h0j h1j _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (by omega)
    simpa using this

end ThreeDim

end SPLP
