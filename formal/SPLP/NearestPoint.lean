import Mathlib
import SPLP.FullHyp
import SPLP.Transport

/-!
# The nearest point of a hypothesis: when a pinned hypothesis can stand for a full one

Modulo a common shift of all demands, an infeasible full hypothesis `d` is a box with at least
one side of length zero: the set where its maximum surplus takes its least value `Full.half d`.
The pinned hypothesis `pinAt y` (`x_j ≥ y_j + 1/2`, `x_j ≤ y_j - 1/2` on every coordinate) is
the box that consists of the single point `y`. This file says when a point of the box of `d`
agrees with an answer that `d` agrees with. Labels are judged with the weak convention.

* `Hyp.pinAt_consistentAtPos`: let `H` agree with the answer `z` at `p`. If no coordinate of
  `y` lies behind `p`, seen along the labels, by as much as the maximum surplus of `H` drops
  from `p` to `y`, then `pinAt y` agrees with `z` at `p`.
* `Full.near d x`: the point of the box of `d` nearest to `x`, coordinate by coordinate.
  `Full.top_near_le`, `Full.half_le_top`: it is a point of least maximum surplus.
* `Full.near_consistent_of_lt`: if `d` agrees with `z` at `p` and `x` lies behind `p` in every
  coordinate by less than the distance `top p - half d` from `p` to the box, then
  `pinAt (near d x)` agrees with `z` at `p`.
* `Full.near_consistent`: in particular when every label of `z` points from `p` towards `x`
  (weakly).
* `Full.near_consistent_or`: in general, either `pinAt (near d x)` agrees with `z` at `p`, or
  `near d x` lies within `δ` of `p` in every coordinate, `δ` being a bound on how far `x` lies
  behind `p`.
* `Full.reaches_pinAt_of_target`: **a branch whose labels have a common target.** If `d`
  agrees with every answer of a branch and every label of the branch points towards one point
  `x`, then the pinned hypothesis at `near d x` agrees with every answer of the branch. So on
  such branches a hypothesis survives no longer than the points of its box.
* `Full.near_halfInt`, `Full.near_abs_le`: for a half-integral target in `[-R, R]^N` and
  demands at most `R`, the nearest point is half-integral and lies in `[-R, R]^N`.
* `Full.target_needed`: **the condition cannot be dropped.** Two coordinates, the hypothesis
  `x₀ ≥ 2, x₀ ≤ 0, x₁ ≥ -2, x₁ ≤ 2` (the segment `{1} × [-3, 3]`): it agrees with the answer
  `(+, +)` at `(0, 3)` and with the answer `(-, -)` at `(2, -3)`, and no pinned hypothesis
  `pinAt y`, for any real point `y`, agrees with both. The two answers label the second
  coordinate `+` at `3` and `-` at `-3`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The pinned hypothesis at the point `y`: the demands `x_j ≥ y_j + 1/2` and
`x_j ≤ y_j - 1/2` on every coordinate. Demands are real numbers, read through the identity. -/
noncomputable def pinAt (y : ι → ℝ) : Hyp ι ℝ where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => sp y s + 1 / 2

theorem surplus_pinAt (y p : ι → ℝ) (s : Slot ι) :
    (pinAt y).surplus id p s = sgn s.2 * (y s.1 - p s.1) + 1 / 2 := by
  simp only [Hyp.surplus, pinAt, sp, id]
  ring

/-- Both demands of every coordinate of a pinned hypothesis add up to `1`. -/
theorem pinAt_infeasible (y : ι → ℝ) : ¬ (pinAt y).Feasible id := by
  intro h
  have := h (Classical.arbitrary ι) (by simp [pinAt]) (by simp [pinAt])
  simp only [pinAt, sp, sgn, id, ↓reduceIte, Bool.false_eq_true] at this
  linarith

/-- **A point that is not far behind the query agrees with the answer.** Let `H` agree with
the answer `z` at `p`, with positive maximum surplus there. If for every coordinate `j` the
point `y` lies behind `p`, seen along the label `z j`, by less than
`H.top val p - H.top val y`, then the pinned hypothesis at `y` agrees with `z` at `p`. -/
theorem Hyp.pinAt_consistentAtPos {V : Type*} (val : V → ℝ) (H : Hyp ι V) {p y : ι → ℝ}
    {z : ι → Bool} (hc : H.ConsistentAtPos val p z) (hpos : 0 < H.top val p)
    (hy : ∀ j, sgn (z j) * (p j - y j) < H.top val p - H.top val y) :
    (pinAt y).ConsistentAtPos id p z := by
  obtain ⟨s₀, hs₀, hsup⟩ := Finset.exists_mem_eq_sup' H.ne (fun s => H.surplus val p s)
  have htop : H.top val p = H.surplus val p s₀ := hsup
  have hmax : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s₀ := fun u hu => by
    rw [← htop]
    exact H.surplus_le_top val p hu
  have hz : z s₀.1 = s₀.2 := hc s₀ hs₀ hmax (by rw [← htop]; exact hpos)
  have hy0 := H.surplus_le_top val y hs₀
  have hfwd : H.top val p - H.top val y ≤ sgn (z s₀.1) * (y s₀.1 - p s₀.1) := by
    rw [htop, hz]
    simp only [Hyp.surplus, sp] at hy0 ⊢
    nlinarith
  rintro ⟨j, c⟩ - hm -
  by_contra hne
  have hneg : sgn c = -sgn (z j) := by
    cases c <;> cases hzj : z j <;> simp_all [sgn]
  have h1 := hm (s₀.1, z s₀.1) (Finset.mem_univ _)
  rw [surplus_pinAt, surplus_pinAt] at h1
  simp only at h1
  rw [hneg] at h1
  have h2 := hy j
  nlinarith

namespace Full

/-- Half of the largest sum of the two demands of a coordinate: the least value of the maximum
surplus of the full hypothesis `d` (`half_le_top`, `top_near_le`). -/
noncomputable def half (d : Slot ι → ℤ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty
    fun i : ι => ((d (i, true) : ℝ) + (d (i, false) : ℝ))) / 2

theorem gap_le_half (d : Slot ι → ℤ) (i : ι) :
    (d (i, true) : ℝ) + d (i, false) ≤ 2 * half d := by
  have := Finset.le_sup' (fun i : ι => ((d (i, true) : ℝ) + (d (i, false) : ℝ)))
    (Finset.mem_univ i)
  unfold half
  linarith

theorem exists_gap_eq_half (d : Slot ι → ℤ) :
    ∃ i, (d (i, true) : ℝ) + d (i, false) = 2 * half d := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : ι => ((d (i, true) : ℝ) + (d (i, false) : ℝ)))
  refine ⟨i, ?_⟩
  unfold half
  rw [hi]
  ring

theorem half_pos (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false)) :
    0 < half d := by
  obtain ⟨i, hi⟩ := hinf
  have h1 : (0 : ℝ) < (d (i, true) : ℝ) + d (i, false) := by exact_mod_cast hi
  have := gap_le_half d i
  linarith

theorem not_feasible (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false)) :
    ¬ (hyp d).Feasible TwoDim.icast := by
  intro h
  obtain ⟨i, hi⟩ := hinf
  have := h i (Finset.mem_univ _) (Finset.mem_univ _)
  have h1 : (0 : ℝ) < (d (i, true) : ℝ) + d (i, false) := by exact_mod_cast hi
  simp only [hyp, TwoDim.icast] at this
  linarith

/-- The maximum surplus of `d` is at least `half d` everywhere. -/
theorem half_le_top (d : Slot ι → ℤ) (q : ι → ℝ) : half d ≤ (hyp d).top TwoDim.icast q := by
  obtain ⟨i, hi⟩ := exists_gap_eq_half d
  have h1 := (hyp d).surplus_le_top TwoDim.icast q (Finset.mem_univ (i, true))
  have h2 := (hyp d).surplus_le_top TwoDim.icast q (Finset.mem_univ (i, false))
  rw [surplus_hyp] at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  linarith

/-- The point of the box of `d` nearest to `x`: each coordinate of `x` is moved into the
interval `[d (j, +) - half d, half d - d (j, -)]`. -/
noncomputable def near (d : Slot ι → ℤ) (x : ι → ℝ) : ι → ℝ :=
  fun j => max ((d (j, true) : ℝ) - half d) (min (half d - d (j, false)) (x j))

theorem lo_le_near (d : Slot ι → ℤ) (x : ι → ℝ) (j : ι) :
    (d (j, true) : ℝ) - half d ≤ near d x j := le_max_left _ _

theorem near_le_hi (d : Slot ι → ℤ) (x : ι → ℝ) (j : ι) :
    near d x j ≤ half d - d (j, false) := by
  have := gap_le_half d j
  exact max_le (by linarith) (min_le_left _ _)

/-- The nearest point is a point of least maximum surplus. -/
theorem top_near_le (d : Slot ι → ℤ) (x : ι → ℝ) :
    (hyp d).top TwoDim.icast (near d x) ≤ half d := by
  refine Hyp.top_le ?_
  rintro ⟨j, b⟩ -
  rw [surplus_hyp]
  have h1 := lo_le_near d x j
  have h2 := near_le_hi d x j
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem top_pos (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false)) (p : ι → ℝ) :
    0 < (hyp d).top TwoDim.icast p :=
  lt_of_lt_of_le (half_pos d hinf) (half_le_top d p)

/-- A slot whose sign differs from the label of its coordinate lies strictly below the top. -/
theorem surplus_lt_top_of_ne (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) (j : ι) (b : Bool) (hb : z j ≠ b) :
    (hyp d).surplus TwoDim.icast p (j, b) < (hyp d).top TwoDim.icast p := by
  refine lt_of_le_of_ne ((hyp d).surplus_le_top TwoDim.icast p (Finset.mem_univ _)) ?_
  intro heq
  refine hb (h (j, b) (Finset.mem_univ _) (fun u hu => ?_) ?_)
  · rw [heq]
    exact (hyp d).surplus_le_top TwoDim.icast p hu
  · rw [heq]
    exact top_pos d hinf p

/-- If `d` agrees with `z` at `p`, the query is not a point of least maximum surplus. -/
theorem half_lt_top (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) : half d < (hyp d).top TwoDim.icast p := by
  by_contra hle
  have hle := not_lt.1 hle
  exact Hyp.not_consistentAtPos_of_min TwoDim.icast (hyp d) (not_feasible d hinf) p
    (fun q => hle.trans (half_le_top d q)) z h

/-- In every coordinate the nearest point to `x` lies behind `p`, seen along the label, no
farther than `x` does, or by less than the distance from `p` to the box. -/
theorem near_behind (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) (x : ι → ℝ) (j : ι) :
    sgn (z j) * (p j - near d x j) ≤ sgn (z j) * (p j - x j) ∨
      sgn (z j) * (p j - near d x j) < (hyp d).top TwoDim.icast p - half d := by
  have hgap := gap_le_half d j
  cases hz : z j
  · -- label `-`
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    by_cases hx : (d (j, true) : ℝ) - half d ≤ x j
    · left
      have : near d x j ≤ x j := max_le hx (min_le_right _ _)
      linarith
    · right
      have hx := not_le.1 hx
      have hnear : near d x j = (d (j, true) : ℝ) - half d := by
        unfold near
        exact max_eq_left ((min_le_right _ _).trans hx.le)
      have := surplus_lt_top_of_ne d hinf h j true (by simp [hz])
      rw [surplus_hyp] at this
      simp only [↓reduceIte] at this
      rw [hnear]
      linarith
  · -- label `+`
    simp only [sgn, ↓reduceIte]
    by_cases hx : x j ≤ half d - d (j, false)
    · left
      have : x j ≤ near d x j := by
        unfold near
        rw [min_eq_right hx]
        exact le_max_right _ _
      linarith
    · right
      have hx := not_le.1 hx
      have hnear : near d x j = half d - d (j, false) := by
        unfold near
        rw [min_eq_left hx.le]
        exact max_eq_right (by linarith)
      have := surplus_lt_top_of_ne d hinf h j false (by simp [hz])
      rw [surplus_hyp] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [hnear]
      linarith

/-- **The nearest point to a point that is not far behind the query.** If `d` agrees with the
answer `z` at `p` and `x` lies behind `p`, seen along the labels, by less than
`top p - half d` in every coordinate, then the pinned hypothesis at the point of the box
nearest to `x` agrees with `z` at `p`. -/
theorem near_consistent_of_lt (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p x : ι → ℝ} {z : ι → Bool} (h : Cons d p z)
    (hx : ∀ j, sgn (z j) * (p j - x j) < (hyp d).top TwoDim.icast p - half d) :
    (pinAt (near d x)).ConsistentAtPos id p z := by
  refine Hyp.pinAt_consistentAtPos TwoDim.icast (hyp d) h (top_pos d hinf p) (fun j => ?_)
  have h1 := top_near_le d x
  rcases near_behind d hinf h x j with h2 | h2
  · linarith [hx j]
  · linarith

/-- **A common target.** If `d` agrees with the answer `z` at `p` and every label of `z`
points from `p` towards `x` (weakly), then the pinned hypothesis at the point of the box
nearest to `x` agrees with `z` at `p`. -/
theorem near_consistent (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p x : ι → ℝ} {z : ι → Bool} (h : Cons d p z)
    (hx : ∀ j, 0 ≤ sgn (z j) * (x j - p j)) :
    (pinAt (near d x)).ConsistentAtPos id p z := by
  refine near_consistent_of_lt d hinf h (fun j => ?_)
  have h1 := half_lt_top d hinf h
  have h2 := hx j
  have : sgn (z j) * (p j - x j) = -(sgn (z j) * (x j - p j)) := by ring
  linarith

/-- **The general case.** Let `d` agree with the answer `z` at `p`, and let `δ` bound how far
`x` lies behind `p` in each coordinate, seen along the labels. Then the pinned hypothesis at
the point of the box nearest to `x` agrees with `z` at `p`, or that point lies within `δ` of
`p` in every coordinate. -/
theorem near_consistent_or (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p x : ι → ℝ} {z : ι → Bool} (h : Cons d p z) (δ : ℝ)
    (hδ : ∀ j, sgn (z j) * (p j - x j) ≤ δ) :
    (pinAt (near d x)).ConsistentAtPos id p z ∨ ∀ j, |near d x j - p j| ≤ δ := by
  by_cases hall : ∀ j, |near d x j - p j| ≤ δ
  · exact Or.inr hall
  left
  obtain ⟨j₀, hj₀⟩ := not_forall.1 hall
  have hj₀ := not_le.1 hj₀
  set y := near d x with hy
  obtain ⟨s₀, hs₀, hsup⟩ := Finset.exists_mem_eq_sup' (hyp d).ne
    (fun s => (hyp d).surplus TwoDim.icast p s)
  have htop : (hyp d).top TwoDim.icast p = (hyp d).surplus TwoDim.icast p s₀ := hsup
  have hmax : ∀ u ∈ (hyp d).S,
      (hyp d).surplus TwoDim.icast p u ≤ (hyp d).surplus TwoDim.icast p s₀ := fun u hu => by
    rw [← htop]
    exact (hyp d).surplus_le_top TwoDim.icast p hu
  have hz : z s₀.1 = s₀.2 := h s₀ hs₀ hmax (by rw [← htop]; exact top_pos d hinf p)
  have hy0 := (hyp d).surplus_le_top TwoDim.icast y hs₀
  have hny := top_near_le d x
  have hfwd : (hyp d).top TwoDim.icast p - half d ≤ sgn (z s₀.1) * (y s₀.1 - p s₀.1) := by
    rw [htop, hz]
    simp only [Hyp.surplus, sp] at hy0 ⊢
    nlinarith
  rintro ⟨j, c⟩ - hm -
  by_contra hne
  have hneg : sgn c = -sgn (z j) := by
    cases c <;> cases hzj : z j <;> simp_all [sgn]
  have h1 := hm (s₀.1, z s₀.1) (Finset.mem_univ _)
  have h2 := hm (j₀, true) (Finset.mem_univ _)
  have h3 := hm (j₀, false) (Finset.mem_univ _)
  rw [surplus_pinAt, surplus_pinAt] at h1 h2 h3
  simp only at h1 h2 h3
  have hs1 : sgn true = 1 := by simp [sgn]
  have hs0 : sgn false = -1 := by simp [sgn]
  rw [hneg] at h1 h2 h3
  rw [hs1] at h2
  rw [hs0] at h3
  have habs : |y j₀ - p j₀| ≤ -sgn (z j) * (y j - p j) := by
    rw [abs_le]
    constructor <;> linarith
  rcases near_behind d hinf h x j with h4 | h4
  · have := hδ j
    rw [← hy] at h4
    nlinarith
  · rw [← hy] at h4
    nlinarith

/-- **A branch whose labels have a common target.** If the full hypothesis `d` agrees with
every answer of a branch of `S`, and every label of the branch points towards the point `x`
(weakly), then the pinned hypothesis at the point of the box of `d` nearest to `x` agrees
with every answer of the branch. -/
theorem reaches_pinAt_of_target {α : Type*} (d : Slot ι → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false)) (x : ι → ℝ) (S : Strat ι α) (a : α)
    (h : S.Reaches (fun p z => Cons d p z ∧ ∀ j, 0 ≤ sgn (z j) * (x j - p j)) a) :
    S.Reaches (fun p z => (pinAt (near d x)).ConsistentAtPos id p z) a := by
  induction h with
  | done a => exact .done a
  | ask hok _ ih => exact .ask (near_consistent d hinf hok.1 hok.2) ih

/-! ### The nearest point to a half-integral target -/

theorem two_half_int (d : Slot ι → ℤ) : ∃ n : ℤ, 2 * half d = n := by
  obtain ⟨i, hi⟩ := exists_gap_eq_half d
  exact ⟨d (i, true) + d (i, false), by rw [← hi]; push_cast; ring⟩

/-- The nearest point to a half-integral point is half-integral. -/
theorem near_halfInt (d : Slot ι → ℤ) (x : ι → ℝ) (hx : ∀ j, ∃ n : ℤ, 2 * x j = n) (j : ι) :
    ∃ n : ℤ, 2 * near d x j = n := by
  obtain ⟨g, hg⟩ := two_half_int d
  obtain ⟨n, hn⟩ := hx j
  unfold near
  rcases max_choice ((d (j, true) : ℝ) - half d) (min (half d - d (j, false)) (x j)) with h | h
  · rw [h]
    exact ⟨2 * d (j, true) - g, by push_cast; linarith⟩
  · rw [h]
    rcases min_choice (half d - d (j, false)) (x j) with h' | h'
    · rw [h']
      exact ⟨g - 2 * d (j, false), by push_cast; linarith⟩
    · rw [h']
      exact ⟨n, hn⟩

/-- For demands at most `R` and a target in `[-R, R]^N`, the nearest point lies in
`[-R, R]^N`. -/
theorem near_abs_le (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false)) (R : ℕ)
    (hd : ∀ s, d s ≤ R) (x : ι → ℝ) (hx : ∀ j, |x j| ≤ R) (j : ι) : |near d x j| ≤ R := by
  have hg := half_pos d hinf
  have h1 : (d (j, true) : ℝ) ≤ R := by exact_mod_cast hd (j, true)
  have h2 : (d (j, false) : ℝ) ≤ R := by exact_mod_cast hd (j, false)
  obtain ⟨hx1, hx2⟩ := abs_le.1 (hx j)
  rw [abs_le]
  unfold near
  constructor
  · refine le_max_of_le_right (le_min ?_ hx1)
    linarith
  · exact max_le (by linarith) ((min_le_right _ _).trans hx2)

end Full

/-! ### The condition on the labels cannot be dropped -/

namespace TargetEx

/-- The hypothesis `x₀ ≥ 2, x₀ ≤ 0, x₁ ≥ -2, x₁ ≤ 2`: in normal form the segment
`{1} × [-3, 3]`. -/
def exD : Slot (Fin 2) → ℤ := fun s => if s.1 = 0 then (if s.2 then 2 else 0) else -2

/-- The first query, `(0, 3)`. -/
noncomputable def p₁ : Fin 2 → ℝ := ![0, 3]

/-- The second query, `(2, -3)`. -/
noncomputable def p₂ : Fin 2 → ℝ := ![2, -3]

theorem exD_infeasible : ∃ i, 0 < exD (i, true) + exD (i, false) := ⟨0, by decide⟩

theorem slot_cases (s : Slot (Fin 2)) :
    s = (0, true) ∨ s = (0, false) ∨ s = (1, true) ∨ s = (1, false) := by
  obtain ⟨j, b⟩ := s
  fin_cases j <;> cases b <;> simp

theorem cons_p₁ : Full.Cons exD p₁ (fun _ => true) := by
  intro s _ hmax _
  have h1 := hmax (0, true) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₁] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₁] at h1

theorem cons_p₂ : Full.Cons exD p₂ (fun _ => false) := by
  intro s _ hmax _
  have h1 := hmax (0, false) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₂] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₂] at h1
  · rfl

/-- A pinned hypothesis on two coordinates that agrees with `(+, +)` at `p` lies strictly
above `p` in the sum of the coordinates. -/
theorem sum_lt_of_pp (y p : Fin 2 → ℝ)
    (h : (pinAt y).ConsistentAtPos id p (fun _ => true)) : p 0 + p 1 < y 0 + y 1 := by
  by_contra hle
  have hle := not_lt.1 hle
  have key : ∀ s : Slot (Fin 2), s.2 = false →
      (∀ u, (pinAt y).surplus id p u ≤ (pinAt y).surplus id p s) → False := by
    intro s hs hmax
    have hpos : 0 < (pinAt y).surplus id p s := by
      have h1 := hmax (s.1, true)
      have h2 := hmax (s.1, false)
      rw [surplus_pinAt] at h1 h2
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] at h1 h2
      linarith
    have := h s (Finset.mem_univ _) (fun u _ => hmax u) hpos
    rw [hs] at this
    exact absurd this (by simp)
  by_cases hab : y 1 - p 1 ≤ y 0 - p 0
  · refine key (1, false) rfl (fun u => ?_)
    rw [surplus_pinAt, surplus_pinAt]
    rcases slot_cases u with rfl | rfl | rfl | rfl <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] <;> linarith
  · have hab := not_le.1 hab
    refine key (0, false) rfl (fun u => ?_)
    rw [surplus_pinAt, surplus_pinAt]
    rcases slot_cases u with rfl | rfl | rfl | rfl <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] <;> linarith

/-- A pinned hypothesis on two coordinates that agrees with `(-, -)` at `p` lies strictly
below `p` in the sum of the coordinates. -/
theorem sum_lt_of_mm (y p : Fin 2 → ℝ)
    (h : (pinAt y).ConsistentAtPos id p (fun _ => false)) : y 0 + y 1 < p 0 + p 1 := by
  by_contra hle
  have hle := not_lt.1 hle
  have key : ∀ s : Slot (Fin 2), s.2 = true →
      (∀ u, (pinAt y).surplus id p u ≤ (pinAt y).surplus id p s) → False := by
    intro s hs hmax
    have hpos : 0 < (pinAt y).surplus id p s := by
      have h1 := hmax (s.1, true)
      have h2 := hmax (s.1, false)
      rw [surplus_pinAt] at h1 h2
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] at h1 h2
      linarith
    have := h s (Finset.mem_univ _) (fun u _ => hmax u) hpos
    rw [hs] at this
    exact absurd this (by simp)
  by_cases hab : y 0 - p 0 ≤ y 1 - p 1
  · refine key (1, true) rfl (fun u => ?_)
    rw [surplus_pinAt, surplus_pinAt]
    rcases slot_cases u with rfl | rfl | rfl | rfl <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] <;> linarith
  · have hab := not_le.1 hab
    refine key (0, true) rfl (fun u => ?_)
    rw [surplus_pinAt, surplus_pinAt]
    rcases slot_cases u with rfl | rfl | rfl | rfl <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] <;> linarith

end TargetEx

open TargetEx in
/-- **The condition on the labels cannot be dropped.** The infeasible hypothesis
`x₀ ≥ 2, x₀ ≤ 0, x₁ ≥ -2, x₁ ≤ 2` on two coordinates agrees with the answer `(+, +)` at
`(0, 3)` and with the answer `(-, -)` at `(2, -3)`, and no pinned hypothesis, at any real
point, agrees with both answers. -/
theorem Full.target_needed :
    (∃ i, 0 < exD (i, true) + exD (i, false)) ∧
      Full.Cons exD p₁ (fun _ => true) ∧ Full.Cons exD p₂ (fun _ => false) ∧
      ∀ y : Fin 2 → ℝ, ¬ ((pinAt y).ConsistentAtPos id p₁ (fun _ => true) ∧
        (pinAt y).ConsistentAtPos id p₂ (fun _ => false)) := by
  refine ⟨exD_infeasible, cons_p₁, cons_p₂, fun y hy => ?_⟩
  have h1 := sum_lt_of_pp y p₁ hy.1
  have h2 := sum_lt_of_mm y p₂ hy.2
  norm_num [p₁, p₂] at h1 h2
  linarith

end SPLP
