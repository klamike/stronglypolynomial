import Mathlib
import SPLP.FullHyp

/-!
# The flag of a full hypothesis: answer by answer, one of at most `N` pinned hypotheses

A full hypothesis `d` on the coordinates `ι` carries two integer demands on every coordinate
`j`; write `gap d j = d (j, +) + d (j, -)` and `mid d j = (d (j, +) - d (j, -)) / 2`. In the
normal form modulo a common shift of all demands, `d` is a box with centre `mid d` whose side
in the coordinate `j` has length `(max gap) - gap d j`: the larger the gap, the thinner the
coordinate.

For a coordinate `i` let `Full.flat d i` be the pinned hypothesis that keeps the coordinates
at least as thin as `i` (`gap d i ≤ gap d j`) and demands `x_j ≥ mid d j + 1/2`,
`x_j ≤ mid d j - 1/2` on each of them: a point in these coordinates, with no demand on the
others. The hypotheses `flat d i` for the different `i` form a chain (the flag of `d`); there
are at most as many of them as there are coordinates, and each depends only on a set of
coordinates and on the centre restricted to it.

* `Full.surplus_flat`, `Full.surplus_hyp_eq`: the surpluses of `flat d i` and of `d` at a
  point differ, on a slot of the coordinate `j`, by `(gap d j - 1) / 2`.
* `Full.flat_infeasible`: every coordinate of `flat d i` is contradictory.
* `Full.cons_flat`: **if an infeasible `d` agrees with the answer `z` at `p`, then `flat d i`
  agrees with `z` at `p` for the coordinate `i` of any slot of `d` on top at `p`.** So an
  answer with which every member of the flag disagrees refutes `d`.
* `Full.cons_raise`: the rule for sub-boxes. If `d ≤ d'` slot by slot and at `p` every raised
  slot stays strictly below some slot of `d`, then `d'` agrees with every answer at `p` that
  `d` agrees with.
* `Full.cons_add_const`: a common shift of all demands keeps the labels at a point where some
  surplus is positive, also when the hypothesis is feasible.
* `Full.flag_not_cover`: **the flag is not a cover.** Two coordinates, the hypothesis
  `x₀ ≥ 1, x₀ ≤ -1, x₁ ≥ -1, x₁ ≤ 1` (the segment `{0} × [-2, 2]` in normal form), the answer
  `(-, -)` at `(-1, 10)` and the answer `(+, +)` at `(-2, 3)`: the hypothesis agrees with
  both answers, and each of the two members of its flag disagrees with one of them. So
  refuting every pinned hypothesis of the flags does not refute the hypothesis; which member
  stands for `d` changes from query to query.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

namespace Full

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The sum of the two demands of a coordinate. -/
def gap (d : Slot ι → ℤ) (j : ι) : ℤ := d (j, true) + d (j, false)

/-- Half the difference of the two demands of a coordinate: the centre of `d` in normal
form. -/
noncomputable def mid (d : Slot ι → ℤ) (j : ι) : ℝ := ((d (j, true) : ℝ) - d (j, false)) / 2

/-- The member of the flag of `d` at the coordinate `i`: the coordinates at least as thin as
`i`, pinned at the centre of `d` with the two demands `mid + 1/2` and `-mid + 1/2`. Demands
are real numbers, read through the identity. -/
noncomputable def flat (d : Slot ι → ℤ) (i : ι) : Hyp ι ℝ where
  S := Finset.univ.filter fun s : Slot ι => gap d i ≤ gap d s.1
  ne := ⟨(i, true), by simp⟩
  a := fun s => (if s.2 then mid d s.1 else -mid d s.1) + 1 / 2

theorem mem_flat (d : Slot ι → ℤ) (i : ι) (s : Slot ι) :
    s ∈ (flat d i).S ↔ gap d i ≤ gap d s.1 := by
  simp [flat]

theorem surplus_flat (d : Slot ι → ℤ) (i j : ι) (b : Bool) (p : ι → ℝ) :
    (flat d i).surplus id p (j, b)
      = (if b then mid d j - p j else p j - mid d j) + 1 / 2 := by
  cases b <;> simp [Hyp.surplus, flat, sp, sgn] <;> ring

/-- The surplus of `d` on a slot of the coordinate `j` is that of the pinned hypothesis plus
`(gap d j - 1) / 2`. -/
theorem surplus_hyp_eq (d : Slot ι → ℤ) (i j : ι) (b : Bool) (p : ι → ℝ) :
    (hyp d).surplus TwoDim.icast p (j, b)
      = (flat d i).surplus id p (j, b) + ((gap d j : ℝ) - 1) / 2 := by
  rw [surplus_hyp, surplus_flat]
  cases b <;> simp only [gap, mid, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- Every coordinate of a member of the flag is contradictory: its two demands add up
to `1`. -/
theorem flat_infeasible (d : Slot ι → ℤ) (i : ι) : ¬ (flat d i).Feasible id := by
  intro h
  have := h i (by simp [flat]) (by simp [flat])
  simp only [flat, id, ↓reduceIte, Bool.false_eq_true] at this
  linarith

/-- **The member of the flag at a top coordinate agrees with the answer.** If the full
hypothesis `d` agrees with the answer `z` at `p`, and the slot `(i, b)` of `d` is on top at
`p` with positive surplus, then the pinned hypothesis `flat d i` agrees with `z` at `p`: every
slot on top of `flat d i` is on top of `d`. -/
theorem cons_flat_of_top (d : Slot ι → ℤ) {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z)
    (i : ι) (b : Bool)
    (hmax : ∀ u, (hyp d).surplus TwoDim.icast p u ≤ (hyp d).surplus TwoDim.icast p (i, b))
    (hpos : 0 < (hyp d).surplus TwoDim.icast p (i, b)) :
    (flat d i).ConsistentAtPos id p z := by
  rintro ⟨j, c⟩ hs hm -
  have hj : gap d i ≤ gap d j := (mem_flat d i _).1 hs
  have hj' : (gap d i : ℝ) ≤ gap d j := by exact_mod_cast hj
  have h0 := hm (i, b) ((mem_flat d i _).2 le_rfl)
  have e1 := surplus_hyp_eq d i j c p
  have e2 := surplus_hyp_eq d i i b p
  have hge : (hyp d).surplus TwoDim.icast p (i, b) ≤ (hyp d).surplus TwoDim.icast p (j, c) := by
    rw [e1, e2]
    linarith
  exact h (j, c) (Finset.mem_univ _) (fun u _ => (hmax u).trans hge) (lt_of_lt_of_le hpos hge)

/-- **The flag theorem.** If an infeasible full hypothesis `d` agrees with the answer `z` at
`p`, some member of its flag agrees with `z` at `p`. -/
theorem cons_flat (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) :
    ∃ i, (flat d i).ConsistentAtPos id p z := by
  obtain ⟨⟨i, b⟩, -, hmax⟩ := Finset.exists_max_image (hyp d).S
    (fun s => (hyp d).surplus TwoDim.icast p s) (hyp d).ne
  obtain ⟨s₀, hs₀, hpos₀⟩ := exists_pos d hinf p
  exact ⟨i, cons_flat_of_top d h i b (fun u => hmax u (Finset.mem_univ _))
    (lt_of_lt_of_le hpos₀ (hmax s₀ hs₀))⟩

/-! ### Raising demands that stay below the top -/

/-- **Raising demands that stay below the top keeps the labels.** Let `d ≤ d'` slot by slot,
and suppose that at `p` every slot whose demand was raised has, with its new demand, a surplus
strictly below the surplus of some slot of `d`. Then `d'` agrees with every answer at `p` that
`d` agrees with: the slots on top of `d'` are slots on top of `d`, with the same surplus.
In normal form this is the rule for sub-boxes: a box may be replaced, at the query `p`, by any
smaller box that contains the point of the box nearest to `p`. -/
theorem cons_raise (d d' : Slot ι → ℤ) (hle : ∀ s, d s ≤ d' s) {p : ι → ℝ} {z : ι → Bool}
    (hlow : ∀ s, d s < d' s →
      ∃ u, (hyp d').surplus TwoDim.icast p s < (hyp d).surplus TwoDim.icast p u)
    (h : Cons d p z) : Cons d' p z := by
  have hmono : ∀ u, (hyp d).surplus TwoDim.icast p u ≤ (hyp d').surplus TwoDim.icast p u := by
    rintro ⟨j, b⟩
    rw [surplus_hyp, surplus_hyp]
    have : (d (j, b) : ℝ) ≤ d' (j, b) := by exact_mod_cast hle (j, b)
    linarith
  intro s _ hmax hpos
  have hs : d s = d' s := by
    rcases (hle s).lt_or_eq with hlt | heq
    · obtain ⟨u, hu⟩ := hlow s hlt
      have := hmax u (Finset.mem_univ _)
      linarith [hmono u]
    · exact heq
  have heq : (hyp d).surplus TwoDim.icast p s = (hyp d').surplus TwoDim.icast p s := by
    obtain ⟨j, b⟩ := s
    rw [surplus_hyp, surplus_hyp, hs]
  refine h s (Finset.mem_univ _) (fun u _ => ?_) (heq ▸ hpos)
  rw [heq]
  exact (hmono u).trans (hmax u (Finset.mem_univ _))

/-- **A common shift of all demands keeps the labels where some surplus is positive.** If `d`
agrees with `z` at `p` and some slot of `d` has positive surplus at `p`, then for every
integer `c` the hypothesis with all demands changed by `c` agrees with `z` at `p`; `d` itself
need not be infeasible. For two coordinates this is `ThreeDim.cons_shift`, which lets a
feasible restriction of a hypothesis stand in for an infeasible one. -/
theorem cons_add_const (d : Slot ι → ℤ) (c : ℤ) {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z)
    (hpos : ∃ s, 0 < (hyp d).surplus TwoDim.icast p s) :
    Cons (fun s => d s + c) p z := by
  obtain ⟨s0, hs0⟩ := hpos
  have key : ∀ u, (hyp fun s => d s + c).surplus TwoDim.icast p u
      = (hyp d).surplus TwoDim.icast p u + c := by
    rintro ⟨j, b⟩
    rw [surplus_hyp, surplus_hyp]
    push_cast
    ring
  intro s _ hmax _
  refine h s (Finset.mem_univ _) (fun u _ => ?_) ?_
  · have := hmax u (Finset.mem_univ _)
    rw [key, key] at this
    linarith
  · have := hmax s0 (Finset.mem_univ _)
    rw [key, key] at this
    linarith

end Full

/-! ### The flag is not a cover -/

namespace FlagEx

/-- The hypothesis `x₀ ≥ 1, x₀ ≤ -1, x₁ ≥ -1, x₁ ≤ 1`: in normal form the segment
`{0} × [-2, 2]`. -/
def exD : Slot (Fin 2) → ℤ := fun s => if s.1 = 0 then 1 else -1

/-- The first query, `(-1, 10)`. -/
noncomputable def p₁ : Fin 2 → ℝ := ![-1, 10]

/-- The second query, `(-2, 3)`. -/
noncomputable def p₂ : Fin 2 → ℝ := ![-2, 3]

theorem exD_infeasible : ∃ i, 0 < exD (i, true) + exD (i, false) := ⟨0, by decide⟩

theorem slot_cases (s : Slot (Fin 2)) :
    s = (0, true) ∨ s = (0, false) ∨ s = (1, true) ∨ s = (1, false) := by
  obtain ⟨j, b⟩ := s
  fin_cases j <;> cases b <;> simp

theorem cons_p₁ : Full.Cons exD p₁ (fun _ => false) := by
  intro s _ hmax _
  have h1 := hmax (1, false) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₁] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₁] at h1
  · rfl

theorem cons_p₂ : Full.Cons exD p₂ (fun _ => true) := by
  intro s _ hmax _
  have h1 := hmax (0, true) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₂] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [exD, p₂] at h1

/-- The member of the flag at the coordinate `0` (the line `x₀ = 0`) disagrees with the
answer `(-, -)` at `(-1, 10)`. -/
theorem flat0_p₁ : ¬ (Full.flat exD 0).ConsistentAtPos id p₁ (fun _ => false) := by
  intro h
  have key := h (0, true) (by rw [Full.mem_flat]) (fun u hu => ?_) ?_
  · simp at key
  · rw [Full.mem_flat] at hu
    obtain ⟨j, b⟩ := u
    have hj : j = 0 := by
      fin_cases j
      · rfl
      · simp [Full.gap, exD] at hu
    subst hj
    rw [Full.surplus_flat, Full.surplus_flat]
    cases b <;> norm_num [Full.mid, exD, p₁]
  · rw [Full.surplus_flat]
    norm_num [Full.mid, exD, p₁]

/-- The member of the flag at the coordinate `1` (the point `(0, 0)`) disagrees with the
answer `(+, +)` at `(-2, 3)`. -/
theorem flat1_p₂ : ¬ (Full.flat exD 1).ConsistentAtPos id p₂ (fun _ => true) := by
  intro h
  have key := h (1, false) (by rw [Full.mem_flat]) (fun u _ => ?_) ?_
  · simp at key
  · rw [Full.surplus_flat, Full.surplus_flat]
    rcases slot_cases u with rfl | rfl | rfl | rfl <;> norm_num [Full.mid, exD, p₂]
  · rw [Full.surplus_flat]
    norm_num [Full.mid, exD, p₂]

/-- The hypothesis `exD` with the demand of the slot `(1, +)` raised from `-1` to `0`. -/
def exD' : Slot (Fin 2) → ℤ := fun s => if s = (1, true) then 0 else exD s

/-- An instance of `Full.cons_raise` in which a demand is strictly raised: at `(-1, 10)` the
raised slot `(1, +)` has surplus `-10`, below the surplus `9` of the slot `(1, -)`, so the
raised hypothesis agrees with the answer `(-, -)` as well. -/
theorem cons_raise_instance : exD (1, true) < exD' (1, true) ∧
    Full.Cons exD' p₁ (fun _ => false) := by
  refine ⟨by decide, Full.cons_raise exD exD' (fun s => ?_) (fun s hs => ?_) cons_p₁⟩
  · rcases slot_cases s with rfl | rfl | rfl | rfl <;> decide
  · have hs' : s = (1, true) := by
      rcases slot_cases s with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hs (by decide)
    subst hs'
    refine ⟨(1, false), ?_⟩
    rw [Full.surplus_hyp, Full.surplus_hyp]
    norm_num [exD, exD', p₁]

end FlagEx

open FlagEx in
/-- **The flag is not a cover.** The infeasible hypothesis `x₀ ≥ 1, x₀ ≤ -1, x₁ ≥ -1, x₁ ≤ 1`
on two coordinates agrees with the answer `(-, -)` at `(-1, 10)` and with the answer `(+, +)`
at `(-2, 3)`, and every member of its flag disagrees with one of the two answers. -/
theorem Full.flag_not_cover :
    (∃ i, 0 < exD (i, true) + exD (i, false)) ∧
      Full.Cons exD p₁ (fun _ => false) ∧ Full.Cons exD p₂ (fun _ => true) ∧
      ∀ i, ¬ (Full.flat exD i).ConsistentAtPos id p₁ (fun _ => false) ∨
        ¬ (Full.flat exD i).ConsistentAtPos id p₂ (fun _ => true) := by
  refine ⟨exD_infeasible, cons_p₁, cons_p₂, fun i => ?_⟩
  fin_cases i
  · exact Or.inl flat0_p₁
  · exact Or.inr flat1_p₂

end SPLP
