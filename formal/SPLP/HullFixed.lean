import Mathlib
import SPLP.LineChild

/-!
# Ruled out: uniform weight on the product hull of the survivors has a fixed point

The hull rule on two coordinates. Its state is a finite set `A` of infeasible hypotheses with
all four slots (the survivors). Its weight is `1` on every infeasible hypothesis in the product
hull of `A`: the hypotheses `pairHyp c₀ c₁` whose pair of demands `c_i = (x_i ≥ ·, x_i ≤ ·)` on
the coordinate `i` is the pair of some member of `A`, for `i = 0, 1`. The hull contains `A`, so
no survivor ever loses weight, and it is described by two lists of pairs. The query is a
minimizer of the summed maximum surplus of the weighted hypotheses (`hullPot`), and the answer
`z` at `p` replaces `A` by its members that agree with `z` at `p`.

Integer demands (`V = ℤ`, read as real numbers), here in `[-6, 6]`.

* `pairHyp`, `Hyp.pairAt`, `hullPot`: the hull and its potential.
* `pairHyp_top`, `pairHyp_feasible_iff`: the maximum surplus and the feasibility of
  `pairHyp c₀ c₁`.
* `fixA`: four infeasible hypotheses, with demands `(x₀ ≥, x₀ ≤, x₁ ≥, x₁ ≤)` =
  `(3,-3,0,2)`, `(1,0,2,-2)`, `(5,-5,0,4)`, `(0,5,6,-6)`. `hullPot_fixA`: 12 of the 16 products
  of their pairs are infeasible, and the potential is the sum of their maximum surpluses.
* `hull_fixed`: **the state `fixA` is a fixed point.** All four members are infeasible, the
  origin minimizes the potential of their hull, and all four agree with the answer "all labels
  `+`" at the origin. So if the rule asks at the origin, which is a legal query, that answer
  returns the same state, the same weights and the same query, for ever, while four infeasible
  hypotheses remain consistent.

The reason: the weight of the eight infeasible hypotheses of the hull that are not survivors
balances the survivors at the origin; an exact halving query on the four survivors could not
keep all of them. Not proved: that the origin is the only minimizer (it is not), and that the
state `fixA` is reached from the initial state of the rule. The fixed point found by the
experiment for demands in `[-3, 3]` has 85 survivors (`notes/fc/hull_trace.py`, not
formalized).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace SPLP

open Finset

variable {V : Type*}

/-- The hypothesis on two coordinates with all four slots and the demands `x_i ≥ c_i.1`,
`x_i ≤ -c_i.2` (slot `(i, +)` carries `c_i.1`, slot `(i, -)` carries `c_i.2`). -/
def pairHyp (c₀ c₁ : V × V) : Hyp (Fin 2) V where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.1 = 0 then (if s.2 then c₀.1 else c₀.2) else (if s.2 then c₁.1 else c₁.2)

/-- The pair of demands of a hypothesis on the coordinate `i`. -/
def Hyp.pairAt (H : Hyp (Fin 2) V) (i : Fin 2) : V × V := (H.a (i, true), H.a (i, false))

/-- The maximum of the four surpluses `l₀ - q₀`, `b₀ + q₀`, `l₁ - q₁`, `b₁ + q₁`. -/
noncomputable def top4 (l₀ b₀ l₁ b₁ : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  max (max (l₀ - q 0) (b₀ + q 0)) (max (l₁ - q 1) (b₁ + q 1))

theorem pairHyp_surplus (val : V → ℝ) (c₀ c₁ : V × V) (q : Fin 2 → ℝ) :
    (pairHyp c₀ c₁).surplus val q (0, true) = val c₀.1 - q 0 ∧
    (pairHyp c₀ c₁).surplus val q (0, false) = val c₀.2 + q 0 ∧
    (pairHyp c₀ c₁).surplus val q (1, true) = val c₁.1 - q 1 ∧
    (pairHyp c₀ c₁).surplus val q (1, false) = val c₁.2 + q 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Hyp.surplus, sp, sgn, pairHyp]

/-- The maximum surplus of `pairHyp c₀ c₁`. -/
theorem pairHyp_top (val : V → ℝ) (c₀ c₁ : V × V) (q : Fin 2 → ℝ) :
    (pairHyp c₀ c₁).top val q = top4 (val c₀.1) (val c₀.2) (val c₁.1) (val c₁.2) q := by
  obtain ⟨h1, h2, h3, h4⟩ := pairHyp_surplus val c₀ c₁ q
  unfold top4
  refine le_antisymm (Hyp.top_le ?_) ?_
  · rintro ⟨i, c⟩ -
    fin_cases i <;> cases c
    · show (pairHyp c₀ c₁).surplus val q (0, false) ≤ _
      rw [h2]
      exact le_max_of_le_left (le_max_right _ _)
    · show (pairHyp c₀ c₁).surplus val q (0, true) ≤ _
      rw [h1]
      exact le_max_of_le_left (le_max_left _ _)
    · show (pairHyp c₀ c₁).surplus val q (1, false) ≤ _
      rw [h4]
      exact le_max_of_le_right (le_max_right _ _)
    · show (pairHyp c₀ c₁).surplus val q (1, true) ≤ _
      rw [h3]
      exact le_max_of_le_right (le_max_left _ _)
  · have m : ∀ s, (pairHyp c₀ c₁).surplus val q s ≤ (pairHyp c₀ c₁).top val q := fun s =>
      Hyp.surplus_le_top val _ q (Finset.mem_univ s)
    rw [← h1, ← h2, ← h3, ← h4]
    exact max_le (max_le (m _) (m _)) (max_le (m _) (m _))

/-- `pairHyp c₀ c₁` is feasible iff neither coordinate carries contradicting demands. -/
theorem pairHyp_feasible_iff (val : V → ℝ) (c₀ c₁ : V × V) :
    (pairHyp c₀ c₁).Feasible val ↔ val c₀.1 + val c₀.2 ≤ 0 ∧ val c₁.1 + val c₁.2 ≤ 0 := by
  constructor
  · intro h
    have h0 := h 0 (Finset.mem_univ _) (Finset.mem_univ _)
    have h1 := h 1 (Finset.mem_univ _) (Finset.mem_univ _)
    simp [pairHyp] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i - -
    fin_cases i
    · simpa [pairHyp] using h0
    · simpa [pairHyp] using h1

open Classical in
/-- **The potential of the hull rule** at the state `A`: the sum, over the infeasible
hypotheses `pairHyp c₀ c₁` with `c₀` the coordinate-0 pair of a member of `A` and `c₁` the
coordinate-1 pair of a member of `A`, of the maximum surplus at `p`. -/
noncomputable def hullPot [DecidableEq V] (val : V → ℝ) (A : Finset (Hyp (Fin 2) V))
    (p : Fin 2 → ℝ) : ℝ :=
  ∑ c₀ ∈ A.image (fun H => H.pairAt 0), ∑ c₁ ∈ A.image (fun H => H.pairAt 1),
    if (pairHyp c₀ c₁).Feasible val then 0 else (pairHyp c₀ c₁).top val p

/-! ### The fixed point -/

/-- Integer demands read as real numbers. -/
def zVal : ℤ → ℝ := fun v => (v : ℝ)

open Classical in
/-- The four survivors, with demands `(x₀ ≥, x₀ ≤, x₁ ≥, x₁ ≤)` equal to `(3,-3,0,2)`,
`(1,0,2,-2)`, `(5,-5,0,4)`, `(0,5,6,-6)` in the convention of `pairHyp`. -/
noncomputable def fixA : Finset (Hyp (Fin 2) ℤ) :=
  {pairHyp (3, -3) (0, 2), pairHyp (1, 0) (2, -2), pairHyp (5, -5) (0, 4),
    pairHyp (0, 5) (6, -6)}

theorem mem_fixA (H : Hyp (Fin 2) ℤ) :
    H ∈ fixA ↔ H = pairHyp (3, -3) (0, 2) ∨ H = pairHyp (1, 0) (2, -2) ∨
      H = pairHyp (5, -5) (0, 4) ∨ H = pairHyp (0, 5) (6, -6) := by
  simp [fixA]

/-- The demands of the four survivors lie in `[-6, 6]`. -/
theorem fixA_range (H : Hyp (Fin 2) ℤ) (hH : H ∈ fixA) (s : Slot (Fin 2)) :
    -6 ≤ H.a s ∧ H.a s ≤ 6 := by
  obtain ⟨i, c⟩ := s
  rcases (mem_fixA H).1 hH with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases c <;>
    simp [pairHyp]

theorem fixA_pairs :
    fixA.image (fun H => H.pairAt 0) = {((3, -3) : ℤ × ℤ), (1, 0), (5, -5), (0, 5)} ∧
    fixA.image (fun H => H.pairAt 1) = {((0, 2) : ℤ × ℤ), (2, -2), (0, 4), (6, -6)} := by
  constructor <;> simp [fixA, Finset.image_insert, Hyp.pairAt, pairHyp]

/-- **The potential of the hull of `fixA`**: the sum of the maximum surpluses of the 12
infeasible products of the pairs of its members. -/
theorem hullPot_fixA (q : Fin 2 → ℝ) :
    hullPot zVal fixA q
      = top4 3 (-3) 0 2 q + top4 3 (-3) 0 4 q
        + (top4 1 0 0 2 q + top4 1 0 2 (-2) q + top4 1 0 0 4 q + top4 1 0 6 (-6) q)
        + (top4 5 (-5) 0 2 q + top4 5 (-5) 0 4 q)
        + (top4 0 5 0 2 q + top4 0 5 2 (-2) q + top4 0 5 0 4 q + top4 0 5 6 (-6) q) := by
  unfold hullPot
  rw [fixA_pairs.1, fixA_pairs.2]
  have o1 : ((3, -3) : ℤ × ℤ) ∉ ({(1, 0), (5, -5), (0, 5)} : Finset (ℤ × ℤ)) := by decide
  have o2 : ((1, 0) : ℤ × ℤ) ∉ ({(5, -5), (0, 5)} : Finset (ℤ × ℤ)) := by decide
  have o3 : ((5, -5) : ℤ × ℤ) ∉ ({(0, 5)} : Finset (ℤ × ℤ)) := by decide
  have i1 : ((0, 2) : ℤ × ℤ) ∉ ({(2, -2), (0, 4), (6, -6)} : Finset (ℤ × ℤ)) := by decide
  have i2 : ((2, -2) : ℤ × ℤ) ∉ ({(0, 4), (6, -6)} : Finset (ℤ × ℤ)) := by decide
  have i3 : ((0, 4) : ℤ × ℤ) ∉ ({(6, -6)} : Finset (ℤ × ℤ)) := by decide
  rw [Finset.sum_insert o1, Finset.sum_insert o2, Finset.sum_insert o3, Finset.sum_singleton]
  simp only [Finset.sum_insert i1, Finset.sum_insert i2, Finset.sum_insert i3,
    Finset.sum_singleton, pairHyp_feasible_iff, pairHyp_top, zVal]
  norm_num
  ring

/-- **A fixed point of the hull rule.** The four hypotheses of `fixA` are infeasible; the
origin minimizes the potential of the hull of `fixA`; and every member of `fixA` agrees with
the answer "all labels `+`" at the origin, so that answer leaves the state `fixA` unchanged. -/
theorem hull_fixed :
    (∀ H ∈ fixA, ¬ H.Feasible zVal) ∧
    (∀ q : Fin 2 → ℝ, hullPot zVal fixA (fun _ => 0) ≤ hullPot zVal fixA q) ∧
    (∀ H ∈ fixA, H.ConsistentAtPos zVal (fun _ => (0 : ℝ)) (fun _ => true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    rcases (mem_fixA H).1 hH with rfl | rfl | rfl | rfl <;>
      rw [pairHyp_feasible_iff] <;> norm_num [zVal]
  · intro q
    rw [hullPot_fixA, hullPot_fixA]
    have a1 : ∀ l₀ b₀ l₁ b₁ : ℝ, l₀ - q 0 ≤ top4 l₀ b₀ l₁ b₁ q := fun _ _ _ _ =>
      le_max_of_le_left (le_max_left _ _)
    have a2 : ∀ l₀ b₀ l₁ b₁ : ℝ, b₀ + q 0 ≤ top4 l₀ b₀ l₁ b₁ q := fun _ _ _ _ =>
      le_max_of_le_left (le_max_right _ _)
    have a3 : ∀ l₀ b₀ l₁ b₁ : ℝ, l₁ - q 1 ≤ top4 l₀ b₀ l₁ b₁ q := fun _ _ _ _ =>
      le_max_of_le_right (le_max_left _ _)
    have a4 : ∀ l₀ b₀ l₁ b₁ : ℝ, b₁ + q 1 ≤ top4 l₀ b₀ l₁ b₁ q := fun _ _ _ _ =>
      le_max_of_le_right (le_max_right _ _)
    have e0 : top4 3 (-3) 0 2 (fun _ => 0) + top4 3 (-3) 0 4 (fun _ => 0)
        + (top4 1 0 0 2 (fun _ => 0) + top4 1 0 2 (-2) (fun _ => 0) + top4 1 0 0 4 (fun _ => 0)
          + top4 1 0 6 (-6) (fun _ => 0))
        + (top4 5 (-5) 0 2 (fun _ => 0) + top4 5 (-5) 0 4 (fun _ => 0))
        + (top4 0 5 0 2 (fun _ => 0) + top4 0 5 2 (-2) (fun _ => 0) + top4 0 5 0 4 (fun _ => 0)
          + top4 0 5 6 (-6) (fun _ => 0)) = 52 := by
      simp only [top4]
      norm_num
    rw [e0]
    linarith [a1 3 (-3) 0 2, a4 3 (-3) 0 4, a4 1 0 0 2, a3 1 0 2 (-2), a4 1 0 0 4,
      a3 1 0 6 (-6), a1 5 (-5) 0 2, a1 5 (-5) 0 4, a2 0 5 0 2, a2 0 5 2 (-2), a2 0 5 0 4,
      a3 0 5 6 (-6)]
  · intro H hH
    refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
    rintro ⟨i, c⟩ - hne
    have hc : c = false := by
      cases c
      · rfl
      · exact absurd rfl hne
    subst hc
    rcases (mem_fixA H).1 hH with rfl | rfl | rfl | rfl
    · refine ⟨(0, true), Finset.mem_univ _, ?_⟩
      fin_cases i <;> norm_num [Hyp.surplus, sp, sgn, pairHyp, zVal]
    · refine ⟨(1, true), Finset.mem_univ _, ?_⟩
      fin_cases i <;> norm_num [Hyp.surplus, sp, sgn, pairHyp, zVal]
    · refine ⟨(0, true), Finset.mem_univ _, ?_⟩
      fin_cases i <;> norm_num [Hyp.surplus, sp, sgn, pairHyp, zVal]
    · refine ⟨(1, true), Finset.mem_univ _, ?_⟩
      fin_cases i <;> norm_num [Hyp.surplus, sp, sgn, pairHyp, zVal]

open Classical in
/-- **The answer returns the same state.** The update of the hull rule (keep the members that
agree with the answer) at the state `fixA`, the query `0` and the answer "all labels `+`" is
`fixA` again, and `fixA` has four members. -/
theorem hull_fixed_state :
    fixA.filter (fun H => H.ConsistentAtPos zVal (fun _ => (0 : ℝ)) (fun _ => true)) = fixA ∧
      fixA.card = 4 := by
  refine ⟨Finset.filter_true_of_mem hull_fixed.2.2, ?_⟩
  have hinj : ∀ c₀ c₁ d₀ d₁ : ℤ × ℤ, pairHyp c₀ c₁ = pairHyp d₀ d₁ → c₀ = d₀ := by
    intro c₀ c₁ d₀ d₁ h
    have h1 := congrArg (fun H : Hyp (Fin 2) ℤ => H.a (0, true)) h
    have h2 := congrArg (fun H : Hyp (Fin 2) ℤ => H.a (0, false)) h
    simp [pairHyp] at h1 h2
    exact Prod.ext h1 h2
  unfold fixA
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h
    have := hinj _ _ _ _ (Finset.mem_singleton.1 h)
    exact absurd this (by decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact absurd (hinj _ _ _ _ h) (by decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact absurd (hinj _ _ _ _ h) (by decide)

end SPLP
