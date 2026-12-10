import Mathlib
import SPLP.SteepCrossing

/-!
# When the points that are still possible lie near one grid point, one more query suffices

`SPLP/SteepCrossing.lean` shows, for a full hypothesis with at most one coordinate of
positive length (on two coordinates: for every infeasible full hypothesis), that after a list
of answers in which every query is a point that agrees with the earlier answers, a point of
the box of the hypothesis agrees with all answers. Here the last step is added: the box has
half-integral ends, so a box that contains a point within less than `1/2` of a half-integral
point `w` in every coordinate contains `w`, and a query at `w` refutes the hypothesis.

* `Full.not_cons_of_near`: if a point `y` of least maximum surplus of `d` lies within less
  than `1/2` of the half-integral point `w` in every coordinate, `d` agrees with no answer
  at `w`.
* `Full.refuted_of_small_region`: let every coordinate of `d` other than `j₀` be pinned, let
  every query of the list agree, as a pinned hypothesis, with the earlier answers, and let
  every point that agrees with all answers of the list lie within less than `1/2` of `w` in
  every coordinate. Then `d` does not agree with all answers of the list and an answer at `w`.
* `Full.two_dim_refuted_of_small_region`: the same for every infeasible full hypothesis on
  two coordinates.

These statements do not bound a number of queries: they reduce the refutation of the
hypotheses they cover to shrinking the set of points that are still possible, by queries
taken from that set. `SPLP/AliveNoConfine.lean` shows that no tree shrinks that set on all of
its branches (`no_branch_small_region`).
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace Full

/-- **A box that comes close to a grid point contains it.** If the point `y` of least maximum
surplus of the infeasible full hypothesis `d` lies within less than `1/2` of the
half-integral point `w` in every coordinate, then `d` agrees with no answer at `w`. -/
theorem not_cons_of_near (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (y w : ι → ℝ) (hy : (hyp d).top TwoDim.icast y ≤ half d)
    (hw : ∀ j, ∃ m : ℤ, 2 * w j = m) (hnear : ∀ j, |y j - w j| < 1 / 2) (z : ι → Bool) :
    ¬ Cons d w z := by
  obtain ⟨g, hg⟩ := two_half_int d
  have htop : (hyp d).top TwoDim.icast w ≤ half d := by
    refine Hyp.top_le ?_
    rintro ⟨j, b⟩ -
    obtain ⟨m, hm⟩ := hw j
    obtain ⟨h1, h2⟩ := abs_lt.1 (hnear j)
    have hs := ((hyp d).surplus_le_top TwoDim.icast y (Finset.mem_univ (j, b))).trans hy
    rw [surplus_hyp] at hs ⊢
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      -- `2 d (j, -) + m < g + 1` between integers
      have hlt : ((2 * d (j, false) + m : ℤ) : ℝ) < ((g + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have hle : 2 * d (j, false) + m ≤ g := by
        have : 2 * d (j, false) + m < g + 1 := by exact_mod_cast hlt
        omega
      have hle' : ((2 * d (j, false) + m : ℤ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      linarith
    · simp only [↓reduceIte] at hs ⊢
      have hlt : ((2 * d (j, true) - m : ℤ) : ℝ) < ((g + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have hle : 2 * d (j, true) - m ≤ g := by
        have : 2 * d (j, true) - m < g + 1 := by exact_mod_cast hlt
        omega
      have hle' : ((2 * d (j, true) - m : ℤ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      linarith
  exact Hyp.not_consistentAtPos_of_min TwoDim.icast (hyp d) (not_feasible d hinf) w
    (fun q => htop.trans (half_le_top d q)) z

/-- **One more query.** Let every coordinate of the infeasible full hypothesis `d` other than
`j₀` be pinned. Let every query of the list `tr`, as a pinned hypothesis, agree with all
earlier answers of the list, and let every point that agrees, as a pinned hypothesis, with
all answers of the list lie within less than `1/2` of the half-integral point `w` in every
coordinate. Then `d` does not agree with all answers of the list and with an answer at
`w`. -/
theorem refuted_of_small_region (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (j₀ : ι) (hpin : ∀ i, i ≠ j₀ → (d (i, true) : ℝ) + d (i, false) = 2 * half d)
    (tr : List ((ι → ℝ) × (ι → Bool)))
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2)
    (w : ι → ℝ) (hw : ∀ j, ∃ m : ℤ, 2 * w j = m)
    (hsmall : ∀ y : ι → ℝ, (∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) →
      ∀ j, |y j - w j| < 1 / 2)
    (z : ι → Bool) : ¬ ((∀ a ∈ tr, Cons d a.1 a.2) ∧ Cons d w z) := by
  rintro ⟨hc, hz⟩
  obtain ⟨y, hy, hya⟩ := exists_point_of_alive d hinf j₀ hpin tr hc halive
  exact not_cons_of_near d hinf y w hy hw (hsmall y hya) z hz

/-- **Two coordinates: one more query.** Let every query of the list `tr`, as a pinned
hypothesis, agree with all earlier answers of the list, and let every point that agrees with
all answers of the list lie within less than `1/2` of the half-integral point `w` in both
coordinates. Then no infeasible full hypothesis on two coordinates agrees with all answers
of the list and with an answer at `w`. -/
theorem two_dim_refuted_of_small_region (d : Slot (Fin 2) → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((Fin 2 → ℝ) × (Fin 2 → Bool)))
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2)
    (w : Fin 2 → ℝ) (hw : ∀ j, ∃ m : ℤ, 2 * w j = m)
    (hsmall : ∀ y : Fin 2 → ℝ, (∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) →
      ∀ j, |y j - w j| < 1 / 2)
    (z : Fin 2 → Bool) : ¬ ((∀ a ∈ tr, Cons d a.1 a.2) ∧ Cons d w z) := by
  rintro ⟨hc, hz⟩
  obtain ⟨y, hy, hya⟩ := two_dim_exists_point_of_alive d hinf tr hc halive
  exact not_cons_of_near d hinf y w hy hw (hsmall y hya) z hz

end Full

/-! ### Two coordinates: agreement of a pinned hypothesis, and an instance -/

/-- On two coordinates the pinned hypothesis at `y` agrees with the answer `z` at `p` exactly
when `y` lies in front of `p` in the sum of the two coordinates signed by the labels. -/
theorem two_dim_pinAt_iff (y p : Fin 2 → ℝ) (z : Fin 2 → Bool) :
    (pinAt y).ConsistentAtPos id p z ↔
      0 < sgn (z 0) * (y 0 - p 0) + sgn (z 1) * (y 1 - p 1) := by
  constructor
  · intro h
    obtain ⟨m0, h0⟩ := pinAt_forward h 0
    obtain ⟨m1, h1⟩ := pinAt_forward h 1
    fin_cases m0 <;> fin_cases m1 <;> simp only [Fin.zero_eta, Fin.mk_one] at h0 h1 <;>
      nlinarith
  · rintro h ⟨j, c⟩ - hm -
    by_contra hne
    have hneg : sgn c = -sgn (z j) := by
      cases c <;> cases hzj : z j <;> simp_all [sgn]
    have h0 := hm (0, z 0) (Finset.mem_univ _)
    have h1 := hm (1, z 1) (Finset.mem_univ _)
    rw [surplus_pinAt, surplus_pinAt] at h0 h1
    simp only at h0 h1
    rw [hneg] at h0 h1
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at h0 h1 <;> nlinarith

namespace TargetEx

/-- The four queries of the instance: `(-1/5, -1/5)`, `(1/5, 1/5)`, `(-1/5, 1/5)`,
`(1/5, -1/5)`. -/
noncomputable def r₁ : Fin 2 → ℝ := ![-1 / 5, -1 / 5]

@[inherit_doc r₁] noncomputable def r₂ : Fin 2 → ℝ := ![1 / 5, 1 / 5]

@[inherit_doc r₁] noncomputable def r₃ : Fin 2 → ℝ := ![-1 / 5, 1 / 5]

@[inherit_doc r₁] noncomputable def r₄ : Fin 2 → ℝ := ![1 / 5, -1 / 5]

/-- The answers `(+, +)`, `(-, -)`, `(+, -)`, `(-, +)` at the four queries. -/
noncomputable def fourAnswers : List ((Fin 2 → ℝ) × (Fin 2 → Bool)) :=
  [(r₁, fun _ => true), (r₂, fun _ => false), (r₃, ![true, false]), (r₄, ![false, true])]

end TargetEx

open TargetEx in
/-- **An instance of the hypotheses of `Full.two_dim_refuted_of_small_region`.** In the list
of the answers `(+, +)` at `(-1/5, -1/5)`, `(-, -)` at `(1/5, 1/5)`, `(+, -)` at
`(-1/5, 1/5)` and `(-, +)` at `(1/5, -1/5)`, every query agrees, as a pinned hypothesis, with
the earlier answers, and every point that agrees with the four answers lies within less than
`1/2` of the origin in both coordinates. -/
theorem Full.small_region_instance :
    fourAnswers.Pairwise
        (fun a b : (Fin 2 → ℝ) × (Fin 2 → Bool) => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
      ∀ y : Fin 2 → ℝ, (∀ a ∈ fourAnswers, (pinAt y).ConsistentAtPos id a.1 a.2) →
        ∀ j, |y j - (0 : Fin 2 → ℝ) j| < 1 / 2 := by
  constructor
  · simp only [fourAnswers, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_true, two_dim_pinAt_iff]
    norm_num [r₁, r₂, r₃, r₄, sgn]
  · intro y hy j
    have h1 := (two_dim_pinAt_iff y r₁ _).1 (hy (r₁, fun _ => true) (by simp [fourAnswers]))
    have h2 := (two_dim_pinAt_iff y r₂ _).1 (hy (r₂, fun _ => false) (by simp [fourAnswers]))
    have h3 := (two_dim_pinAt_iff y r₃ _).1 (hy (r₃, ![true, false]) (by simp [fourAnswers]))
    have h4 := (two_dim_pinAt_iff y r₄ _).1 (hy (r₄, ![false, true]) (by simp [fourAnswers]))
    norm_num [r₁, r₂, r₃, r₄, sgn] at h1 h2 h3 h4
    rw [abs_lt]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply, sub_zero] <;>
      constructor <;> linarith

end SPLP
