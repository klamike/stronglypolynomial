import Mathlib
import SPLP.Experts

/-!
# Experts of arity 1: explicit formulas

An expert of arity 1 has one slot, one guessed demand and a threshold description. This file
computes the library's market quantities for such experts, with no change to any definition.

* `single s a`: the expert with slot `s`, demand `a` and the zero threshold.
* `best_arity_one`, `gain_arity_one`: best utility and gain in terms of the utility `u` of
  the one option and its payoff `p`: `max 0 u` and `gainOne u p`.
* `best_single`, `gain_single`: for `single s a` the utility is the surplus `val a - sp y s`
  and the payoff is `1` when the feedback on the slot's coordinate is the slot's sign, else
  `-1`.
* `sum_expert_one`, `Phi_arity_one_zero`: a sum over the pool of arity 1 that vanishes on
  experts with a pivot is a double sum over slots and demands; at level `0` the potential is
  `∑ i, slotPot val w i (y i)`, a sum of functions of one coordinate each.
* `min_coord_of_min`: a minimizer of a sum of functions of one coordinate each minimizes each
  of them.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*} {D : ℕ}

/-- The expert of arity 1 with slot `s`, demand `a` and the zero threshold. -/
def single (s : Slot ι) (a : V) : Expert ι V 1 D := (fun _ => s, fun _ => a, none)

/-- Gain of an expert with one option of utility `u` and payoff `p`: the payoff if it bets,
`0` if it stays out, the smaller of the two at a tie. -/
noncomputable def gainOne (u p : ℝ) : ℝ := if 0 < u then p else if u < 0 then 0 else min 0 p

theorem gainOne_of_pos {u : ℝ} (h : 0 < u) (p : ℝ) : gainOne u p = p := by
  simp [gainOne, h]

theorem gainOne_of_neg {u : ℝ} (h : u < 0) (p : ℝ) : gainOne u p = 0 := by
  simp [gainOne, h, not_lt.2 h.le]

theorem gainOne_zero (p : ℝ) : gainOne 0 p = min 0 p := by
  simp [gainOne]

variable [Fintype ι] [DecidableEq ι]

section ArityOne

variable (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ) (e : Expert ι V 1 D)

/-- Best utility of an expert of arity 1. -/
theorem best_arity_one (y : ι → ℝ) :
    best (bidOf val l hist) (dirOf val l hist) e y
      = max 0 (util (bidOf val l hist) (dirOf val l hist) e (some 0) y) := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) (max_le ?_ ?_)
  · intro o _
    cases o with
    | none => rw [util_none]; exact le_max_left _ _
    | some q => rw [Subsingleton.elim q 0]; exact le_max_right _ _
  · rw [← util_none val l hist e y]; exact util_le_best _ _ _ _ _
  · exact util_le_best _ _ _ _ _

/-- Gain of an expert of arity 1. -/
theorem gain_arity_one (y : ι → ℝ) (v : ι → Bool) :
    gain val l hist y v e
      = gainOne (util (bidOf val l hist) (dirOf val l hist) e (some 0) y)
          (pay (dirOf val l hist) e (some 0) (vreal v)) := by
  have hb := best_arity_one val l hist e y
  rcases lt_trichotomy (util (bidOf val l hist) (dirOf val l hist) e (some 0) y) 0
    with h | h | h
  · rw [gainOne_of_neg h]
    rw [max_eq_left h.le] at hb
    refine le_antisymm ?_ (le_minPay _ _ _ _ _ _ ?_)
    · have := minPay_le (bidOf val l hist) (dirOf val l hist) e y (vreal v) none
        (by rw [util_none, hb])
      rwa [pay_none] at this
    · intro o ho
      cases o with
      | none => rw [pay_none]
      | some q =>
        rw [Subsingleton.elim q 0, hb] at ho
        linarith
  · rw [h, gainOne_zero]
    rw [h, max_self] at hb
    refine le_antisymm (le_min ?_ ?_) (le_minPay _ _ _ _ _ _ ?_)
    · have := minPay_le (bidOf val l hist) (dirOf val l hist) e y (vreal v) none
        (by rw [util_none, hb])
      rwa [pay_none] at this
    · exact minPay_le _ _ _ _ _ (some 0) (by rw [h, hb])
    · intro o _
      cases o with
      | none => rw [pay_none]; exact min_le_left _ _
      | some q => rw [Subsingleton.elim q 0]; exact min_le_right _ _
  · rw [gainOne_of_pos h]
    rw [max_eq_right h.le] at hb
    refine le_antisymm (minPay_le _ _ _ _ _ (some 0) hb.symm) (le_minPay _ _ _ _ _ _ ?_)
    intro o ho
    cases o with
    | none => rw [util_none, hb] at ho; linarith
    | some q => rw [Subsingleton.elim q 0]

/-- An expert that does not bid has best utility zero. -/
theorem best_of_inactive {k : ℕ} (e : Expert ι V k D) (h : thr val l hist e = none)
    (y : ι → ℝ) : best (bidOf val l hist) (dirOf val l hist) e y = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) ?_
  · intro o _
    cases o with
    | none => rw [util_none]
    | some q => rw [util_some_of_inactive h]
  · rw [← util_none val l hist e y]; exact util_le_best _ _ _ _ _

end ArityOne

section Single

variable (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ) (s : Slot ι) (a : V)

theorem thr_single : thr val l hist (single s a : Expert ι V 1 D) = some 0 := rfl

theorem util_single (y : ι → ℝ) :
    util (bidOf val l hist) (dirOf val l hist) (single s a : Expert ι V 1 D) (some 0) y
      = val a - sp y s := by
  rw [util_some_of_thr (thr_single val l hist s a)]
  simp [single]

theorem pay_single (v : ι → Bool) :
    pay (dirOf val l hist) (single s a : Expert ι V 1 D) (some 0) (vreal v)
      = if v s.1 = s.2 then 1 else -1 := by
  rw [pay_some_of_thr (thr_single val l hist s a)]
  rfl

/-- Best utility of a single guess: the positive part of its surplus. -/
theorem best_single (y : ι → ℝ) :
    best (bidOf val l hist) (dirOf val l hist) (single s a : Expert ι V 1 D) y
      = max 0 (val a - sp y s) := by
  rw [best_arity_one, util_single]

/-- Gain of a single guess. -/
theorem gain_single (y : ι → ℝ) (v : ι → Bool) :
    gain val l hist y v (single s a : Expert ι V 1 D)
      = gainOne (val a - sp y s) (if v s.1 = s.2 then 1 else -1) := by
  rw [gain_arity_one, util_single, pay_single]

end Single

/-- At level `0` an expert with a pivot does not bid. -/
theorem thr_zero_of_pivot (val : V → ℝ) (hist : ℕ → ι → ℝ) {k : ℕ} (e : Expert ι V k D)
    (h : e.2.2 ≠ none) : thr val 0 hist e = none := by
  obtain ⟨s, a, t⟩ := e
  cases t with
  | none => exact absurd rfl h
  | some t => simp [thr]

variable [Fintype V]

/-- A sum over the pool of arity 1 that vanishes on experts with a pivot is a double sum over
slots and demands. -/
theorem sum_expert_one (f : Expert ι V 1 D → ℝ) (hf : ∀ e, e.2.2 ≠ none → f e = 0) :
    ∑ e, f e = ∑ s : Slot ι, ∑ a : V, f (single s a) := by
  have h1 : ∑ e, f e = ∑ x : Fin 1 → Slot ι, ∑ b : Fin 1 → V, f (x, b, none) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_option]
    have : ∑ t, f (x, b, some t) = 0 :=
      Finset.sum_eq_zero (fun t _ => hf (x, b, some t) (by simp))
    rw [this, add_zero]
  rw [h1]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Slot ι)) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ (fun b => ?_)
  have hx : x = fun _ => x default := funext (fun j => by rw [Subsingleton.elim j default])
  have hb : b = fun _ => b default := funext (fun j => by rw [Subsingleton.elim j default])
  simp only [Equiv.funUnique_apply, single]
  rw [← hx, ← hb]

/-- The part of the level-`0` potential that depends on coordinate `i`. -/
noncomputable def slotPot (val : V → ℝ) (w : Expert ι V 1 D → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∑ a : V, (w (single (i, true) a) * max 0 (val a - t)
    + w (single (i, false) a) * max 0 (val a + t))

/-- **The potential of single guesses is a sum over coordinates.** -/
theorem Phi_arity_one_zero (val : V → ℝ) (hist : ℕ → ι → ℝ) (w : Expert ι V 1 D → ℝ)
    (y : ι → ℝ) : Phi val 0 hist w y = ∑ i, slotPot val w i (y i) := by
  unfold Phi potential
  rw [sum_expert_one]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_bool, slotPot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [best_single, best_single]
    simp [sp, sgn]
  · intro e he
    rw [best_of_inactive val 0 hist e (thr_zero_of_pivot val hist e he), mul_zero]

omit [DecidableEq ι] [Fintype V] in
/-- A minimizer of a sum of functions of one coordinate each minimizes each of them. -/
theorem min_coord_of_min [DecidableEq ι] (φ : ι → ℝ → ℝ) (y : ι → ℝ)
    (h : ∀ y' : ι → ℝ, ∑ i, φ i (y i) ≤ ∑ i, φ i (y' i)) (i : ι) (t : ℝ) :
    φ i (y i) ≤ φ i t := by
  have h1 := h (Function.update y i t)
  have h2 : ∑ j, (φ j (Function.update y i t j) - φ j (y j)) = φ i t - φ i (y i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_sub_distrib] at h2
  linarith

end SPLP
