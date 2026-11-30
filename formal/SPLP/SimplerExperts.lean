import Mathlib
import SPLP.FlatMarket
import SPLP.ChildFeedback

/-!
# Simpler experts lose where the library's expert wins

The library's expert guesses `k` slots and bets on **one** of them, the one of largest
utility. `gain_trueExp_eq_one_of_hit_above` shows why this matters: if the feedback is right
on every slot of the hypothesis whose surplus is at least some level `t'` above the expert's
threshold, and one of the expert's slots reaches `t'`, the expert that guesses true demands
wins, whatever the feedback is on the slots below `t'`. Two simpler designs lose this.

**`k` single-slot experts in place of one** (in the run of `SPLP/FlatMarket.lean`, where the
labels agree with the hypothesis `Flat.cycHyp` at every point):

* `Flat.true_single_wealth`: in every run of the market over single guesses, the wealth of
  each of the two single guesses with the true demand is `((1 - η)(1 + η))^m` after `2m`
  steps; `Flat.true_single_log` : its logarithm is `m · log ((1 - η)(1 + η))`, and
  `log ((1 - η)(1 + η)) < 0`.
* `Flat.true_pair_gain`: at the same proposals and labels, the expert of arity 2 that
  guesses both true demands has gain `1` at every step.

**An expert that bets on every slot above its threshold.** `basketPay val H t y v` is the
payoff of holding one unit of every slot of `H` whose surplus at `y` exceeds `t`.

* `basket_loses`: three coordinates, the feasible hypothesis `x 0 ≥ 2`, `x 1 ≥ 1`,
  `x 2 ≥ 1`, the proposal `0` and the label vector `(+, -, -)`, which agrees with the
  hypothesis at `0` and is right on every slot of surplus at least `2`. The library's expert
  of arity 3 with the true demands and threshold `0` has gain `1`; the bet on every slot above
  `0` pays `-1`.

`basketPay` is a definition made here; the library has no expert of this kind, and no run of
a market with such experts is formalized.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

namespace Flat

variable {η : ℝ} {D : ℕ}

/-- **The true single guesses lose.** In every run of the market over single guesses with
the labels of `awayRule`, the single guess with the true demand of either slot of `cycHyp`
has wealth `((1 - η)(1 + η))^m` after `2m` steps. -/
theorem true_single_wealth {w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ} {y : ℕ → Fin 2 → ℝ}
    (h1 : 1 / 3 < η) (h2 : η < 1) (hr : FlatRun (intVal 1) η awayRule w y)
    (s : Slot (Fin 2)) (hs : s ∈ cycHyp.S) (m : ℕ) :
    w (2 * m) (trueExp cycHyp (fun _ => s) none) = ((1 - η) * (1 + η)) ^ m := by
  have hI := (run_inv h1 h2 hr (2 * m)).1
  have hb : (2 * m).bodd = false := by simp
  have hd : (2 * m).div2 = m := by rw [Nat.div2_val]; omega
  rw [hb, hd] at hI
  simp only [cycHyp, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · have e : trueExp cycHyp (fun _ : Fin 1 => ((0 : Fin 2), true)) none
        = (single (0, true) 1 : Expert (Fin 2) (Fin 3) 1 D) := rfl
    rw [e, hI 0 true 1]
    simp [wt, fOf]
  · have e : trueExp cycHyp (fun _ : Fin 1 => ((1 : Fin 2), true)) none
        = (single (1, true) 2 : Expert (Fin 2) (Fin 3) 1 D) := rfl
    rw [e, hI 1 true 2]
    simp [wt, gOf]

/-- The logarithm of that wealth is `m · log ((1 - η)(1 + η))`, and the factor is negative:
the average log gain of the true single guesses per two steps is negative. -/
theorem true_single_log {w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ} {y : ℕ → Fin 2 → ℝ}
    (h1 : 1 / 3 < η) (h2 : η < 1) (hr : FlatRun (intVal 1) η awayRule w y)
    (s : Slot (Fin 2)) (hs : s ∈ cycHyp.S) (m : ℕ) :
    Real.log (w (2 * m) (trueExp cycHyp (fun _ => s) none))
        = m * Real.log ((1 - η) * (1 + η)) ∧
      Real.log ((1 - η) * (1 + η)) < 0 := by
  rw [true_single_wealth h1 h2 hr s hs m, Real.log_pow]
  refine ⟨rfl, Real.log_neg (q_pos h1 h2) ?_⟩
  nlinarith

/-- **The expert of arity 2 wins.** At each point of the cycle, with the labels of
`awayRule`, the expert that guesses both true demands of `cycHyp` (threshold `0`) has
gain `1`. -/
theorem true_pair_gain (o : Bool) (hist : ℕ → Fin 2 → ℝ) :
    gain (intVal 1) 0 hist (cycPt o) (awayRule (cycPt o))
      (trueExp cycHyp ![(0, true), (1, true)] none : Expert (Fin 2) (Fin 3) 2 D) = 1 := by
  refine gain_trueExp_eq_one_of_hit_above (t := 0) ![(0, true), (1, true)]
    (thr_trueExp_none _ _ _ _ _) (cycPt o) (awayRule (cycPt o)) 1 one_pos ?_ ?_ ?_
  · intro s hs h
    simp only [cycHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [cycHyp_surplus_zero] at h
      rw [awayRule_cycPt]
      cases o
      · simp [cycPt, pOf] at h
        linarith
      · simp
    · rw [cycHyp_surplus_one] at h
      rw [awayRule_cycPt]
      cases o
      · simp
      · simp [cycPt, pOf] at h
        norm_num at h
  · intro q
    fin_cases q <;> simp [cycHyp]
  · cases o
    · refine ⟨1, ?_⟩
      show 1 ≤ cycHyp.surplus (intVal 1) (cycPt false) (1, true)
      rw [cycHyp_surplus_one]
      simp [cycPt, pOf]
    · refine ⟨0, ?_⟩
      show 1 ≤ cycHyp.surplus (intVal 1) (cycPt true) (0, true)
      rw [cycHyp_surplus_zero]
      simp [cycPt, pOf]

/-- In every run of the market over single guesses, at every step, the expert of arity 2
with both true demands would have gain `1` under the proposal and labels of that step. -/
theorem true_pair_gain_run {w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ} {y : ℕ → Fin 2 → ℝ}
    (h1 : 1 / 3 < η) (h2 : η < 1) (hr : FlatRun (intVal 1) η awayRule w y) (n : ℕ)
    (hist : ℕ → Fin 2 → ℝ) (D' : ℕ) :
    gain (intVal 1) 0 hist (y n) (awayRule (y n))
      (trueExp cycHyp ![(0, true), (1, true)] none : Expert (Fin 2) (Fin 3) 2 D') = 1 := by
  rw [(run_inv h1 h2 hr n).2]
  exact true_pair_gain _ hist

end Flat

/-! ### A bet on every slot above the threshold -/

/-- Payoff, under the feedback `v`, of one unit of every slot of `H` whose surplus at `y`
exceeds `t`. -/
noncomputable def basketPay {ι V : Type*} (val : V → ℝ) (H : Hyp ι V) (t : ℝ) (y : ι → ℝ)
    (v : ι → Bool) : ℝ :=
  ∑ s ∈ H.S.filter (fun s => t < H.surplus val y s), (if v s.1 = s.2 then (1 : ℝ) else -1)

/-- The hypothesis `x 0 ≥ 2`, `x 1 ≥ 1`, `x 2 ≥ 1` with demand values in `{-2, …, 2}`. -/
def basketHyp : Hyp (Fin 3) (Fin 5) where
  S := {(0, true), (1, true), (2, true)}
  ne := ⟨(0, true), by simp⟩
  a := fun s => if s.1 = 0 then 4 else 3

theorem basketHyp_surplus (i : Fin 3) :
    basketHyp.surplus (intVal 2) (fun _ => 0) (i, true) = if i = 0 then 2 else 1 := by
  fin_cases i <;> simp [Hyp.surplus, basketHyp, intVal, sp] <;> norm_num

/-- **A bet on every slot above the threshold loses where the library's expert wins.** For
`basketHyp`, the proposal `0` and the labels `(+, -, -)`:

* the labels agree with the hypothesis at the proposal, and the hypothesis is feasible;
* the labels are right on every slot whose surplus is at least `2`;
* the library's expert with the three true demands and threshold `0` has gain `1`;
* the bet on every slot of surplus above `0` pays `-1`. -/
theorem basket_loses (hist : ℕ → Fin 3 → ℝ) (D : ℕ) :
    let z : Fin 3 → Bool := fun i => decide (i = 0)
    basketHyp.ConsistentAt (intVal 2) (fun _ => 0) z ∧
    (∃ x : Fin 3 → ℝ, ∀ s ∈ basketHyp.S, intVal 2 (basketHyp.a s) ≤ sp x s) ∧
    (∀ s ∈ basketHyp.S, 2 ≤ basketHyp.surplus (intVal 2) (fun _ => 0) s → z s.1 = s.2) ∧
    gain (intVal 2) 0 hist (fun _ => 0) z
      (trueExp basketHyp ![(0, true), (1, true), (2, true)] none : Expert (Fin 3) (Fin 5) 3 D)
        = 1 ∧
    basketPay (intVal 2) basketHyp 0 (fun _ => 0) z = -1 := by
  intro z
  have hmem : ∀ s ∈ basketHyp.S, ∃ i, s = (i, true) := by
    intro s hs
    simp only [basketHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hright : ∀ s ∈ basketHyp.S,
      2 ≤ basketHyp.surplus (intVal 2) (fun _ => 0) s → z s.1 = s.2 := by
    intro s hs h
    obtain ⟨i, rfl⟩ := hmem s hs
    rw [basketHyp_surplus] at h
    by_cases hi : i = 0
    · simp [z, hi]
    · simp only [hi, ite_false] at h
      norm_num at h
  refine ⟨?_, ?_, hright, ?_, ?_⟩
  · intro s hs hmax _
    obtain ⟨i, rfl⟩ := hmem s hs
    have h0 := hmax (0, true) (by simp [basketHyp])
    rw [basketHyp_surplus, basketHyp_surplus] at h0
    by_cases hi : i = 0
    · simp [z, hi]
    · simp only [hi, ite_false] at h0
      norm_num at h0
  · refine ⟨fun i => if i = 0 then 2 else 1, ?_⟩
    intro s hs
    simp only [basketHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp [basketHyp, intVal, sp, sgn] <;> norm_num
  · refine gain_trueExp_eq_one_of_hit_above (t := 0) ![(0, true), (1, true), (2, true)]
      (thr_trueExp_none _ _ _ _ _) (fun _ => 0) z 2 (by norm_num) hright ?_ ⟨0, ?_⟩
    · intro q
      fin_cases q <;> simp [basketHyp]
    · show 2 ≤ basketHyp.surplus (intVal 2) (fun _ => 0) (0, true)
      rw [basketHyp_surplus]
      simp
  · have hfilter : basketHyp.S.filter
        (fun s => 0 < basketHyp.surplus (intVal 2) (fun _ => 0) s) = basketHyp.S := by
      refine Finset.filter_true_of_mem (fun s hs => ?_)
      obtain ⟨i, rfl⟩ := hmem s hs
      rw [basketHyp_surplus]
      split_ifs <;> norm_num
    rw [basketPay, hfilter]
    simp [basketHyp, z]
