import Mathlib
import SPLP.SingleSlot
import SPLP.Summary

/-!
# A market over single guesses without recursion cycles on two coordinates

With experts of arity 1 and no pivots the market potential is a sum of functions of one
coordinate each (`Phi_arity_one_zero`): the pool is a product of independent pools, one per
slot. `FlatRun val η ρ w y` is a run of that market without recursion: the proposal `y n`
minimizes the level-`0` potential for the wealth `w n`, the labels `ρ (y n)` are queried at
the proposal itself and are used as feedback, and every expert's wealth is multiplied by
`1 + η * gain`. All quantities are the library's `Phi` and `gain`.

The instance: two coordinates, demands `-1, 0, 1` (`intVal 1`), the feasible hypothesis
`cycHyp` with the two demands `x 0 ≥ 0` and `x 1 ≥ 1`, and the label rule `awayRule`: the
label of a coordinate is `+` exactly when its slot has the larger surplus (ties: both `+`).
The rule agrees with `cycHyp` at every point (`awayRule_consistent`).

* `product_market_cycles`: for every rate `1/3 < η < 1` a run from unit wealth exists, and in
  **every** such run the proposals are `(0, 0), (-1, 1), (0, 0), (-1, 1), …` for ever; none
  of them meets both demands.

The proof keeps an invariant: after `2m` steps the wealth of the six experts `x 0 ≥ 0`,
`x 0 ≥ 1`, `x 0 ≤ -1`, `x 1 ≤ 0`, `x 1 ≤ -1`, `x 1 ≥ 1` is `(1 - η²)^m` and all other wealth
is `1`; the minimizer of each one-coordinate potential is then unique.

Scope. One hypothesis, one label rule, rates above `1/3`, and proposals only: nothing is
said about rates `η ≤ 1/3`, about other pools, or about a rule that would read the answer off
the sequence of proposals.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-- A run of the market over single guesses without recursion. -/
structure FlatRun {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {D : ℕ}
    (val : V → ℝ) (η : ℝ) (ρ : (ι → ℝ) → (ι → Bool))
    (w : ℕ → Expert ι V 1 D → ℝ) (y : ℕ → ι → ℝ) : Prop where
  /-- unit wealth at the start -/
  init : ∀ e, w 0 e = 1
  /-- every proposal minimizes the level-`0` potential of the current wealth -/
  min : ∀ n y', Phi val 0 (fun _ _ => 0) (w n) (y n) ≤ Phi val 0 (fun _ _ => 0) (w n) y'
  /-- multiplicative update with the labels at the proposal as feedback -/
  upd : ∀ n e, w (n + 1) e
    = w n e * (1 + η * gain val 0 (fun _ _ => 0) (y n) (ρ (y n)) e)

namespace Flat

/-- The hypothesis `x 0 ≥ 0`, `x 1 ≥ 1` with demand values in `{-1, 0, 1}`. -/
def cycHyp : Hyp (Fin 2) (Fin 3) where
  S := {(0, true), (1, true)}
  ne := ⟨(0, true), by simp⟩
  a := fun s => if s.1 = 0 then 1 else 2

/-- The label rule: a coordinate is labelled `+` exactly when its slot of `cycHyp` has a
surplus at least as large as the other one. -/
noncomputable def awayRule (x : Fin 2 → ℝ) : Fin 2 → Bool :=
  fun i => if i = 0 then decide (1 - x 1 ≤ 0 - x 0) else decide (0 - x 0 ≤ 1 - x 1)

theorem cycHyp_surplus_zero (x : Fin 2 → ℝ) :
    cycHyp.surplus (intVal 1) x (0, true) = 0 - x 0 := by
  simp [Hyp.surplus, cycHyp, intVal, sp, sgn]

theorem cycHyp_surplus_one (x : Fin 2 → ℝ) :
    cycHyp.surplus (intVal 1) x (1, true) = 1 - x 1 := by
  simp [Hyp.surplus, cycHyp, intVal, sp, sgn]
  norm_num

/-- The rule agrees with `cycHyp` at every point. -/
theorem awayRule_consistent (x : Fin 2 → ℝ) :
    cycHyp.ConsistentAt (intVal 1) x (awayRule x) := by
  intro s hs hmax _
  simp only [cycHyp, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · have := hmax (1, true) (by simp [cycHyp])
    rw [cycHyp_surplus_zero, cycHyp_surplus_one] at this
    simp [awayRule]
    linarith
  · have := hmax (0, true) (by simp [cycHyp])
    rw [cycHyp_surplus_zero, cycHyp_surplus_one] at this
    simp [awayRule]
    linarith

/-- The point `(0, 1)` meets both demands of `cycHyp`. -/
theorem cycHyp_feasible :
    ∃ x : Fin 2 → ℝ, ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp x s := by
  refine ⟨fun i => if i = 0 then 0 else 1, ?_⟩
  intro s hs
  have h0 := cycHyp_surplus_zero (fun i => if i = 0 then 0 else 1)
  have h1 := cycHyp_surplus_one (fun i => if i = 0 then 0 else 1)
  simp only [cycHyp, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · simp only [Hyp.surplus] at h0
    simp at h0
    linarith
  · simp only [Hyp.surplus] at h1
    simp at h1
    linarith

/-! ### The cycle -/

/-- The first coordinate of the proposal: `0` at even steps, `-1` at odd steps. -/
def pOf (o : Bool) : ℝ := if o then -1 else 0

/-- The proposal at a step of parity `o`: `(0, 0)` or `(-1, 1)`. -/
def cycPt (o : Bool) : Fin 2 → ℝ := fun i => if i = 0 then pOf o else -pOf o

/-- The proposal at step `n`. -/
def cycP (n : ℕ) : Fin 2 → ℝ := cycPt n.bodd

/-- No proposal of the cycle meets both demands of `cycHyp`. -/
theorem cycPt_misses (o : Bool) : ¬ ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp (cycPt o) s := by
  intro h
  have h0 := h (0, true) (by simp [cycHyp])
  have h1 := h (1, true) (by simp [cycHyp])
  have e0 := cycHyp_surplus_zero (cycPt o)
  have e1 := cycHyp_surplus_one (cycPt o)
  simp only [Hyp.surplus] at e0 e1
  cases o
  · simp [cycPt, pOf] at e1
    linarith
  · simp [cycPt, pOf] at e0
    linarith

theorem awayRule_cycPt (o : Bool) (i : Fin 2) :
    awayRule (cycPt o) i = if i = 0 then o else !o := by
  cases o <;> fin_cases i <;> simp [awayRule, cycPt, pOf]

/-! ### The invariant -/

variable (η : ℝ)

/-- Factor of the experts that lose at even steps. -/
def fOf (o : Bool) : ℝ := if o then 1 - η else 1

/-- Factor of the experts that win at even steps. -/
def gOf (o : Bool) : ℝ := if o then 1 + η else 1

/-- The wealth of the single guess with slot `(i, b)` and demand `a`. -/
def wt (Q f g : ℝ) (i : Fin 2) (b : Bool) (a : Fin 3) : ℝ :=
  if b = decide (i = 0) then (if 1 ≤ a.val then Q * f else 1)
  else (if a.val = 2 then Q * g else 1)

variable {D : ℕ}

/-- The invariant at a step of parity `o`. -/
def Inv (Q : ℝ) (o : Bool) (w : Expert (Fin 2) (Fin 3) 1 D → ℝ) : Prop :=
  ∀ i b a, w (single (i, b) a) = wt Q (fOf η o) (gOf η o) i b a

/-- The one-coordinate potential under the invariant. -/
noncomputable def psi (Q f g t : ℝ) : ℝ :=
  max 0 (-1 - t) + max 0 (-1 + t) + Q * f * max 0 (-t) + max 0 t
    + Q * f * max 0 (1 - t) + Q * g * max 0 (1 + t)

theorem psi_even_lt {Q t : ℝ} (hQ : 0 < Q) (ht : t ≠ 0) : psi Q 1 1 0 < psi Q 1 1 t := by
  have e : psi Q 1 1 0 = 2 * Q := by
    simp [psi]
    ring
  rw [e]
  unfold psi
  have a1 := le_max_left 0 (-1 - t)
  have a2 := le_max_left 0 (-1 + t)
  have a3 := le_max_left 0 (-t)
  have a3' := le_max_right 0 (-t)
  have a4 := le_max_left 0 t
  have a4' := le_max_right 0 t
  have a5 := le_max_right 0 (1 - t)
  have a6 := le_max_right 0 (1 + t)
  have b3 := mul_le_mul_of_nonneg_left a3 hQ.le
  have b3' := mul_le_mul_of_nonneg_left a3' hQ.le
  have b5 := mul_le_mul_of_nonneg_left a5 hQ.le
  have b6 := mul_le_mul_of_nonneg_left a6 hQ.le
  rcases lt_or_gt_of_ne ht with h | h
  · have := mul_pos hQ (neg_pos.2 h)
    nlinarith
  · nlinarith

theorem psi_odd_lt {Q t : ℝ} (hQ : 0 < Q) (h1 : 1 / 3 < η) (h2 : η < 1) (ht : t ≠ -1) :
    psi Q (1 - η) (1 + η) (-1) < psi Q (1 - η) (1 + η) t := by
  have e : psi Q (1 - η) (1 + η) (-1) = 3 * (Q * (1 - η)) := by
    simp [psi]
    norm_num
    ring
  rw [e]
  unfold psi
  have hf : 0 < Q * (1 - η) := mul_pos hQ (by linarith)
  have hg : 0 < Q * (1 + η) := mul_pos hQ (by linarith)
  have a1 := le_max_right 0 (-1 - t)
  have a1' := le_max_left 0 (-1 - t)
  have a2 := le_max_left 0 (-1 + t)
  have a3 := le_max_right 0 (-t)
  have a4 := le_max_left 0 t
  have a5 := le_max_right 0 (1 - t)
  have a6 := le_max_right 0 (1 + t)
  have a6' := le_max_left 0 (1 + t)
  have b3 := mul_le_mul_of_nonneg_left a3 hf.le
  have b5 := mul_le_mul_of_nonneg_left a5 hf.le
  have b6 := mul_le_mul_of_nonneg_left a6 hg.le
  have b6' := mul_le_mul_of_nonneg_left a6' hg.le
  rcases lt_or_gt_of_ne ht with h | h
  · have := mul_pos hf (show 0 < -1 - t by linarith)
    nlinarith
  · have := mul_pos (mul_pos hQ (show 0 < 1 + t by linarith)) (show 0 < 3 * η - 1 by linarith)
    nlinarith

/-- Under the invariant the one-coordinate potential has the unique minimizer `pOf o`. -/
theorem psi_lt {Q t : ℝ} (o : Bool) (hQ : 0 < Q) (h1 : 1 / 3 < η) (h2 : η < 1)
    (ht : t ≠ pOf o) :
    psi Q (fOf η o) (gOf η o) (pOf o) < psi Q (fOf η o) (gOf η o) t := by
  cases o
  · simpa [fOf, gOf, pOf] using psi_even_lt hQ (by simpa [pOf] using ht)
  · simpa [fOf, gOf, pOf] using psi_odd_lt η hQ h1 h2 (by simpa [pOf] using ht)

theorem psi_le {Q : ℝ} (o : Bool) (hQ : 0 < Q) (h1 : 1 / 3 < η) (h2 : η < 1) (t : ℝ) :
    psi Q (fOf η o) (gOf η o) (pOf o) ≤ psi Q (fOf η o) (gOf η o) t := by
  by_cases ht : t = pOf o
  · rw [ht]
  · exact (psi_lt η o hQ h1 h2 ht).le

variable {η}

theorem slotPot_zero {Q : ℝ} {o : Bool} {w : Expert (Fin 2) (Fin 3) 1 D → ℝ}
    (h : Inv η Q o w) (t : ℝ) :
    slotPot (intVal 1) w 0 t = psi Q (fOf η o) (gOf η o) t := by
  simp only [slotPot, h 0 true, h 0 false]
  change (∑ x : Fin 3, _) = _
  rw [Fin.sum_univ_three]
  simp [wt, intVal, psi]
  norm_num
  ring

theorem slotPot_one {Q : ℝ} {o : Bool} {w : Expert (Fin 2) (Fin 3) 1 D → ℝ}
    (h : Inv η Q o w) (t : ℝ) :
    slotPot (intVal 1) w 1 t = psi Q (fOf η o) (gOf η o) (-t) := by
  simp only [slotPot, h 1 true, h 1 false]
  change (∑ x : Fin 3, _) = _
  rw [Fin.sum_univ_three]
  simp [wt, intVal, psi]
  norm_num
  ring_nf

/-- Under the invariant the potential has exactly one minimizer, the point of the cycle. -/
theorem min_iff {Q : ℝ} {o : Bool} {w : Expert (Fin 2) (Fin 3) 1 D → ℝ} (h : Inv η Q o w)
    (hQ : 0 < Q) (h1 : 1 / 3 < η) (h2 : η < 1) (hist : ℕ → Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    (∀ y', Phi (intVal 1) 0 hist w y ≤ Phi (intVal 1) 0 hist w y') ↔ y = cycPt o := by
  constructor
  · intro hmin
    have hm : ∀ y' : Fin 2 → ℝ, ∑ i, slotPot (intVal 1) w i (y i)
        ≤ ∑ i, slotPot (intVal 1) w i (y' i) := by
      intro y'
      have := hmin y'
      rwa [Phi_arity_one_zero, Phi_arity_one_zero] at this
    have c0 := min_coord_of_min (fun i t => slotPot (intVal 1) w i t) y hm 0 (pOf o)
    have c1 := min_coord_of_min (fun i t => slotPot (intVal 1) w i t) y hm 1 (-pOf o)
    simp only [slotPot_zero h, slotPot_one h, neg_neg] at c0 c1
    have e0 : y 0 = pOf o := by
      by_contra hne
      exact absurd (psi_lt η o hQ h1 h2 hne) (not_lt.2 c0)
    have e1 : -y 1 = pOf o := by
      by_contra hne
      exact absurd (psi_lt η o hQ h1 h2 hne) (not_lt.2 c1)
    funext i
    fin_cases i
    · simpa [cycPt] using e0
    · simp [cycPt]
      linarith
  · rintro rfl y'
    rw [Phi_arity_one_zero, Phi_arity_one_zero, Fin.sum_univ_two, Fin.sum_univ_two,
      slotPot_zero h, slotPot_one h, slotPot_zero h, slotPot_one h]
    have a0 := psi_le η o hQ h1 h2 (y' 0)
    have a1 := psi_le η o hQ h1 h2 (-y' 1)
    simp only [cycPt]
    simp
    linarith

/-- One step of the cycle keeps the invariant: after an even step the parity is odd with the
same `Q`, after an odd step it is even with `Q (1 - η) (1 + η)`. -/
theorem inv_step {Q : ℝ} {o : Bool} {w w' : Expert (Fin 2) (Fin 3) 1 D → ℝ} (h : Inv η Q o w)
    (hw' : ∀ e, w' e = w e * (1 + η * gain (intVal 1) 0 (fun _ _ => 0) (cycPt o)
      (awayRule (cycPt o)) e)) :
    Inv η (if o then Q * (1 - η) * (1 + η) else Q) (!o) w' := by
  intro i b a
  rw [hw', h i b a, gain_single, awayRule_cycPt]
  cases o <;> fin_cases i <;> cases b <;> fin_cases a <;>
    norm_num [wt, fOf, gOf, gainOne, intVal, sp, sgn, cycPt, pOf] <;>
    first | ring1 | (left; ring1)

theorem inv_init {w : Expert (Fin 2) (Fin 3) 1 D → ℝ} (h : ∀ e, w e = 1) :
    Inv η 1 false w := by
  intro i b a
  rw [h]
  simp [wt, fOf, gOf]

theorem q_pos (h1 : 1 / 3 < η) (h2 : η < 1) : 0 < (1 - η) * (1 + η) :=
  mul_pos (by linarith) (by linarith)

theorem q_step (n : ℕ) :
    (if n.bodd then ((1 - η) * (1 + η)) ^ n.div2 * (1 - η) * (1 + η)
      else ((1 - η) * (1 + η)) ^ n.div2) = ((1 - η) * (1 + η)) ^ (n + 1).div2 := by
  rw [Nat.div2_succ]
  cases n.bodd <;> simp [pow_succ, mul_assoc]

/-- In a run the invariant holds at every step, with `Q = ((1 - η) (1 + η)) ^ ⌊n / 2⌋`, and
the proposal is the point of the cycle. -/
theorem run_inv {w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ} {y : ℕ → Fin 2 → ℝ}
    (h1 : 1 / 3 < η) (h2 : η < 1) (hr : FlatRun (intVal 1) η awayRule w y) (n : ℕ) :
    Inv η (((1 - η) * (1 + η)) ^ n.div2) n.bodd (w n) ∧ y n = cycP n := by
  have key : ∀ n, Inv η (((1 - η) * (1 + η)) ^ n.div2) n.bodd (w n) := by
    intro n
    induction n with
    | zero => simpa using inv_init (η := η) hr.init
    | succ n ih =>
      have hy : y n = cycPt n.bodd :=
        (min_iff ih (pow_pos (q_pos h1 h2) _) h1 h2 (fun _ _ => 0) (y n)).1 (hr.min n)
      have hstep := inv_step ih (w' := w (n + 1)) (fun e => by rw [hr.upd n e, hy])
      rw [q_step] at hstep
      rw [Nat.bodd_succ]
      exact hstep
  exact ⟨key n, (min_iff (key n) (pow_pos (q_pos h1 h2) _) h1 h2 (fun _ _ => 0) (y n)).1
    (hr.min n)⟩

/-- The wealth of the run that follows the cycle. -/
noncomputable def cycW (η : ℝ) (D : ℕ) : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun e => cycW η D n e * (1 + η * gain (intVal 1) 0 (fun _ _ => 0) (cycP n)
      (awayRule (cycP n)) e)

theorem cycW_inv (n : ℕ) :
    Inv η (((1 - η) * (1 + η)) ^ n.div2) n.bodd (cycW η D n) := by
  induction n with
  | zero => simpa using inv_init (η := η) (w := cycW η D 0) (fun _ => rfl)
  | succ n ih =>
    have hstep := inv_step ih (w' := cycW η D (n + 1)) (fun e => rfl)
    rw [q_step] at hstep
    rw [Nat.bodd_succ]
    exact hstep

/-- The cycle is a run. -/
theorem cyc_flatRun (h1 : 1 / 3 < η) (h2 : η < 1) :
    FlatRun (intVal 1) η awayRule (cycW η D) cycP where
  init := fun _ => rfl
  min := fun n y' => by
    exact (min_iff (cycW_inv (D := D) n) (pow_pos (q_pos h1 h2) _) h1 h2
      (fun _ _ => 0) (cycP n)).2 rfl y'
  upd := fun _ _ => rfl

end Flat

open Flat in
/-- **The market over single guesses without recursion cycles.** Two coordinates, demands in
`{-1, 0, 1}`, the hypothesis `x 0 ≥ 0`, `x 1 ≥ 1` (`Flat.cycHyp`) and the label rule
`Flat.awayRule`, for any rate `1/3 < η < 1` and any `D` (experts with a pivot do not bid at
level `0`; for `D = 0` there are none):

* the rule agrees with the hypothesis at every point, and the hypothesis is feasible;
* a run of the market from unit wealth exists;
* in every run, for every `n`, the proposal `y n` is `(0, 0)` for even `n` and `(-1, 1)` for
  odd `n`, and it does not meet both demands. -/
theorem product_market_cycles (η : ℝ) (h1 : 1 / 3 < η) (h2 : η < 1) (D : ℕ) :
    (∀ x, cycHyp.ConsistentAt (intVal 1) x (awayRule x)) ∧
    (∃ x : Fin 2 → ℝ, ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp x s) ∧
    (∃ (w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ) (y : ℕ → Fin 2 → ℝ),
      FlatRun (intVal 1) η awayRule w y) ∧
    (∀ (w : ℕ → Expert (Fin 2) (Fin 3) 1 D → ℝ) (y : ℕ → Fin 2 → ℝ),
      FlatRun (intVal 1) η awayRule w y → ∀ n,
        y n = (fun i => if i = 0 then (if n.bodd then -1 else 0)
          else (if n.bodd then 1 else 0)) ∧
        ¬ ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp (y n) s) := by
  refine ⟨awayRule_consistent, cycHyp_feasible, ⟨cycW η D, cycP, cyc_flatRun h1 h2⟩, ?_⟩
  intro w y hr n
  have hy := (run_inv h1 h2 hr n).2
  refine ⟨?_, ?_⟩
  · rw [hy]
    funext i
    cases h : n.bodd <;> simp [cycP, cycPt, pOf, h]
  · rw [hy]
    exact cycPt_misses _

end SPLP
