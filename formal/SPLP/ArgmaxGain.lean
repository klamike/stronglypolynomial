import Mathlib
import SPLP.ArgmaxGeneral
import SPLP.Experts

/-!
# The market's update factor is not a product of pairwise functions of the option utilities

`argmax_factor_const` and `argmax_pairwise_general_pos` are statements about a function of
the index of the maximum of three free real values. This file applies the second one to the
library's update factor `1 + η * gain`.

The expert `triExp` has arity 3: the slots `(0, +)`, `(1, +)`, `(2, +)` on three
coordinates, demand value `0` on each, threshold `0`. At prices `y` its option `q` has
utility `-y q` (`util_triExp`) and the outside option has utility `0`. Under the feedback
`(+, -, -)` option `0` pays `1` and the other two pay `-1`.

* `gain_of_unique_best`: an expert with one strictly best option gains that option's payoff.
* `triExp_gain`: where all three utilities are positive and option `q` is strictly best, the
  gain of `triExp` is `1` for `q = 0` and `-1` otherwise.
* `gain_factor_not_pairwise`: for `η ≠ 0`, `|η| < 1` there are no positive functions
  `a`, `b`, `c` of two real arguments with
  `1 + η * gain = a (u 0) (u 1) * b (u 0) (u 2) * c (u 1) (u 2)` at all prices where the
  three utilities `u q = -y q` are positive and one of them is strictly largest.

Scope. One probe, one expert and one feedback vector, and positive factors. The statement is
about the factor of a single update as a function of the three utilities. It says nothing
about the wealth after several probes or about the cost of computing sums over the pool. For
arity 2 the analogous statement is false for a trivial reason: the factor is then a function
of the two utilities, which is a single pairwise function.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

section Unique

variable {ι V : Type*} {k D : ℕ} [Fintype ι] [DecidableEq ι]

/-- An expert with one strictly best option gains that option's payoff. -/
theorem gain_of_unique_best (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ) (e : Expert ι V k D)
    (y : ι → ℝ) (v : ι → Bool) (o : Option (Fin k))
    (ho : ∀ o', o' ≠ o → util (bidOf val l hist) (dirOf val l hist) e o' y
      < util (bidOf val l hist) (dirOf val l hist) e o y) :
    gain val l hist y v e = pay (dirOf val l hist) e o (vreal v) := by
  have hb : util (bidOf val l hist) (dirOf val l hist) e o y
      = best (bidOf val l hist) (dirOf val l hist) e y := by
    refine le_antisymm (util_le_best _ _ _ _ _) (Finset.sup'_le _ _ (fun o' _ => ?_))
    by_cases h : o' = o
    · rw [h]
    · exact (ho o' h).le
  refine le_antisymm (minPay_le _ _ _ _ _ o hb) (le_minPay _ _ _ _ _ _ ?_)
  intro o' ho'
  by_cases h : o' = o
  · rw [h]
  · have := ho o' h
    rw [ho', hb] at this
    exact absurd this (lt_irrefl _)

end Unique

/-- The expert of arity 3 with the slots `(q, +)`, demand value `0` and threshold `0`. -/
def triExp (D : ℕ) : Expert (Fin 3) Unit 3 D := (fun q => (q, true), fun _ => (), none)

theorem util_triExp (hist : ℕ → Fin 3 → ℝ) (D : ℕ) (y : Fin 3 → ℝ) (q : Fin 3) :
    util (bidOf (fun _ : Unit => (0 : ℝ)) 0 hist) (dirOf (fun _ : Unit => (0 : ℝ)) 0 hist)
      (triExp D) (some q) y = -y q := by
  rw [util_some_of_thr (τ := 0) rfl]
  simp [triExp, sp, sgn]

/-- Where all utilities of `triExp` are positive and option `q` is strictly best, its gain
under the feedback `(+, -, -)` is `1` for `q = 0` and `-1` otherwise. -/
theorem triExp_gain (hist : ℕ → Fin 3 → ℝ) (D : ℕ) (y : Fin 3 → ℝ) (hneg : ∀ q, y q < 0)
    (q : Fin 3) (hq : ∀ q', q' ≠ q → y q < y q') :
    gain (fun _ : Unit => (0 : ℝ)) 0 hist y (fun i => decide (i = 0)) (triExp D)
      = if q = 0 then 1 else -1 := by
  rw [gain_of_unique_best _ _ _ _ _ _ (some q)]
  · rw [pay_some_of_thr (τ := 0) rfl]
    by_cases hq0 : q = 0 <;> simp [triExp, hq0]
  · intro o' ho'
    cases o' with
    | none =>
      rw [util_none, util_triExp]
      linarith [hneg q]
    | some q' =>
      rw [util_triExp, util_triExp]
      have := hq q' (by rintro rfl; exact ho' rfl)
      linarith

/-- **The update factor of an expert of arity 3 is not a product of positive pairwise
functions of its utilities.** For `η ≠ 0`, `-1 < η < 1`: no positive `a`, `b`, `c` satisfy
`1 + η * gain = a (u 0) (u 1) * b (u 0) (u 2) * c (u 1) (u 2)`, with `u q = -y q`, at all
prices `y` where the three utilities are positive and one option is strictly best. -/
theorem gain_factor_not_pairwise (η : ℝ) (hη : η ≠ 0) (h1 : -1 < η) (h2 : η < 1)
    (hist : ℕ → Fin 3 → ℝ) (D : ℕ) (a b c : ℝ → ℝ → ℝ) (ha : ∀ x y, 0 < a x y)
    (hb : ∀ x y, 0 < b x y) (hc : ∀ x y, 0 < c x y) :
    ¬ ∀ y : Fin 3 → ℝ, (∀ q, y q < 0) → (∃ q, ∀ q', q' ≠ q → y q < y q') →
      1 + η * gain (fun _ : Unit => (0 : ℝ)) 0 hist y (fun i => decide (i = 0)) (triExp D)
        = a (-y 0) (-y 1) * b (-y 0) (-y 2) * c (-y 1) (-y 2) := by
  intro h
  have key := argmax_pairwise_general_pos (1 + η) (1 - η) (1 - η) (by linarith) (by linarith)
    (by linarith) (fun x y => a (Real.exp x) (Real.exp y))
    (fun x y => b (Real.exp x) (Real.exp y)) (fun x y => c (Real.exp x) (Real.exp y))
    (fun _ _ => ha _ _) (fun _ _ => hb _ _) (fun _ _ => hc _ _) ?_
  · have := key.1
    apply hη
    linarith
  · intro x0 x1 x2
    have hneg : ∀ q, (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) q < 0 := by
      intro q
      fin_cases q <;> simp [Real.exp_pos]
    refine ⟨fun h10 h20 => ?_, fun h01 h21 => ?_, fun h02 h12 => ?_⟩
    · have hq : ∀ q', q' ≠ (0 : Fin 3) →
          (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) 0
            < (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) q' := by
        intro q' hq'
        fin_cases q'
        · exact absurd rfl hq'
        · simpa using h10
        · simpa using h20
      have e := h _ hneg ⟨0, hq⟩
      rw [triExp_gain hist D _ hneg 0 hq] at e
      simpa using e
    · have hq : ∀ q', q' ≠ (1 : Fin 3) →
          (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) 1
            < (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) q' := by
        intro q' hq'
        fin_cases q'
        · simpa using h01
        · exact absurd rfl hq'
        · simpa using h21
      have e := h _ hneg ⟨1, hq⟩
      rw [triExp_gain hist D _ hneg 1 hq] at e
      have e' : (1 : ℝ) + η * (if (1 : Fin 3) = 0 then 1 else -1) = 1 - η := by
        simp
        ring
      rw [e'] at e
      simpa using e
    · have hq : ∀ q', q' ≠ (2 : Fin 3) →
          (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) 2
            < (![-Real.exp x0, -Real.exp x1, -Real.exp x2] : Fin 3 → ℝ) q' := by
        intro q' hq'
        fin_cases q'
        · simpa using h02
        · simpa using h12
        · exact absurd rfl hq'
      have e := h _ hneg ⟨2, hq⟩
      rw [triExp_gain hist D _ hneg 2 hq] at e
      have e' : (1 : ℝ) + η * (if (2 : Fin 3) = 0 then 1 else -1) = 1 - η := by
        simp
        ring
      rw [e'] at e
      simpa using e

end SPLP
