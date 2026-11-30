import Mathlib
import SPLP.Returns

/-!
# Thresholded returns: the experts above the threshold can hold most of the returned wealth

With thresholded returns (`Exec.ValidThr` in `SPLP/Returns.lean`) the child's output for an
expert enters only through `max 1 (κ · ratio)`, where `ratio = (output) / (input)`. The
experts with `1 < κ · ratio` are the ones whose individual return cannot be dropped.
`boosted_mass_le` bounds their share of the child's **input** wealth by `κ` times the child's
total output. This file shows that nothing of the kind holds for their number or for their
share of the **output**:

* `boosted_hold_most`: for every `n ≥ 1`, every `0 < κ ≤ 1` and every `0 < θ < 1` there are
  positive input and output weights on `n + 1` experts, with equal totals, such that every
  expert but one has `1 < κ · ratio`, and these `n` experts hold the fraction `θ` of the
  output.

The weights are an explicit pair of vectors. It is not shown that a run of the algorithm
produces them, and nothing is proved about a number of cells.
-/

namespace SPLP

open Finset

/-- **The experts above the threshold can be all but one and hold most of the output.** -/
theorem boosted_hold_most (n : ℕ) (hn : 1 ≤ n) (κ θ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ wc cOut : Fin (n + 1) → ℝ, (∀ e, 0 < wc e) ∧ (∀ e, 0 < cOut e) ∧
      ∑ e, cOut e = ∑ e, wc e ∧
      (∀ e, e ≠ 0 → 1 < κ * (cOut e / wc e)) ∧
      ∑ e ∈ univ.filter (fun e => e ≠ 0), cOut e = θ * ∑ e, cOut e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < κ * θ / (2 * n) := by positivity
  have hsum : ∀ f : Fin (n + 1) → ℝ, ∑ e ∈ univ.filter (fun e => e ≠ 0), f e
      = ∑ i : Fin n, f i.succ := by
    intro f
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  refine ⟨Fin.cons (1 - κ * θ / 2) (fun _ => κ * θ / (2 * n)),
    Fin.cons (1 - θ) (fun _ => θ / n), ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    refine Fin.cases ?_ (fun i => ?_) e
    · simp only [Fin.cons_zero]
      nlinarith
    · simp only [Fin.cons_succ]
      exact hδ
  · intro e
    refine Fin.cases ?_ (fun i => ?_) e
    · simp only [Fin.cons_zero]
      linarith
    · simp only [Fin.cons_succ]
      positivity
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · intro e he
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 he
    simp only [Fin.cons_succ]
    have : κ * (θ / n / (κ * θ / (2 * n))) = 2 := by
      field_simp
    rw [this]
    norm_num
  · rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end SPLP
