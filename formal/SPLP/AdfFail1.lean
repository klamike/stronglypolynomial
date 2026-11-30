import Mathlib
import SPLP.AdfFail

/-!
# The product posterior conditioned on all hypotheses also lowers the share of a survivor

The setting of `SPLP/AdfFail.lean`: two coordinates, integer demands in `[-2, 2]`, product
weights `μ₀ c₀ · μ₁ c₁` restricted to the infeasible hypotheses (`prodW`). Here the product is
conditioned on *all* hypotheses that agree with the answer, feasible or not (`adfKeep₁`), and
replaced by the product of the two coordinate marginals (`adf1Marg₀`, `adf1Marg₁`). This is
the rule `adf1` of the study's experiments.

* `adf1H = pairHyp (-2, 1) (2, -1)` (`x₀ ≥ -2, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 1`): infeasible, and it
  agrees with the answer "all labels `+`" at the origin, which is a legal first query
  (`adf_uniform_min`).
* `adf1_share_before`, `adf1_share_after`: from the uniform product, the share of `adf1H`
  among the infeasible hypotheses is `1/400` before that answer and `5/2583` after the update:
  it is multiplied by `2000/2583 < 1`.

One state and one answer; nothing is proved about later answers.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

/-- The product weight restricted to the hypotheses that agree with the answer `z` at `p`. -/
noncomputable def adfKeep₁ (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ) (z : Fin 2 → Bool)
    (c₀ c₁ : ℤ × ℤ) : ℝ :=
  open Classical in
  if (pairHyp c₀ c₁).ConsistentAtPos zVal p z then μ₀ c₀ * μ₁ c₁ else 0

/-- The coordinate-0 marginal of the kept weight, normalized. -/
noncomputable def adf1Marg₀ (D : Finset (ℤ × ℤ)) (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 → Bool) (c₀ : ℤ × ℤ) : ℝ :=
  (∑ c₁ ∈ D, adfKeep₁ μ₀ μ₁ p z c₀ c₁) / ∑ a ∈ D, ∑ b ∈ D, adfKeep₁ μ₀ μ₁ p z a b

/-- The coordinate-1 marginal of the kept weight, normalized. -/
noncomputable def adf1Marg₁ (D : Finset (ℤ × ℤ)) (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 → Bool) (c₁ : ℤ × ℤ) : ℝ :=
  (∑ c₀ ∈ D, adfKeep₁ μ₀ μ₁ p z c₀ c₁) / ∑ a ∈ D, ∑ b ∈ D, adfKeep₁ μ₀ μ₁ p z a b

/-- The hypothesis whose share falls: `x₀ ≥ -2, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 1`. -/
def adf1H : Hyp (Fin 2) ℤ := pairHyp (-2, 1) (2, -1)

theorem adf1H_infeasible : ¬ adf1H.Feasible zVal :=
  (pairHyp_infeasible_iffZ _ _).2 (by decide)

theorem adf1H_consistent : adf1H.ConsistentAtPos zVal (fun _ => (0 : ℝ)) (fun _ => true) :=
  (pairHyp_cons_iffZ _ _).2 (by decide)

/-- The number of pairs `b` with `pairHyp a b` agreeing with the answer. -/
def knt₀ (a : ℤ × ℤ) : ℕ := ((pairBox 2).filter (fun b => consZ a b)).card

/-- The number of pairs `a` with `pairHyp a b` agreeing with the answer. -/
def knt₁ (b : ℤ × ℤ) : ℕ := ((pairBox 2).filter (fun a => consZ a b)).card

theorem adfKeep₁_uni (a b : ℤ × ℤ) :
    adfKeep₁ uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = if consZ a b then 1 / 625 else 0 := by
  unfold adfKeep₁
  simp only [pairHyp_cons_iffZ, uni]
  split_ifs <;> norm_num

theorem sum_keep₁_right (a : ℤ × ℤ) :
    ∑ b ∈ pairBox 2, adfKeep₁ uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = (knt₀ a : ℝ) / 625 := by
  simp only [adfKeep₁_uni]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, knt₀]
  ring

theorem sum_keep₁_left (b : ℤ × ℤ) :
    ∑ a ∈ pairBox 2, adfKeep₁ uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = (knt₁ b : ℝ) / 625 := by
  simp only [adfKeep₁_uni]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, knt₁]
  ring

theorem knt_total : ∑ a ∈ pairBox 2, knt₀ a = 288 := by decide

theorem knt_at : knt₀ (-2, 1) = 4 ∧ knt₁ (2, -1) = 20 := by decide

theorem knt_inf_sum :
    ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, (if infZ a b then knt₀ a * knt₁ b else 0) = 41328 := by
  decide

theorem sum_keep₁_all :
    ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, adfKeep₁ uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = 288 / 625 := by
  simp only [sum_keep₁_right]
  rw [← Finset.sum_div, ← Nat.cast_sum, knt_total]
  norm_num

theorem adf1Marg₀_uni (a : ℤ × ℤ) :
    adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true) a = (knt₀ a : ℝ) / 288 := by
  unfold adf1Marg₀
  rw [sum_keep₁_right, sum_keep₁_all]
  field_simp

theorem adf1Marg₁_uni (b : ℤ × ℤ) :
    adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true) b = (knt₁ b : ℝ) / 288 := by
  unfold adf1Marg₁
  rw [sum_keep₁_left, sum_keep₁_all]
  field_simp

/-- **The share before the answer**: `1/400`. -/
theorem adf1_share_before :
    prodW uni uni (-2, 1) (2, -1) / ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, prodW uni uni a b
      = 1 / 400 := by
  have h1 : prodW uni uni (-2, 1) (2, -1) = 1 / 625 := by
    rw [prodW_eq, if_pos (by decide)]
    norm_num [uni]
  have h2 : ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, prodW uni uni a b = 400 / 625 := by
    have e : ∀ a b : ℤ × ℤ, prodW uni uni a b
        = ((if infZ a b then 1 else 0 : ℕ) : ℝ) / 625 := by
      intro a b
      rw [prodW_eq]
      split_ifs <;> norm_num [uni]
    simp only [e]
    simp only [← Finset.sum_div, ← Nat.cast_sum]
    rw [card_inf]
    norm_num
  rw [h1, h2]
  norm_num

/-- **The share after the answer** "all labels `+`" at the origin: `5/2583`, which is
`2000/2583` times the share before. -/
theorem adf1_share_after :
    prodW (adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
        (adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (-2, 1) (2, -1)
      / ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
          prodW (adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
            (adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
      = 5 / 2583 := by
  have h1 : prodW (adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
      (adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (-2, 1) (2, -1)
      = 80 / 82944 := by
    rw [prodW_eq, if_pos (by decide), adf1Marg₀_uni, adf1Marg₁_uni, knt_at.1, knt_at.2]
    norm_num
  have h2 : ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
      prodW (adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
        (adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
      = 41328 / 82944 := by
    have e : ∀ a b : ℤ × ℤ,
        prodW (adf1Marg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
          (adf1Marg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
        = ((if infZ a b then knt₀ a * knt₁ b else 0 : ℕ) : ℝ) / 82944 := by
      intro a b
      rw [prodW_eq, adf1Marg₀_uni, adf1Marg₁_uni]
      split_ifs
      · push_cast
        ring
      · simp
    simp only [e]
    simp only [← Finset.sum_div, ← Nat.cast_sum]
    rw [knt_inf_sum]
    norm_num
  rw [h1, h2]
  norm_num

end SPLP
