import Mathlib
import SPLP.HullFixed

/-!
# Ruled out: a product posterior re-fitted after an answer lowers the share of a survivor

Two coordinates, integer demands in `[-2, 2]` (`V = ℤ`, read as real numbers), hypotheses with
all four slots, written `pairHyp c₀ c₁` with `c_i` the pair of demands on the coordinate `i`.
The rule keeps a product weight `μ₀ c₀ · μ₁ c₁`, restricted to the infeasible hypotheses
(`prodW`). After the answer `z` at the query `p` it restricts the weight to the infeasible
hypotheses that agree with the answer (`adfKeep`) and replaces it by the product of the two
coordinate marginals of the result (`adfMarg₀`, `adfMarg₁`). This is the rule `adf2` of the
study's experiments (assumed density filtering on the infeasible posterior).

* `adf_uniform_min`: for a constant `μ₀ = μ₁` the origin minimizes the potential of the rule
  (the weighted sum of the maximum surpluses), so it is a legal first query.
* `adfH = pairHyp (0, 1) (2, -2)` (`x₀ ≥ 0, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 2`): infeasible, and it agrees
  with the answer "all labels `+`" at the origin (`adfH_infeasible`, `adfH_consistent`).
* `adf_share_before`, `adf_share_after`: **the share falls.** From the uniform product on the
  25 × 25 pairs, the share of `adfH` (its weight over the total weight) is `1/400` before that
  answer and `1/686` after the update.
* `adf_rho_theta`: so properties (i) and (ii) of `WeightScheme` at this state and answer force
  `ρ θ ≥ 343/200`; a scheme needs `ρ θ < 1` to make progress.

One state and one answer. Not proved: anything about later answers; mixtures of products. The
variant `adf1`, which conditions the product on all hypotheses, is in `SPLP/AdfFail1.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

/-- The pairs of integer demands in `[-R, R]`. -/
def pairBox (R : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

/-- The product weight `μ₀ c₀ · μ₁ c₁` restricted to the infeasible hypotheses. -/
noncomputable def prodW (μ₀ μ₁ : ℤ × ℤ → ℝ) (c₀ c₁ : ℤ × ℤ) : ℝ :=
  open Classical in if (pairHyp c₀ c₁).Feasible zVal then 0 else μ₀ c₀ * μ₁ c₁

/-- The product weight restricted to the infeasible hypotheses that agree with the answer `z`
at `p`. -/
noncomputable def adfKeep (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ) (z : Fin 2 → Bool)
    (c₀ c₁ : ℤ × ℤ) : ℝ :=
  open Classical in
  if ¬ (pairHyp c₀ c₁).Feasible zVal ∧ (pairHyp c₀ c₁).ConsistentAtPos zVal p z
  then μ₀ c₀ * μ₁ c₁ else 0

/-- The coordinate-0 marginal of the kept weight, normalized. -/
noncomputable def adfMarg₀ (D : Finset (ℤ × ℤ)) (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 → Bool) (c₀ : ℤ × ℤ) : ℝ :=
  (∑ c₁ ∈ D, adfKeep μ₀ μ₁ p z c₀ c₁) / ∑ a ∈ D, ∑ b ∈ D, adfKeep μ₀ μ₁ p z a b

/-- The coordinate-1 marginal of the kept weight, normalized. -/
noncomputable def adfMarg₁ (D : Finset (ℤ × ℤ)) (μ₀ μ₁ : ℤ × ℤ → ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 → Bool) (c₁ : ℤ × ℤ) : ℝ :=
  (∑ c₀ ∈ D, adfKeep μ₀ μ₁ p z c₀ c₁) / ∑ a ∈ D, ∑ b ∈ D, adfKeep μ₀ μ₁ p z a b

/-- The potential of the rule: the weighted sum of the maximum surpluses. -/
noncomputable def adfPot (D : Finset (ℤ × ℤ)) (μ₀ μ₁ : ℤ × ℤ → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∑ a ∈ D, ∑ b ∈ D, prodW μ₀ μ₁ a b * (pairHyp a b).top zVal q

/-! ### The origin is a legal first query -/

theorem top4_zero_le (l₀ b₀ l₁ b₁ : ℝ) (q : Fin 2 → ℝ) :
    top4 l₀ b₀ l₁ b₁ (fun _ => 0)
      ≤ (top4 l₀ b₀ l₁ b₁ q + top4 l₀ b₀ l₁ b₁ (fun i => -q i)) / 2 := by
  have a1 : ∀ r : Fin 2 → ℝ, l₀ - r 0 ≤ top4 l₀ b₀ l₁ b₁ r := fun _ =>
    le_max_of_le_left (le_max_left _ _)
  have a2 : ∀ r : Fin 2 → ℝ, b₀ + r 0 ≤ top4 l₀ b₀ l₁ b₁ r := fun _ =>
    le_max_of_le_left (le_max_right _ _)
  have a3 : ∀ r : Fin 2 → ℝ, l₁ - r 1 ≤ top4 l₀ b₀ l₁ b₁ r := fun _ =>
    le_max_of_le_right (le_max_left _ _)
  have a4 : ∀ r : Fin 2 → ℝ, b₁ + r 1 ≤ top4 l₀ b₀ l₁ b₁ r := fun _ =>
    le_max_of_le_right (le_max_right _ _)
  have h1 := a1 q
  have h1' := a1 (fun i => -q i)
  have h2 := a2 q
  have h2' := a2 (fun i => -q i)
  have h3 := a3 q
  have h3' := a3 (fun i => -q i)
  have h4 := a4 q
  have h4' := a4 (fun i => -q i)
  show max (max (l₀ - 0) (b₀ + 0)) (max (l₁ - 0) (b₁ + 0)) ≤ _
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith

theorem top4_swap (l₀ b₀ l₁ b₁ : ℝ) (q : Fin 2 → ℝ) :
    top4 b₀ l₀ b₁ l₁ (fun i => -q i) = top4 l₀ b₀ l₁ b₁ q := by
  unfold top4
  simp only [sub_neg_eq_add]
  rw [max_comm (b₀ + q 0), max_comm (b₁ + q 1), ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem prodW_swap (m : ℝ) (a b : ℤ × ℤ) :
    prodW (fun _ => m) (fun _ => m) a.swap b.swap = prodW (fun _ => m) (fun _ => m) a b := by
  unfold prodW
  simp only [pairHyp_feasible_iff, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (zVal a.2), add_comm (zVal b.2)]

theorem pairBox_swap (R : ℕ) (a : ℤ × ℤ) : a.swap ∈ pairBox R ↔ a ∈ pairBox R := by
  simp only [pairBox, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
  exact and_comm

/-- The potential of a constant product is even. -/
theorem adfPot_neg (R : ℕ) (m : ℝ) (q : Fin 2 → ℝ) :
    adfPot (pairBox R) (fun _ => m) (fun _ => m) (fun i => -q i)
      = adfPot (pairBox R) (fun _ => m) (fun _ => m) q := by
  unfold adfPot
  have hsw : ∀ F : ℤ × ℤ → ℝ, ∑ a ∈ pairBox R, F a = ∑ a ∈ pairBox R, F a.swap := by
    intro F
    refine Finset.sum_nbij' (fun a => a.swap) (fun a => a.swap) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact (pairBox_swap R a).2 ha
    · intro a ha
      exact (pairBox_swap R a).2 ha
    · intro a _
      exact Prod.swap_swap a
    · intro a _
      exact Prod.swap_swap a
    · intro a _
      rw [Prod.swap_swap]
  rw [hsw]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [hsw]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [prodW_swap, pairHyp_top, pairHyp_top]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [top4_swap]

theorem prodW_nonneg (m : ℝ) (a b : ℤ × ℤ) : 0 ≤ prodW (fun _ => m) (fun _ => m) a b := by
  unfold prodW
  split_ifs
  · exact le_rfl
  · exact mul_self_nonneg m

/-- **The origin minimizes the potential of a constant product**, restricted to the infeasible
hypotheses with demands in `[-R, R]`. -/
theorem adf_uniform_min (R : ℕ) (m : ℝ) (q : Fin 2 → ℝ) :
    adfPot (pairBox R) (fun _ => m) (fun _ => m) (fun _ => 0)
      ≤ adfPot (pairBox R) (fun _ => m) (fun _ => m) q := by
  have hneg := adfPot_neg R m q
  have hmid : adfPot (pairBox R) (fun _ => m) (fun _ => m) (fun _ => 0)
      ≤ (adfPot (pairBox R) (fun _ => m) (fun _ => m) q
        + adfPot (pairBox R) (fun _ => m) (fun _ => m) (fun i => -q i)) / 2 := by
    unfold adfPot
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [pairHyp_top, pairHyp_top, pairHyp_top]
    have h := top4_zero_le (zVal a.1) (zVal a.2) (zVal b.1) (zVal b.2) q
    have hw := prodW_nonneg m a b
    nlinarith [mul_le_mul_of_nonneg_left h hw]
  linarith

/-! ### Integer forms of the two conditions -/

/-- `pairHyp c₀ c₁` is infeasible. -/
def infZ (c₀ c₁ : ℤ × ℤ) : Prop := 0 < c₀.1 + c₀.2 ∨ 0 < c₁.1 + c₁.2

/-- `pairHyp c₀ c₁` agrees with the answer "all labels `+`" at the origin: neither `-` slot is
a positive maximum of the four demands. -/
def consZ (c₀ c₁ : ℤ × ℤ) : Prop :=
  ¬ (0 < c₀.2 ∧ c₀.1 ≤ c₀.2 ∧ c₁.1 ≤ c₀.2 ∧ c₁.2 ≤ c₀.2) ∧
    ¬ (0 < c₁.2 ∧ c₀.1 ≤ c₁.2 ∧ c₀.2 ≤ c₁.2 ∧ c₁.1 ≤ c₁.2)

instance (c₀ c₁ : ℤ × ℤ) : Decidable (infZ c₀ c₁) := by unfold infZ; infer_instance

instance (c₀ c₁ : ℤ × ℤ) : Decidable (consZ c₀ c₁) := by unfold consZ; infer_instance

theorem pairHyp_infeasible_iffZ (c₀ c₁ : ℤ × ℤ) :
    ¬ (pairHyp c₀ c₁).Feasible zVal ↔ infZ c₀ c₁ := by
  rw [pairHyp_feasible_iff, not_and_or, not_le, not_le]
  simp only [zVal, infZ]
  constructor
  · rintro (h | h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  · rintro (h | h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)

theorem pairHyp_surplus_zero (c₀ c₁ : ℤ × ℤ) (u : Slot (Fin 2)) :
    (pairHyp c₀ c₁).surplus zVal (fun _ => (0 : ℝ)) u = (((pairHyp c₀ c₁).a u : ℤ) : ℝ) := by
  simp [Hyp.surplus, sp, zVal]

theorem pairHyp_cons_iffZ (c₀ c₁ : ℤ × ℤ) :
    (pairHyp c₀ c₁).ConsistentAtPos zVal (fun _ => (0 : ℝ)) (fun _ => true) ↔ consZ c₀ c₁ := by
  have e1 : (pairHyp c₀ c₁).a (0, true) = c₀.1 := by simp [pairHyp]
  have e2 : (pairHyp c₀ c₁).a (0, false) = c₀.2 := by simp [pairHyp]
  have e3 : (pairHyp c₀ c₁).a (1, true) = c₁.1 := by simp [pairHyp]
  have e4 : (pairHyp c₀ c₁).a (1, false) = c₁.2 := by simp [pairHyp]
  constructor
  · intro h
    constructor
    · rintro ⟨hpos, h1, h2, h3⟩
      have := h (0, false) (Finset.mem_univ _) (fun u _ => ?_) ?_
      · exact absurd this (by decide)
      · rw [pairHyp_surplus_zero, pairHyp_surplus_zero, e2]
        obtain ⟨i, c⟩ := u
        fin_cases i <;> cases c
        · show (((pairHyp c₀ c₁).a (0, false) : ℤ) : ℝ) ≤ _
          rw [e2]
        · show (((pairHyp c₀ c₁).a (0, true) : ℤ) : ℝ) ≤ _
          rw [e1]
          exact_mod_cast h1
        · show (((pairHyp c₀ c₁).a (1, false) : ℤ) : ℝ) ≤ _
          rw [e4]
          exact_mod_cast h3
        · show (((pairHyp c₀ c₁).a (1, true) : ℤ) : ℝ) ≤ _
          rw [e3]
          exact_mod_cast h2
      · rw [pairHyp_surplus_zero, e2]
        exact_mod_cast hpos
    · rintro ⟨hpos, h1, h2, h3⟩
      have := h (1, false) (Finset.mem_univ _) (fun u _ => ?_) ?_
      · exact absurd this (by decide)
      · rw [pairHyp_surplus_zero, pairHyp_surplus_zero, e4]
        obtain ⟨i, c⟩ := u
        fin_cases i <;> cases c
        · show (((pairHyp c₀ c₁).a (0, false) : ℤ) : ℝ) ≤ _
          rw [e2]
          exact_mod_cast h2
        · show (((pairHyp c₀ c₁).a (0, true) : ℤ) : ℝ) ≤ _
          rw [e1]
          exact_mod_cast h1
        · show (((pairHyp c₀ c₁).a (1, false) : ℤ) : ℝ) ≤ _
          rw [e4]
        · show (((pairHyp c₀ c₁).a (1, true) : ℤ) : ℝ) ≤ _
          rw [e3]
          exact_mod_cast h3
      · rw [pairHyp_surplus_zero, e4]
        exact_mod_cast hpos
  · rintro ⟨n0, n1⟩ ⟨i, c⟩ - hmax hpos
    cases c
    · exfalso
      have m : ∀ u : Slot (Fin 2), (pairHyp c₀ c₁).a u ≤ (pairHyp c₀ c₁).a (i, false) := by
        intro u
        have := hmax u (Finset.mem_univ _)
        rw [pairHyp_surplus_zero, pairHyp_surplus_zero] at this
        exact_mod_cast this
      have hp : 0 < (pairHyp c₀ c₁).a (i, false) := by
        rw [pairHyp_surplus_zero] at hpos
        exact_mod_cast hpos
      fin_cases i
      · refine n0 ⟨?_, ?_, ?_, ?_⟩
        · rw [← e2]; exact hp
        · rw [← e1, ← e2]; exact m _
        · rw [← e3, ← e2]; exact m _
        · rw [← e4, ← e2]; exact m _
      · refine n1 ⟨?_, ?_, ?_, ?_⟩
        · rw [← e4]; exact hp
        · rw [← e1, ← e4]; exact m _
        · rw [← e2, ← e4]; exact m _
        · rw [← e3, ← e4]; exact m _
    · rfl

/-! ### The first answer -/

/-- The uniform weight `1/25` on the 25 pairs of demands in `[-2, 2]`. -/
noncomputable def uni : ℤ × ℤ → ℝ := fun _ => 1 / 25

/-- The hypothesis whose share falls: `x₀ ≥ 0, x₀ ≤ -1, x₁ ≥ 2, x₁ ≤ 2`. -/
def adfH : Hyp (Fin 2) ℤ := pairHyp (0, 1) (2, -2)

theorem adfH_infeasible : ¬ adfH.Feasible zVal :=
  (pairHyp_infeasible_iffZ _ _).2 (by decide)

theorem adfH_consistent : adfH.ConsistentAtPos zVal (fun _ => (0 : ℝ)) (fun _ => true) :=
  (pairHyp_cons_iffZ _ _).2 (by decide)

/-- The number of pairs `b` with `pairHyp a b` infeasible and agreeing with the answer. -/
def cnt₀ (a : ℤ × ℤ) : ℕ := ((pairBox 2).filter (fun b => infZ a b ∧ consZ a b)).card

/-- The number of pairs `a` with `pairHyp a b` infeasible and agreeing with the answer. -/
def cnt₁ (b : ℤ × ℤ) : ℕ := ((pairBox 2).filter (fun a => infZ a b ∧ consZ a b)).card

theorem prodW_eq (μ₀ μ₁ : ℤ × ℤ → ℝ) (a b : ℤ × ℤ) :
    prodW μ₀ μ₁ a b = if infZ a b then μ₀ a * μ₁ b else 0 := by
  unfold prodW
  by_cases h : infZ a b
  · rw [if_neg ((pairHyp_infeasible_iffZ a b).2 h), if_pos h]
  · rw [if_pos (not_not.1 (fun hf => h ((pairHyp_infeasible_iffZ a b).1 hf))), if_neg h]

theorem adfKeep_uni (a b : ℤ × ℤ) :
    adfKeep uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = if infZ a b ∧ consZ a b then 1 / 625 else 0 := by
  unfold adfKeep
  simp only [pairHyp_infeasible_iffZ, pairHyp_cons_iffZ, uni]
  split_ifs <;> norm_num

theorem sum_keep_right (a : ℤ × ℤ) :
    ∑ b ∈ pairBox 2, adfKeep uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = (cnt₀ a : ℝ) / 625 := by
  simp only [adfKeep_uni]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt₀]
  ring

theorem sum_keep_left (b : ℤ × ℤ) :
    ∑ a ∈ pairBox 2, adfKeep uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = (cnt₁ b : ℝ) / 625 := by
  simp only [adfKeep_uni]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt₁]
  ring

theorem cnt_total : ∑ a ∈ pairBox 2, cnt₀ a = 140 := by decide

theorem cnt_at : cnt₀ (0, 1) = 4 ∧ cnt₁ (2, -2) = 6 := by decide

theorem cnt_inf_sum :
    ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, (if infZ a b then cnt₀ a * cnt₁ b else 0) = 16464 := by
  decide

theorem card_inf :
    ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, (if infZ a b then 1 else 0) = 400 := by
  decide

theorem sum_keep_all :
    ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, adfKeep uni uni (fun _ => (0 : ℝ)) (fun _ => true) a b
      = 140 / 625 := by
  simp only [sum_keep_right]
  rw [← Finset.sum_div, ← Nat.cast_sum, cnt_total]
  norm_num

theorem adfMarg₀_uni (a : ℤ × ℤ) :
    adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true) a = (cnt₀ a : ℝ) / 140 := by
  unfold adfMarg₀
  rw [sum_keep_right, sum_keep_all]
  field_simp

theorem adfMarg₁_uni (b : ℤ × ℤ) :
    adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true) b = (cnt₁ b : ℝ) / 140 := by
  unfold adfMarg₁
  rw [sum_keep_left, sum_keep_all]
  field_simp

/-- **The share before the answer**: `1/400`. -/
theorem adf_share_before :
    prodW uni uni (0, 1) (2, -2) / ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, prodW uni uni a b
      = 1 / 400 := by
  have h1 : prodW uni uni (0, 1) (2, -2) = 1 / 625 := by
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

/-- **The share after the answer** "all labels `+`" at the origin: `1/686`. -/
theorem adf_share_after :
    prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
        (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (0, 1) (2, -2)
      / ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
          prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
            (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
      = 1 / 686 := by
  have h1 : prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
      (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (0, 1) (2, -2)
      = 24 / 19600 := by
    rw [prodW_eq, if_pos (by decide), adfMarg₀_uni, adfMarg₁_uni, cnt_at.1, cnt_at.2]
    norm_num
  have h2 : ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
      prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
        (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
      = 16464 / 19600 := by
    have e : ∀ a b : ℤ × ℤ,
        prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
          (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
        = ((if infZ a b then cnt₀ a * cnt₁ b else 0 : ℕ) : ℝ) / 19600 := by
      intro a b
      rw [prodW_eq, adfMarg₀_uni, adfMarg₁_uni]
      split_ifs
      · push_cast
        ring
      · simp
    simp only [e]
    simp only [← Finset.sum_div, ← Nat.cast_sum]
    rw [cnt_inf_sum]
    norm_num
  rw [h1, h2]
  norm_num

/-- **Properties (i) and (ii) of `WeightScheme` at this answer force `ρ θ ≥ 343/200`.** Write
`W, W'` for the total weight before and after the answer and `M, M'` for the weight of `adfH`.
If `W' ≤ ρ W` and `M ≤ θ M'` with `ρ, θ ≥ 0`, then `343/200 ≤ ρ θ`. -/
theorem adf_rho_theta (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hi : ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
        prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
          (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b
      ≤ ρ * ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, prodW uni uni a b)
    (hii : prodW uni uni (0, 1) (2, -2)
      ≤ θ * prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
          (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (0, 1) (2, -2)) :
    343 / 200 ≤ ρ * θ := by
  have hb := adf_share_before
  have ha := adf_share_after
  set W := ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2, prodW uni uni a b with hW
  set W' := ∑ a ∈ pairBox 2, ∑ b ∈ pairBox 2,
    prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
      (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) a b with hW'
  set M := prodW uni uni (0, 1) (2, -2) with hM
  set M' := prodW (adfMarg₀ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true))
    (adfMarg₁ (pairBox 2) uni uni (fun _ => (0 : ℝ)) (fun _ => true)) (0, 1) (2, -2) with hM'
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hb
    norm_num at hb
  have hW'ne : W' ≠ 0 := by
    intro h0
    rw [h0, div_zero] at ha
    norm_num at ha
  have hMW : M = W / 400 := by
    field_simp at hb ⊢
    linarith
  have hMW' : M' = W' / 686 := by
    field_simp at ha ⊢
    linarith
  have hWpos : 0 < W := by
    have : 0 ≤ W := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
      rw [prodW_eq]
      split_ifs
      · norm_num [uni]
      · exact le_rfl))
    exact lt_of_le_of_ne this (Ne.symm hWne)
  rw [hMW, hMW'] at hii
  have h3 : W / 400 ≤ θ * (ρ * W / 686) := by
    refine hii.trans ?_
    have : W' / 686 ≤ ρ * W / 686 := by linarith
    exact mul_le_mul_of_nonneg_left this hθ
  have h4 : W * (343 / 200) ≤ W * (ρ * θ) := by
    have : θ * (ρ * W / 686) = W * (ρ * θ) / 686 := by ring
    rw [this] at h3
    linarith
  exact le_of_mul_le_mul_left h4 hWpos

end SPLP
