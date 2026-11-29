import Mathlib
import SPLP.HalvingRobust

/-!
# Robust halving as a strategy

`halve val c n A` (in `SPLP/Halving.lean`) asks at the point `c A` chosen for the current set
`A` of hypotheses and keeps the members that agree with the answer. `halving_strategy` takes
for `c A` an exact minimizer of the summed maximum surplus. Here `c` is any rule that removes
a constant fraction.

* `Shrinks val ρ c`: for every finite set `A` of infeasible hypotheses and every label vector,
  at most the fraction `ρ` of `A` agrees with the label at `c A`.
* `exists_shrinks_half`: exact minimizers give `ρ = 1/2`. `shrinks_of_balance`: a rule whose
  points carry a selection of maximizing slots with imbalance at most `β |A|` in 1-norm has
  `ρ = (1 + β) / 2`.
* `halve_no_reach_of_shrink`, `strategy_of_shrinks`: if `(number of hypotheses) * ρ ^ n < 1`,
  the tree of depth `n` refutes every infeasible hypothesis, and gives a price strategy of
  height at most `n`.
* `strategy_of_shrinks_intVal`: integer demands in `[-R, R]`, `R ≤ 2 ^ k`, `N` coordinates,
  `ρ = 3/4`: height at most `5N(k + 3) + 1`.
* Witnesses for the hypotheses of `SPLP/HalvingRobust.lean`: `pinHyp_balanced_selection`
  (a selection with a tie and zero net mass) and `pinHyp_agreesWithMargin`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

open Classical in
/-- The rule `c` shrinks by `ρ`: at the point chosen for a finite set `A` of infeasible
hypotheses, every label vector is agreed with by at most the fraction `ρ` of `A`. -/
def Shrinks (val : V → ℝ) (ρ : ℝ) (c : Finset (Hyp ι V) → ι → ℝ) : Prop :=
  ∀ A : Finset (Hyp ι V), (∀ H ∈ A, ¬ H.Feasible val) → ∀ z : ι → Bool,
    ((A.filter (fun H => H.ConsistentAtPos val (c A) z)).card : ℝ) ≤ ρ * A.card

/-- Exact minimizers shrink by `1/2`. -/
theorem exists_shrinks_half [Fintype ι] (val : V → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ v, val v ≤ B) : ∃ c : Finset (Hyp ι V) → ι → ℝ, Shrinks val (1 / 2) c := by
  classical
  refine ⟨fun A => Classical.epsilon fun p : ι → ℝ =>
    ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q, fun A hA z => ?_⟩
  have hmin := Classical.epsilon_spec (exists_min_top val B hB0 hB A hA)
  have h := halving val A hA _ hmin z
  have h' : (2 * (A.filter (fun H => H.ConsistentAtPos val
      (Classical.epsilon fun p : ι → ℝ =>
        ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q) z)).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast h
  linarith

/-- A rule whose points carry a selection of maximizing slots with imbalance at most `β |A|`
in 1-norm shrinks by `(1 + β) / 2`. -/
theorem shrinks_of_balance [Fintype ι] [DecidableEq ι] (val : V → ℝ) (β : ℝ)
    (c : Finset (Hyp ι V) → ι → ℝ)
    (hc : ∀ A : Finset (Hyp ι V), (∀ H ∈ A, ¬ H.Feasible val) →
      ∃ lam : Hyp ι V → Slot ι → ℝ, (∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) ∧
        (∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1) ∧
        (∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val (c A) s = H.top val (c A)) ∧
        ∑ i, |netMass A (fun _ => 1) lam i| ≤ β * A.card) :
    Shrinks val ((1 + β) / 2) c := by
  intro A hA z
  obtain ⟨lam, h0, h1, hs, hb⟩ := hc A hA
  have h := halving_of_balance_card val A hA (c A) lam h0 h1 hs β hb z
  linarith

open Classical in
/-- If the rule shrinks by `ρ` and `|A| ρ ^ n < 1`, no member of the set `A` of infeasible
hypotheses agrees with a whole branch of the tree of depth `n`. -/
theorem halve_no_reach_of_shrink (val : V → ℝ) (c : Finset (Hyp ι V) → ι → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hc : Shrinks val ρ c) :
    ∀ n (A : Finset (Hyp ι V)), (∀ H ∈ A, ¬ H.Feasible val) → (A.card : ℝ) * ρ ^ n < 1 →
      ∀ H ∈ A, ∀ a, ¬ (halve val c n A).Reaches (fun p z => H.ConsistentAtPos val p z) a := by
  intro n
  induction n with
  | zero =>
    intro A _ hcard H hH
    simp only [pow_zero, mul_one] at hcard
    have h0 : A.card = 0 := by
      have : A.card < 1 := by exact_mod_cast hcard
      omega
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hH
    exact absurd hH (Finset.notMem_empty _)
  | succ n ih =>
    intro A hinf hcard H hH a h
    rw [halve] at h
    cases h with
    | @ask x next z a hok rest =>
      refine ih (A.filter (fun H => H.ConsistentAtPos val (c A) z))
        (fun H' hH' => hinf H' (Finset.mem_filter.1 hH').1) ?_ H
        (Finset.mem_filter.2 ⟨hH, hok⟩) a rest
      have h1 := hc A hinf z
      calc ((A.filter (fun H => H.ConsistentAtPos val (c A) z)).card : ℝ) * ρ ^ n
          ≤ ρ * A.card * ρ ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ n)
        _ = A.card * ρ ^ (n + 1) := by ring
        _ < 1 := hcard

/-- **Robust halving strategy.** Finitely many coordinates and demand values, the values
bounded above. If the rule `c` shrinks by `ρ` and `(number of hypotheses) * ρ ^ n < 1`, there
is a decision tree of height at most `n` whose result meets every demand of every hypothesis
that agrees with all answers on the branch (weak convention). Its queries are the points
`c A` for the sets `A` of infeasible hypotheses still in play. -/
theorem strategy_of_shrinks [Fintype ι] [DecidableEq ι] [Fintype V] (val : V → ℝ) (B : ℝ)
    (hB : ∀ v, val v ≤ B) (ρ : ℝ) (hρ : 0 ≤ ρ) (c : Finset (Hyp ι V) → ι → ℝ)
    (hc : Shrinks val ρ c) (n : ℕ) (hn : (Fintype.card (Hyp ι V) : ℝ) * ρ ^ n < 1) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ n ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  classical
  let A₀ : Finset (Hyp ι V) := Finset.univ.filter (fun H => ¬ H.Feasible val)
  have hcard : (A₀.card : ℝ) * ρ ^ n < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ n)) hn
    exact_mod_cast Finset.card_le_univ A₀
  obtain ⟨S, hS, hcorr⟩ := Strat.exists_of_refuter val B hB (halve val c n A₀)
    (fun H hH a => halve_no_reach_of_shrink val c ρ hρ hc n A₀
      (fun H' hH' => (Finset.mem_filter.1 hH').2) hcard H
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩) a)
  exact ⟨S, hS ▸ halve_height val c n A₀, hcorr⟩

theorem four_pow_mul_three_quarters (m : ℕ) :
    (4 : ℝ) ^ m * (3 / 4 : ℝ) ^ (5 * m + 1) = 3 / 4 * (243 / 256 : ℝ) ^ m := by
  have h : (243 / 256 : ℝ) = 4 * (3 / 4) ^ 5 := by norm_num
  rw [h, mul_pow, ← pow_mul, pow_succ]
  ring

/-- **`5N(k + 3) + 1` queries from any rule that removes a quarter.** Integer demands in
`[-R, R]`, `R ≤ 2 ^ k`, `N` coordinates. If the rule `c` shrinks by `3/4` (for instance: its
points have imbalance at most half of the hypotheses in play, `shrinks_of_balance` with
`β = 1/2`), there is a decision tree of height at most `5N(k + 3) + 1` whose result meets
every demand of every hypothesis that agrees with all answers on the branch. -/
theorem strategy_of_shrinks_intVal [Fintype ι] [DecidableEq ι] (R k : ℕ) (hR : R ≤ 2 ^ k)
    (c : Finset (Hyp ι (Fin (2 * R + 1))) → ι → ℝ) (hc : Shrinks (intVal R) (3 / 4) c) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 5 * Fintype.card ι * (k + 3) + 1 ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  set m := Fintype.card ι * (k + 3) with hm
  have hcard := Hyp.card_le (ι := ι) (V := Fin (2 * R + 1))
  rw [Fintype.card_fin] at hcard
  have h1 : 2 * R + 1 ≤ 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have h2 : Fintype.card (Hyp ι (Fin (2 * R + 1))) ≤ 4 ^ m := by
    refine hcard.trans ?_
    calc 2 ^ (2 * Fintype.card ι) * (2 * R + 1) ^ (2 * Fintype.card ι)
        ≤ 2 ^ (2 * Fintype.card ι) * (2 ^ (k + 2)) ^ (2 * Fintype.card ι) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 4 ^ m := by
          rw [← pow_mul, ← pow_add, hm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1
          ring
  have h3 : (Fintype.card (Hyp ι (Fin (2 * R + 1))) : ℝ) * (3 / 4 : ℝ) ^ (5 * m + 1) < 1 := by
    have h4 : (Fintype.card (Hyp ι (Fin (2 * R + 1))) : ℝ) ≤ (4 : ℝ) ^ m := by
      exact_mod_cast h2
    have h5 : (4 : ℝ) ^ m * (3 / 4 : ℝ) ^ (5 * m + 1) = 3 / 4 * (243 / 256 : ℝ) ^ m :=
      four_pow_mul_three_quarters m
    have h6 : (243 / 256 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (Fintype.card (Hyp ι (Fin (2 * R + 1))) : ℝ) * (3 / 4 : ℝ) ^ (5 * m + 1)
        ≤ (4 : ℝ) ^ m * (3 / 4 : ℝ) ^ (5 * m + 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 3 / 4 * (243 / 256 : ℝ) ^ m := h5
      _ < 1 := by nlinarith
  obtain ⟨S, hS, hcorr⟩ := strategy_of_shrinks (ι := ι) (intVal R) R hB (3 / 4)
    (by norm_num) c hc (5 * m + 1) h3
  refine ⟨S, hS.trans (le_of_eq ?_), hcorr⟩
  rw [hm]
  ring

/-- Rules as in `strategy_of_shrinks_intVal` exist. -/
theorem exists_shrinks_intVal [Fintype ι] (R : ℕ) :
    ∃ c : Finset (Hyp ι (Fin (2 * R + 1))) → ι → ℝ, Shrinks (intVal R) (3 / 4) c := by
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  obtain ⟨c, hc⟩ := exists_shrinks_half (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB
  refine ⟨c, fun A hA z => (hc A hA z).trans ?_⟩
  have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith

/-! ### Witnesses for the hypotheses of `SPLP/HalvingRobust.lean` -/

/-- **A balanced selection with a tie.** At `p = 1/2` both slots of `pinHyp` have maximum
surplus; the selection that puts `1/2` on each satisfies the hypotheses of
`halving_of_selection` and has zero net mass, so no label vector is agreed with. -/
theorem pinHyp_balanced_selection :
    ∃ lam : Hyp Unit Bool → Slot Unit → ℝ,
      (∀ H ∈ ({pinHyp} : Finset (Hyp Unit Bool)), ∀ s ∈ H.S, 0 ≤ lam H s) ∧
      (∀ H ∈ ({pinHyp} : Finset (Hyp Unit Bool)), ∑ s ∈ H.S, lam H s = 1) ∧
      (∀ H ∈ ({pinHyp} : Finset (Hyp Unit Bool)), ∀ s ∈ H.S, lam H s ≠ 0 →
        H.surplus pinVal (fun _ => 1 / 2) s = H.top pinVal (fun _ => 1 / 2)) ∧
      ∀ i, netMass ({pinHyp} : Finset (Hyp Unit Bool)) (fun _ => 1) lam i = 0 := by
  refine ⟨fun _ _ => 1 / 2, fun _ _ _ _ => by norm_num, ?_, ?_, ?_⟩
  · intro H hH
    rw [Finset.mem_singleton.1 hH]
    simp [pinHyp]
  · intro H hH s hs _
    rw [Finset.mem_singleton.1 hH] at hs ⊢
    rw [pinHyp_top]
    simp only [pinHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [Hyp.surplus, sp, sgn, pinHyp, pinVal] <;> norm_num
  · intro i
    simp [netMass, pinHyp, sgn]

/-- `pinHyp` agrees with the label `+` at `p = 0` with margin `1`. -/
theorem pinHyp_agreesWithMargin :
    pinHyp.AgreesWithMargin pinVal 1 (fun _ => 0) (fun _ => true) := by
  rintro ⟨⟨⟩, b⟩ _ hz
  cases b
  · rw [pinHyp_top]
    simp [Hyp.surplus, sp, sgn, pinHyp, pinVal]
  · simp at hz

end SPLP
