import Mathlib
import SPLP.Halving
import SPLP.DimLogLower

/-!
# The pinned hypotheses alone: at most `N (k + 1) + 1` queries

The lower bounds of `SPLP/DimLogLower.lean` and `SPLP/BoxSurvive.lean` are proved on the
pinned hypotheses `DimLogLower.pinHyp R v` (`x_i ≥ l_i`, `x_i ≤ l_i - 1` on every coordinate),
of which there are `(2R)^N`. Halving over this family alone (`halve_no_reach`) refutes each of
them within `log₂ ((2R)^N) + 1` queries.

* `pinned_halving_refuter`: for `R ≤ 2 ^ k` there is a tree of height at most `N (k + 1) + 1`
  such that no pinned hypothesis agrees with all answers of a branch (weak convention).
* `points_halving_refuter`: the same with height `N (k + 1) + 2` for the pinned hypotheses of
  gap `1` and of gap `2` together (`pin2Hyp`: `x_i ≥ c_i + 1`, `x_i ≤ c_i - 1`). Both carry
  all slots with the same gap on every coordinate, so in the normal form modulo a common shift
  their box is a single point; the second family is the one the exact lower bounds for two
  coordinates use besides the first (`SPLP/TwoDimSplit.lean`).

For comparison, `DimLogLower.adversary` is stated for this family: every tree of height `n`
has a branch that agrees with some pinned hypothesis as soon as
`2 (2 (q + 1))^n (2 (q + 1) N²)^N ≤ ((2R)^N + 1) q^n`, which is the source of the bound
`N k - 2` for `N² (N k + 1) 2^k ≤ R` in `dim_log_lower_sharp_intVal_misses`. The tree of this
file depends on the family: it is not claimed to refute any hypothesis that is not pinned, and
the upper bound for all hypotheses stays `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2`
(`normalized_halving_strategy_intVal`).
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Halving over the pinned hypotheses.** Integer demands in `[-R, R]` with `R ≤ 2 ^ k` on
`N` coordinates. There is a tree of height at most `N (k + 1) + 1` such that no pinned
hypothesis `DimLogLower.pinHyp R v` agrees with every answer of a branch. -/
theorem pinned_halving_refuter (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ K : Strat ι Unit, K.height ≤ Fintype.card ι * (k + 1) + 1 ∧
      ∀ (v : ι → Fin (2 * R)) (a : Unit),
        ¬ K.Reaches
          (fun p z => (DimLogLower.pinHyp R v).ConsistentAtPos (intVal R) p z) a := by
  classical
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  let c : Finset (Hyp ι (Fin (2 * R + 1))) → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ =>
      ∀ q, ∑ H ∈ A, H.top (intVal R) p ≤ ∑ H ∈ A, H.top (intVal R) q
  have hc : ∀ A : Finset (Hyp ι (Fin (2 * R + 1))), (∀ H ∈ A, ¬ H.Feasible (intVal R)) →
      ∀ q, ∑ H ∈ A, H.top (intVal R) (c A) ≤ ∑ H ∈ A, H.top (intVal R) q :=
    fun A hA => Classical.epsilon_spec (exists_min_top (intVal R) R (Nat.cast_nonneg R) hB A hA)
  let A₀ : Finset (Hyp ι (Fin (2 * R + 1))) :=
    Finset.univ.image (DimLogLower.pinHyp (ι := ι) R)
  have hinf : ∀ H ∈ A₀, ¬ H.Feasible (intVal R) := by
    intro H hH
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hH
    exact DimLogLower.pinHyp_infeasible R v
  have hcard : A₀.card < 2 ^ (Fintype.card ι * (k + 1) + 1) := by
    have h1 : A₀.card ≤ (2 * R) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h2 : (2 * R) ^ Fintype.card ι ≤ (2 ^ (k + 1)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    have h3 : (2 ^ (k + 1)) ^ Fintype.card ι = 2 ^ (Fintype.card ι * (k + 1)) := by
      rw [← pow_mul, mul_comm]
    have h4 : 2 ^ (Fintype.card ι * (k + 1)) < 2 ^ (Fintype.card ι * (k + 1) + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    omega
  exact ⟨halve (intVal R) c _ A₀, halve_height (intVal R) c _ A₀, fun v a =>
    halve_no_reach (intVal R) c hc _ A₀ hinf hcard _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v)) a⟩

/-! ### Both gaps: the hypotheses that are points in normal form -/

/-- The pinned hypothesis with gap `2`: `x_i ≥ c_i + 1`, `x_i ≤ c_i - 1` with the integer
centre `c_i = v_i + 1 - R`; `v_i` ranges over `0, …, 2R - 2`, so `1 - R ≤ c_i ≤ R - 1` and
the demands lie in `[-R, R]`. -/
def pin2Hyp (R : ℕ) (v : ι → Fin (2 * R - 1)) : Hyp ι (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => if s.2 then ⟨(v s.1 : ℕ) + 2, by have := (v s.1).2; omega⟩
    else ⟨2 * R - (v s.1 : ℕ), by omega⟩

omit [DecidableEq ι] in
theorem pin2Hyp_infeasible (R : ℕ) (v : ι → Fin (2 * R - 1)) :
    ¬ (pin2Hyp R v).Feasible (intVal R) := by
  intro hfeas
  have h := hfeas (Classical.arbitrary ι) (Finset.mem_univ _) (Finset.mem_univ _)
  have hv := (v (Classical.arbitrary ι)).2
  have hv' : ((v (Classical.arbitrary ι) : ℕ)) ≤ 2 * R := by omega
  simp only [intVal, pin2Hyp, ite_true, Bool.false_eq_true, ite_false] at h
  rw [Nat.cast_sub hv'] at h
  push_cast at h
  linarith

/-- **Halving over the hypotheses that are points.** Integer demands in `[-R, R]` with
`R ≤ 2 ^ k` on `N` coordinates. There is a tree of height at most `N (k + 1) + 2` such that no
pinned hypothesis with gap `1` (`DimLogLower.pinHyp R v`) or with gap `2` (`pin2Hyp R v`)
agrees with every answer of a branch. -/
theorem points_halving_refuter (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ K : Strat ι Unit, K.height ≤ Fintype.card ι * (k + 1) + 2 ∧
      (∀ (v : ι → Fin (2 * R)) (a : Unit),
        ¬ K.Reaches
          (fun p z => (DimLogLower.pinHyp R v).ConsistentAtPos (intVal R) p z) a) ∧
      ∀ (v : ι → Fin (2 * R - 1)) (a : Unit),
        ¬ K.Reaches (fun p z => (pin2Hyp R v).ConsistentAtPos (intVal R) p z) a := by
  classical
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  let c : Finset (Hyp ι (Fin (2 * R + 1))) → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ =>
      ∀ q, ∑ H ∈ A, H.top (intVal R) p ≤ ∑ H ∈ A, H.top (intVal R) q
  have hc : ∀ A : Finset (Hyp ι (Fin (2 * R + 1))), (∀ H ∈ A, ¬ H.Feasible (intVal R)) →
      ∀ q, ∑ H ∈ A, H.top (intVal R) (c A) ≤ ∑ H ∈ A, H.top (intVal R) q :=
    fun A hA => Classical.epsilon_spec (exists_min_top (intVal R) R (Nat.cast_nonneg R) hB A hA)
  let A₁ : Finset (Hyp ι (Fin (2 * R + 1))) :=
    Finset.univ.image (DimLogLower.pinHyp (ι := ι) R)
  let A₂ : Finset (Hyp ι (Fin (2 * R + 1))) := Finset.univ.image (pin2Hyp (ι := ι) R)
  have hinf : ∀ H ∈ A₁ ∪ A₂, ¬ H.Feasible (intVal R) := by
    intro H hH
    rcases Finset.mem_union.1 hH with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      exact DimLogLower.pinHyp_infeasible R v
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      exact pin2Hyp_infeasible R v
  have hcard : (A₁ ∪ A₂).card < 2 ^ (Fintype.card ι * (k + 1) + 2) := by
    have h1 : A₁.card ≤ (2 * R) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h1' : A₂.card ≤ (2 * R) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by omega) _
    have h2 : (2 * R) ^ Fintype.card ι ≤ (2 ^ (k + 1)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    have h3 : (2 ^ (k + 1)) ^ Fintype.card ι = 2 ^ (Fintype.card ι * (k + 1)) := by
      rw [← pow_mul, mul_comm]
    have h4 : 2 ^ (Fintype.card ι * (k + 1) + 2) = 4 * 2 ^ (Fintype.card ι * (k + 1)) := by
      ring
    have h5 : 0 < 2 ^ (Fintype.card ι * (k + 1)) := by positivity
    have h6 := Finset.card_union_le A₁ A₂
    omega
  refine ⟨halve (intVal R) c _ (A₁ ∪ A₂), halve_height (intVal R) c _ _, fun v a => ?_,
    fun v a => ?_⟩
  · exact halve_no_reach (intVal R) c hc _ _ hinf hcard _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) a
  · exact halve_no_reach (intVal R) c hc _ _ hinf hcard _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) a

end SPLP
