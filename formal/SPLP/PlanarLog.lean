import Mathlib
import SPLP.PlanarSurvive

/-!
# Two free coordinates: thresholds on the sum and on the difference

The planar game `MidLower.PSurv` of `SPLP/PlanarSurvive.lean`: with two free coordinates the
adversary may answer a query by a threshold on `u + v` or on `u - v`.

* `MidLower.psurv_cb`: the pairs `(u, v)` with `u + v` in a range of `2 ^ (a + 1)` consecutive
  integers and `u - v` in a range of `2 ^ b` consecutive integers survive `a + b` queries: each
  answer halves one of the two ranges.
* `MidLower.psurv_sq_cb`: the square `[0, w]²` contains such a set when `2 ^ a + 2 ^ b ≤ w`,
  and survives `a + b + 1` queries.
* `mid_lower_two_log_intVal_misses`: `N` coordinates, integer demands in `[-R, R]`: every
  decision tree of height at most `j + a + b + 1` with `j + 2 ≤ N` and
  `2 ^ a + 2 ^ b + j + 1 ≤ 2R` fails. With `j = N - 2` and `a = b`: height at most
  `N - 1 + 2a` when `2 ^ (a + 1) + N - 1 ≤ 2R`, where `mid_lower_log_intVal_misses` has
  `N + a`.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

/-- The pairs with `s ≤ u + v ≤ s + m` and `d ≤ u - v ≤ d + k`. -/
def cb (s d m k : ℤ) : Set (ℤ × ℤ) :=
  {uv | s ≤ uv.1 + uv.2 ∧ uv.1 + uv.2 ≤ s + m ∧ d ≤ uv.1 - uv.2 ∧ uv.1 - uv.2 ≤ d + k}

/-- Two consecutive sums and `2 ^ b` consecutive differences survive `b` queries. -/
theorem psurv_cb_diff : ∀ (b : ℕ) (s d : ℤ), PSurv b (cb s d 1 (2 ^ b - 1)) := by
  intro b
  induction b with
  | zero =>
    intro s d
    refine ⟨((s + d + 1) / 2, (s + d + 1) / 2 - d), ?_⟩
    simp only [cb, Set.mem_ofPred_eq, pow_zero]
    omega
  | succ b ih =>
    intro s d p₁ p₂
    have hpos : (0 : ℤ) < 2 ^ b := by positivity
    have h2 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    by_cases hc : ((d + 2 ^ b - 1 : ℤ) : ℝ) < p₁ - p₂
    · refine ⟨false, true, cb s d 1 (2 ^ b - 1), ?_, ih s d, ?_⟩
      · intro uv huv
        simp only [cb, Set.mem_ofPred_eq] at huv ⊢
        omega
      · intro u v huv
        simp only [cb, Set.mem_ofPred_eq] at huv
        have hi : u - v ≤ d + 2 ^ b - 1 := by omega
        have h3 : ((u - v : ℤ) : ℝ) ≤ ((d + 2 ^ b - 1 : ℤ) : ℝ) := Int.cast_le.2 hi
        push_cast at h3 hc
        simp only [sg, ite_true, Bool.false_eq_true, ite_false]
        linarith
    · refine ⟨true, false, cb s (d + 2 ^ b) 1 (2 ^ b - 1), ?_, ih s (d + 2 ^ b), ?_⟩
      · intro uv huv
        simp only [cb, Set.mem_ofPred_eq] at huv ⊢
        omega
      · intro u v huv
        simp only [cb, Set.mem_ofPred_eq] at huv
        have hi : d + 2 ^ b - 1 + 1 ≤ u - v := by omega
        have h3 : ((d + 2 ^ b - 1 + 1 : ℤ) : ℝ) ≤ ((u - v : ℤ) : ℝ) := Int.cast_le.2 hi
        have hc' := not_lt.1 hc
        push_cast at h3 hc'
        simp only [sg, ite_true, Bool.false_eq_true, ite_false]
        linarith

/-- **Halving the two ranges.** `2 ^ (a + 1)` consecutive sums and `2 ^ b` consecutive
differences survive `a + b` queries. -/
theorem psurv_cb : ∀ (a b : ℕ) (s d : ℤ),
    PSurv (a + b) (cb s d (2 ^ (a + 1) - 1) (2 ^ b - 1)) := by
  intro a
  induction a with
  | zero =>
    intro b s d
    have := psurv_cb_diff b s d
    simpa using this
  | succ a ih =>
    intro b s d
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    intro p₁ p₂
    have hpos : (0 : ℤ) < 2 ^ (a + 1) := by positivity
    have h2 : (2 : ℤ) ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by ring
    by_cases hc : ((s + 2 ^ (a + 1) - 1 : ℤ) : ℝ) < p₁ + p₂
    · refine ⟨false, false, cb s d (2 ^ (a + 1) - 1) (2 ^ b - 1), ?_, ih b s d, ?_⟩
      · intro uv huv
        simp only [cb, Set.mem_ofPred_eq] at huv ⊢
        omega
      · intro u v huv
        simp only [cb, Set.mem_ofPred_eq] at huv
        have hi : u + v ≤ s + 2 ^ (a + 1) - 1 := by omega
        have h3 : ((u + v : ℤ) : ℝ) ≤ ((s + 2 ^ (a + 1) - 1 : ℤ) : ℝ) := Int.cast_le.2 hi
        push_cast at h3 hc
        simp only [sg, Bool.false_eq_true, ite_false]
        linarith
    · refine ⟨true, true, cb (s + 2 ^ (a + 1)) d (2 ^ (a + 1) - 1) (2 ^ b - 1), ?_,
        ih b (s + 2 ^ (a + 1)) d, ?_⟩
      · intro uv huv
        simp only [cb, Set.mem_ofPred_eq] at huv ⊢
        omega
      · intro u v huv
        simp only [cb, Set.mem_ofPred_eq] at huv
        have hi : s + 2 ^ (a + 1) - 1 + 1 ≤ u + v := by omega
        have h3 : ((s + 2 ^ (a + 1) - 1 + 1 : ℤ) : ℝ) ≤ ((u + v : ℤ) : ℝ) := Int.cast_le.2 hi
        have hc' := not_lt.1 hc
        push_cast at h3 hc'
        simp only [sg, ite_true]
        linarith

/-- The square `[0, w]²` with `2 ^ a + 2 ^ b ≤ w` survives `a + b + 1` queries. -/
theorem psurv_sq_cb (a b : ℕ) (w : ℤ) (hw : (2 : ℤ) ^ a + 2 ^ b ≤ w) :
    PSurv (a + b + 1) (sq w) := by
  have h := psurv_cb a (b + 1) (w - 2 ^ a + 1) (-2 ^ b + 1)
  refine h.mono ?_
  intro uv huv
  have ha : (0 : ℤ) < 2 ^ a := by positivity
  have hb : (0 : ℤ) < 2 ^ b := by positivity
  have h1 : (2 : ℤ) ^ (a + 1) = 2 * 2 ^ a := by ring
  have h2 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  simp only [cb, sq, Set.mem_ofPred_eq] at huv ⊢
  omega

end MidLower

/-- **Fixing `j` coordinates, then two free coordinates: at least `j + a + b + 2` queries when
`j + 2 ≤ N` and `2 ^ a + 2 ^ b + j + 1 ≤ 2R`.** `N` coordinates, integer demands in `[-R, R]`.
No decision tree of height at most `j + a + b + 1` solves the price problem: some hypothesis
agrees (weak convention) with all answers of a branch whose result misses one of its demands.
With `j = N - 2` and `a = b`: height at most `N - 1 + 2a` when `2 ^ (a + 1) + N - 1 ≤ 2R`. -/
theorem mid_lower_two_log_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R j a b : ℕ) (S : Strat ι (ι → ℝ)) (hj : j + 2 ≤ Fintype.card ι)
    (hR : 2 ^ a + 2 ^ b + j + 1 ≤ 2 * R) (hS : S.height ≤ j + a + b + 1) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (2 ^ a + 2 ^ b)
    (a + b + 1) (MidLower.psurv_sq_cb a b _ (by push_cast; exact le_rfl))).freeze_iter j)
  exact MidLower.misses_of_survives R (a + b + 1 + j)
    (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)

/-- `mid_lower_two_log_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_two_log_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R j a b : ℕ) (S : Strat ι (ι → ℝ)) (hj : j + 2 ≤ Fintype.card ι)
    (hR : 2 ^ a + 2 ^ b + j + 1 ≤ 2 * R) (hS : S.height ≤ j + a + b + 1) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (2 ^ a + 2 ^ b)
    (a + b + 1) (MidLower.psurv_sq_cb a b _ (by push_cast; exact le_rfl))).freeze_iter j)
  exact MidLower.misses_of_survives_nonneg R (a + b + 1 + j)
    (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)

/-- An instance of `mid_lower_two_log_intVal_misses`: three coordinates, integer demands in
`[-5, 5]` (`j = 1`, `a = b = 2`, `2R = 10`): no decision tree of height at most 6 solves the
price problem (`mid_lower_log_fin_three` has height at most 5). -/
theorem mid_lower_two_log_fin_three (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 6) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 5 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 5) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s :=
  mid_lower_two_log_intVal_misses 5 1 2 2 S (by simp) (by norm_num) (by omega)

/-- **Two coordinates, range a power of two.** Integer demands in `[-2^k, 2^k]` with `k ≥ 1`:
no decision tree of height at most `2k` solves the price problem, so at least `2k + 1`
queries are needed (`mid_lower_two_log_intVal_misses` with `j = 0`, `a = k`, `b = k - 1`).
The upper bound of `normalized_halving_strategy_intVal` for two coordinates is `3k + 9`;
`two_dim_fast_strategy_intVal` (in `SPLP/TwoDimFast.lean`) lowers it to `2k + 3`. -/
theorem two_dim_lower_pow_two (k : ℕ) (hk : 1 ≤ k) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height ≤ 2 * k) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine mid_lower_two_log_intVal_misses (2 ^ (k' + 1)) 0 (k' + 1) k' S (by simp) ?_ (by omega)
  have h1 : 2 ^ (k' + 1) = 2 * 2 ^ k' := pow_succ' 2 k'
  have h2 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  omega

end SPLP
