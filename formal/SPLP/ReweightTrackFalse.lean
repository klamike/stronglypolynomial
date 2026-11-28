import Mathlib
import SPLP.Reweight
import SPLP.ReweightTrack

/-!
# Tracking without mixing: charging initial weights is not enough

`track_rounds_no_mixing` (in `SPLP/ReweightTrack.lean`) charges every element that enters the
target set the logarithm of total over its weight *at the time of the switch*. This file
shows that the weight at the start of the run cannot be used instead: the statement obtained
from `track_rounds_no_mixing` by replacing `log(W_{t+1} / w_{t+1} h)` with `log(W₀ / w₀ h)`
is false.

* `initial_weight_candidate_false`: an explicit run on 6 constraints with initial weights
  `1, 5, 29, 19, 12, 2`, `d = 1`, `ρ = 1/3`, target `{0}` for 8 rounds and then `{1}` for 9
  rounds. All 17 rounds are light and hit their target, yet
  `log(W₀/w₀ 0) + log(W₀/w₀ 1) < 17·(log 2 − log(1 + 1/3))`
  (numerically `6.83 < 6.89`).

The run was found by a computer search. The weights of the run are natural numbers; `weightsN` computes them and `weights_natCast` identifies them with
the real weights, so lightness is checked by evaluation in `ℕ`.
-/

namespace SPLP.Reweight

open Finset Real

section Nat

variable {H : Type*} [DecidableEq H]

/-- `double` on natural-number weights. -/
def doubleN (V : Finset H) (w : H → ℕ) : H → ℕ := fun h => if h ∈ V then 2 * w h else w h

/-- `weights` on natural-number weights. -/
def weightsN (w₀ : H → ℕ) (V : ℕ → Finset H) : ℕ → H → ℕ
  | 0 => w₀
  | t + 1 => doubleN (V t) (weightsN w₀ V t)

theorem weights_natCast (w₀ : H → ℕ) (V : ℕ → Finset H) :
    ∀ t h, weights (fun h => (w₀ h : ℝ)) V t h = (weightsN w₀ V t h : ℝ)
  | 0, _ => rfl
  | t + 1, h => by
    change double (V t) (weights (fun h => (w₀ h : ℝ)) V t) h
      = ((doubleN (V t) (weightsN w₀ V t) h : ℕ) : ℝ)
    unfold double doubleN
    rw [weights_natCast w₀ V t h]
    split_ifs <;> push_cast <;> rfl

end Nat

/-- Initial weights of the counterexample. -/
def cexW : Fin 6 → ℕ := ![1, 5, 29, 19, 12, 2]

/-- The doubled sets of the counterexample, round by round. -/
def cexV (t : ℕ) : Finset (Fin 6) :=
  ([{0, 3, 5}, {0, 4, 5}, {0, 4, 5}, {0, 3}, {0, 2, 5}, {0, 4}, {0, 5}, {0},
    {1, 3, 4}, {1, 3, 5}, {1, 2, 4}, {1, 3}, {1, 4}, {1, 2, 5}, {1, 2, 5}, {1}, {1}] :
    List (Finset (Fin 6))).getD t ∅

/-- The target sets of the counterexample: `{0}` for the first 8 rounds, then `{1}`. -/
def cexB (t : ℕ) : Finset (Fin 6) := if t < 8 then {0} else {1}

theorem cex_light : ∀ t < 17, 3 * ∑ h ∈ cexV t, weightsN cexW cexV t h
    ≤ ∑ h, weightsN cexW cexV t h := by
  decide

/-- **The candidate with initial weights is false.** A run of 17 rounds with `d = 1` and
`ρ = 1/3` in which every round is light and hits its target set, and for which
`∑_{h ∈ B 0} log(W₀/(d·w₀ h)) + ∑_{t<17} ∑_{h ∈ B(t+1) \ B t} log(W₀ / w₀ h)` is strictly
smaller than `17·(log 2 − d·log(1+ρ))`. -/
theorem initial_weight_candidate_false :
    ∃ (w₀ : Fin 6 → ℝ) (V : ℕ → Finset (Fin 6)) (B : ℕ → Finset (Fin 6)),
      (∀ h, 0 < w₀ h) ∧ (∀ t, (B t).card = 1) ∧
      (∀ t < 17, ∑ h ∈ V t, weights w₀ V t h ≤ (1 / 3 : ℝ) * ∑ h, weights w₀ V t h) ∧
      (∀ t < 17, (V t ∩ B t).Nonempty) ∧
      ∑ h ∈ B 0, log ((∑ h, w₀ h) / (((1 : ℕ) : ℝ) * w₀ h))
          + ∑ t ∈ range 17, ∑ h ∈ B (t + 1) \ B t, log ((∑ h, w₀ h) / w₀ h)
        < (17 : ℝ) * (log 2 - ((1 : ℕ) : ℝ) * log (1 + 1 / 3)) := by
  refine ⟨fun h => (cexW h : ℝ), cexV, cexB, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : 0 < cexW h := by revert h; decide
    change (0 : ℝ) < (cexW h : ℝ)
    exact_mod_cast this
  · intro t; unfold cexB; split_ifs <;> rfl
  · intro t ht
    have h := cex_light t ht
    simp_rw [weights_natCast]
    have h' : ((3 * ∑ h ∈ cexV t, weightsN cexW cexV t h : ℕ) : ℝ)
        ≤ ((∑ h, weightsN cexW cexV t h : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · decide
  · have hW : (∑ h, ((cexW h : ℕ) : ℝ)) = 68 := by
      have : (∑ h, cexW h) = 68 := by decide
      exact_mod_cast this
    have hsw : ∀ t ∈ range 17, t ≠ 7 → cexB (t + 1) \ cexB t = ∅ := by decide
    rw [hW, sum_eq_single 7 (fun t ht hne => by rw [hsw t ht hne, sum_empty])
      (fun h => absurd (mem_range.mpr (by norm_num)) h)]
    have hB0 : cexB 0 = {0} := by decide
    have hB8 : cexB (7 + 1) \ cexB 7 = {1} := by decide
    rw [hB0, hB8, sum_singleton, sum_singleton]
    have h0 : ((cexW 0 : ℕ) : ℝ) = 1 := by norm_num [cexW]
    have h1 : ((cexW 1 : ℕ) : ℝ) = 5 := by norm_num [cexW]
    beta_reduce
    rw [h0, h1]
    have e1 : log 2 - ((1 : ℕ) : ℝ) * log (1 + 1 / 3) = log (3 / 2) := by
      rw [Nat.cast_one, one_mul, ← log_div (by norm_num) (by norm_num)]; norm_num
    rw [e1, ← log_mul (by norm_num) (by norm_num), ← Nat.cast_ofNat (n := 17), ← log_pow]
    exact log_lt_log (by norm_num) (by norm_num)

end SPLP.Reweight
