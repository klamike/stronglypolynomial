import Mathlib
import SPLP.DimLogLower

/-!
# `dim_log_lower_general` with the threshold `k / (k + 1)`: range `N² (k + 1) 2 ^ k`

`dim_log_lower_sharp_intVal_misses` takes `q = N k` in `dim_log_lower_general` and needs
`R ≥ N² (N k + 1) 2 ^ k` for the bound `N k - 3`. Taking `q = k` instead (and `j = N` in
`DimLogLower.arith_q`) gives a range condition without the factor `N`:

* `dim_log_lower_range_intVal_misses`: if `N² (k + 1) 2 ^ k ≤ R`, every decision tree of height
  `h` with `h + 2 N + 1 ≤ k N` fails. So at least `(k - 2) N` queries are needed for
  `R ≥ N² (k + 1) 2 ^ k`.

For a given `R` this `k` is larger by about `log₂ N` than the `k` of
`dim_log_lower_sharp_intVal_misses`, at a cost of `2 N` queries. Nothing here is new
mathematics: it is an instance of `dim_log_lower_general` that was not stated.
-/

namespace SPLP

open Finset

variable {ι : Type*}

open DimLogLower

/-- **More than `(k - 2) N - 1` queries for `R ≥ N² (k + 1) 2 ^ k`.** `N` coordinates, integer
demands in `[-R, R]` with `N² (k + 1) 2 ^ k ≤ R`. No decision tree of height `h` with
`h + 2 N + 1 ≤ k N` solves the price problem: some hypothesis agrees (weak convention) with all
answers of a branch whose result misses one of its demands. (The case `q = k` of
`dim_log_lower_general`.) -/
theorem dim_log_lower_range_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (k + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height + 2 * Fintype.card ι + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hS
    · exact hk
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general R k S
    (arith_q _ R k _ k (Fintype.card ι) hk hR (by omega) hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- `dim_log_lower_range_intVal_misses` in the preprint's convention (labels constrained also
at maximum surplus zero). -/
theorem dim_log_lower_range_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R k : ℕ) (hR : Fintype.card ι ^ 2 * (k + 1) * 2 ^ k ≤ R) (S : Strat ι (ι → ℝ))
    (hS : S.height + 2 * Fintype.card ι + 1 ≤ k * Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hS
    · exact hk
  obtain ⟨H, hinf, x, hx⟩ := dim_log_lower_general_nonneg R k S
    (arith_q _ R k _ k (Fintype.card ι) hk hR (by omega) hS)
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

end SPLP
