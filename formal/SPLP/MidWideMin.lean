import Mathlib
import SPLP.MidExactWide

/-!
# At least `min (2R) (N + 6)` queries for `N ≥ 3` coordinates, for every range

`mid_lower_wide_intVal_misses` (`SPLP/MidExactWide.lean`) says that for `N ≥ 3` coordinates and
`2R ≤ N + 6` no decision tree of height `2R - 1` solves the price problem. Its proof uses a box
of pinned centres with `N` coordinates of `2R` points each; a larger range contains the same
box, so the bound `N + 6` stays for every larger range.

* `mid_lower_wide_min_intVal_misses`: `N ≥ 3`, integer demands in `[-R, R]`: every decision
  tree of height `h` with `h + 1 ≤ 2R` and `h + 1 ≤ N + 6` fails (weak convention), and
  `mid_lower_wide_min_intVal_misses_nonneg` under the preprint's convention.
* `three_dim_lower_nine`: three coordinates, `R ≥ 5`: every decision tree of height at most
  `8` fails. With the walk (`walk_strategy_intVal`, `2R` queries) the number of queries for
  three coordinates and `R = 5` is `9` or `10`.
-/

namespace SPLP

variable {ι : Type*}

/-- **At least `min (2R) (N + 6)` queries for `N ≥ 3`.** `N ≥ 3` coordinates, integer demands
in `[-R, R]`. No decision tree of height `h` with `h + 1 ≤ 2R` and `h + 1 ≤ N + 6` solves the
price problem: some hypothesis agrees (weak convention) with all answers of a branch whose
result misses one of its demands. -/
theorem mid_lower_wide_min_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : 3 ≤ Fintype.card ι) (hR : S.height + 1 ≤ 2 * R)
    (hS : S.height + 1 ≤ Fintype.card ι + 6) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives R S.height
    (MidLower.survives_of_boxSurvives R (Fintype.card ι) S.height S.height _
      (MidLower.boxSurvives_wide _ _ _ _ hN hS) le_rfl hR) S le_rfl

/-- `mid_lower_wide_min_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_wide_min_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R : ℕ) (S : Strat ι (ι → ℝ)) (hN : 3 ≤ Fintype.card ι) (hR : S.height + 1 ≤ 2 * R)
    (hS : S.height + 1 ≤ Fintype.card ι + 6) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives_nonneg R S.height
    (MidLower.survives_of_boxSurvives R (Fintype.card ι) S.height S.height _
      (MidLower.boxSurvives_wide _ _ _ _ hN hS) le_rfl hR) S le_rfl

/-- **Three coordinates, `R ≥ 5`: at least nine queries.** Integer demands in `[-R, R]` with
`R ≥ 5` on three coordinates: no decision tree of height at most `8` solves the price problem
(weak convention). -/
theorem three_dim_lower_nine (R : ℕ) (hR : 5 ≤ R) (S : Strat (Fin 3) (Fin 3 → ℝ))
    (hS : S.height ≤ 8) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * R + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  mid_lower_wide_min_intVal_misses R S (by simp) (by omega) (by simp; omega)

end SPLP
