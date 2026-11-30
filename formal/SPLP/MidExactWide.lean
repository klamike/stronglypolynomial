import Mathlib
import SPLP.CubeSeven
import SPLP.CubeEight
import SPLP.CubeNine

/-!
# The walk is optimal for `N ≥ 3` and `2R ≤ N + 6`

`N` coordinates, integer demands in `[-R, R]`. `mid_exact_intVal` (`SPLP/PlanarSurvive.lean`)
shows that the number of queries is exactly `2R` when `N ≥ 2` and `2R ≤ N + 3`, by an
adversary with two free coordinates. Here three coordinates are free.

* `MidLower.boxSurvives_three`: a box of centres with three coordinates of `w + 1 ≤ 9` points
  survives `w` queries. For `w ≤ 5` this is `MidLower.boxSurvives_log` and the squares of
  `SPLP/PlanarSurvive.lean` with one coordinate fixed; for `w = 6, 7, 8` it is a certificate
  evaluated by the kernel (`SPLP/CubeSeven.lean`, `SPLP/CubeEight.lean`, `SPLP/CubeNine.lean`:
  the cubes `[0, 6]³`, `[0, 7]³`, `[0, 8]³` survive `6`, `7`, `8` queries).
* `MidLower.boxSurvives_wide`: a box with `u ≥ 3` coordinates of `w + 1 ≤ u + 6` points
  survives `w` queries (`MidLower.BoxSurvives.freeze` applied `u - 3` times). In the terms of
  the pinned sub-game with `n = w + 1` centres per axis: `n - 1` queries do not refute all
  centres when `n ≤ u + 6`; for three coordinates `n ≤ 9`, for four `n ≤ 10`.
* `mid_lower_wide_intVal_misses`: for `N ≥ 3` and `2R ≤ N + 6` every decision tree of height at
  most `2R - 1` fails; `mid_exact_wide_intVal`: so the number of queries is exactly `2R`
  (`_nonneg`: preprint's convention). New compared with `mid_exact_intVal`:
  `N + 4 ≤ 2R ≤ N + 6`.
* `pinned_exact_wide`: the pinned sub-game with `2R` centres per axis, `N ≥ 3`, `2R ≤ N + 6`:
  the centres survive `2R - 1` queries and do not survive `2R`.
* `mid_lower_wide_fin`: four coordinates, demands in `[-5, 5]`: no tree of height `9`.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

variable [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*}

/-- Boxes with three coordinates of `w + 1 ≤ 9` points survive `w` queries. -/
theorem boxSurvives_three (θ : ℝ) (α : Type*) (w : ℕ) (hw : w ≤ 8) :
    BoxSurvives (ι := ι) θ α 3 w w := by
  have h3 : Fintype.card (Fin 3) = 3 := by simp
  interval_cases w
  · exact (boxSurvives_log (ι := ι) θ α 0 0 0 (by norm_num)).mono (by omega) le_rfl le_rfl
  · exact (boxSurvives_log (ι := ι) θ α 0 1 1 (by norm_num)).mono (by omega) le_rfl le_rfl
  · exact (boxSurvives_log (ι := ι) θ α 1 1 2 (by norm_num)).mono (by omega) le_rfl le_rfl
  · exact boxSurvives_log (ι := ι) θ α 2 1 3 (by norm_num)
  · exact (boxSurvives_two (ι := ι) θ α 3 3 psurv_sq_three).freeze
  · exact (boxSurvives_two (ι := ι) θ α 4 4 psurv_sq_four).freeze
  · exact h3 ▸ boxSurvives_of_ksurv (ι := ι) (κ := Fin 3) θ α 6 6 CubeCert.ksurv_cert7
  · exact h3 ▸ boxSurvives_of_ksurv (ι := ι) (κ := Fin 3) θ α 7 7 CubeCert.ksurv_cert8
  · exact h3 ▸ boxSurvives_of_ksurv (ι := ι) (κ := Fin 3) θ α 8 8 CubeCert.ksurv_cert9

/-- **Boxes with `u ≥ 3` coordinates of `w + 1 ≤ u + 6` points survive `w` queries.** -/
theorem boxSurvives_wide (θ : ℝ) (α : Type*) (u w : ℕ) (hu : 3 ≤ u) (hw : w + 1 ≤ u + 6) :
    BoxSurvives (ι := ι) θ α u w w := by
  have h := (boxSurvives_three (ι := ι) θ α (w - min (u - 3) w) (by omega)).freeze_iter
    (min (u - 3) w)
  exact h.mono (by omega) (by omega) (by omega)

end MidLower

/-- **At least `2R` queries for `N ≥ 3` and `2R ≤ N + 6`.** `N ≥ 3` coordinates, integer
demands in `[-R, R]` with `2R ≤ N + 6`. No decision tree of height at most `2R - 1` solves the
price problem: some hypothesis agrees (weak convention) with all answers of a branch whose
result misses one of its demands. -/
theorem mid_lower_wide_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : 3 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 6)
    (hS : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives R (2 * R - 1)
    (MidLower.survives_of_boxSurvives R (Fintype.card ι) (2 * R - 1) (2 * R - 1) _
      (MidLower.boxSurvives_wide _ _ _ _ hN (by omega)) le_rfl (by omega)) S (by omega)

/-- `mid_lower_wide_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_wide_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : 3 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 6)
    (hS : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives_nonneg R (2 * R - 1)
    (MidLower.survives_of_boxSurvives R (Fintype.card ι) (2 * R - 1) (2 * R - 1) _
      (MidLower.boxSurvives_wide _ _ _ _ hN (by omega)) le_rfl (by omega)) S (by omega)

/-- **For `N ≥ 3` and `2R ≤ N + 6` the number of queries is exactly `2R`.** `N ≥ 3`
coordinates, integer demands in `[-R, R]` with `2R ≤ N + 6`, weak convention. There is a
decision tree of height at most `2R` whose result meets every demand of every hypothesis that
agrees with all answers on the branch (the half-step walk, `walk_strategy_intVal`), and for
every decision tree of height at most `2R - 1` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem mid_exact_wide_intVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 3 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 6) :
    (∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat ι (ι → ℝ), S.height + 1 ≤ 2 * R →
      ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨walk_strategy_intVal R, fun S hS => mid_lower_wide_intVal_misses R S hN hR hS⟩

/-- `mid_exact_wide_intVal` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem mid_exact_wide_intVal_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 3 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 6) :
    (∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat ι (ι → ℝ), S.height + 1 ≤ 2 * R →
      ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := walk_strategy_intVal (ι := ι) R
  exact ⟨⟨S, hS, fun H x hx => hc H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩,
    fun S hS => mid_lower_wide_intVal_misses_nonneg R S hN hR hS⟩

/-- **The pinned sub-game with `2R` centres per axis, `N ≥ 3`, `2R ≤ N + 6`: exactly `2R`
queries.** The `(2R)^N` centres of the pinned hypotheses with integer demands in `[-R, R]`
survive `2R - 1` queries (`MidLower.Survives`: every decision tree of height at most `2R - 1`
has a branch on which every answer is right in the farthest coordinates of one centre) and do
not survive `2R` queries (the walk refutes them). -/
theorem pinned_exact_wide [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 3 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 6) (hR0 : 1 ≤ R) :
    MidLower.Survives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ)
        (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) (2 * R - 1) ∧
      ¬ MidLower.Survives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ)
        (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) (2 * R) := by
  refine ⟨MidLower.survives_of_boxSurvives R (Fintype.card ι) (2 * R - 1) (2 * R - 1) _
    (MidLower.boxSurvives_wide _ _ _ _ hN (by omega)) le_rfl (by omega), fun h => ?_⟩
  obtain ⟨S, hS, hc⟩ := walk_strategy_intVal (ι := ι) R
  obtain ⟨H, x, hx, hm⟩ := MidLower.misses_of_survives R (2 * R) h S hS
  exact hm (hc H x hx)

/-- An instance outside the range of `mid_exact_intVal`: four coordinates, integer demands in
`[-5, 5]`: no decision tree of height at most 9 solves the price problem (the walk has
height 10). -/
theorem mid_lower_wide_fin (S : Strat (Fin 4) (Fin 4 → ℝ)) (hS : S.height ≤ 9) :
    ∃ (H : Hyp (Fin 4) (Fin (2 * 5 + 1))) (x : Fin 4 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 5) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s :=
  mid_lower_wide_intVal_misses 5 S (by simp) (by simp) (by omega)

end SPLP
