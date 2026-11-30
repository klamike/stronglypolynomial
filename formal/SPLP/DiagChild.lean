import Mathlib
import SPLP.DiagRaysP
import SPLP.DiagRaysM
import SPLP.GeoChild

/-!
# Queries on the 13 lines through the proposal do not give rank 2 (three coordinates)

`lines_not_rank_two` (in `SPLP/LineChild.lean`) rules out child searches whose queries differ
from the proposal in one coordinate. Here the class is larger: all queries lie on the lines
through the proposal `y` in the 13 directions with coordinates in `{-1, 0, 1}` (the coordinate
lines and all diagonals). It contains the bisections along rays in the label directions for
every subset of coordinates.

* `OnDiagLines p`: for some `τ ≥ 0` every coordinate of `p - diagY` is `0`, `τ` or `-τ`.
* `diag_joint`: at every such point some label vector agrees with both `diagPlus` and
  `diagMinus` (the 26 rays are in `SPLP/DiagRays.lean`, `DiagRaysP.lean`, `DiagRaysM.lean`).
* `diagLines_not_rank_two_val`, `diagLines_not_rank_two`: for integer demands in `[-R, R]`,
  `R ≥ 2`, a child search on three coordinates all of whose queries satisfy `OnDiagLines`,
  adaptive or not and of any height, does not have the rank-2 feedback guarantee at
  `diagY = (-1, -2, -2)`: some branch agrees with both hypotheses, the first needs the
  feedback `+` on the coordinate `0` and the second needs `-`.
* `labelChild_onDiagLines`, `onDiagLines_of_line`: the class is not empty and contains the
  points that differ from `diagY` in one coordinate.

One proposal, three coordinates, `R ≥ 2`. A search by script (not formalized,
`notes/fc/rays_pair.c`) finds such a pair at 116 of the 125 integer proposals for `R = 2` and
at none for `R = 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace SPLP

open Finset

/-- The points on the 13 lines through `diagY` in the directions with coordinates in
`{-1, 0, 1}`: for some `τ ≥ 0`, every coordinate of `p - diagY` is `0`, `τ` or `-τ`. -/
def OnDiagLines (p : Fin 3 → ℝ) : Prop :=
  ∃ τ : ℝ, 0 ≤ τ ∧ ∀ i, p i = diagY i ∨ p i = diagY i + τ ∨ p i = diagY i - τ

/-- Witness: the child that asks one label at `diagY` has all its queries on the lines. -/
theorem labelChild_onDiagLines : (labelChild diagY).Forall OnDiagLines (fun _ => True) :=
  .ask ⟨0, le_rfl, fun _ => Or.inl rfl⟩ (fun _ => .done trivial)

/-- A point that differs from `diagY` in at most one coordinate is on the lines. -/
theorem onDiagLines_of_line (p : Fin 3 → ℝ) (i : Fin 3) (h : ∀ j, j ≠ i → p j = diagY j) :
    OnDiagLines p := by
  refine ⟨|p i - diagY i|, abs_nonneg _, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rcases abs_cases (p j - diagY j) with ⟨h1, -⟩ | ⟨h1, -⟩
    · right; left; rw [h1]; ring
    · right; right; rw [h1]; ring
  · exact Or.inl (h j hj)

section Diag

variable {V : Type*} {val : V → ℝ} {vm2 vm1 v0 v1 v2 : V}

/-- **The two hypotheses are not told apart on the 13 lines.** At every point `p` such that
every coordinate of `p - diagY` is `0`, `τ` or `-τ` for one `τ ≥ 0`, some label vector agrees
with both. -/
theorem diag_joint (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (p : Fin 3 → ℝ) (hp : OnDiagLines p) :
    ∃ z : Fin 3 → Bool, (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val p z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val p z := by
  obtain ⟨τ, hτ, hc⟩ := hp
  have e : p = ![p 0, p 1, p 2] := by
    funext j
    fin_cases j <;> rfl
  have q0 := hc 0
  have q1 := hc 1
  have q2 := hc 2
  simp only [diagY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at q0 q1 q2
  rw [e]
  rcases q0 with q0 | q0 | q0 <;> rcases q1 with q1 | q1 | q1 <;>
    rcases q2 with q2 | q2 | q2 <;> rw [q0, q1, q2]
  · have := diag_joint_pzz (val := val) (vm2 := vm2) (vm1 := vm1) (v0 := v0) (v1 := v1)
      (v2 := v2) hm2 hm1 h0 h1 h2 0 le_rfl
    simpa using this
  · exact diag_joint_zzp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zzm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zpz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zpp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zpm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zmz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zmp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_zmm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pzz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pzp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pzm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_ppz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_ppp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_ppm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pmz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pmp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_pmm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mzz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mzp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mzm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mpz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mpp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mpm hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mmz hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mmp hm2 hm1 h0 h1 h2 τ hτ
  · exact diag_joint_mmm hm2 hm1 h0 h1 h2 τ hτ

/-- **Searches on the 13 lines do not give rank 2.** A valuation with the values
`-2, -1, 0, 1, 2`. A child search on three coordinates all of whose queries lie on the lines
through `diagY` in the directions with coordinates in `{-1, 0, 1}` does not have the rank-2
feedback guarantee at `diagY`: some branch agrees with `diagPlus` and with `diagMinus`, the
first needs the feedback `+` on the coordinate `0` and the second needs `-`. -/
theorem diagLines_not_rank_two_val (hm2 : val vm2 = -2) (hm1 : val vm1 = -1) (h0 : val v0 = 0)
    (h1 : val v1 = 1) (h2 : val v2 = 2) (C : Strat (Fin 3) ((Fin 3 → ℝ) × (Fin 3 → Bool)))
    (hq : C.Forall OnDiagLines (fun _ => True)) : ¬ FeedbackRank val 2 C diagY := by
  classical
  intro hC
  obtain ⟨xz, hreach⟩ := Strat.exists_reaches_of_forall OnDiagLines
    (fun p z => (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val p z ∧
      (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val p z)
    (fun p hp => diag_joint hm2 hm1 h0 h1 h2 p hp) C hq
  have hr1 : C.Reaches (fun p z => (diagPlus vm2 vm1 v0 v2).ConsistentAtPos val p z) xz :=
    Strat.reaches_imp (fun _ _ h => h.1) hreach
  have hr2 : C.Reaches (fun p z => (diagMinus vm2 vm1 v0 v1 v2).ConsistentAtPos val p z) xz :=
    Strat.reaches_imp (fun _ _ h => h.2) hreach
  have hinf1 : ¬ (diagPlus vm2 vm1 v0 v2).Feasible val := by
    intro hf
    have := hf 2 (Finset.mem_univ _) (Finset.mem_univ _)
    simp [diagPlus, hm1, h2] at this
  have hinf2 : ¬ (diagMinus vm2 vm1 v0 v1 v2).Feasible val := by
    intro hf
    have := hf 0 (Finset.mem_univ _) (Finset.mem_univ _)
    simp [diagMinus, hm1, h2] at this
  -- `diagPlus` needs `+` on the coordinate `0`
  have t : feedback diagY xz.1 xz.2 0 = true := by
    refine hC (diagPlus vm2 vm1 v0 v2) hinf1 xz hr1 (0, true) (Finset.mem_univ _) ?_ ?_
    · simp [Hyp.surplus, sp, sgn, diagPlus, diagY, h0]
    · have hsub : (diagPlus vm2 vm1 v0 v2).S.filter (fun u =>
          (diagPlus vm2 vm1 v0 v2).surplus val diagY (0, true)
            < (diagPlus vm2 vm1 v0 v2).surplus val diagY u) ⊆ {(2, true)} := by
        rintro ⟨i, b⟩ hu
        have hlt := (Finset.mem_filter.1 hu).2
        fin_cases i <;> cases b <;>
          simp [Hyp.surplus, sp, sgn, diagPlus, diagY, hm2, hm1, h0, h1, h2] at hlt ⊢ <;>
          linarith
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  -- `diagMinus` needs `-` on the coordinate `0`
  have f : feedback diagY xz.1 xz.2 0 = false := by
    refine hC (diagMinus vm2 vm1 v0 v1 v2) hinf2 xz hr2 (0, false) (Finset.mem_univ _) ?_ ?_
    · simp [Hyp.surplus, sp, sgn, diagMinus, diagY, h2]
    · have hsub : (diagMinus vm2 vm1 v0 v1 v2).S.filter (fun u =>
          (diagMinus vm2 vm1 v0 v1 v2).surplus val diagY (0, false)
            < (diagMinus vm2 vm1 v0 v1 v2).surplus val diagY u) ⊆ {(1, true)} := by
        rintro ⟨i, b⟩ hu
        have hlt := (Finset.mem_filter.1 hu).2
        fin_cases i <;> cases b <;>
          simp [Hyp.surplus, sp, sgn, diagMinus, diagY, hm2, hm1, h0, h1, h2] at hlt ⊢ <;>
          linarith
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  rw [t] at f
  exact absurd f (by decide)

end Diag

/-- **Searches on the 13 lines do not give rank 2, integer demands.** Demands in `[-R, R]`
with `R ≥ 2`, three coordinates. A child search all of whose queries `p` lie on the lines
through the proposal `diagY = (-1, -2, -2)` in the directions with coordinates in
`{-1, 0, 1}` (for some `τ ≥ 0`, every coordinate of `p - diagY` is `0`, `τ` or `-τ`) does not
have the rank-2 feedback guarantee at `diagY`, whatever its height. -/
theorem diagLines_not_rank_two (R : ℕ) (hR : 2 ≤ R)
    (C : Strat (Fin 3) ((Fin 3 → ℝ) × (Fin 3 → Bool)))
    (hq : C.Forall OnDiagLines (fun _ => True)) : ¬ FeedbackRank (intVal R) 2 C diagY := by
  have hR' : (2 : ℤ) ≤ R := by exact_mod_cast hR
  have e : ∀ m : ℤ, -2 ≤ m → m ≤ 2 → intVal R (clipFin R m) = (m : ℝ) := fun m h1 h2 =>
    intVal_clipFin_of_mem R m (by omega) (by omega)
  exact diagLines_not_rank_two_val (val := intVal R) (vm2 := clipFin R (-2))
    (vm1 := clipFin R (-1)) (v0 := clipFin R 0) (v1 := clipFin R 1) (v2 := clipFin R 2)
    (by simpa using e (-2) (by norm_num) (by norm_num))
    (by simpa using e (-1) (by norm_num) (by norm_num))
    (by simpa using e 0 (by norm_num) (by norm_num))
    (by simpa using e 1 (by norm_num) (by norm_num))
    (by simpa using e 2 (by norm_num) (by norm_num)) C hq

end SPLP
