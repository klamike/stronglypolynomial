import Mathlib
import SPLP.Reweight
import SPLP.ReweightConst
import SPLP.ReweightTrack

/-!
# Tracking with a fixed share: closed forms

Setting of `SPLP/ReweightTrack.lean`: one run, `B t` is the set that round `t` must hit, all
`B t` have size `d`, a switch is a round `t` with `B (t+1) ≠ B t`. After a round at which the
target set switches, the weights are mixed with the uniform distribution with parameter
`1/(d+1)` (every weight `w h` becomes `(1 − 1/(d+1))·w h + W/((d+1)·n)`); after other rounds
nothing is done. "Light" and "hitting" are hypotheses.

Write `Φ₀ = ∑_{h ∈ B 0} log(W₀/(d·w₀ h))`, `S` for the number of switches among the first
`T` rounds, `K = ∑_{t<T} |B(t+1) \ B t|` for the number of entering elements, `n = |H|`.

* `track_fixed_share`: `T·(log 2 − d·log(1+ρ)) ≤ Φ₀ + S + K·log(n·(d+1))`.
* `switches_le_entering`: `S ≤ K`.
* `track_fixed_share_third`: for `ρ = 1/(3d)`, `T ≤ 2.78·(Φ₀ + S + K·log(n·(d+1)))`.
* `track_fixed_share_clarkson`: for `ρ = 2/(9d−1)`, `T ≤ 2.13·(Φ₀ + S + K·log(n·(d+1)))`.
* `track_uniform_fixed_share_third`: with uniform initial weights and `ρ = 1/(3d)`,
  `T ≤ 2.78·(d·log(n/d) + S + K·log(n·(d+1)))`.
* `track_fixed_share_witness`: an instance with a switch in which all hypotheses of
  `track_fixed_share_third` hold for two rounds.
-/

namespace SPLP.Reweight

open Finset Real

variable {H : Type*} [Fintype H] [DecidableEq H]

omit [Fintype H] in
/-- The number of switches is at most the number of entering elements. -/
theorem switches_le_entering (B : ℕ → Finset H) (d : ℕ) (hB : ∀ t, (B t).card = d) (T : ℕ) :
    ((range T).filter fun t => B (t + 1) ≠ B t).card ≤ ∑ t ∈ range T, (B (t + 1) \ B t).card := by
  rw [card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  · rw [Nat.succ_le_iff, card_pos, sdiff_nonempty]
    intro hsub
    exact h (eq_of_subset_of_card_le hsub (by rw [hB, hB]))
  · exact Nat.zero_le _

/-- **Tracking with fixed share `1/(d+1)` at switches.** Round `t` doubles the weights on
`V t`; if `B (t+1) ≠ B t` it then mixes with parameter `1/(d+1)`. If each of the first `T`
rounds is light and hits its `B t`, then
`T·(log 2 − d·log(1+ρ)) ≤ ∑_{h ∈ B 0} log(W₀/(d·w₀ h)) + S + K·log(n·(d+1))`,
where `S` is the number of switches among the first `T` rounds, `K` the total number of
entering elements, and `n = |H|`. -/
theorem track_fixed_share {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (α : ℕ → ℝ)
    (B : ℕ → Finset H) (d : ℕ) (hB : ∀ t, (B t).card = d) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (hα : ∀ t, α t = if B (t + 1) = B t then 0 else 1 / ((d : ℝ) + 1))
    (light : ∀ t < T, ∑ h ∈ V t, trackWeights w₀ V α t h
      ≤ ρ * ∑ h, trackWeights w₀ V α t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) * (log 2 - d * log (1 + ρ))
      ≤ ∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h))
        + ((range T).filter fun t => B (t + 1) ≠ B t).card
        + ((∑ t ∈ range T, (B (t + 1) \ B t).card : ℕ) : ℝ) * log (Fintype.card H * (d + 1)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have := potential_nonneg hw (B 0)
    unfold potential total at this
    rw [hB] at this
    simpa using this
  have hd : 1 ≤ d := by
    obtain ⟨b, hb⟩ := hit 0 hT
    rw [← hB 0]; exact card_pos.mpr ⟨b, (mem_inter.mp hb).2⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα01 : ∀ t, 0 ≤ α t ∧ α t < 1 := by
    intro t; rw [hα]; split_ifs
    · exact ⟨le_rfl, one_pos⟩
    · exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have hsw : ∀ t, B (t + 1) ≠ B t → 0 < α t := by
    intro t h; rw [hα]; split_ifs with h'
    exacts [absurd h' h, by positivity]
  have main := track_rounds hw V α B d hB hρ T (fun t _ => hα01 t) (fun t _ => hsw t) light hit
  have cost : ∀ t ∈ range T, ((B (t + 1) ∩ B t).card : ℝ) * log (1 / (1 - α t))
        + ((B (t + 1) \ B t).card : ℝ) * log (Fintype.card H / α t)
      ≤ (if B (t + 1) ≠ B t then 1 else 0)
        + ((B (t + 1) \ B t).card : ℝ) * log (Fintype.card H * (d + 1)) := by
    intro t _
    by_cases h : B (t + 1) = B t
    · simp [hα, h]
    · have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
      have hαt : α t = 1 / ((d : ℝ) + 1) := by simp [hα, h]
      have hne : (if B (t + 1) ≠ B t then (1 : ℝ) else 0) = 1 := by simp [h]
      rw [hαt, hne]
      have e0 : (1 : ℝ) - 1 / ((d : ℝ) + 1) = d / (d + 1) := by field_simp; ring
      have e1 : (1 : ℝ) / (1 - 1 / ((d : ℝ) + 1)) = 1 + 1 / d := by
        rw [e0]; field_simp
      have e2 : (Fintype.card H : ℝ) / (1 / ((d : ℝ) + 1)) = Fintype.card H * (d + 1) := by
        field_simp
      rw [e1, e2]
      have hpos : (0 : ℝ) < 1 / d := by positivity
      have h1 : log (1 + 1 / (d : ℝ)) ≤ 1 / d := by
        have := log_le_sub_one_of_pos (x := 1 + 1 / (d : ℝ)) (by positivity)
        linarith
      have h2 : ((B (t + 1) ∩ B t).card : ℝ) ≤ d := by
        have := card_le_card (inter_subset_left : B (t + 1) ∩ B t ⊆ B (t + 1))
        rw [hB] at this; exact_mod_cast this
      have h3 : 0 ≤ log (1 + 1 / (d : ℝ)) := log_nonneg (by linarith)
      have h4 : ((B (t + 1) ∩ B t).card : ℝ) * log (1 + 1 / (d : ℝ)) ≤ d * (1 / d) :=
        mul_le_mul h2 h1 h3 (by positivity)
      have h5 : (d : ℝ) * (1 / d) = 1 := mul_one_div_cancel hd0
      linarith
  have hsum := sum_le_sum cost
  have e : ∑ t ∈ range T, ((if B (t + 1) ≠ B t then (1 : ℝ) else 0)
        + ((B (t + 1) \ B t).card : ℝ) * log (Fintype.card H * (d + 1)))
      = ((range T).filter fun t => B (t + 1) ≠ B t).card
        + (∑ t ∈ range T, ((B (t + 1) \ B t).card : ℝ)) * log (Fintype.card H * (d + 1)) := by
    rw [sum_add_distrib, sum_boole, ← sum_mul]
  rw [e] at hsum
  push_cast
  linarith

/-- **Tracking, fixed share, `ρ = 1/(3d)`**: `T ≤ 2.78·(Φ₀ + S + K·log(n·(d+1)))`. -/
theorem track_fixed_share_third {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (α : ℕ → ℝ) (B : ℕ → Finset H) (d : ℕ) (hd : 1 ≤ d) (hB : ∀ t, (B t).card = d) (T : ℕ)
    (hα : ∀ t, α t = if B (t + 1) = B t then 0 else 1 / ((d : ℝ) + 1))
    (light : ∀ t < T, ∑ h ∈ V t, trackWeights w₀ V α t h
      ≤ 1 / (3 * d) * ∑ h, trackWeights w₀ V α t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) ≤ 2.78 * (∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h))
        + ((range T).filter fun t => B (t + 1) ≠ B t).card
        + ((∑ t ∈ range T, (B (t + 1) \ B t).card : ℕ) : ℝ) * log (Fintype.card H * (d + 1))) :=
  le_const_mul (Nat.cast_nonneg T) (by norm_num) const_third (gap_third hd)
    (track_fixed_share hw V α B d hB (by positivity) T hα light hit)

/-- **Tracking, fixed share, Clarkson's `ρ = 2/(9d−1)`**:
`T ≤ 2.13·(Φ₀ + S + K·log(n·(d+1)))`. -/
theorem track_fixed_share_clarkson {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (α : ℕ → ℝ) (B : ℕ → Finset H) (d : ℕ) (hd : 1 ≤ d) (hB : ∀ t, (B t).card = d) (T : ℕ)
    (hα : ∀ t, α t = if B (t + 1) = B t then 0 else 1 / ((d : ℝ) + 1))
    (light : ∀ t < T, ∑ h ∈ V t, trackWeights w₀ V α t h
      ≤ 2 / (9 * d - 1) * ∑ h, trackWeights w₀ V α t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) ≤ 2.13 * (∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h))
        + ((range T).filter fun t => B (t + 1) ≠ B t).card
        + ((∑ t ∈ range T, (B (t + 1) \ B t).card : ℕ) : ℝ) * log (Fintype.card H * (d + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ : (0 : ℝ) ≤ 2 / (9 * d - 1) := div_nonneg (by norm_num) (by linarith)
  exact le_const_mul (Nat.cast_nonneg T) (by norm_num) const_clarkson (gap_clarkson hd)
    (track_fixed_share hw V α B d hB hρ T hα light hit)

/-- **Tracking from uniform weights, fixed share, `ρ = 1/(3d)`**:
`T ≤ 2.78·(d·log(n/d) + S + K·log(n·(d+1)))`, with `n` constraints, `S` switches and `K`
entering elements in total. -/
theorem track_uniform_fixed_share_third (V : ℕ → Finset H) (α : ℕ → ℝ) (B : ℕ → Finset H)
    (d : ℕ) (hd : 1 ≤ d) (hB : ∀ t, (B t).card = d) (T : ℕ)
    (hα : ∀ t, α t = if B (t + 1) = B t then 0 else 1 / ((d : ℝ) + 1))
    (light : ∀ t < T, ∑ h ∈ V t, trackWeights (fun _ => 1) V α t h
      ≤ 1 / (3 * d) * ∑ h, trackWeights (fun _ => 1) V α t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) ≤ 2.78 * (d * log (Fintype.card H / d)
        + ((range T).filter fun t => B (t + 1) ≠ B t).card
        + ((∑ t ∈ range T, (B (t + 1) \ B t).card : ℕ) : ℝ) * log (Fintype.card H * (d + 1))) := by
  have h := track_fixed_share_third (w₀ := fun _ : H => (1 : ℝ)) (fun _ => one_pos) V α B d hd
    hB T hα light hit
  have e := sum_log_uniform (H := H) (B 0) (c := 1) one_pos
  rw [hB] at e
  rwa [e] at h

/-! ### A witness -/

/-- The hypotheses of `track_fixed_share_third` hold in a concrete case with a switch:
12 constraints of weight 1, `d = 2`, `B 0 = {0, 1}` and `B t = {1, 2}` for `t ≥ 1`, mixing
with `1/3` after round 0 only, round 0 doubles `{0}` and round 1 doubles `{2}`. -/
theorem track_fixed_share_witness :
    ∃ (w₀ : Fin 12 → ℝ) (V : ℕ → Finset (Fin 12)) (α : ℕ → ℝ) (B : ℕ → Finset (Fin 12)),
      (∀ h, 0 < w₀ h) ∧ (∀ t, (B t).card = 2) ∧ B 1 ≠ B 0 ∧
      (∀ t, α t = if B (t + 1) = B t then 0 else 1 / (((2 : ℕ) : ℝ) + 1)) ∧
      (∀ t < 2, ∑ h ∈ V t, trackWeights w₀ V α t h
        ≤ 1 / (3 * ((2 : ℕ) : ℝ)) * ∑ h, trackWeights w₀ V α t h) ∧
      (∀ t < 2, (V t ∩ B t).Nonempty) := by
  refine ⟨fun _ => 1, fun t => if t = 0 then {0} else {2}, fun t => if t = 0 then 1 / 3 else 0,
    fun t => if t = 0 then {0, 1} else {1, 2}, fun _ => one_pos, ?_, by decide, ?_, ?_, ?_⟩
  · intro t; dsimp only; split_ifs <;> decide
  · intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [show ¬ (({1, 2} : Finset (Fin 12)) = {0, 1}) by decide]; norm_num
    · have h1 : t ≠ 0 := by omega
      simp [h1]
  · have hT : total (double ({0} : Finset (Fin 12)) (fun _ => (1 : ℝ))) = 13 := by
      rw [total_double]; simp [total]; norm_num
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp [trackWeights]; norm_num
    · change ∑ h ∈ ({2} : Finset (Fin 12)), mix (1 / 3) (double {0} (fun _ => 1)) h
        ≤ 1 / (3 * ((2 : ℕ) : ℝ)) * total (mix (1 / 3) (double {0} (fun _ => 1)))
      rw [total_mix, hT, sum_singleton]
      unfold mix
      rw [hT]
      simp [double]; norm_num
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> decide

end SPLP.Reweight
