import Mathlib
import SPLP.Reweight
import SPLP.ReweightConst

/-!
# Iterative reweighting for a sequence of problems (tracking)

A sequence of instances is solved one after another, each starting from the final weights of
the previous one. Here this is modelled by one run in which the target set may change from
round to round: `B t` is the set (the optimal basis of the instance in force) that the
doubled set `V t` of round `t` must hit. Within an instance `B` is constant; a *switch* is a
round `t` with `B (t+1) ≠ B t`. All `B t` have the same size `d`. The number of rounds `T` is
then the total over all instances. As in `SPLP/Reweight.lean`, "light" and "hitting" are
hypotheses.

**What is proved.**

* `potential_switch`: the general comparison. If `w'` has the same total as `w`, and
  `w' ≥ β·w` on `B' ∩ B`, then
  `potential B' w' ≤ potential B w + |B' ∩ B|·log(1/β) + ∑_{h ∈ B' \ B} log(W / w' h)`.
* `track_rounds_no_mixing`: without any change to the update rule,
  `T·(log 2 − d·log(1+ρ)) ≤ Φ₀ + ∑_{t<T} ∑_{h ∈ B(t+1) \ B t} log(W_{t+1} / w_{t+1} h)`:
  each element that enters the basis costs the logarithm of total over its weight **at the
  time of the switch**. Here `Φ₀ = ∑_{h ∈ B 0} log(W₀/(d·w₀ h))`.
* `block_rounds_le`: without mixing, an instance that occupies rounds `s, …, s+T'−1` with
  basis `B` satisfies `T'·log 2 ≤ (s+T')·d·log(1+ρ) + ∑_{h ∈ B} log(W₀/(d·w₀ h))`. The
  bound on `T'` grows linearly with the number `s` of rounds already spent.
* `track_rounds`: with fixed-share mixing (`mix α`: after round `t` every weight `w h` is
  replaced by `(1−α_t)·w h + α_t·W/n`, which keeps the total), where `α_t > 0` is required
  only at switches,
  `T·(log 2 − d·log(1+ρ)) ≤ Φ₀ + ∑_{t<T} (|B(t+1) ∩ B t|·log(1/(1−α_t)) + |B(t+1) \ B t|·log(n/α_t))`.
* The closed forms for the fixed share `1/(d+1)` are in `SPLP/ReweightFixedShare.lean`.
* `potential_smul`: rescaling all weights does not change the potential (renormalizing
  between instances changes nothing).

**Ruled out** (Lean theorem `initial_weight_candidate_false` in
`SPLP/ReweightTrackFalse.lean`): without mixing, the bound that charges an entering element
the logarithm of total over its *initial* weight instead of its weight at the switch.

**Not formalized** (simulation only, not part of the library): without mixing and with fresh
disjoint bases, the number of rounds per instance grew geometrically with the number of
instances, as `block_rounds_le` allows; this suggests that no bound of the form
`C·(d·log(n/d) + K·log n)` holds for the plain update with uniform initial weights. With mixing, the term
`|B(t+1) ∩ B t|·log(1/(1−α_t))` cannot be dropped.
-/

namespace SPLP.Reweight

open Finset Real

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Fixed-share mixing: move the fraction `α` of the total weight to the uniform
distribution. -/
noncomputable def mix (α : ℝ) (w : H → ℝ) : H → ℝ :=
  fun h => (1 - α) * w h + α * (total w / Fintype.card H)

/-- The weights after `t` rounds when round `s` doubles the weights on `V s` and then mixes
with parameter `α s`. With `α = 0` these are `weights w₀ V`. -/
noncomputable def trackWeights (w₀ : H → ℝ) (V : ℕ → Finset H) (α : ℕ → ℝ) : ℕ → H → ℝ
  | 0 => w₀
  | t + 1 => mix (α t) (double (V t) (trackWeights w₀ V α t))

section Mix

variable {w : H → ℝ} {α : ℝ}

omit [DecidableEq H] in
theorem total_mix (α : ℝ) (w : H → ℝ) : total (mix α w) = total w := by
  rcases isEmpty_or_nonempty H with hH | hH
  · simp [total]
  have hn : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold mix
  change ∑ h, ((1 - α) * w h + α * (total w / Fintype.card H)) = total w
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  change (1 - α) * total w + _ = _
  field_simp
  ring

omit [DecidableEq H] in
theorem le_mix_left (hw : ∀ h, 0 < w h) (hα : 0 ≤ α) (h : H) :
    (1 - α) * w h ≤ mix α w h := by
  unfold mix
  have : 0 ≤ α * (total w / Fintype.card H) :=
    mul_nonneg hα (div_nonneg (total_nonneg hw) (Nat.cast_nonneg _))
  linarith

omit [DecidableEq H] in
theorem le_mix_right (hw : ∀ h, 0 < w h) (hα : α ≤ 1) (h : H) :
    α * (total w / Fintype.card H) ≤ mix α w h := by
  unfold mix
  have : 0 ≤ (1 - α) * w h := mul_nonneg (by linarith) (hw h).le
  linarith

omit [DecidableEq H] in
theorem mix_pos (hw : ∀ h, 0 < w h) (hα : 0 ≤ α) (hα1 : α < 1) (h : H) : 0 < mix α w h :=
  lt_of_lt_of_le (mul_pos (by linarith) (hw h)) (le_mix_left hw hα h)

omit [DecidableEq H] in
theorem mix_zero (w : H → ℝ) : mix 0 w = w := by
  funext h; simp [mix]

end Mix

theorem trackWeights_zero (w₀ : H → ℝ) (V : ℕ → Finset H) :
    ∀ t, trackWeights w₀ V (fun _ => 0) t = weights w₀ V t
  | 0 => rfl
  | t + 1 => by
    change mix 0 (double (V t) (trackWeights w₀ V (fun _ => 0) t)) = double (V t) (weights w₀ V t)
    rw [mix_zero, trackWeights_zero w₀ V t]

omit [DecidableEq H] in
/-- Rescaling all weights does not change the potential. -/
theorem potential_smul (B : Finset H) (w : H → ℝ) {c : ℝ} (hc : 0 < c) :
    potential B (fun h => c * w h) = potential B w := by
  unfold potential total
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum, mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-! ### Changing the target set -/

/-- **Switching lemma.** Let `w'` have the same total as `w`, let `B'` and `B` have the same
size, and let `w' ≥ β·w` on `B' ∩ B` with `β > 0`. Then the potential of `B'` under `w'`
exceeds the potential of `B` under `w` by at most `|B' ∩ B|·log(1/β)` plus, for every
element of `B' \ B`, the logarithm of total over its weight under `w'`. -/
theorem potential_switch {w w' : H → ℝ} (hw : ∀ h, 0 < w h) (hw' : ∀ h, 0 < w' h)
    (htot : total w' = total w) {B B' : Finset H} (hcard : B'.card = B.card) {β : ℝ}
    (hβ0 : 0 < β) (hstay : ∀ h ∈ B' ∩ B, β * w h ≤ w' h) :
    potential B' w' ≤ potential B w + (B' ∩ B).card * log (1 / β)
      + ∑ h ∈ B' \ B, log (total w / w' h) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · have : B' = ∅ := card_eq_zero.mp (by simpa using hcard)
    subst this; simp [potential]
  have hW := total_pos hw b
  have hd : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b, hb⟩)
  unfold potential
  rw [hcard, htot]
  -- elements that stay
  have hS : ∀ h ∈ B' ∩ B, log (total w / (B.card * w' h))
      ≤ log (total w / (B.card * w h)) + log (1 / β) := by
    intro h hh
    rw [← log_mul (div_pos hW (mul_pos hd (hw h))).ne' (one_div_pos.mpr hβ0).ne']
    apply log_le_log (div_pos hW (mul_pos hd (hw' h)))
    rw [div_mul_div_comm, mul_one]
    apply div_le_div_of_nonneg_left hW.le (by have := hw h; positivity)
    have := hstay h hh
    nlinarith
  -- elements that enter
  have hN : ∀ h ∈ B' \ B, log (total w / (B.card * w' h))
      = log (total w / w' h) - log B.card := by
    intro h _
    rw [log_div hW.ne' (mul_pos hd (hw' h)).ne', log_mul hd.ne' (hw' h).ne',
      log_div hW.ne' (hw' h).ne']
    ring
  -- elements that leave
  have hO : ∀ h ∈ B \ B', -log B.card ≤ log (total w / (B.card * w h)) := by
    intro h _
    rw [← log_inv]
    apply log_le_log (inv_pos.mpr hd)
    rw [le_div_iff₀ (mul_pos hd (hw h)), ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    exact single_le_sum (fun i _ => (hw i).le) (mem_univ h)
  have e1 := sum_inter_add_sum_sdiff B' B fun h => log (total w / (B.card * w' h))
  have e2 := sum_inter_add_sum_sdiff B B' fun h => log (total w / (B.card * w h))
  have b1 := sum_le_sum hS
  have b2 := sum_congr rfl hN
  have b3 := sum_le_sum hO
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at b2
  rw [sum_const, nsmul_eq_mul, card_sdiff_comm hcard.symm] at b3
  rw [inter_comm] at e2
  linarith

/-- The switching lemma for a mixing step: `mix α` keeps at least the fraction `1−α` of
every weight and gives every element at least `α·W/n`. A positive `α` is needed only if the
target set changes. -/
theorem potential_mix_switch {w : H → ℝ} (hw : ∀ h, 0 < w h) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {B B' : Finset H} (hcard : B'.card = B.card) (hsw : B' ≠ B → 0 < α) :
    potential B' (mix α w) ≤ potential B w + (B' ∩ B).card * log (1 / (1 - α))
      + (B' \ B).card * log (Fintype.card H / α) := by
  have h1 := potential_switch hw (mix_pos hw hα0 hα1) (total_mix α w) hcard
    (β := 1 - α) (by linarith) (fun h _ => le_mix_left hw hα0 h)
  have h2 : ∑ h ∈ B' \ B, log (total w / mix α w h)
      ≤ ∑ _h ∈ B' \ B, log (Fintype.card H / α) := by
    refine sum_le_sum fun h hh => ?_
    have hα : 0 < α := hsw (by rintro rfl; simp at hh)
    have hW := total_pos hw h
    have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨h⟩)
    have hm := mix_pos hw hα0 hα1 h
    apply log_le_log (div_pos hW hm)
    rw [div_le_div_iff₀ hm hα]
    have := le_mix_right hw hα1.le h
    rw [mul_div_assoc', div_le_iff₀ hn] at this
    linarith
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

/-! ### Tracking without mixing -/

/-- **Tracking, plain update.** `B t` is the set that round `t` must hit; all `B t` have size
`d`. If each of the first `T` rounds is light and hits its `B t`, then
`T·(log 2 − d·log(1+ρ))` is at most `∑_{h ∈ B 0} log(W₀/(d·w₀ h))` plus, for every round
`t < T` and every element entering at the switch `B t → B (t+1)`, the logarithm of total over
its weight after round `t`. -/
theorem track_rounds_no_mixing {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : ℕ → Finset H) (d : ℕ) (hB : ∀ t, (B t).card = d) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) * (log 2 - d * log (1 + ρ))
      ≤ ∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h))
        + ∑ t ∈ range T, ∑ h ∈ B (t + 1) \ B t,
            log ((∑ h, weights w₀ V (t + 1) h) / weights w₀ V (t + 1) h) := by
  have key : (T : ℝ) * (log 2 - d * log (1 + ρ)) + potential (B T) (weights w₀ V T)
      ≤ potential (B 0) w₀ + ∑ t ∈ range T, ∑ h ∈ B (t + 1) \ B t,
            log (total (weights w₀ V (t + 1)) / weights w₀ V (t + 1) h) := by
    induction T with
    | zero => simp [weights]
    | succ T ih =>
      have ih := ih (fun t ht => light t (by omega)) (fun t ht => hit t (by omega))
      have hpos := weights_pos hw V T
      have step := potential_double_le hpos hρ (light T (by omega)) (hit T (by omega))
      have sw := potential_switch (double_pos hpos (V := V T)) (double_pos hpos) rfl
        (B := B T) (B' := B (T + 1)) (by rw [hB, hB]) one_pos
        (fun h _ => by rw [one_mul])
      rw [div_one, log_one, mul_zero, add_zero] at sw
      rw [hB] at step
      rw [sum_range_succ]
      change _ + potential (B (T + 1)) (double (V T) (weights w₀ V T)) ≤ _ + (_ +
        ∑ h ∈ B (T + 1) \ B T, log (total (double (V T) (weights w₀ V T)) /
          double (V T) (weights w₀ V T) h))
      push_cast
      linarith
  have h0 := potential_nonneg (weights_pos hw V T) (B T)
  have e : potential (B 0) w₀ = ∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h)) := by
    unfold potential total; rw [hB]
  rw [e] at key
  exact le_trans (by linarith) key

omit [Fintype H] in
theorem weights_add (w₀ : H → ℝ) (V : ℕ → Finset H) (s : ℕ) :
    ∀ t, weights w₀ V (s + t) = weights (weights w₀ V s) (fun t => V (s + t)) t
  | 0 => rfl
  | t + 1 => by
    change double (V (s + t)) (weights w₀ V (s + t)) = double (V (s + t)) _
    rw [weights_add w₀ V s t]

omit [Fintype H] in
theorem le_weights {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (h : H) :
    ∀ t, w₀ h ≤ weights w₀ V t h
  | 0 => le_rfl
  | t + 1 => le_trans (le_weights hw V h t) (le_double (weights_pos hw V t) h)

/-- **One instance late in a run, plain update.** Suppose the first `s + T'` rounds are
light and the rounds `s, …, s+T'−1` all hit the same set `B` of size `d`. Then
`T'·log 2 ≤ (s+T')·d·log(1+ρ) + ∑_{h ∈ B} log(W₀/(d·w₀ h))`, with `w₀` the weights at the
start of the whole run. -/
theorem block_rounds_le {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (B : Finset H)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (s T' : ℕ)
    (light : ∀ t < s + T', ∑ h ∈ V t, weights w₀ V t h ≤ ρ * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T', (V (s + t) ∩ B).Nonempty) :
    (T' : ℝ) * log 2 ≤ ((s + T' : ℕ) : ℝ) * (B.card * log (1 + ρ))
      + ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) := by
  change _ ≤ _ + potential B w₀
  have hl : 0 ≤ log (1 + ρ) := log_nonneg (by linarith)
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rcases Nat.eq_zero_or_pos T' with rfl | hT
    · simp [potential]
    · simpa using hit 0 hT
  have hps := weights_pos hw V s
  have hpe := weights_pos hw V (s + T')
  have hW0 := total_pos hw b
  -- product on `B` at the end
  have hP : 2 ^ T' * ∏ h ∈ B, w₀ h ≤ ∏ h ∈ B, weights w₀ V (s + T') h := by
    have h1 := prod_weights_ge hps (fun t => V (s + t)) B T' hit
    rw [← weights_add] at h1
    have h2 : ∏ h ∈ B, w₀ h ≤ ∏ h ∈ B, weights w₀ V s h :=
      prod_le_prod₀ (fun h _ => (hw h).le) (fun h _ => le_weights hw V h s)
    have : (2 : ℝ) ^ T' * ∏ h ∈ B, w₀ h ≤ 2 ^ T' * ∏ h ∈ B, weights w₀ V s h :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hP' : T' * log 2 + ∑ h ∈ B, log (w₀ h) ≤ ∑ h ∈ B, log (weights w₀ V (s + T') h) := by
    have := log_le_log (mul_pos (by positivity) (prod_pos fun h _ => hw h)) hP
    rwa [log_mul (by positivity) (prod_pos fun h _ => hw h).ne', log_pow,
      log_prod fun h _ => (hw h).ne', log_prod fun h _ => (hpe h).ne'] at this
  -- total at the end
  have hT : log (total (weights w₀ V (s + T'))) ≤ ((s + T' : ℕ) : ℝ) * log (1 + ρ)
      + log (total w₀) := by
    have := log_le_log (total_pos hpe b) (total_weights_le w₀ V hρ (s + T') light)
    rwa [log_mul (by positivity) hW0.ne', log_pow] at this
  have h0 := potential_nonneg hpe B
  rw [potential_eq hpe] at h0
  rw [potential_eq hw]
  have h3 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) B.card)
  nlinarith

/-! ### Tracking with fixed-share mixing -/

/-- **Tracking with mixing.** Round `t` doubles the weights on `V t` and then mixes with
parameter `α t ∈ [0, 1)`, where `α t > 0` is required whenever `B (t+1) ≠ B t`. All `B t`
have size `d`. If each of the first `T` rounds is light and hits its `B t`, then
`T·(log 2 − d·log(1+ρ))` is at most `∑_{h ∈ B 0} log(W₀/(d·w₀ h))` plus, for every round
`t < T`, `|B(t+1) ∩ B t|·log(1/(1−α t)) + |B(t+1) \ B t|·log(n/α t)`, with `n = |H|`. -/
theorem track_rounds {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (α : ℕ → ℝ)
    (B : ℕ → Finset H) (d : ℕ) (hB : ∀ t, (B t).card = d) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (hα : ∀ t < T, 0 ≤ α t ∧ α t < 1) (hsw : ∀ t < T, B (t + 1) ≠ B t → 0 < α t)
    (light : ∀ t < T, ∑ h ∈ V t, trackWeights w₀ V α t h
      ≤ ρ * ∑ h, trackWeights w₀ V α t h)
    (hit : ∀ t < T, (V t ∩ B t).Nonempty) :
    (T : ℝ) * (log 2 - d * log (1 + ρ))
      ≤ ∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h))
        + ∑ t ∈ range T, (((B (t + 1) ∩ B t).card : ℝ) * log (1 / (1 - α t))
            + ((B (t + 1) \ B t).card : ℝ) * log (Fintype.card H / α t)) := by
  have key : (∀ h, 0 < trackWeights w₀ V α T h) ∧
      (T : ℝ) * (log 2 - d * log (1 + ρ)) + potential (B T) (trackWeights w₀ V α T)
      ≤ potential (B 0) w₀
        + ∑ t ∈ range T, (((B (t + 1) ∩ B t).card : ℝ) * log (1 / (1 - α t))
            + ((B (t + 1) \ B t).card : ℝ) * log (Fintype.card H / α t)) := by
    induction T with
    | zero => exact ⟨hw, by simp [trackWeights]⟩
    | succ T ih =>
      obtain ⟨hpos, ih⟩ := ih (fun t ht => hα t (by omega)) (fun t ht => hsw t (by omega))
        (fun t ht => light t (by omega)) (fun t ht => hit t (by omega))
      obtain ⟨hα0, hα1⟩ := hα T (by omega)
      have step := potential_double_le hpos hρ (light T (by omega)) (hit T (by omega))
      have sw := potential_mix_switch (double_pos hpos (V := V T)) hα0 hα1
        (B := B T) (B' := B (T + 1)) (by rw [hB, hB]) (hsw T (by omega))
      rw [hB] at step
      refine ⟨mix_pos (double_pos hpos) hα0 hα1, ?_⟩
      rw [sum_range_succ]
      change _ + potential (B (T + 1)) (mix (α T) (double (V T) (trackWeights w₀ V α T))) ≤ _
      push_cast
      linarith
  have h0 := potential_nonneg key.1 (B T)
  have e : potential (B 0) w₀ = ∑ h ∈ B 0, log ((∑ h, w₀ h) / (d * w₀ h)) := by
    unfold potential total; rw [hB]
  rw [← e]
  linarith [key.2]

end SPLP.Reweight
