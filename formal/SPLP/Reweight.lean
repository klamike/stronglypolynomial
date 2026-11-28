import Mathlib

/-!
# Iterative reweighting with arbitrary initial weights: the deterministic core

Clarkson's algorithm for linear programming keeps a weight on every constraint, samples
constraints with probability proportional to the weights, solves the sampled problem and
doubles the weights of the constraints that the sample's optimum violates. This file contains
the part of its analysis that involves no probability and no geometry.

**Setting.** `H` is a finite type (the constraints), `w₀ : H → ℝ` the initial weights, all
positive but otherwise arbitrary. `V t : Finset H` is the set whose weights are doubled in
round `t`, and `weights w₀ V t` are the weights after `t` rounds. `B : Finset H` is a fixed
set (think: the constraints of an optimal basis); its size `B.card` is called `d` below.

**Hypotheses** on each of the first `T` rounds, both *assumed*, never derived here:

* *light*: the set `V t` carries at most a fraction `ρ` of the current total weight;
* *hitting*: `V t` contains an element of `B`.

In Clarkson's algorithm "light" holds for a random sample with probability at least `1/2`
(the sampling lemma); that lemma is **not** in this library. "Hitting" is derived from the
axioms of LP-type problems in `SPLP/ReweightLPType.lean`.

**What is proved.**

* `total_weights_le`: the total weight after `T` light rounds is at most `(1+ρ)^T` times the
  initial total.
* `prod_weights_ge`: the product of the weights on `B` after `T` hitting rounds is at least
  `2^T` times the initial product.
* `card_pow_mul_prod_le`: the inequality of arithmetic and geometric means,
  `d^d · ∏_B w ≤ (∑_B w)^d`.
* `reweight_pow`: `d^d · 2^T · ∏_B w₀ ≤ ((1+ρ)^T · W₀)^d`, and `reweight_geom_mean`, the same
  with a `d`-th root taken: `d · 2^(T/d) · (∏_B w₀)^(1/d) ≤ (1+ρ)^T · W₀`.
* `reweight_rounds` (headline): `T · (log 2 − d·log(1+ρ)) ≤ ∑_{h ∈ B} log(W₀ / (d · w₀ h))`.
  The right side is `∑_{h ∈ B} log(1/(d·q_h))` for the normalized weights `q = w₀/W₀`.
* `witness`: an instance (12 constraints, `d = 2`, `ρ = 1/6`, two rounds) in which all
  hypotheses hold and the coefficient `log 2 − d·log(1+ρ)` is positive.

The proof of the headline goes through the potential `potential B w = ∑_B log(W/(d·w h))`:
it is nonnegative (`potential_nonneg`) and a light hitting round lowers it by at least
`log 2 − d·log(1+ρ)` (`potential_double_le`). The same potential is used for the tracking
bounds in `SPLP/ReweightTrack.lean`. Constants and corollaries are in
`SPLP/ReweightConst.lean`.

This is the deterministic core only: no statement here is about expected running time, and
nothing here says how the doubled sets are found.
-/

namespace SPLP.Reweight

open Finset Real

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Total weight. -/
def total (w : H → ℝ) : ℝ := ∑ h, w h

/-- One round: the weights of the elements of `V` are doubled. -/
def double (V : Finset H) (w : H → ℝ) : H → ℝ := fun h => if h ∈ V then 2 * w h else w h

/-- The weights after `t` rounds, round `s` doubling the weights on `V s`. -/
def weights (w₀ : H → ℝ) (V : ℕ → Finset H) : ℕ → H → ℝ
  | 0 => w₀
  | t + 1 => double (V t) (weights w₀ V t)

/-- The potential of the set `B` under the weights `w`: `∑_{h ∈ B} log(W / (|B| · w h))`. -/
noncomputable def potential (B : Finset H) (w : H → ℝ) : ℝ :=
  ∑ h ∈ B, log (total w / (B.card * w h))

section Basic

variable {w w₀ : H → ℝ} {V : Finset H}

omit [Fintype H] in
theorem double_pos (hw : ∀ h, 0 < w h) (h : H) : 0 < double V w h := by
  unfold double; split_ifs
  · linarith [hw h]
  · exact hw h

omit [Fintype H] in
theorem le_double (hw : ∀ h, 0 < w h) (h : H) : w h ≤ double V w h := by
  unfold double; split_ifs
  · linarith [hw h]
  · exact le_rfl

omit [Fintype H] in
theorem weights_pos (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) : ∀ t h, 0 < weights w₀ V t h
  | 0 => hw
  | t + 1 => double_pos (weights_pos hw V t)

omit [DecidableEq H] in
theorem total_pos (hw : ∀ h, 0 < w h) (h : H) : 0 < total w :=
  lt_of_lt_of_le (hw h) (single_le_sum (fun i _ => (hw i).le) (mem_univ h))

omit [DecidableEq H] in
theorem total_nonneg (hw : ∀ h, 0 < w h) : 0 ≤ total w :=
  sum_nonneg fun i _ => (hw i).le

omit [DecidableEq H] in
theorem sum_le_total (hw : ∀ h, 0 < w h) (B : Finset H) : ∑ h ∈ B, w h ≤ total w :=
  sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => (hw i).le

/-- Doubling the weights on `V` adds the weight of `V` to the total. -/
theorem total_double (V : Finset H) (w : H → ℝ) :
    total (double V w) = total w + ∑ h ∈ V, w h := by
  unfold total double
  have e : ∀ h, (if h ∈ V then 2 * w h else w h) = w h + (if h ∈ V then w h else 0) := by
    intro h; split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_mem, univ_inter]

omit [Fintype H] in
/-- Doubling the weights on `V` multiplies the product over `B` by `2^|B ∩ V|`. -/
theorem prod_double (V B : Finset H) (w : H → ℝ) :
    ∏ h ∈ B, double V w h = 2 ^ (B ∩ V).card * ∏ h ∈ B, w h := by
  have e : ∀ h, double V w h = (if h ∈ V then 2 else 1) * w h := by
    intro h; unfold double; split_ifs <;> ring
  simp_rw [e]
  rw [prod_mul_distrib, prod_ite_mem, prod_const]

end Basic

/-! ### Claim 1: the total grows slowly -/

/-- **Growth of the total.** If each of the first `T` rounds is light (the doubled set has
weight at most `ρ` times the total), the total after `T` rounds is at most `(1+ρ)^T` times
the initial total. -/
theorem total_weights_le (w₀ : H → ℝ) (V : ℕ → Finset H) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * total (weights w₀ V t)) :
    total (weights w₀ V T) ≤ (1 + ρ) ^ T * total w₀ := by
  induction T with
  | zero => simp [weights]
  | succ T ih =>
    have ih := ih fun t ht => light t (by omega)
    have hl := light T (by omega)
    change total (double (V T) (weights w₀ V T)) ≤ _
    rw [total_double]
    calc total (weights w₀ V T) + ∑ h ∈ V T, weights w₀ V T h
        ≤ (1 + ρ) * total (weights w₀ V T) := by linarith
      _ ≤ (1 + ρ) * ((1 + ρ) ^ T * total w₀) := by gcongr
      _ = (1 + ρ) ^ (T + 1) * total w₀ := by ring

/-! ### Claim 2: the product on the basis doubles -/

omit [Fintype H] in
/-- **Growth on the basis.** If each of the first `T` rounds doubles at least one element of
`B`, the product of the weights on `B` after `T` rounds is at least `2^T` times the initial
product. -/
theorem prod_weights_ge {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (B : Finset H)
    (T : ℕ) (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    2 ^ T * ∏ h ∈ B, w₀ h ≤ ∏ h ∈ B, weights w₀ V T h := by
  induction T with
  | zero => simp [weights]
  | succ T ih =>
    have ih := ih fun t ht => hit t (by omega)
    have hpos : 0 ≤ ∏ h ∈ B, weights w₀ V T h :=
      prod_nonneg fun h _ => (weights_pos hw V T h).le
    have hc : 1 ≤ (B ∩ V T).card := by
      rw [inter_comm]; exact (hit T (by omega)).card_pos
    have h2 : (2 : ℝ) ≤ 2 ^ (B ∩ V T).card := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (B ∩ V T).card := pow_le_pow_right₀ (by norm_num) hc
    change _ ≤ ∏ h ∈ B, double (V T) (weights w₀ V T) h
    rw [prod_double]
    calc (2 : ℝ) ^ (T + 1) * ∏ h ∈ B, w₀ h = 2 * (2 ^ T * ∏ h ∈ B, w₀ h) := by ring
      _ ≤ 2 * ∏ h ∈ B, weights w₀ V T h := by linarith
      _ ≤ 2 ^ (B ∩ V T).card * ∏ h ∈ B, weights w₀ V T h :=
          mul_le_mul_of_nonneg_right h2 hpos

/-! ### Arithmetic and geometric means, and the power form of the bound -/

omit [Fintype H] [DecidableEq H] in
/-- The inequality of arithmetic and geometric means on a finite set, without roots:
`d^d · ∏_B w ≤ (∑_B w)^d` with `d = |B|`. -/
theorem card_pow_mul_prod_le (B : Finset H) (w : H → ℝ) (hw : ∀ h ∈ B, 0 < w h) :
    (B.card : ℝ) ^ B.card * ∏ h ∈ B, w h ≤ (∑ h ∈ B, w h) ^ B.card := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hd : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hS : 0 < ∑ h ∈ B, w h := sum_pos hw hne
  have h1 : ∏ h ∈ B, (B.card * w h / ∑ h ∈ B, w h) ≤ 1 := by
    calc ∏ h ∈ B, (B.card * w h / ∑ h ∈ B, w h)
        ≤ ∏ h ∈ B, exp (B.card * w h / ∑ h ∈ B, w h - 1) :=
          prod_le_prod₀ (fun h hh => by have := hw h hh; positivity)
            (fun h _ => by linarith [add_one_le_exp (B.card * w h / ∑ h ∈ B, w h - 1)])
      _ = exp (∑ h ∈ B, (B.card * w h / ∑ h ∈ B, w h - 1)) := (exp_sum _ _).symm
      _ = 1 := by
          rw [sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
            mul_div_assoc, div_self hS.ne', mul_one, sub_self, exp_zero]
  have h2 : ∏ h ∈ B, (B.card * w h / ∑ h ∈ B, w h)
      = (B.card : ℝ) ^ B.card * (∏ h ∈ B, w h) / (∑ h ∈ B, w h) ^ B.card := by
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const]
  rw [h2, div_le_one (by positivity)] at h1
  exact h1

/-- **Power form of the bound.** After `T` rounds that are light and hit `B`,
`d^d · 2^T · ∏_B w₀ ≤ ((1+ρ)^T · W₀)^d` with `d = |B|` and `W₀` the initial total. -/
theorem reweight_pow {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (B : Finset H)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (B.card : ℝ) ^ B.card * (2 ^ T * ∏ h ∈ B, w₀ h) ≤ ((1 + ρ) ^ T * ∑ h, w₀ h) ^ B.card := by
  have hpos := weights_pos hw V T
  calc (B.card : ℝ) ^ B.card * (2 ^ T * ∏ h ∈ B, w₀ h)
      ≤ (B.card : ℝ) ^ B.card * ∏ h ∈ B, weights w₀ V T h :=
        mul_le_mul_of_nonneg_left (prod_weights_ge hw V B T hit) (by positivity)
    _ ≤ (∑ h ∈ B, weights w₀ V T h) ^ B.card :=
        card_pow_mul_prod_le B _ fun h _ => hpos h
    _ ≤ (total (weights w₀ V T)) ^ B.card :=
        pow_le_pow_left₀ (sum_nonneg fun h _ => (hpos h).le) (sum_le_total hpos B) _
    _ ≤ ((1 + ρ) ^ T * ∑ h, w₀ h) ^ B.card :=
        pow_le_pow_left₀ (total_nonneg hpos) (total_weights_le w₀ V hρ T light) _

/-- **Geometric-mean form of the bound.** After `T` rounds that are light and hit `B`,
`d · 2^(T/d) · (∏_B w₀)^(1/d) ≤ (1+ρ)^T · W₀`, with real exponents `T/d` and `1/d`. -/
theorem reweight_geom_mean {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (B.card : ℝ) * (2 : ℝ) ^ ((T : ℝ) / B.card) * (∏ h ∈ B, w₀ h) ^ ((1 : ℝ) / B.card)
      ≤ (1 + ρ) ^ T * ∑ h, w₀ h := by
  have hR : 0 ≤ (1 + ρ) ^ T * ∑ h, w₀ h :=
    mul_nonneg (by positivity) (total_nonneg hw)
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simpa using hR
  have hd : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hP : 0 ≤ ∏ h ∈ B, w₀ h := prod_nonneg fun h _ => (hw h).le
  have key := reweight_pow hw V B hρ T light hit
  have e1 : ((2 : ℝ) ^ ((T : ℝ) / B.card)) ^ B.card = 2 ^ T := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), div_mul_cancel₀ _ hd, rpow_natCast]
  have e2 : ((∏ h ∈ B, w₀ h) ^ ((1 : ℝ) / B.card)) ^ B.card = ∏ h ∈ B, w₀ h := by
    rw [← rpow_natCast, ← rpow_mul hP, div_mul_cancel₀ _ hd, rpow_one]
  refine (pow_le_pow_iff_left₀ (by positivity) hR hne.card_pos.ne').mp ?_
  rw [mul_pow, mul_pow, e1, e2, mul_assoc]
  exact key

/-! ### The potential and the logarithmic form -/

section Potential

variable {w : H → ℝ} {B V : Finset H}

omit [DecidableEq H] in
theorem potential_eq (hw : ∀ h, 0 < w h) (B : Finset H) :
    potential B w = B.card * (log (total w) - log B.card) - ∑ h ∈ B, log (w h) := by
  unfold potential
  have e : ∀ h ∈ B, log (total w / (B.card * w h))
      = (log (total w) - log B.card) - log (w h) := by
    intro h hh
    have hd : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨h, hh⟩).ne'
    rw [log_div (total_pos hw h).ne' (mul_ne_zero hd (hw h).ne'), log_mul hd (hw h).ne']
    ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul]

omit [DecidableEq H] in
/-- The potential is nonnegative: this is the inequality of arithmetic and geometric means
together with `∑_B w ≤ W`. -/
theorem potential_nonneg (hw : ∀ h, 0 < w h) (B : Finset H) : 0 ≤ potential B w := by
  unfold potential
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  have hW := total_pos hw b
  have hd : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b, hb⟩)
  have key : ∀ h ∈ B, 1 - B.card * w h / total w ≤ log (total w / (B.card * w h)) := by
    intro h _
    have hx : 0 < B.card * w h / total w := by have := hw h; positivity
    have e : total w / (B.card * w h) = (B.card * w h / total w)⁻¹ := (inv_div _ _).symm
    rw [e, log_inv]
    linarith [log_le_sub_one_of_pos hx]
  have hsum : ∑ h ∈ B, (1 - B.card * w h / total w)
      = B.card * (1 - (∑ h ∈ B, w h) / total w) := by
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  have hle : (∑ h ∈ B, w h) / total w ≤ 1 := (div_le_one hW).mpr (sum_le_total hw B)
  calc (0 : ℝ) ≤ B.card * (1 - (∑ h ∈ B, w h) / total w) :=
        mul_nonneg hd.le (by linarith)
    _ = ∑ h ∈ B, (1 - B.card * w h / total w) := hsum.symm
    _ ≤ _ := sum_le_sum key

/-- A round that is light and hits `B` lowers the potential of `B` by at least
`log 2 − |B|·log(1+ρ)`. -/
theorem potential_double_le (hw : ∀ h, 0 < w h) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (light : ∑ h ∈ V, w h ≤ ρ * total w) (hit : (V ∩ B).Nonempty) :
    potential B (double V w) ≤ potential B w - (log 2 - B.card * log (1 + ρ)) := by
  obtain ⟨b, hb⟩ := hit
  have hW := total_pos hw b
  have hw' : ∀ h, 0 < double V w h := double_pos hw
  rw [potential_eq hw', potential_eq hw]
  have h1 : log (total (double V w)) ≤ log (1 + ρ) + log (total w) := by
    rw [← log_mul (by positivity) hW.ne']
    apply log_le_log (total_pos hw' b)
    rw [total_double]; linarith
  have h2 : ∑ h ∈ B, log (double V w h) = (B ∩ V).card * log 2 + ∑ h ∈ B, log (w h) := by
    rw [← log_prod fun h _ => (hw' h).ne', prod_double,
      log_mul (by positivity) (prod_pos fun h _ => hw h).ne', log_pow,
      log_prod fun h _ => (hw h).ne']
  have hc : (1 : ℝ) ≤ (B ∩ V).card := by
    have : b ∈ B ∩ V := by rw [inter_comm]; exact hb
    exact_mod_cast card_pos.mpr ⟨b, this⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) B.card)
  have h4 := mul_le_mul_of_nonneg_right hc hl2.le
  rw [h2]
  linarith

end Potential

/-- Light hitting rounds, with the potential after the last round kept on the left. -/
theorem rounds_add_potential_le {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H)
    (B : Finset H) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * total (weights w₀ V t))
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) * (log 2 - B.card * log (1 + ρ)) + potential B (weights w₀ V T)
      ≤ potential B w₀ := by
  induction T with
  | zero => simp [weights]
  | succ T ih =>
    have ih := ih (fun t ht => light t (by omega)) (fun t ht => hit t (by omega))
    have step := potential_double_le (weights_pos hw V T) hρ (light T (by omega))
      (hit T (by omega))
    change _ + potential B (double (V T) (weights w₀ V T)) ≤ _
    push_cast
    linarith

/-- **The number of rounds (logarithmic form).** Let all initial weights be positive, and
suppose each of the first `T` rounds is light (the doubled set carries at most `ρ` times the
current total weight) and doubles at least one element of `B`. Then, with `d = |B|` and
`W₀ = ∑ w₀`,

`T · (log 2 − d · log(1+ρ)) ≤ ∑_{h ∈ B} log (W₀ / (d · w₀ h))`.

The bound limits `T` exactly when `log 2 > d · log(1+ρ)`, that is `(1+ρ)^d < 2`. -/
theorem reweight_rounds {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (V : ℕ → Finset H) (B : Finset H)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ V t, weights w₀ V t h ≤ ρ * ∑ h, weights w₀ V t h)
    (hit : ∀ t < T, (V t ∩ B).Nonempty) :
    (T : ℝ) * (log 2 - B.card * log (1 + ρ))
      ≤ ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) := by
  have h1 := rounds_add_potential_le hw V B hρ T light hit
  have h2 := potential_nonneg (weights_pos hw V T) B
  change _ ≤ potential B w₀
  linarith

/-! ### A witness -/

/-- The hypotheses of `reweight_rounds` hold in a concrete case with a positive number of
rounds and a positive coefficient: 12 constraints of weight 1, `B = {0, 1}` (so `d = 2`),
`ρ = 1/6`, round 0 doubles `{0}` and round 1 doubles `{1}`. -/
theorem witness :
    ∃ (w₀ : Fin 12 → ℝ) (V : ℕ → Finset (Fin 12)) (B : Finset (Fin 12)),
      (∀ h, 0 < w₀ h) ∧ B.card = 2 ∧
      (∀ t < 2, ∑ h ∈ V t, weights w₀ V t h ≤ (1 / 6 : ℝ) * ∑ h, weights w₀ V t h) ∧
      (∀ t < 2, (V t ∩ B).Nonempty) ∧
      0 < log 2 - (B.card : ℝ) * log (1 + 1 / 6) := by
  refine ⟨fun _ => 1, fun t => if t = 0 then {0} else {1}, {0, 1}, fun _ => one_pos,
    by decide, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp [weights]; norm_num
    · have e : (∑ h, weights (fun _ : Fin 12 => (1 : ℝ)) (fun t => if t = 0 then {0} else {1}) 1 h)
          = 13 := by
        change total (double _ _) = 13
        rw [total_double]; simp [weights, total]; norm_num
      rw [e]
      simp [weights, double]; norm_num
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> decide
  · have h : (2 : ℝ) * log (1 + 1 / 6) = log ((7 / 6) ^ 2) := by
      rw [log_pow]; norm_num
    have hc : (({0, 1} : Finset (Fin 12)).card : ℝ) = 2 := by
      norm_num [show ({0, 1} : Finset (Fin 12)).card = 2 by decide]
    rw [hc, h, sub_pos]
    exact log_lt_log (by norm_num) (by norm_num)

end SPLP.Reweight
