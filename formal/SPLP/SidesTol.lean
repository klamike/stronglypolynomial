import SPLP.SidesWalk
import SPLP.SidesExample

/-!
# Sides at a tolerance

A tolerance `δ` stands for the feasibility tolerance of a solver. Everything here is in terms
of ideal labels (`IdealLabel`, `SPLP/Sides.lean`); nothing is said about producing a label.

## Definitions

* `RobustPlus C δ i`: some `c ∈ C` with all entries `≥ 0` has `c i > 0` and every positive
  entry at least `δ` times every entry (so at least `δ` times the largest).
  `RobustMinus C δ i`: the same in `orth C`. For `δ > 1` both are false.
* `tolR δ = ⌈log₂ ⌈1/δ⌉⌉ + 1` (as `Nat.clog 2 ⌈1 / δ⌉₊ + 1`). `le_two_pow_tolR` and
  `tolR_le`: it is the least `R ≥ 1` with `1 / δ ≤ 2 ^ (R - 1)`.

## Results

* `sides_at_tolerance`: let `δ > 0`, `R ≥ 1` and `1 / δ ≤ 2 ^ (R - 1)`. If the labels at the
  steps `0, …, 2R - 1` of the half-step walk from the origin are ideal, the point `x` after
  `2R` steps has `x i ≥ 1` for every `i` with `RobustPlus C δ i` and `x i ≤ -1` for every `i`
  with `RobustMinus C δ i`. `sides_at_tolerance_tolR` is the case `R = tolR δ`:
  `2 * tolR δ` queries.
* `tolerance_sign_sound`: what the sign of `x i` shows about a coordinate with no assumption
  on it. `x i < 1` excludes `RobustPlus C δ i`, and `x i > -1` excludes `RobustMinus C δ i`.
  Nothing else is concluded.
* `tolerance_undetermined`: a coordinate that is on a side only through witnesses with smaller
  entries may end with either sign. For `R ≥ 1` and `0 < t` with `t * 2 ^ (R + 1) < 1`, on
  `C = span {(t, 1)}`, where coordinate `0` **is** on the `+` side, there are two label
  sequences, each ideal at every step of its own walk from the origin, with `x 0 = -1` for
  one and `x 0 = R` for the other after `2R` steps. `tolerance_undetermined_tolR`: the same in
  terms of `δ ∈ (0, 1]`, for `R = tolR δ` and `0 < t ≤ δ / 8`.

## What a reader should not conclude

`x i ≤ -1` does not show that `i` is on the `-` side, and `x i ≥ 1` does not show that it is
on the `+` side: `tolerance_undetermined` has `x 0 = -1` for a coordinate on the `+` side. The
sign of `x i` is the side of `i` only for coordinates known to be `δ`-robust on some side.
On `span {(t, 1)}` coordinate `0` is `δ`-robust for `δ ≤ t ≤ 1`, hence decided, and is shown
undecided for `t ≤ δ / 8` (with `R = tolR δ`); in between nothing is proved.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- Coordinate `i` is `δ`-robustly on the `+` side of `C`: some vector of `C` with all entries
nonnegative has a positive `i`th entry, and every positive entry is at least `δ` times every
entry. -/
def RobustPlus (C : Submodule ℝ (ι → ℝ)) (δ : ℝ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i ∧ ∀ j k, 0 < c j → δ * c k ≤ c j

/-- Coordinate `i` is `δ`-robustly on the `-` side of `C`: the same in the orthogonal
complement. -/
def RobustMinus (C : Submodule ℝ (ι → ℝ)) (δ : ℝ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i ∧ ∀ j k, 0 < u j → δ * u k ≤ u j

omit [Fintype ι] in
/-- Entries within a factor `δ` are in ratio at most `2 ^ (R - 1)` when `1 / δ ≤ 2 ^ (R - 1)`. -/
theorem ratio_of_robust {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hδR : 1 / δ ≤ 2 ^ (R - 1)) {c : ι → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j k, 0 < c j → δ * c k ≤ c j) :
    ∀ j k, 0 < c j → 0 < c k → c j ≤ 2 ^ (R - 1) * c k := by
  intro j k _ hk
  have h1 : c j ≤ 1 / δ * c k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
    linarith [hr k j hk]
  exact h1.trans (mul_le_mul_of_nonneg_right hδR (hc k))

omit [Fintype ι] in
theorem RobustPlus.plusWitness {C : Submodule ℝ (ι → ℝ)} {δ : ℝ} (hδ : 0 < δ) {R : ℕ}
    (hδR : 1 / δ ≤ 2 ^ (R - 1)) {i : ι} (h : RobustPlus C δ i) : PlusWitness C R i := by
  obtain ⟨c, hC, hc, hi, hr⟩ := h
  exact ⟨c, hC, hc, hi, ratio_of_robust hδ hδR hc hr⟩

theorem RobustMinus.minusWitness {C : Submodule ℝ (ι → ℝ)} {δ : ℝ} (hδ : 0 < δ) {R : ℕ}
    (hδR : 1 / δ ≤ 2 ^ (R - 1)) {i : ι} (h : RobustMinus C δ i) : MinusWitness C R i := by
  obtain ⟨u, hU, hu, hi, hr⟩ := h
  exact ⟨u, hU, hu, hi, ratio_of_robust hδ hδR hu hr⟩

omit [Fintype ι] in
/-- A witness of ratio at most `2 ^ (R - 1)` is robust at the tolerance `(2 ^ (R - 1))⁻¹`. -/
theorem PlusWitness.robustPlus {C : Submodule ℝ (ι → ℝ)} {R : ℕ} {i : ι}
    (h : PlusWitness C R i) : RobustPlus C ((2 : ℝ) ^ (R - 1))⁻¹ i := by
  obtain ⟨c, hC, hc, hi, hr⟩ := h
  refine ⟨c, hC, hc, hi, fun j k hj => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ (R - 1) := by positivity
  rw [inv_mul_le_iff₀ h2]
  rcases (hc k).eq_or_lt with hk | hk
  · rw [← hk]; exact mul_nonneg h2.le hj.le
  · exact hr k j hk hj

/-! ### The number of queries for a tolerance -/

/-- The least `R ≥ 1` with `1 / δ ≤ 2 ^ (R - 1)` (`le_two_pow_tolR`, `tolR_le`). -/
noncomputable def tolR (δ : ℝ) : ℕ := Nat.clog 2 ⌈1 / δ⌉₊ + 1

theorem one_le_tolR (δ : ℝ) : 1 ≤ tolR δ := Nat.le_add_left 1 _

theorem le_two_pow_tolR (δ : ℝ) : 1 / δ ≤ 2 ^ (tolR δ - 1) := by
  have h1 : (⌈1 / δ⌉₊ : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog one_lt_two ⌈1 / δ⌉₊
  have h2 : tolR δ - 1 = Nat.clog 2 ⌈1 / δ⌉₊ := rfl
  rw [h2]
  push_cast at h1
  exact (Nat.le_ceil _).trans h1

theorem tolR_le {δ : ℝ} {R : ℕ} (hR : 1 ≤ R) (hδR : 1 / δ ≤ 2 ^ (R - 1)) : tolR δ ≤ R := by
  have h1 : ⌈1 / δ⌉₊ ≤ 2 ^ (R - 1) := Nat.ceil_le.2 (by push_cast; exact hδR)
  have h2 := Nat.clog_le_of_le_pow h1
  unfold tolR
  omega

/-! ### The walk at a tolerance -/

/-- **`2R` queries decide every `δ`-robust side.** Let `δ > 0`, `R ≥ 1` and
`1 / δ ≤ 2 ^ (R - 1)`. Start at the origin and move every price by `1/2` in the direction of
its label, for `2R` steps, the label vector at each step being ideal at the current point.
Then the point `x` reached has `x i ≥ 1` for every coordinate that is `δ`-robustly on the `+`
side and `x i ≤ -1` for every coordinate that is `δ`-robustly on the `-` side. Nothing is said
about the other coordinates (see `tolerance_undetermined`). -/
theorem sides_at_tolerance (C : Submodule ℝ (ι → ℝ)) {δ : ℝ} (hδ : 0 < δ) (R : ℕ)
    (hR : 1 ≤ R) (hδR : 1 / δ ≤ 2 ^ (R - 1)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (RobustPlus C δ i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (RobustMinus C δ i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  ⟨fun h => (sides_of_ideal_walk C R hR z hz i).1 (h.plusWitness hδ hδR),
    fun h => (sides_of_ideal_walk C R hR z hz i).2 (h.minusWitness hδ hδR)⟩

/-- **The same with the least `R`:** `2 * tolR δ` queries, where
`tolR δ = ⌈log₂ ⌈1/δ⌉⌉ + 1`. -/
theorem sides_at_tolerance_tolR (C : Submodule ℝ (ι → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * tolR δ → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (RobustPlus C δ i → 1 ≤ halfRun z (fun _ => 0) (2 * tolR δ) i) ∧
    (RobustMinus C δ i → halfRun z (fun _ => 0) (2 * tolR δ) i ≤ -1) :=
  sides_at_tolerance C hδ (tolR δ) (one_le_tolR δ) (le_two_pow_tolR δ) z hz i

/-- **What the final point shows about an arbitrary coordinate.** Under the assumptions of
`sides_at_tolerance`: if `x i < 1` then `i` is not `δ`-robustly on the `+` side, and if
`x i > -1` then `i` is not `δ`-robustly on the `-` side. Neither excludes that `i` is on that
side through witnesses with smaller entries. -/
theorem tolerance_sign_sound (C : Submodule ℝ (ι → ℝ)) {δ : ℝ} (hδ : 0 < δ) (R : ℕ)
    (hR : 1 ≤ R) (hδR : 1 / δ ≤ 2 ^ (R - 1)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (halfRun z (fun _ => 0) (2 * R) i < 1 → ¬ RobustPlus C δ i) ∧
    (-1 < halfRun z (fun _ => 0) (2 * R) i → ¬ RobustMinus C δ i) := by
  obtain ⟨hp, hm⟩ := sides_at_tolerance C hδ R hR hδR z hz i
  exact ⟨fun hx h => absurd (hp h) (not_le.2 hx), fun hx h => absurd (hm h) (not_le.2 hx)⟩

/-! ### A side the walk does not decide -/

open SidesExample in
/-- **Below the tolerance the sign is undetermined.** Let `R ≥ 1` and `0 < t` with
`t * 2 ^ (R + 1) < 1`, and `C = span {(t, 1)}`. Coordinate `0` is on the `+` side of `C`.
There are label sequences `z` and `z'`, each ideal at **every** step of its own half-step walk
from the origin, such that after `2R` steps coordinate `0` is at `-1` for `z` and at `R` for
`z'`. (By `sides_of_ideal_walk`, coordinate `0` therefore has no `+` witness of ratio at most
`2 ^ (R - 1)`.) -/
theorem tolerance_undetermined (R : ℕ) (hR : 1 ≤ R) {t : ℝ} (ht : 0 < t)
    (hsmall : t * 2 ^ (R + 1) < 1) :
    PlusSide (line t) 0 ∧
    ∃ z z' : ℕ → Fin 2 → Bool,
      (∀ n, IdealLabel (line t) (halfRun z (fun _ => 0) n) (z n)) ∧
      (∀ n, IdealLabel (line t) (halfRun z' (fun _ => 0) n) (z' n)) ∧
      halfRun z (fun _ => 0) (2 * R) 0 = -1 ∧
      halfRun z' (fun _ => 0) (2 * R) 0 = R := by
  refine ⟨plusSide_line ht 0, lab (R + 1), lab 0, ?_, ?_, ?_, ?_⟩
  · refine lab_ideal ht (R + 1) _ (fun n hn => ?_)
    have h1 : (2 : ℝ) ^ ((n : ℝ) + 0 - 0) ≤ 2 ^ R := by
      rw [add_zero, sub_zero, Real.rpow_natCast]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h2 : t * (2 : ℝ) ^ ((n : ℝ) + 0 - 0) ≤ t * 2 ^ R :=
      mul_le_mul_of_nonneg_left h1 ht.le
    rw [pow_succ] at hsmall
    linarith
  · exact lab_ideal ht 0 _ (fun n hn => absurd hn (Nat.not_lt_zero n))
  · obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    have e : 2 * (k + 1) = (k + 1 + 1) + k := by ring
    rw [e, halfRun_lab_zero_late]
    push_cast
    ring
  · have e : 2 * R = 0 + 2 * R := by ring
    rw [e, halfRun_lab_zero_late]
    push_cast
    ring

open SidesExample in
/-- **The same in terms of the tolerance.** Let `0 < δ ≤ 1` and `0 < t ≤ δ / 8`. On
`C = span {(t, 1)}`, coordinate `0` is on the `+` side, and with `R = tolR δ` (the number of
queries of `sides_at_tolerance_tolR` is `2R`) there are ideal label sequences ending with
coordinate `0` at `-1` and at `R`. -/
theorem tolerance_undetermined_tolR {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    (h8 : 8 * t ≤ δ) :
    PlusSide (line t) 0 ∧
    ∃ z z' : ℕ → Fin 2 → Bool,
      (∀ n, IdealLabel (line t) (halfRun z (fun _ => 0) n) (z n)) ∧
      (∀ n, IdealLabel (line t) (halfRun z' (fun _ => 0) n) (z' n)) ∧
      halfRun z (fun _ => 0) (2 * tolR δ) 0 = -1 ∧
      halfRun z' (fun _ => 0) (2 * tolR δ) 0 = tolR δ := by
  refine tolerance_undetermined (tolR δ) (one_le_tolR δ) ht ?_
  by_cases h1 : tolR δ = 1
  · rw [h1]
    norm_num
    linarith
  · have h2 : 2 ≤ tolR δ := by have := one_le_tolR δ; omega
    have h3 : ¬ (1 / δ ≤ 2 ^ (tolR δ - 1 - 1)) := fun h => by
      have := tolR_le (R := tolR δ - 1) (by omega) h
      omega
    have h4 : (2 : ℝ) ^ (tolR δ - 1 - 1) < 1 / δ := not_le.1 h3
    obtain ⟨k, hk⟩ : ∃ k, tolR δ = k + 2 := ⟨tolR δ - 2, by omega⟩
    rw [hk] at h4 ⊢
    have e : k + 2 - 1 - 1 = k := by omega
    rw [e] at h4
    have h5 : (2 : ℝ) ^ k * δ < 1 := by
      rw [lt_div_iff₀ hδ] at h4
      exact h4
    have h6 : (0 : ℝ) < 2 ^ k := by positivity
    have e2 : (2 : ℝ) ^ (k + 2 + 1) = 8 * 2 ^ k := by ring
    rw [e2]
    nlinarith
end SPLP
