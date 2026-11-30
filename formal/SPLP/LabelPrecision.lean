import Mathlib
import SPLP.Precision

/-!
# The label test at an explicit precision: one theorem, and its bit count

`SPLP/Precision.lean` has two separate statements: the coefficient bound `3^j` for echelon
rows (`coeff_bound`) and the label test under a closeness hypothesis `r H η ≤ …`
(`label_test_sound`). This file composes them.

* `EchelonRows Bs t`: the rows `Bs` on paired slots have pivot entries of magnitude one at the
  slots `t j`, zeros at earlier pivots, and entries of magnitude at most two. This is the
  hypothesis of `coeff_bound`.
* `labelEta N r = 1 / (500 N r 3^(r-1))`: the explicit entrywise precision.
* `label_test_composed`: if the exact rows `Bs` are echelon rows, the form `Q` vanishes on
  their span, and `B` is within `labelEta N r` of `Bs` entrywise, then with the coefficient
  bound `H = 3^(r-1)` and the tolerance `ε = 1/(400 N)` in the test box of `B`:
  opposing slots never both pass at threshold `1/4`, and every vector of the span of `Bs`
  with entries in `[0, 1]` and an entry at least `1/3` makes the test pass at that slot.
  No bound on the coefficients of that vector is assumed: `coeff_bound` supplies it.
* `label_test_decides`: the same in the form the preprint's "Deciding all coordinates" uses:
  a visible entry on the positive slot makes the positive test succeed, a visible entry on
  the negative slot makes it fail.
* `labelBits N r = 9 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌈8 (r - 1) / 5⌉` bits are enough:
  `2^-(labelBits N r) ≤ labelEta N r` (`labelBits_spec`, `label_test_bits`), and
  `⌈log₂ (1 / labelEta N r)⌉ ≤ (8/5) r + log₂ N + log₂ r + 42/5` (`labelEta_log_ceil`), with
  the lower bound `(3/2)(r - 1) + log₂ N + log₂ r + 8 ≤ log₂ (1 / labelEta N r)`
  (`labelEta_log_lower`).
* `Qf_comb_eq_zero_of_orth`: the hypothesis on `Q` holds for every reciprocal scaling of rows
  whose positive parts are orthogonal to all negative parts (the case `W = C × C⊥`).
* `label_test_needs_Q`: the hypothesis on `Q` cannot be dropped.
* `label_precision_witness`: all hypotheses hold in a case with `N = r = 2` and `B ≠ Bs`,
  and the conclusion is not vacuous there.

Not in this file: that the rows of the preprint's calibration are echelon rows (see
`SPLP/CalibrationRows.lean`), and that calibration delivers the closeness.
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ}

/-- The entry of a vector on paired slots at a slot: `Sum.inl i` is the positive slot of `i`,
`Sum.inr i` its negative slot. -/
def slotVal (y : (ι → ℝ) × (ι → ℝ)) : ι ⊕ ι → ℝ := Sum.elim y.1 y.2

/-- Echelon rows on paired slots, as in `coeff_bound`: pivot entries of magnitude one at the
slots `t j`, zeros at earlier pivots, entries of magnitude at most two. -/
structure EchelonRows (Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (t : Fin r → ι ⊕ ι) : Prop where
  pivot : ∀ j, |slotVal (Bs j) (t j)| = 1
  zero : ∀ i j, i < j → slotVal (Bs j) (t i) = 0
  bound : ∀ j s, |slotVal (Bs j) s| ≤ 2

/-- The explicit entrywise precision `1 / (500 N r 3^(r-1))`. -/
noncomputable def labelEta (N r : ℕ) : ℝ := 1 / (500 * (N : ℝ) * (r : ℝ) * 3 ^ (r - 1))

theorem labelEta_nonneg (N r : ℕ) : 0 ≤ labelEta N r := by
  unfold labelEta; positivity

/-- With `H = 3^(r-1)` and `η = labelEta N r`, the product `r H η` is `1/(500 N)` (or zero in
the degenerate cases). -/
theorem labelEta_prod (N r : ℕ) :
    (r : ℝ) * 3 ^ (r - 1) * labelEta N r * (500 * (N : ℝ)) ≤ 1 ∧
      (r : ℝ) * 3 ^ (r - 1) * labelEta N r ≤ 1 / (400 * (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [labelEta]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ⟨by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : (0 : ℝ) < 3 ^ (r - 1) := by positivity
  have e : (r : ℝ) * 3 ^ (r - 1) * labelEta N r = 1 / (500 * (N : ℝ)) := by
    unfold labelEta; field_simp
  rw [e]
  constructor
  · rw [one_div, inv_mul_cancel₀ (by positivity)]
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit r in
theorem slotVal_comb {r : ℕ} (ξ : Fin r → ℝ) (Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (s : ι ⊕ ι) :
    slotVal (comb ξ Bs) s = ∑ j, ξ j * slotVal (Bs j) s := by
  cases s with
  | inl i => simp [slotVal, comb_fst]
  | inr i => simp [slotVal, comb_snd]

/-- **Coefficients of a vector of sup norm at most one, for echelon rows on paired slots.** -/
theorem echelon_coeff_le (Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (t : Fin r → ι ⊕ ι)
    (hech : EchelonRows Bs t) (ξ : Fin r → ℝ)
    (hv : ∀ i, |(comb ξ Bs).1 i| ≤ 1 ∧ |(comb ξ Bs).2 i| ≤ 1) (j : Fin r) :
    |ξ j| ≤ 3 ^ (r - 1) := by
  have h := coeff_bound (fun j s => slotVal (Bs j) s) t hech.pivot hech.zero hech.bound ξ
    (fun s => by
      rw [← slotVal_comb]
      cases s with
      | inl i => exact (hv i).1
      | inr i => exact (hv i).2) j
  refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
  have := j.isLt
  omega

variable [Fintype ι] [DecidableEq ι]

/-- **The label test at the explicit precision `1 / (500 N r 3^(r-1))`.** -/
theorem label_test_composed (B Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (t : Fin r → ι ⊕ ι)
    (hech : EchelonRows Bs t)
    (hQ : ∀ ξ : Fin r → ℝ, Qf (comb ξ Bs) = 0)
    (hclose : ∀ j i, |(B j).1 i - (Bs j).1 i| ≤ labelEta (Fintype.card ι) r ∧
      |(B j).2 i - (Bs j).2 i| ≤ labelEta (Fintype.card ι) r) :
    (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) ∧
        (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.2 i))) ∧
    (∀ ξ : Fin r → ℝ,
      (∀ i, (0 ≤ (comb ξ Bs).1 i ∧ (comb ξ Bs).1 i ≤ 1) ∧
        (0 ≤ (comb ξ Bs).2 i ∧ (comb ξ Bs).2 i ≤ 1)) →
      ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ Bs).1 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.1 i) ∧
        ((1 / 3 : ℝ) ≤ (comb ξ Bs).2 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨h500, h400⟩ := labelEta_prod (Fintype.card ι) r
  have hεN : 1 / (400 * (Fintype.card ι : ℝ)) * (400 * (Fintype.card ι : ℝ)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h]; simp
    · have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
      rw [one_div, inv_mul_cancel₀ (by positivity)]
  obtain ⟨h1, h2⟩ := label_test_sound B Bs (H := 3 ^ (r - 1))
    (ε := 1 / (400 * (Fintype.card ι : ℝ))) (by positivity)
    (labelEta_nonneg _ _) hclose hQ h400 hεN h500
  refine ⟨h1, fun ξ hbnd i => h2 ξ (fun j => ?_) hbnd i⟩
  exact echelon_coeff_le Bs t hech ξ
    (fun k => ⟨abs_le.2 ⟨by linarith [(hbnd k).1.1], (hbnd k).1.2⟩,
      abs_le.2 ⟨by linarith [(hbnd k).2.1], (hbnd k).2.2⟩⟩) j

/-- **The positive test returns the side of a visible entry.** Under the hypotheses of
`label_test_composed`, let `y* = comb ξ Bs` be any vector of the span of the exact rows with
entries in `[0, 1]`. If its entry on the positive slot of `i` is at least `1/3`, the test on
the positive slot of `i` succeeds; if its entry on the negative slot of `i` is at least
`1/3`, the test on the positive slot of `i` fails. -/
theorem label_test_decides (B Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (t : Fin r → ι ⊕ ι)
    (hech : EchelonRows Bs t)
    (hQ : ∀ ξ : Fin r → ℝ, Qf (comb ξ Bs) = 0)
    (hclose : ∀ j i, |(B j).1 i - (Bs j).1 i| ≤ labelEta (Fintype.card ι) r ∧
      |(B j).2 i - (Bs j).2 i| ≤ labelEta (Fintype.card ι) r)
    (ξ : Fin r → ℝ)
    (hbnd : ∀ i, (0 ≤ (comb ξ Bs).1 i ∧ (comb ξ Bs).1 i ≤ 1) ∧
      (0 ≤ (comb ξ Bs).2 i ∧ (comb ξ Bs).2 i ≤ 1)) (i : ι) :
    ((1 / 3 : ℝ) ≤ (comb ξ Bs).1 i →
        ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) ∧
      ((1 / 3 : ℝ) ≤ (comb ξ Bs).2 i →
        ¬ ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) := by
  obtain ⟨h1, h2⟩ := label_test_composed B Bs t hech hQ hclose
  exact ⟨(h2 ξ hbnd i).1, fun h hpos => h1 i ⟨hpos, (h2 ξ hbnd i).2 h⟩⟩

/-! ### The bit count -/

/-- A number of bits that suffices: `9 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌈8 (r - 1) / 5⌉`. -/
def labelBits (N r : ℕ) : ℕ := 9 + Nat.clog 2 N + Nat.clog 2 r + (8 * (r - 1) + 4) / 5

private lemma three_pow_le (k : ℕ) : 3 ^ k ≤ 2 ^ ((8 * k + 4) / 5) := by
  have h5 : (3 ^ k) ^ 5 ≤ (2 ^ ((8 * k + 4) / 5)) ^ 5 := by
    calc (3 ^ k) ^ 5 = 243 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 256 ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ ((8 * k + 4) / 5 * 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ ((8 * k + 4) / 5)) ^ 5 := by rw [pow_mul]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h5

theorem labelBits_pow (N r : ℕ) : 500 * N * r * 3 ^ (r - 1) ≤ 2 ^ labelBits N r := by
  have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have h2 : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by norm_num) r
  have h3 := three_pow_le (r - 1)
  unfold labelBits
  rw [pow_add, pow_add, pow_add]
  have h0 : 500 ≤ 2 ^ 9 := by norm_num
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3

/-- **`labelBits N r` bits reach the precision `labelEta N r`.** -/
theorem labelBits_spec (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (1 / 2 : ℝ) ^ labelBits N r ≤ labelEta N r := by
  have h := labelBits_pow N r
  have h' : (500 * (N : ℝ) * (r : ℝ) * 3 ^ (r - 1)) ≤ 2 ^ labelBits N r := by exact_mod_cast h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 500 * (N : ℝ) * (r : ℝ) * 3 ^ (r - 1) := by positivity
  unfold labelEta
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hpos h'

/-- **The label test with `labelBits N r` bits.** If `B` is within `2^-P` of the exact echelon
rows for some `P ≥ 9 + ⌈log₂ N⌉ + ⌈log₂ r⌉ + ⌈8 (r - 1) / 5⌉`, the two facts of
`label_test_composed` hold. -/
theorem label_test_bits (B Bs : Fin r → (ι → ℝ) × (ι → ℝ)) (t : Fin r → ι ⊕ ι)
    (hech : EchelonRows Bs t)
    (hQ : ∀ ξ : Fin r → ℝ, Qf (comb ξ Bs) = 0)
    (hN : 1 ≤ Fintype.card ι) (hr : 1 ≤ r) (P : ℕ) (hP : labelBits (Fintype.card ι) r ≤ P)
    (hclose : ∀ j i, |(B j).1 i - (Bs j).1 i| ≤ (1 / 2 : ℝ) ^ P ∧
      |(B j).2 i - (Bs j).2 i| ≤ (1 / 2 : ℝ) ^ P) :
    (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) ∧
        (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.2 i))) ∧
    (∀ ξ : Fin r → ℝ,
      (∀ i, (0 ≤ (comb ξ Bs).1 i ∧ (comb ξ Bs).1 i ≤ 1) ∧
        (0 ≤ (comb ξ Bs).2 i ∧ (comb ξ Bs).2 i ≤ 1)) →
      ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ Bs).1 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.1 i) ∧
        ((1 / 3 : ℝ) ≤ (comb ξ Bs).2 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.2 i)) := by
  have hle : (1 / 2 : ℝ) ^ P ≤ labelEta (Fintype.card ι) r :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hP).trans (labelBits_spec _ _ hN hr)
  exact label_test_composed B Bs t hech hQ
    (fun j i => ⟨(hclose j i).1.trans hle, (hclose j i).2.trans hle⟩)

private lemma logb_two_three_le : Real.logb 2 3 ≤ 8 / 5 := by
  have h : Real.logb 2 ((3 : ℝ) ^ (5 : ℕ)) ≤ Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

private lemma logb_two_three_ge : 3 / 2 ≤ Real.logb 2 3 := by
  have h : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) ≤ Real.logb 2 ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

private lemma logb_inv_labelEta (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    Real.logb 2 (1 / labelEta N r) =
      Real.logb 2 500 + Real.logb 2 N + Real.logb 2 r + ((r : ℝ) - 1) * Real.logb 2 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : (0 : ℝ) < 3 ^ (r - 1) := by positivity
  have e : 1 / labelEta N r = 500 * (N : ℝ) * (r : ℝ) * 3 ^ (r - 1) := by
    unfold labelEta; rw [one_div_one_div]
  rw [e, Real.logb_mul (by positivity) h3.ne', Real.logb_mul (by positivity) hr'.ne',
    Real.logb_mul (by norm_num) hN'.ne', Real.logb_pow, Nat.cast_sub hr, Nat.cast_one]

/-- **The bit count, upper bound.**
`⌈log₂ (1/η)⌉ ≤ (8/5) r + log₂ N + log₂ r + 42/5` for `η = 1 / (500 N r 3^(r-1))`. -/
theorem labelEta_log_ceil (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (⌈Real.logb 2 (1 / labelEta N r)⌉ : ℝ) ≤
      8 / 5 * (r : ℝ) + Real.logb 2 N + Real.logb 2 r + 42 / 5 := by
  have h500 : Real.logb 2 500 ≤ 9 := by
    have h : Real.logb 2 500 ≤ Real.logb 2 ((2 : ℝ) ^ (9 : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    norm_num at h
    exact h
  have hr' : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h3 := mul_le_mul_of_nonneg_left logb_two_three_le hr'
  have hc := Int.ceil_lt_add_one (Real.logb 2 (1 / labelEta N r))
  rw [logb_inv_labelEta N r hN hr] at hc ⊢
  linarith

/-- **The bit count, lower bound.**
`(3/2)(r - 1) + log₂ N + log₂ r + 8 ≤ log₂ (1/η)` for `η = 1 / (500 N r 3^(r-1))`. -/
theorem labelEta_log_lower (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    3 / 2 * ((r : ℝ) - 1) + Real.logb 2 N + Real.logb 2 r + 8 ≤
      Real.logb 2 (1 / labelEta N r) := by
  have h500 : 8 ≤ Real.logb 2 500 := by
    have h : Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) ≤ Real.logb 2 500 :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    norm_num at h
    exact h
  have hr' : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h3 := mul_le_mul_of_nonneg_left logb_two_three_ge hr'
  rw [logb_inv_labelEta N r hN hr]
  linarith

/-- With at most `2 N` rows (there are `2 N` slots):
`⌈log₂ (1/η)⌉ ≤ (8/5) r + 2 log₂ N + 47/5`. -/
theorem labelEta_log_ceil_of_le (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ 2 * N) :
    (⌈Real.logb 2 (1 / labelEta N r)⌉ : ℝ) ≤
      8 / 5 * (r : ℝ) + 2 * Real.logb 2 N + 47 / 5 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h : Real.logb 2 r ≤ Real.logb 2 (2 * (N : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) hr' (by exact_mod_cast hrN)
  rw [Real.logb_mul (by norm_num) hN'.ne', Real.logb_self_eq_one (by norm_num)] at h
  linarith [labelEta_log_ceil N r hN hr]

/-! ### The hypothesis on `Q` -/

omit [DecidableEq ι] in
/-- **`Q` vanishes on reciprocally scaled spaces `(C × C⊥) D`.** If the positive part of
every row is orthogonal to the negative part of every row, then after scaling the positive
slot of `i` by `d i ≠ 0` and its negative slot by `1 / d i`, the form `Q` vanishes on every
combination of the rows. -/
theorem Qf_comb_eq_zero_of_orth (a b : Fin r → ι → ℝ) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (horth : ∀ j k, ∑ i, a j i * b k i = 0) (ξ : Fin r → ℝ) :
    Qf (comb ξ (fun j => ((fun i => a j i * d i), (fun i => b j i / d i)))) = 0 := by
  unfold Qf
  simp only [comb_fst, comb_snd]
  have hterm : ∀ i, (∑ j, ξ j * (a j i * d i)) * (∑ k, ξ k * (b k i / d i))
      = ∑ j, ∑ k, ξ j * ξ k * (a j i * b k i) := by
    intro i
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    field_simp [hd i]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, horth, mul_zero]

/-- **The hypothesis on `Q` cannot be dropped.** One echelon row `(1, 1)` on one coordinate,
known exactly: both slots pass the test. -/
theorem label_test_needs_Q :
    ∃ (Bs : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) (t : Fin 1 → Fin 1 ⊕ Fin 1),
      EchelonRows Bs t ∧
      ∃ i, (∃ y ∈ testBox Bs (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 1) : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) ∧
        (∃ y ∈ testBox Bs (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 1) : ℝ))),
          (1 / 4 : ℝ) ≤ y.2 i) := by
  refine ⟨fun _ => (fun _ => 1, fun _ => 1), fun _ => Sum.inl 0, ⟨?_, ?_, ?_⟩, 0, ?_⟩
  · intro j; simp [slotVal]
  · intro i j hij; exact absurd hij (by omega)
  · intro j s; cases s <;> simp [slotVal]
  · have hmem : ((fun _ => 1, fun _ => 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈
        testBox (fun _ : Fin 1 => ((fun _ => 1, fun _ => 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)))
          (3 ^ (1 - 1)) (1 / (400 * (Fintype.card (Fin 1) : ℝ))) := by
      refine ⟨fun _ => 1, by simp, by simp [comb], fun i => ?_⟩
      norm_num
    exact ⟨⟨_, hmem, by norm_num⟩, ⟨_, hmem, by norm_num⟩⟩

/-! ### A witness -/

/-- Exact rows for `N = 2`, `C` spanned by `(1, 1)` on the positive slots and `C⊥` spanned by
`(1, -1)` on the negative slots. -/
def witBs : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) := ![(![1, 1], ![0, 0]), (![0, 0], ![1, -1])]

/-- The same rows with one entry off by `1/6000 = labelEta 2 2`. -/
noncomputable def witB : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  ![(![1, 1 - 1 / 6000], ![0, 0]), (![0, 0], ![1, -1])]

/-- The pivots: the positive slot of `0`, then the negative slot of `0`. -/
def witT : Fin 2 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 0]

/-- **Witness.** The hypotheses of `label_test_composed` hold for `witB`, `witBs`, `witT`
(`N = r = 2`), with `witB ≠ witBs`; and the first exact row has entries in `[0, 1]` with a
visible entry on the positive slot of `0`, so the conclusion says something there. -/
theorem label_precision_witness :
    EchelonRows witBs witT ∧ (∀ ξ : Fin 2 → ℝ, Qf (comb ξ witBs) = 0) ∧
    (∀ j i, |(witB j).1 i - (witBs j).1 i| ≤ labelEta (Fintype.card (Fin 2)) 2 ∧
      |(witB j).2 i - (witBs j).2 i| ≤ labelEta (Fintype.card (Fin 2)) 2) ∧
    witB ≠ witBs ∧
    (∀ i, (0 ≤ (comb ![1, 0] witBs).1 i ∧ (comb ![1, 0] witBs).1 i ≤ 1) ∧
        (0 ≤ (comb ![1, 0] witBs).2 i ∧ (comb ![1, 0] witBs).2 i ≤ 1)) ∧
    (1 / 3 : ℝ) ≤ (comb ![1, 0] witBs).1 0 := by
  have hη : labelEta (Fintype.card (Fin 2)) 2 = 1 / 6000 := by
    simp [labelEta]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [witBs, witT, slotVal]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [witBs, witT, slotVal]
  · intro j s
    fin_cases j <;> rcases s with s | s <;> fin_cases s <;> simp [witBs, slotVal]
  · intro ξ
    simp [Qf, comb_fst, comb_snd, Fin.sum_univ_two, witBs]
  · intro j i
    rw [hη]
    fin_cases j <;> fin_cases i <;> simp [witB, witBs]
  · intro h
    have := congrArg (fun M : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) => (M 0).1 1) h
    simp [witB, witBs] at this
  · intro i
    fin_cases i <;> simp [comb_fst, comb_snd, Fin.sum_univ_two, witBs]
  · simp [comb_fst, Fin.sum_univ_two, witBs]
    norm_num

end SPLP
