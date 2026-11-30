import Mathlib
import SPLP.CalibratedLabelTest

/-!
# The rows that calibration computes are close to the exact rows

`exists_lift_label_test` (`SPLP/CalibratedLabelTest.lean`) takes as a hypothesis that the rows
`B` handed to the label test are within `labelEta N r` of the exact rows. This file
transcribes, from the text of the preprint, how the calibration procedure computes `B`, and
proves that closeness.

Transcribed definitions (Section 4.4 of the preprint, "The calibration procedure"):

* `pivotMinor B0 t k`: the number `d_{j-1} = det B0[[j-1], T]` for the row `j = k + 1` and `T`
  the list of earlier pivots ("Its coefficient on original row `j` is
  `d_{j-1} = det B0[[j-1], T]`, nonzero by construction (`d_0 = 1`)").
* `calibSign B0 t k = sgn(d_{j-1})`: the sign adjustment of the exact row ("For row `j` of
  `B*`, use the corresponding `cD` with sign adjusted by `sgn(d_{j-1})`", proof of Theorem 3).
* `calibTarget B0 t f p k s = sgn(d_{j-1} c_s) · 2^(ρ_s(f, p) - ρ_t(f, p))`: the number that
  the entry of the answer approximates (second bullet of Section 4.4).
* `CalibAnswer B0 t f p er B`: "For row `j` of the answer `B`, keep zeros, and at each
  supported slot `s` put a rational within `e` of `sgn(d_{j-1} c_s) · 2^(ρ_s(f,p) - ρ_t(f,p))`",
  with the rounding error `er` as a parameter (the preprint takes `er = e = 2^-E`). The
  entries are real numbers here; that they are rational is not used.

Theorems:

* `pivotMinor_succ`, `pivotMinor_ne_zero`: `d_j` is the pivot entry of the cofactor vector of
  row `j` ("This gives `d_j = c_t ≠ 0` for the next step"), so no `d_j` vanishes.
* `abs_two_rpow_sub_le`: `|2^x - 2^w| ≤ δ` if `w ≤ 0`, `|x - w| ≤ δ ≤ 1`.
* `calib_entry_gap`: the estimate that replaces the preprint's (4.4). With `e = 2^-E`,
  `E ≥ 2`: if `w ≤ 0`, the lifted difference `Δ` satisfies the two cases of the system of
  Section 4.3, and the true difference `x` is within `2e` of `Δ`, then `|2^x - 2^w| ≤ 3e`.
  (The preprint states `8e`.)
* `calibRow_eq_sign_rpow`: the exact row entry is `σ · sgn(c_s) · 2^(ρ_s(ℓ, p̂) - ρ_t(ℓ, p̂))`.
* `calibAnswer_close`: every `B` with `CalibAnswer … er B` is within `3 · 2^-E + er` of the
  exact rows `calibRows B0 t (scaleOf p̂) (calibSign B0 t)`, entrywise. (With `er = e` this is
  `4e`; the preprint states `9e`.)
* `calibAnswer_exact`, `calibAnswer_truncated`: the predicate can be met, by the exact
  numbers and by the rule "For exponents below `-E`, use zero".
* `pivSeq`, `pivSeq_spec`, `exists_pivotRule_seq`: a pivot rule and a pivot sequence with the
  properties assumed of them exist for every basis and query.

The explicit precisions and the composition with the label test are in
`SPLP/CalibrationAnswerTest.lean`.
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ}

/-! ### Real-number estimates -/

/-- `2^δ ≤ 1 + δ` for `0 ≤ δ ≤ 1`. -/
theorem two_rpow_le_one_add {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : (2 : ℝ) ^ δ ≤ 1 + δ := by
  have h := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (by norm_num) h0 h1
  have e : (1 + 1 : ℝ) = 2 := by norm_num
  rw [e, mul_one] at h
  exact h

private lemma two_rpow_sub_le {a b : ℝ} (hab : a ≤ b) (ha : a ≤ 0) (h1 : b - a ≤ 1) :
    (2 : ℝ) ^ b - 2 ^ a ≤ b - a := by
  have e : (2 : ℝ) ^ b = 2 ^ a * 2 ^ (b - a) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have ha1 : (2 : ℝ) ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ha
  have hapos : (0 : ℝ) < 2 ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have h2 := two_rpow_le_one_add (sub_nonneg.2 hab) h1
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h2 hapos.le,
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 ha1)]

/-- `|2^x - 2^w| ≤ δ` if `w ≤ 0` and `|x - w| ≤ δ ≤ 1`. -/
theorem abs_two_rpow_sub_le {x w δ : ℝ} (hw : w ≤ 0) (hxw : |x - w| ≤ δ) (hδ : δ ≤ 1) :
    |(2 : ℝ) ^ x - 2 ^ w| ≤ δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hxw
  rcases le_total w x with h | h
  · have := two_rpow_sub_le h hw (by linarith)
    have hmono : (2 : ℝ) ^ w ≤ 2 ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [abs_le]; constructor <;> linarith
  · have := two_rpow_sub_le h (h.trans hw) (by linarith)
    have hmono : (2 : ℝ) ^ x ≤ 2 ^ w := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [abs_le]; constructor <;> linarith

private lemma two_rpow_neg_nat (E : ℕ) : (2 : ℝ) ^ (-(E : ℝ)) = (1 / 2 : ℝ) ^ E := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- **The estimate behind (4.4).** Let `e = 2^-E` with `E ≥ 2`, let `w ≤ 0` be the difference
computed from `(f, p)`, `Δ` the difference at the lifted prices and the proxies `g`, with
`|Δ - w| ≤ e` if `w ≥ -E` and `Δ ≤ -E` if `w < -E` (the two cases of the system of
Section 4.3), and `x` the true difference, within `2e` of `Δ`. Then `|2^x - 2^w| ≤ 3e`. -/
theorem calib_entry_gap (E : ℕ) (hE : 2 ≤ E) {w Δ x : ℝ} (hw0 : w ≤ 0)
    (hclose : -(E : ℝ) ≤ w → |Δ - w| ≤ (1 / 2 : ℝ) ^ E)
    (hcut : w < -(E : ℝ) → Δ ≤ -(E : ℝ))
    (hx : |x - Δ| ≤ 2 * (1 / 2 : ℝ) ^ E) :
    |(2 : ℝ) ^ x - 2 ^ w| ≤ 3 * (1 / 2 : ℝ) ^ E := by
  have he4 : (1 / 2 : ℝ) ^ E ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
    linarith
  have he0 : (0 : ℝ) < (1 / 2) ^ E := by positivity
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  by_cases hw : -(E : ℝ) ≤ w
  · obtain ⟨h1, h2⟩ := abs_le.1 (hclose hw)
    exact abs_two_rpow_sub_le hw0 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  · have hw' := not_le.1 hw
    have hΔ := hcut hw'
    have hwpos : (0 : ℝ) < 2 ^ w := Real.rpow_pos_of_pos (by norm_num) _
    have hxpos : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos (by norm_num) _
    have hwle : (2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ E := by
      rw [← two_rpow_neg_nat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw'.le
    have hxle : (2 : ℝ) ^ x ≤ (1 / 2 : ℝ) ^ E * (1 + 2 * (1 / 2 : ℝ) ^ E) := by
      calc (2 : ℝ) ^ x ≤ 2 ^ (-(E : ℝ) + 2 * (1 / 2 : ℝ) ^ E) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) ^ E * 2 ^ (2 * (1 / 2 : ℝ) ^ E) := by
            rw [Real.rpow_add (by norm_num), two_rpow_neg_nat]
        _ ≤ (1 / 2 : ℝ) ^ E * (1 + 2 * (1 / 2 : ℝ) ^ E) :=
            mul_le_mul_of_nonneg_left (two_rpow_le_one_add (by linarith) (by linarith)) he0.le
    rw [abs_le]
    constructor <;> nlinarith

/-! ### Signs -/

private lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · subst h; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma abs_real_sign {x : ℝ} (h : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x h with h | h <;> simp [h]

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · subst hb; simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · subst ha; simp
  · subst ha; simp
  · subst ha; simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · subst hb; simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
    norm_num

/-! ### The transcription of Section 4.4 -/

/-- `d_{j-1} = det B0[[j-1], T]` for the row `j = k + 1` and `T` the list of earlier pivots
(Section 4.4; the empty determinant is one). -/
noncomputable def pivotMinor (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) (k : Fin r) :
    ℝ :=
  (B0.submatrix (fun a : Fin k => Fin.castLE k.isLt.le a) (earlierPiv t k)).det

/-- The sign adjustment `sgn(d_{j-1})` of the exact row `j` (proof of Theorem 3). -/
noncomputable def calibSign (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) (k : Fin r) :
    ℝ :=
  Real.sign (pivotMinor B0 t k)

theorem pivotMinor_zero (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) (hr : 0 < r) :
    pivotMinor B0 t ⟨0, hr⟩ = 1 := by
  unfold pivotMinor
  exact Matrix.det_isEmpty

/-- "This gives `d_j = c_t ≠ 0` for the next step": the number `d` of row `n + 2` is the
pivot entry of the cofactor vector of row `n + 1`. -/
theorem pivotMinor_succ (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) (n : ℕ)
    (hn : n + 1 < r) :
    pivotMinor B0 t ⟨n + 1, hn⟩ =
      cofactorVec B0 ⟨n, by omega⟩ (earlierPiv t ⟨n, by omega⟩) (t ⟨n, by omega⟩) := by
  unfold pivotMinor cofactorVec
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply]
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) b
  · simp [earlierPiv]
  · simp [earlierPiv]

/-- No `d_j` vanishes, for independent rows and a pivot sequence that follows a pivot rule
which picks a slot of the support whenever the support is not empty. -/
theorem pivotMinor_ne_zero (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (hind : LinearIndependent ℝ (fun a => B0 a))
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k)) (k : Fin r) :
    pivotMinor B0 t k ≠ 0 := by
  obtain ⟨n, hn⟩ := k
  cases n with
  | zero => rw [pivotMinor_zero]; exact one_ne_zero
  | succ n =>
    rw [pivotMinor_succ]
    exact pivots_ne_zero B0 hind piv hsupp t ht ⟨n, by omega⟩

theorem abs_calibSign (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) (k : Fin r)
    (h : pivotMinor B0 t k ≠ 0) : |calibSign B0 t k| = 1 :=
  abs_real_sign h

/-- The pivot sequence of a pivot rule (Section 4.4: "grow a sequence of pivot slots `T`,
starting empty. At row `j = 1, …, r`, take the cofactor vector with `T` consisting of the
previous pivots"): `t k = piv k (t 0, …, t (k - 1))`. -/
def pivSeqAux (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) : (n : ℕ) → n < r → ι ⊕ ι
  | n, hn => piv ⟨n, hn⟩ (fun i => pivSeqAux piv i.val (i.isLt.trans hn))
termination_by n => n
decreasing_by exact i.isLt

/-- The pivot sequence of a pivot rule. -/
def pivSeq (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) : Fin r → ι ⊕ ι :=
  fun k => pivSeqAux piv k.val k.isLt

/-- The pivot sequence follows its rule. -/
theorem pivSeq_spec (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (k : Fin r) :
    pivSeq piv k = piv k (earlierPiv (pivSeq piv) k) := by
  unfold pivSeq
  rw [pivSeqAux]
  rfl

variable [DecidableEq ι]

/-- **A pivot rule and a pivot sequence with the properties assumed below exist** for every
basis and every query: the rule picks a slot of the support that maximizes `ρ(f, p)` whenever
the support is not empty, and the sequence follows the rule. -/
theorem exists_pivotRule_seq [Fintype ι] [Nonempty ι] (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) :
    ∃ (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (t : Fin r → ι ⊕ ι),
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0) ∧
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0) ∧
      ∀ k, t k = piv k (earlierPiv t k) := by
  obtain ⟨piv, h1, h2⟩ := exists_pivotRule B0 f p
  exact ⟨piv, pivSeq piv, h1, h2, pivSeq_spec piv⟩

/-- The number that an entry of the answer approximates (Section 4.4, second bullet):
`sgn(d_{j-1} c_s) · 2^(ρ_s(f, p) - ρ_t(f, p))`, for the row `j = k + 1`, the cofactor vector
`c` of the earlier pivots and the pivot `t = t k`. -/
noncomputable def calibTarget (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (k : Fin r) (s : ι ⊕ ι) : ℝ :=
  Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)
    * (2 : ℝ) ^ gap f p k (earlierPiv t k) s (t k)

/-- **The answer of the calibration procedure** (Section 4.4, second bullet): "For row `j` of
the answer `B`, keep zeros, and at each supported slot `s` put a rational within `e` of
`sgn(d_{j-1} c_s) · 2^(ρ_s(f,p) - ρ_t(f,p))`." The rounding error is the parameter `er`. -/
def CalibAnswer (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (er : ℝ) (B : Fin r → (ι → ℝ) × (ι → ℝ)) : Prop :=
  ∀ (k : Fin r) (s : ι ⊕ ι),
    (cofactorVec B0 k (earlierPiv t k) s = 0 → slotVal (B k) s = 0) ∧
    (cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |slotVal (B k) s - calibTarget B0 t f p k s| ≤ er)

/-- The exact numbers form an answer, for every rounding error `er ≥ 0`. -/
theorem calibAnswer_exact (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (er : ℝ) (her : 0 ≤ er) :
    CalibAnswer B0 t f p er (fun k =>
      (fun i => calibTarget B0 t f p k (Sum.inl i), fun i => calibTarget B0 t f p k (Sum.inr i))) := by
  intro k s
  have hs : slotVal ((fun i => calibTarget B0 t f p k (Sum.inl i),
      fun i => calibTarget B0 t f p k (Sum.inr i)) : (ι → ℝ) × (ι → ℝ)) s
      = calibTarget B0 t f p k s := by cases s <;> rfl
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [hs]; unfold calibTarget; rw [hc, mul_zero, Real.sign_zero, zero_mul]
  · rw [hs, sub_self, abs_zero]; exact her

open Classical in
/-- "For exponents below `-E`, use zero": the exact numbers, with zero wherever the exponent
is below `-E`, form an answer with rounding error `2^-E`. -/
theorem calibAnswer_truncated (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ) :
    CalibAnswer B0 t f p ((1 / 2 : ℝ) ^ E) (fun k =>
      (fun i => if gap f p k (earlierPiv t k) (Sum.inl i) (t k) < -(E : ℝ) then 0
        else calibTarget B0 t f p k (Sum.inl i),
       fun i => if gap f p k (earlierPiv t k) (Sum.inr i) (t k) < -(E : ℝ) then 0
        else calibTarget B0 t f p k (Sum.inr i))) := by
  intro k s
  have hs : slotVal ((fun i => if gap f p k (earlierPiv t k) (Sum.inl i) (t k) < -(E : ℝ) then 0
        else calibTarget B0 t f p k (Sum.inl i),
       fun i => if gap f p k (earlierPiv t k) (Sum.inr i) (t k) < -(E : ℝ) then 0
        else calibTarget B0 t f p k (Sum.inr i)) : (ι → ℝ) × (ι → ℝ)) s
      = if gap f p k (earlierPiv t k) s (t k) < -(E : ℝ) then 0
        else calibTarget B0 t f p k s := by cases s <;> rfl
  have he0 : (0 : ℝ) ≤ (1 / 2) ^ E := by positivity
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hs]
    split_ifs
    · rfl
    · unfold calibTarget; rw [hc, mul_zero, Real.sign_zero, zero_mul]
  · rw [hs]
    split_ifs with hw
    · rw [zero_sub, abs_neg]
      unfold calibTarget
      rw [abs_mul]
      have h1 : |Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)| ≤ 1 := by
        by_cases h : pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s = 0
        · rw [h, Real.sign_zero, abs_zero]; exact zero_le_one
        · exact (abs_real_sign h).le
      have hpos : (0 : ℝ) < 2 ^ gap f p k (earlierPiv t k) s (t k) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have h2 : (2 : ℝ) ^ gap f p k (earlierPiv t k) s (t k) ≤ (1 / 2 : ℝ) ^ E := by
        rw [← two_rpow_neg_nat]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw.le
      rw [abs_of_pos hpos]
      calc _ ≤ 1 * (2 : ℝ) ^ gap f p k (earlierPiv t k) s (t k) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ ≤ _ := by rw [one_mul]; exact h2
    · rw [sub_self, abs_zero]; exact he0

/-! ### The exact rows in the same form, and the closeness -/

/-- The exact row entry is `σ · sgn(c_s) · 2^(ρ_s(ℓ, p̂) - ρ_t(ℓ, p̂))`, with `ℓ` the logarithms
of the absolute minors. -/
theorem calibRow_eq_sign_rpow (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (ℓ : MinorIdx r ι → ℝ) (ph : ι → ℝ) (σ : Fin r → ℝ) (k : Fin r) (s : ι ⊕ ι)
    (hc : cofactorVec B0 k (earlierPiv t k) s ≠ 0)
    (hp : cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0)
    (hℓs : ℓ (minorIdx k (earlierPiv t k) s)
      = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|)
    (hℓt : ℓ (minorIdx k (earlierPiv t k) (t k))
      = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) (t k)|) :
    calibRow B0 t (scaleOf ph) σ k s
      = σ k * Real.sign (cofactorVec B0 k (earlierPiv t k) s)
        * (2 : ℝ) ^ gap ℓ ph k (earlierPiv t k) s (t k) := by
  have h1 : cofactorVec B0 k (earlierPiv t k) s * scaleOf ph s
      = Real.sign (cofactorVec B0 k (earlierPiv t k) s)
        * (2 : ℝ) ^ rho ℓ ph k (earlierPiv t k) s := by
    rw [← abs_cof_scale B0 ℓ ph k (earlierPiv t k) s hc hℓs, abs_mul,
      abs_of_pos (scaleOf_pos ph s), ← mul_assoc, real_sign_mul_abs]
  unfold calibRow gap
  rw [abs_cof_scale B0 ℓ ph k (earlierPiv t k) (t k) hp hℓt, h1,
    Real.rpow_sub (by norm_num)]
  ring

/-- **The computed rows are within `3 · 2^-E + er` of the exact rows.** Let `p̂` solve the
system of Section 4.3 at the proxies `g`, for pivots that maximize `ρ(f, p)`; let `g` be
within `2^-E` of the logarithms `ℓ` of the absolute minors, `E ≥ 2`; let the pivot sequence
follow the rule and lie on the supports, and no `d_j` vanish. Then every answer `B` computed
as in Section 4.4 with rounding error `er` is within `3 · 2^-E + er`, entrywise, of the exact
rows at `D(p̂)` with the signs `sgn(d_{j-1})`. -/
theorem calibAnswer_close (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (hE : 2 ≤ E)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (g ℓ : MinorIdx r ι → ℝ) (ph : ι → ℝ) (hlift : CommonLift B0 piv f p E g ph)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k))
    (hpiv : ∀ k, cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0)
    (hd : ∀ k, pivotMinor B0 t k ≠ 0)
    (hgℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - g (minorIdx k (earlierPiv t k) s)| ≤ (1 / 2 : ℝ) ^ E)
    (hℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|)
    (er : ℝ) (B : Fin r → (ι → ℝ) × (ι → ℝ)) (hB : CalibAnswer B0 t f p er B)
    (k : Fin r) (s : ι ⊕ ι) :
    |slotVal (B k) s - slotVal (calibRows B0 t (scaleOf ph) (calibSign B0 t) k) s|
      ≤ 3 * (1 / 2 : ℝ) ^ E + er := by
  have he0 : (0 : ℝ) < (1 / 2) ^ E := by positivity
  rw [slotVal_calibRows]
  by_cases hc : cofactorVec B0 k (earlierPiv t k) s = 0
  · have h1 : calibRow B0 t (scaleOf ph) (calibSign B0 t) k s = 0 := by
      unfold calibRow; rw [hc]; simp
    rw [(hB k s).1 hc, h1, sub_self, abs_zero]
    have := (abs_nonneg _).trans ((hB k (t k)).2 (hpiv k))
    linarith
  · have hB' := (hB k s).2 hc
    -- the three differences
    have hw0 : gap f p k (earlierPiv t k) s (t k) ≤ 0 := by
      rw [ht k]; exact hmax k _ s hc
    have hclose : -(E : ℝ) ≤ gap f p k (earlierPiv t k) s (t k) →
        |gap g ph k (earlierPiv t k) s (t k) - gap f p k (earlierPiv t k) s (t k)|
          ≤ (1 / 2 : ℝ) ^ E := by
      intro hw
      have := commonLift_gap_close B0 piv f p E g ph hlift k (earlierPiv t k) s hc
        (by rw [← ht k]; exact hw)
      rwa [← ht k] at this
    have hcut : gap f p k (earlierPiv t k) s (t k) < -(E : ℝ) →
        gap g ph k (earlierPiv t k) s (t k) ≤ -(E : ℝ) := by
      intro hw
      have := (hlift k (earlierPiv t k) s hc).2 (by rw [← ht k]; exact hw)
      rwa [← ht k] at this
    have hx : |gap ℓ ph k (earlierPiv t k) s (t k) - gap g ph k (earlierPiv t k) s (t k)|
        ≤ 2 * (1 / 2 : ℝ) ^ E := by
      obtain ⟨a1, a2⟩ := abs_le.1 (hgℓ k s hc)
      obtain ⟨b1, b2⟩ := abs_le.1 (hgℓ k (t k) (hpiv k))
      unfold gap rho
      rw [abs_le]; constructor <;> linarith
    have hgap := calib_entry_gap E hE hw0 hclose hcut hx
    rw [calibRow_eq_sign_rpow B0 t ℓ ph (calibSign B0 t) k s hc (hpiv k) (hℓ k s hc)
      (hℓ k (t k) (hpiv k))]
    have hsign : calibSign B0 t k * Real.sign (cofactorVec B0 k (earlierPiv t k) s)
        = Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s) := by
      unfold calibSign; rw [real_sign_mul]
    have hs1 : |Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)| = 1 :=
      abs_real_sign (mul_ne_zero (hd k) hc)
    have hdiff : |calibTarget B0 t f p k s
        - Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)
          * (2 : ℝ) ^ gap ℓ ph k (earlierPiv t k) s (t k)| ≤ 3 * (1 / 2 : ℝ) ^ E := by
      unfold calibTarget
      rw [← mul_sub, abs_mul, hs1, one_mul, abs_sub_comm]
      exact hgap
    rw [hsign]
    calc |slotVal (B k) s
          - Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)
            * (2 : ℝ) ^ gap ℓ ph k (earlierPiv t k) s (t k)|
        ≤ |slotVal (B k) s - calibTarget B0 t f p k s|
          + |calibTarget B0 t f p k s
            - Real.sign (pivotMinor B0 t k * cofactorVec B0 k (earlierPiv t k) s)
              * (2 : ℝ) ^ gap ℓ ph k (earlierPiv t k) s (t k)| := abs_sub_le _ _ _
      _ ≤ er + 3 * (1 / 2 : ℝ) ^ E := add_le_add hB' hdiff
      _ = 3 * (1 / 2 : ℝ) ^ E + er := add_comm _ _

end SPLP
