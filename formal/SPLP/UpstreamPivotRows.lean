import Mathlib
import SPLP.Precision

/-!
# The rows of upstream's pivot procedure are echelon rows (a transcription)

Upstream's Lean development (openai/math, `lean/OAI/Optimization/LinearProgramming/`) has its
own variant of the preprint's calibration: the procedure `pivotPrefix`
(`Geometry/Pivot.lean:106`) selects pivots and `pivotRound` (`Geometry/PivotRounding.lean:12`)
rounds the rows. This file transcribes the definitions that describe its output, each with
the place it is copied from, and proves on the transcription that the rounded rows have pivot
entries one, zeros at earlier pivots and entries of magnitude at most one
(`UpstreamPivot.rounded_echelon`), hence satisfy the hypotheses of `coeff_bound`
(`UpstreamPivot.rounded_coeff_bound`).

This is a theorem about transcribed definitions, not about upstream's development. Two
differences from the source: upstream's rounding function `roundedPower`
(`Geometry/Exponential.lean:152`, a rational Taylor approximation of `2^θ`) is replaced by a
parameter `rp`, of which the two facts upstream proves are assumed (`roundedPower_zero`,
`Geometry/Exponential.lean:167`, and `roundedPower_bounds`, `Geometry/Exponential.lean:170`);
and the statement starts from the specification `PivotSystemSpec` of a completed run
(upstream proves that every completed run meets it, `pivotPrefix_run_correct`,
`Geometry/Pivot.lean:192`; the procedure itself is not transcribed). In upstream's tree the
same conclusion is `PivotSystemSpec.rounded_triangular` (`Geometry/Pivot.lean:211`).

`UpstreamPivot.spec_witness` shows that the specification can hold.
-/

namespace SPLP
namespace UpstreamPivot

open Matrix Finset SignType

variable {n k m : ℕ}

/-- Transcribed from `Geometry/Circuits.lean:23`: append the queried column to a list of `k`
columns of a matrix with `k + 1` rows. -/
def circuitMinor {K ι : Type*} [CommRing K] (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι)
    (j : ι) : K :=
  (D.submatrix id (Fin.lastCases (motive := fun _ => ι) j J)).det

/-- Transcribed from `Geometry/Circuits.lean:47`. -/
theorem circuitMinor_of_mem_columns {K ι : Type*} [CommRing K] (D : Matrix (Fin (k + 1)) ι K)
    (J : Fin k → ι) (u : Fin k) : circuitMinor D J (J u) = 0 := by
  apply Matrix.det_zero_of_column_eq (Fin.ne_of_lt (Fin.castSucc_lt_last u))
  intro r
  simp

/-- Transcribed from `Geometry/Pivot.lean:21`. -/
abbrev PivotKey (n : ℕ) := ℕ × Finset (Fin n)

/-- Transcribed from `Geometry/Pivot.lean:23`. -/
def pivotKey (J : Fin k → Fin n) (j : Fin n) : PivotKey n :=
  (k + 1, insert j (Finset.univ.image J))

/-- Transcribed from `Geometry/PivotRounding.lean:12`, with the rounding function as the
parameter `rp` in place of upstream's `roundedPower`. -/
def pivotRound (rp : ℚ → ℕ → ℚ) (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ) (j : Fin n) : ℚ :=
  (sign (raw p) : ℚ) * (sign (raw j) : ℚ) * rp ((f j - price j) - (f p - price p)) B

/-- Transcribed from `Geometry/Pivot.lean:35`. -/
structure PivotRow (n : ℕ) where
  pivot : Fin n
  raw : Fin n → ℚ
  logs : Fin n → ℚ

/-- Transcribed from `Geometry/Pivot.lean:40`. -/
def PivotRow.rounded (rp : ℚ → ℕ → ℚ) (r : PivotRow n) (price : Fin n → ℚ) (B : ℕ) :
    Fin n → ℚ :=
  pivotRound rp r.raw r.logs price r.pivot B

/-- Transcribed from `Geometry/Pivot.lean:60`. -/
structure PivotStepSpec (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (price : Fin n → ℚ) (f : PivotKey n → ℚ) (r : PivotRow n) : Prop where
  minors (j) : r.raw j = circuitMinor D J j
  replies (j) : r.raw j ≠ 0 → r.logs j = f (pivotKey J j)
  nonzero : r.raw r.pivot ≠ 0
  maximizing (j) : r.raw j ≠ 0 → r.logs j - price j ≤ r.logs r.pivot - price r.pivot

/-- Transcribed from `Geometry/Pivot.lean:133`. -/
def earlierPivots {a : ℕ} (rows : Fin a → PivotRow n) (s : Fin a) (j : Fin s.val) : Fin n :=
  (rows ⟨j.val, j.isLt.trans s.isLt⟩).pivot

/-- Transcribed from `Geometry/Pivot.lean:152`. -/
structure PivotSystemSpec (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ)
    (f : PivotKey n → ℚ) {a : ℕ} (ha : a ≤ m) (rows : Fin a → PivotRow n) : Prop where
  nonsingular : (D.submatrix (Fin.castLE ha) (fun j => (rows j).pivot)).det ≠ 0
  stage (s : Fin a) : PivotStepSpec (D.submatrix (Fin.castLE (Nat.le_trans s.isLt ha)) id)
    (earlierPivots rows s) price f (rows s)

/-- **The rounded rows of a run that meets the specification are echelon rows**: pivot
entries one, zeros at earlier pivots, entries of magnitude at most one. (Upstream:
`PivotSystemSpec.rounded_triangular`, `Geometry/Pivot.lean:211`.) -/
theorem rounded_echelon (rp : ℚ → ℕ → ℚ) (hrp0 : ∀ B, rp 0 B = 1)
    (hrp : ∀ θ B, 0 ≤ rp θ B ∧ rp θ B ≤ 1)
    {D : Matrix (Fin m) (Fin n) ℚ} {price : Fin n → ℚ} {f : PivotKey n → ℚ} {a : ℕ}
    {ha : a ≤ m} {rows : Fin a → PivotRow n} (cert : PivotSystemSpec D price f ha rows)
    (B : ℕ) :
    (∀ s, (rows s).rounded rp price B (rows s).pivot = 1) ∧
    (∀ r s, r < s → (rows s).rounded rp price B (rows r).pivot = 0) ∧
    (∀ s j, |(rows s).rounded rp price B j| ≤ 1) := by
  refine ⟨fun s => ?_, fun r s hrs => ?_, fun s j => ?_⟩
  · have hp := (cert.stage s).nonzero
    rcases lt_or_gt_of_ne hp with h | h <;>
      simp [PivotRow.rounded, pivotRound, sign_neg, sign_pos, h, hrp0]
  · have h0 : (rows s).raw (rows r).pivot = 0 := by
      rw [(cert.stage s).minors]
      exact circuitMinor_of_mem_columns _ (earlierPivots rows s) ⟨r.val, hrs⟩
    simp [PivotRow.rounded, pivotRound, h0]
  · have hs : ∀ v : SignType, |(v : ℚ)| ≤ 1 := fun v => by cases v <;> norm_num
    have h := hrp (((rows s).logs j - price j) - ((rows s).logs (rows s).pivot
      - price (rows s).pivot)) B
    rw [PivotRow.rounded, pivotRound, abs_mul, abs_mul, abs_of_nonneg h.1]
    calc _ ≤ (1 : ℚ) * 1 * 1 :=
          mul_le_mul (mul_le_mul (hs _) (hs _) (abs_nonneg _) zero_le_one) h.2 h.1
            (by norm_num)
      _ = 1 := by norm_num

/-- **The coefficient bound for the rounded rows**: a real combination of the rounded rows
with all entries of magnitude at most one has `s`th coefficient at most `3^s`. -/
theorem rounded_coeff_bound (rp : ℚ → ℕ → ℚ) (hrp0 : ∀ B, rp 0 B = 1)
    (hrp : ∀ θ B, 0 ≤ rp θ B ∧ rp θ B ≤ 1)
    {D : Matrix (Fin m) (Fin n) ℚ} {price : Fin n → ℚ} {f : PivotKey n → ℚ} {a : ℕ}
    {ha : a ≤ m} {rows : Fin a → PivotRow n} (cert : PivotSystemSpec D price f ha rows)
    (B : ℕ) (ξ : Fin a → ℝ)
    (hv : ∀ j, |∑ s, ξ s * (((rows s).rounded rp price B j : ℚ) : ℝ)| ≤ 1) (s : Fin a) :
    |ξ s| ≤ 3 ^ (s : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := rounded_echelon rp hrp0 hrp cert B
  refine coeff_bound (fun s j => (((rows s).rounded rp price B j : ℚ) : ℝ))
    (fun s => (rows s).pivot) (fun s => ?_) (fun r s hrs => ?_) (fun s j => ?_) ξ hv s
  · rw [h1 s]; simp
  · rw [h2 r s hrs]; simp
  · have : |(((rows s).rounded rp price B j : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast h3 s j
    linarith

/-- **Witness.** The specification holds for the `1 × 1` matrix `(1)` and one row. -/
theorem spec_witness :
    PivotSystemSpec (m := 1) (n := 1) (fun _ _ => (1 : ℚ)) 0 0 (a := 1) le_rfl
      (fun _ => ⟨0, fun _ => 1, fun _ => 0⟩) := by
  refine ⟨?_, fun s => ⟨fun j => ?_, fun j _ => rfl, one_ne_zero, fun j _ => le_rfl⟩⟩
  · rw [Matrix.det_fin_one]; exact one_ne_zero
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    show (1 : ℚ) = Matrix.det (Matrix.of fun (_ _ : Fin 1) => (1 : ℚ))
    rw [Matrix.det_fin_one]
    rfl

end UpstreamPivot
end SPLP
