import SPLP.SidesFrom
import SPLP.SidesExample

/-!
# How good must a prediction be for the side decision

`sides_of_ideal_walk_from` (`SPLP/SidesFrom.lean`) decides sides relative to an integral
prediction `p₀` with `2B` queries, when the witness has scaled entries at `p₀` in ratio at most
`2 ^ (B - 1)` (`PlusWitnessAt C p₀ B i`, `MinusWitnessAt C p₀ B i`). This file expresses `B`
through the distance of `p₀` from prices `pstar` that balance the witness.

## Results

* `plusWitnessAt_of_balanced`, `minusWitnessAt_of_balanced`: if at `pstar` the scaled entries
  of the witness are in ratio at most `2 ^ k`, and the error `p₀ - pstar` varies by at most `D`
  over the support, then the witness is one at `p₀` with `B = D + k + 1`.
  `plusWitnessAt_of_near`, `minusWitnessAt_of_near`: for `|p₀ j - pstar j| ≤ E` on the support
  this is `B = 2E + k + 1`, so `4E + 2k + 2` queries. (`pstar` need not be integral. For
  entries within a factor two, `k = 1`; for `pstar j = ⌊log₂ (c j)⌋ + b`, also `k = 1`, by
  `balanced_of_floor_demands`.)

## `B ≤ E + O(1)` is false for the side decision

`prediction_needs_two_E`: on `C = span {(1, 1)}`, whose witness `(1, 1)` is perfectly balanced
at `pstar = 0`, take the prediction `p₀ = (E, -E)`, within `E` of `pstar`. For every `B` with
`B + 1 ≤ 2E` there are labels, ideal at every step of the walk from `p₀`, with
`x 0 ≤ p₀ 0` after `2B` steps, although coordinate `0` is on the `+` side.
`plusWitnessAt_span_one` shows that `sides_of_ideal_walk_from` applies to this instance with
`B = 2E + 1`. So the factor `2` in `B = 2E + k + 1` cannot be improved; it is the error
measured as a variation over the support (`D`) that enters with factor one.

Everything is in terms of ideal labels; nothing is said about producing a label.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The quality of a prediction -/

omit [Fintype ι] in
/-- If the entries `c j * 2 ^ (qs j)` on the support of `c` are in ratio at most `2 ^ k` and
`q - qs` varies by at most `D` over the support, the entries `c j * 2 ^ (q j)` are in ratio at
most `2 ^ (D + k)`. -/
theorem ratio_of_balanced {c : ι → ℝ} (q qs : ι → ℝ) (k D : ℕ)
    (hbal : ∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (qs j) ≤ 2 ^ k * (c l * (2 : ℝ) ^ (qs l)))
    (hosc : ∀ j l, 0 < c j → 0 < c l → (q j - qs j) - (q l - qs l) ≤ D) :
    ∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (q j) ≤ 2 ^ (D + k + 1 - 1) * (c l * (2 : ℝ) ^ (q l)) := by
  intro j l hj hl
  have e : ∀ m, (2 : ℝ) ^ (q m) = (2 : ℝ) ^ (qs m) * (2 : ℝ) ^ (q m - qs m) := fun m => by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hD : (2 : ℝ) ^ (q j - qs j) ≤ 2 ^ D * (2 : ℝ) ^ (q l - qs l) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hosc j l hj hl])
  have hP : 0 < (2 : ℝ) ^ (q l - qs l) := Real.rpow_pos_of_pos two_pos _
  have hQ : 0 ≤ c l * (2 : ℝ) ^ (qs l) := (mul_pos hl (Real.rpow_pos_of_pos two_pos _)).le
  have hQj : 0 ≤ c j * (2 : ℝ) ^ (qs j) := (mul_pos hj (Real.rpow_pos_of_pos two_pos _)).le
  have e2 : D + k + 1 - 1 = D + k := by omega
  rw [e2, e j, e l, pow_add]
  calc c j * ((2 : ℝ) ^ (qs j) * (2 : ℝ) ^ (q j - qs j))
      = c j * (2 : ℝ) ^ (qs j) * (2 : ℝ) ^ (q j - qs j) := by ring
    _ ≤ c j * (2 : ℝ) ^ (qs j) * (2 ^ D * (2 : ℝ) ^ (q l - qs l)) :=
        mul_le_mul_of_nonneg_left hD hQj
    _ ≤ 2 ^ k * (c l * (2 : ℝ) ^ (qs l)) * (2 ^ D * (2 : ℝ) ^ (q l - qs l)) :=
        mul_le_mul_of_nonneg_right (hbal j l hj hl) (by positivity)
    _ = 2 ^ D * 2 ^ k * (c l * ((2 : ℝ) ^ (qs l) * (2 : ℝ) ^ (q l - qs l))) := by ring

omit [Fintype ι] in
/-- **Quality of a prediction, `+` side.** If the scaled entries of the witness `c` at `pstar`
are in ratio at most `2 ^ k` and the error `p₀ - pstar` varies by at most `D` over the support
of `c`, then `c` is a witness at `p₀` with `B = D + k + 1`. -/
theorem plusWitnessAt_of_balanced {C : Submodule ℝ (ι → ℝ)} {c : ι → ℝ} (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) {i : ι} (hi : 0 < c i) (pstar p₀ : ι → ℝ) (k D : ℕ)
    (hbal : ∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (-pstar j) ≤ 2 ^ k * (c l * (2 : ℝ) ^ (-pstar l)))
    (hosc : ∀ j l, 0 < c j → 0 < c l → (p₀ j - pstar j) - (p₀ l - pstar l) ≤ D) :
    PlusWitnessAt C p₀ (D + k + 1) i :=
  ⟨c, hC, hc, hi, ratio_of_balanced (fun j => -p₀ j) (fun j => -pstar j) k D hbal
    (fun j l hj hl => by linarith [hosc l j hl hj])⟩

/-- **Quality of a prediction, `-` side.** The same for `u ∈ orth C` and the scaled entries
`u j * 2 ^ (pstar j)`. -/
theorem minusWitnessAt_of_balanced {C : Submodule ℝ (ι → ℝ)} {u : ι → ℝ} (hU : u ∈ orth C)
    (hu : ∀ j, 0 ≤ u j) {i : ι} (hi : 0 < u i) (pstar p₀ : ι → ℝ) (k D : ℕ)
    (hbal : ∀ j l, 0 < u j → 0 < u l →
      u j * (2 : ℝ) ^ (pstar j) ≤ 2 ^ k * (u l * (2 : ℝ) ^ (pstar l)))
    (hosc : ∀ j l, 0 < u j → 0 < u l → (p₀ j - pstar j) - (p₀ l - pstar l) ≤ D) :
    MinusWitnessAt C p₀ (D + k + 1) i :=
  ⟨u, hU, hu, hi, ratio_of_balanced p₀ pstar k D hbal hosc⟩

omit [Fintype ι] in
/-- A sup-norm error `E` on the support varies by at most `2E`. -/
theorem osc_le_of_abs_le {c : ι → ℝ} {pstar p₀ : ι → ℝ} {E : ℕ}
    (hE : ∀ j, 0 < c j → |p₀ j - pstar j| ≤ E) :
    ∀ j l, 0 < c j → 0 < c l → (p₀ j - pstar j) - (p₀ l - pstar l) ≤ ((2 * E : ℕ) : ℝ) := by
  intro j l hj hl
  have h1 := (abs_le.1 (hE j hj)).2
  have h2 := (abs_le.1 (hE l hl)).1
  push_cast
  linarith

omit [Fintype ι] in
/-- **Prediction within `E`, `+` side: `B = 2E + k + 1`.** If the scaled entries of `c` at
`pstar` are in ratio at most `2 ^ k` and `|p₀ j - pstar j| ≤ E` on the support of `c`, then
`c` is a witness at `p₀` with `B = 2E + k + 1`; `sides_of_ideal_walk_from` then uses
`4E + 2k + 2` queries. -/
theorem plusWitnessAt_of_near {C : Submodule ℝ (ι → ℝ)} {c : ι → ℝ} (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) {i : ι} (hi : 0 < c i) (pstar p₀ : ι → ℝ) (k E : ℕ)
    (hbal : ∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (-pstar j) ≤ 2 ^ k * (c l * (2 : ℝ) ^ (-pstar l)))
    (hE : ∀ j, 0 < c j → |p₀ j - pstar j| ≤ E) :
    PlusWitnessAt C p₀ (2 * E + k + 1) i :=
  plusWitnessAt_of_balanced hC hc hi pstar p₀ k (2 * E) hbal (osc_le_of_abs_le hE)

/-- **Prediction within `E`, `-` side: `B = 2E + k + 1`.** -/
theorem minusWitnessAt_of_near {C : Submodule ℝ (ι → ℝ)} {u : ι → ℝ} (hU : u ∈ orth C)
    (hu : ∀ j, 0 ≤ u j) {i : ι} (hi : 0 < u i) (pstar p₀ : ι → ℝ) (k E : ℕ)
    (hbal : ∀ j l, 0 < u j → 0 < u l →
      u j * (2 : ℝ) ^ (pstar j) ≤ 2 ^ k * (u l * (2 : ℝ) ^ (pstar l)))
    (hE : ∀ j, 0 < u j → |p₀ j - pstar j| ≤ E) :
    MinusWitnessAt C p₀ (2 * E + k + 1) i :=
  minusWitnessAt_of_balanced hU hu hi pstar p₀ k (2 * E) hbal (osc_le_of_abs_le hE)

omit [Fintype ι] in
/-- The floored demands balance the witness within a factor two (`k = 1`): if
`pstar j = ⌊log₂ (c j)⌋ + b` on the support of `c`, the scaled entries `c j * 2 ^ (-pstar j)`
on the support are in ratio at most `2 ^ 1`. -/
theorem balanced_of_floor_demands {c : ι → ℝ} (b : ℤ) (pstar : ι → ℝ)
    (hstar : ∀ j, 0 < c j → pstar j = ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ)) :
    ∀ j l, 0 < c j → 0 < c l →
      c j * (2 : ℝ) ^ (-pstar j) ≤ 2 ^ 1 * (c l * (2 : ℝ) ^ (-pstar l)) := by
  intro j l hj hl
  have h1 := scaled_lt_of_demand_le hj (hstar j hj).ge
  have h2 := scaled_ge_of_le_demand_add (x := c l) (q := pstar l) (D := 0) (b := b) hl
    (by linarith [hstar l hl])
  have e : (2 : ℝ) ^ (1 - (b : ℝ)) = 2 ^ 1 * (2 : ℝ) ^ (-(b : ℝ) - 0) := by
    rw [sub_zero, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, pow_one]
  rw [e] at h1
  nlinarith

/-! ### The factor two is needed -/

open SidesExample

/-- The prediction `(E, -E)`. -/
noncomputable def skewStart (E : ℕ) : Fin 2 → ℝ := ![(E : ℝ), -(E : ℝ)]

theorem skewStart_int (E : ℕ) (i : Fin 2) : ∃ k : ℤ, skewStart E i = k := by
  fin_cases i
  · exact ⟨E, by simp [skewStart]⟩
  · exact ⟨-E, by simp [skewStart]⟩

theorem skewStart_near (E : ℕ) (i : Fin 2) : |skewStart E i - 0| ≤ E := by
  fin_cases i <;> simp [skewStart]

/-- **The theorem applies to the example with `B = 2E + 1`.** On `C = span {(1, 1)}` the
witness `(1, 1)` is perfectly balanced at `pstar = 0` (`k = 0`), and the prediction `(E, -E)`
is within `E` of it: both coordinates have a `+` witness at `(E, -E)` with `B = 2E + 1`. -/
theorem plusWitnessAt_span_one (E : ℕ) (i : Fin 2) :
    PlusWitnessAt (line 1) (skewStart E) (2 * E + 0 + 1) i :=
  plusWitnessAt_of_near (vec_mem_line 1) (vec_nonneg one_pos) (vec_pos one_pos i)
    (fun _ => 0) (skewStart E) 0 E
    (fun j l _ _ => by fin_cases j <;> fin_cases l <;> simp [vec])
    (fun j _ => skewStart_near E j)

/-- **`B ≤ E + O(1)` is false for the side decision.** On `C = span {(1, 1)}`, with the
integral prediction `p₀ = (E, -E)`, within `E` of the prices `0` that balance the witness
`(1, 1)` exactly: for every `B` with `B + 1 ≤ 2E` there are labels, ideal at **every** step of
the half-step walk from `p₀`, such that after `2B` steps `x 0 ≤ p₀ 0`, although coordinate `0`
is on the `+` side (and has a `+` witness at `p₀` with `B = 2E + 1`,
`plusWitnessAt_span_one`). -/
theorem prediction_needs_two_E (E B : ℕ) (hB : B + 1 ≤ 2 * E) :
    (∀ i, ∃ k : ℤ, skewStart E i = k) ∧ (∀ i, |skewStart E i - 0| ≤ E) ∧
    PlusSide (line 1) 0 ∧
    ∃ z : ℕ → Fin 2 → Bool,
      (∀ n, IdealLabel (line 1) (halfRun z (skewStart E) n) (z n)) ∧
      halfRun z (skewStart E) (2 * B) 0 ≤ skewStart E 0 := by
  refine ⟨skewStart_int E, skewStart_near E, plusSide_line one_pos 0, lab (2 * E - 1), ?_, ?_⟩
  · refine lab_ideal one_pos (2 * E - 1) _ (fun n hn => ?_)
    have h1 : (n : ℝ) + skewStart E 1 - skewStart E 0 ≤ -2 := by
      have h2 : (n : ℝ) + 2 ≤ 2 * (E : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * E)
      simp only [skewStart, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have h3 : (2 : ℝ) ^ ((n : ℝ) + skewStart E 1 - skewStart E 0) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h1
    have h4 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg two_pos.le]; norm_num
    rw [h4] at h3
    linarith
  · by_cases h : 2 * B ≤ 2 * E - 1
    · rw [halfRun_lab_zero_early _ _ _ h]
      have : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_le.1 h).le
      have hkm : k ≤ 2 * E - 1 := by omega
      have hkm' : (k : ℝ) ≤ ((2 * E - 1 : ℕ) : ℝ) := by exact_mod_cast hkm
      rw [hk, halfRun_lab_zero_late]
      linarith

end SPLP
