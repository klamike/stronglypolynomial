import SPLP.SidesWalk

/-!
# A two-coordinate example: the line spanned by `(t, 1)`

The examples of `SPLP/SidesTol.lean` (a side that the walk does not decide) and of
`SPLP/SidesFrom.lean` (a prediction within `E` of balanced prices that needs about `4E`
queries) are the same computation. It is done once here.

`line t` is the span of `vec t = (t, 1)` in `Fin 2 → ℝ`, for `t > 0`. Both coordinates are on
the `+` side (`plusSide_line`), no coordinate is ever visible on the `-` side
(`not_visMinus_line`), and coordinate `0` is visible at prices `p` only if
`1 ≤ 2 t 2 ^ (p 1 - p 0)` (`visPlus_line_zero`).

`lab m` is the label sequence `(-, +)` at the steps before `m` and `(+, +)` from step `m` on.
`lab_ideal`: if coordinate `0` is invisible at the first `m` points of the half-step walk from
`q`, which is the condition `2 t 2 ^ (n + q 1 - q 0) < 1` for `n < m`, then `lab m` is ideal at
**every** step of that walk. The walk itself is computed in `halfRun_lab_one`,
`halfRun_lab_zero_early` and `halfRun_lab_zero_late`: coordinate `0` first falls for `m`
half-steps and then rises.
-/

namespace SPLP

namespace SidesExample

/-- The vector `(t, 1)`. -/
noncomputable def vec (t : ℝ) : Fin 2 → ℝ := ![t, 1]

/-- The line spanned by `(t, 1)`. -/
noncomputable def line (t : ℝ) : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {vec t}

theorem vec_mem_line (t : ℝ) : vec t ∈ line t := Submodule.subset_span rfl

theorem vec_nonneg {t : ℝ} (ht : 0 < t) (j : Fin 2) : 0 ≤ vec t j := by
  fin_cases j <;> simp [vec, ht.le]

theorem vec_pos {t : ℝ} (ht : 0 < t) (j : Fin 2) : 0 < vec t j := by
  fin_cases j <;> simp [vec, ht]

/-- Both coordinates of the line are on the `+` side. -/
theorem plusSide_line {t : ℝ} (ht : 0 < t) (i : Fin 2) : PlusSide (line t) i :=
  ⟨vec t, vec_mem_line t, vec_nonneg ht, vec_pos ht i⟩

/-- No coordinate of the line is visible on the `-` side, at any prices. -/
theorem not_visMinus_line {t : ℝ} (ht : 0 < t) (p : Fin 2 → ℝ) (i : Fin 2) :
    ¬ VisMinus (line t) p i :=
  fun h => not_plusSide_and_minusSide _ i ⟨plusSide_line ht i, h.minusSide⟩

/-- Coordinate `0` of the line is visible at prices `p` only if `1 ≤ 2 t 2 ^ (p 1 - p 0)`. -/
theorem visPlus_line_zero {t : ℝ} (ht : 0 < t) {p : Fin 2 → ℝ} (h : VisPlus (line t) p 0) :
    1 ≤ 2 * t * (2 : ℝ) ^ (p 1 - p 0) := by
  obtain ⟨c, hC, -, hpos, hv⟩ := h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hC
  have h1 := hv 1
  have e0 : (a • vec t) 0 = a * t := by simp [vec]
  have e1 : (a • vec t) 1 = a := by simp [vec]
  rw [e0] at hpos h1
  rw [e1] at h1
  have hP0 : 0 < (2 : ℝ) ^ (-p 0) := Real.rpow_pos_of_pos two_pos _
  have hP1 : 0 < (2 : ℝ) ^ (p 1) := Real.rpow_pos_of_pos two_pos _
  have ha : 0 < a := by
    have h2 : 0 < a * t := pos_of_mul_pos_left hpos hP0.le
    exact pos_of_mul_pos_left h2 ht.le
  have e : (2 : ℝ) ^ (p 1 - p 0) = (2 : ℝ) ^ (p 1) * (2 : ℝ) ^ (-p 0) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos]
  have e' : (2 : ℝ) ^ (-p 1) * (2 : ℝ) ^ (p 1) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  have h2 : a * (2 : ℝ) ^ (-p 1) * (2 : ℝ) ^ (p 1)
      ≤ 2 * (a * t * (2 : ℝ) ^ (-p 0)) * (2 : ℝ) ^ (p 1) :=
    mul_le_mul_of_nonneg_right h1 hP1.le
  have h3 : a * 1 ≤ a * (2 * t * (2 : ℝ) ^ (p 1 - p 0)) := by
    rw [e]
    calc a * 1 = a * ((2 : ℝ) ^ (-p 1) * (2 : ℝ) ^ (p 1)) := by rw [e']
      _ = a * (2 : ℝ) ^ (-p 1) * (2 : ℝ) ^ (p 1) := by ring
      _ ≤ 2 * (a * t * (2 : ℝ) ^ (-p 0)) * (2 : ℝ) ^ (p 1) := h2
      _ = a * (2 * t * ((2 : ℝ) ^ (p 1) * (2 : ℝ) ^ (-p 0))) := by ring
  exact le_of_mul_le_mul_left h3 ha

/-- The labels `(-, +)` at the steps before `m` and `(+, +)` from step `m` on. -/
def lab (m : ℕ) : ℕ → Fin 2 → Bool := fun n => ![decide (m ≤ n), true]

theorem lab_one (m n : ℕ) : lab m n 1 = true := by simp [lab]

theorem lab_zero_early {m n : ℕ} (h : n < m) : lab m n 0 = false := by
  simp [lab, h]

theorem lab_zero_late {m n : ℕ} (h : m ≤ n) : lab m n 0 = true := by
  simp [lab, h]

/-- Coordinate `1` rises by `1/2` at every step. -/
theorem halfRun_lab_one (m : ℕ) (q : Fin 2 → ℝ) (n : ℕ) :
    halfRun (lab m) q n 1 = q 1 + (n : ℝ) / 2 := by
  induction n with
  | zero => simp [halfRun]
  | succ n ih =>
    rw [halfRun_succ_apply, ih, lab_one]
    simp only [sgn, ite_true]
    push_cast
    ring

/-- Coordinate `0` falls by `1/2` at each of the first `m` steps. -/
theorem halfRun_lab_zero_early (m : ℕ) (q : Fin 2 → ℝ) :
    ∀ n, n ≤ m → halfRun (lab m) q n 0 = q 0 - (n : ℝ) / 2 := by
  intro n
  induction n with
  | zero => intro _; simp [halfRun]
  | succ n ih =>
    intro hn
    have hlt : n < m := hn
    rw [halfRun_succ_apply, ih hlt.le, lab_zero_early hlt]
    simp only [sgn, Bool.false_eq_true, ite_false]
    push_cast
    ring

/-- Coordinate `0` rises by `1/2` at every step from step `m` on. -/
theorem halfRun_lab_zero_late (m : ℕ) (q : Fin 2 → ℝ) (k : ℕ) :
    halfRun (lab m) q (m + k) 0 = q 0 - (m : ℝ) / 2 + (k : ℝ) / 2 := by
  induction k with
  | zero => simp [halfRun_lab_zero_early m q m le_rfl]
  | succ k ih =>
    rw [← add_assoc, halfRun_succ_apply, ih, lab_zero_late (Nat.le_add_right m k)]
    simp only [sgn, ite_true]
    push_cast
    ring

/-- **The labels `lab m` are ideal along their own walk** from `q`, at every step, as soon as
coordinate `0` is invisible at the first `m` points: `2 t 2 ^ (n + q 1 - q 0) < 1` for
`n < m`. -/
theorem lab_ideal {t : ℝ} (ht : 0 < t) (m : ℕ) (q : Fin 2 → ℝ)
    (hinv : ∀ n : ℕ, n < m → 2 * t * (2 : ℝ) ^ ((n : ℝ) + q 1 - q 0) < 1) (n : ℕ) :
    IdealLabel (line t) (halfRun (lab m) q n) (lab m n) := by
  intro i
  refine ⟨fun hv => ?_, fun hv => absurd hv (not_visMinus_line ht _ i)⟩
  fin_cases i
  · by_cases hmn : m ≤ n
    · exact lab_zero_late hmn
    · have hlt : n < m := not_le.1 hmn
      have h1 := visPlus_line_zero ht hv
      rw [halfRun_lab_one, halfRun_lab_zero_early m q n hlt.le] at h1
      have h2 := hinv n hlt
      have e : q 1 + (n : ℝ) / 2 - (q 0 - (n : ℝ) / 2) = (n : ℝ) + q 1 - q 0 := by ring
      rw [e] at h1
      linarith
  · exact lab_one m n

end SidesExample

end SPLP
