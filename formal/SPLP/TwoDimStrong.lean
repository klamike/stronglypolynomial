import Mathlib
import SPLP.TwoDimLabels

/-!
# Two coordinates: the full content of one answer at a point of the rotated grid

Preparation for `SPLP/TwoDimFast.lean`. Notation as in `SPLP/TwoDimLabels.lean`: a full
hypothesis on two coordinates with integer demands `l₀ = d (0, +)`, `b₀ = d (0, -)`,
`l₁ = d (1, +)`, `b₁ = d (1, -)`, infeasible when `l₀ + b₀ > 0` or `l₁ + b₁ > 0`; labels are
judged with the weak convention.

`TwoDim.rot_step` keeps one inequality of each answer. `TwoDim.rot_step_strong` keeps two: at
a point with `p 0 + p 1 = σ` and `p 0 - p 1 = δ`, the slot that carries the right label and
lies strictly above every wrongly labelled slot is one of two slots, and each of them lies
above both wrongly labelled slots. For the answer `(+, +)` this reads

`(σ < l₀ - b₁ ∧ σ + δ < l₀ - b₀) ∨ (σ < l₁ - b₀ ∧ σ - δ < l₁ - b₁)`,

and similarly for the other three answers. The second inequality of each pair is what
`rot_step` drops; it locates the hypothesis on the side of the query point.
-/

namespace SPLP

namespace TwoDim

/-- **One answer, both inequalities.** At a point with `p 0 + p 1 = σ` and `p 0 - p 1 = δ`,
an answer that agrees with an infeasible full hypothesis `d` gives, according to the two
labels, one of two pairs of strict inequalities between `σ`, `δ` and the integers `l₀ - b₁`,
`l₁ - b₀`, `l₀ - l₁`, `b₁ - b₀`, `l₀ - b₀`, `l₁ - b₁`. -/
theorem rot_step_strong (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    {p : Fin 2 → ℝ} {z : Fin 2 → Bool} (σ δ : ℤ) (hσ : p 0 + p 1 = σ) (hδ : p 0 - p 1 = δ)
    (h : Cons d p z) :
    (z 0 = true → z 1 = true →
      (σ < d (0, true) - d (1, false) ∧ σ + δ < d (0, true) - d (0, false)) ∨
        (σ < d (1, true) - d (0, false) ∧ σ - δ < d (1, true) - d (1, false))) ∧
    (z 0 = false → z 1 = false →
      (d (1, true) - d (0, false) < σ ∧ d (0, true) - d (0, false) < σ + δ) ∨
        (d (0, true) - d (1, false) < σ ∧ d (1, true) - d (1, false) < σ - δ)) ∧
    (z 0 = true → z 1 = false →
      (δ < d (0, true) - d (1, true) ∧ σ + δ < d (0, true) - d (0, false)) ∨
        (δ < d (1, false) - d (0, false) ∧ d (1, true) - d (1, false) < σ - δ)) ∧
    (z 0 = false → z 1 = true →
      (d (1, false) - d (0, false) < δ ∧ d (0, true) - d (0, false) < σ + δ) ∨
        (d (0, true) - d (1, true) < δ ∧ σ - δ < d (1, true) - d (1, false))) := by
  obtain ⟨⟨i, b⟩, -, hz, -, hw⟩ := Hyp.exists_right_above_wrong h (exists_pos d hinf p)
  have W : ∀ (j : Fin 2) (c : Bool), z j ≠ c →
      (d (j, c) : ℝ) - (if c then p j else -p j) < (d (i, b) : ℝ) - (if b then p i else -p i) := by
    intro j c hjc
    have := hw (j, c) (Finset.mem_univ _) hjc
    rwa [surplus_full, surplus_full] at this
  have e1 : (σ : ℝ) = p 0 + p 1 := hσ.symm
  have e2 : (δ : ℝ) = p 0 - p 1 := hδ.symm
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · -- labels `+`, `+`: the wrongly labelled slots are `(0, -)` and `(1, -)`
    have w0 := W 0 false (by simp [h0])
    have w1 := W 1 false (by simp [h1])
    simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
    rcases fin2_cases i with rfl | rfl <;> cases b
    · exact absurd hz (by simp [h0])
    · left
      simp only [↓reduceIte] at w0 w1
      have a1 : (σ : ℝ) < ((d (0, true) - d (1, false) : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((σ + δ : ℤ) : ℝ) < ((d (0, true) - d (0, false) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · exact absurd hz (by simp [h1])
    · right
      simp only [↓reduceIte] at w0 w1
      have a1 : (σ : ℝ) < ((d (1, true) - d (0, false) : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((σ - δ : ℤ) : ℝ) < ((d (1, true) - d (1, false) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  · -- labels `-`, `-`: the wrongly labelled slots are `(0, +)` and `(1, +)`
    have w0 := W 0 true (by simp [h0])
    have w1 := W 1 true (by simp [h1])
    simp only [↓reduceIte] at w0 w1
    rcases fin2_cases i with rfl | rfl <;> cases b
    · left
      simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
      have a1 : ((d (1, true) - d (0, false) : ℤ) : ℝ) < σ := by push_cast; linarith
      have a2 : ((d (0, true) - d (0, false) : ℤ) : ℝ) < ((σ + δ : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · exact absurd hz (by simp [h0])
    · right
      simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
      have a1 : ((d (0, true) - d (1, false) : ℤ) : ℝ) < σ := by push_cast; linarith
      have a2 : ((d (1, true) - d (1, false) : ℤ) : ℝ) < ((σ - δ : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · exact absurd hz (by simp [h1])
  · -- labels `+`, `-`: the wrongly labelled slots are `(0, -)` and `(1, +)`
    have w0 := W 0 false (by simp [h0])
    have w1 := W 1 true (by simp [h1])
    simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
    rcases fin2_cases i with rfl | rfl <;> cases b
    · exact absurd hz (by simp [h0])
    · left
      simp only [↓reduceIte] at w0 w1
      have a1 : (δ : ℝ) < ((d (0, true) - d (1, true) : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((σ + δ : ℤ) : ℝ) < ((d (0, true) - d (0, false) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · right
      simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
      have a1 : (δ : ℝ) < ((d (1, false) - d (0, false) : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((d (1, true) - d (1, false) : ℤ) : ℝ) < ((σ - δ : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · exact absurd hz (by simp [h1])
  · -- labels `-`, `+`: the wrongly labelled slots are `(0, +)` and `(1, -)`
    have w0 := W 0 true (by simp [h0])
    have w1 := W 1 false (by simp [h1])
    simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
    rcases fin2_cases i with rfl | rfl <;> cases b
    · left
      simp only [Bool.false_eq_true, ↓reduceIte] at w0 w1
      have a1 : ((d (1, false) - d (0, false) : ℤ) : ℝ) < δ := by push_cast; linarith
      have a2 : ((d (0, true) - d (0, false) : ℤ) : ℝ) < ((σ + δ : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · exact absurd hz (by simp [h0])
    · exact absurd hz (by simp [h1])
    · right
      simp only [↓reduceIte] at w0 w1
      have a1 : ((d (0, true) - d (1, true) : ℤ) : ℝ) < δ := by push_cast; linarith
      have a2 : ((σ - δ : ℤ) : ℝ) < ((d (1, true) - d (1, false) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩

end TwoDim

end SPLP
