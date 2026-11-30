import Mathlib
import SPLP.DiffConstraints

/-!
# Difference constraints with several constraints on one pair

`diff_feasible_of_type` (in `SPLP/DiffConstraints.lean`) is stated for one constraint
`p i - p j ≤ w i j` per ordered pair. The system of the preprint's Section 4.3 has several
constraints on the same pair of unknowns. `diffFamily_feasible_of_type` is the same transfer
statement for a finite family of constraints `p (a k) - p (b k) ≤ F k (data)`, `k : κ`, with
integer affine forms `F k` of 1-norm at most `A`: feasibility at data `g` passes to any data
`f` on which every integer form of 1-norm at most `card ι * A` that is nonnegative at `g` is
nonnegative. The bound does not depend on the number of constraints.

Also here: `evalForm` and `normForm` of sums and of forms with one nonzero coefficient.
-/

namespace SPLP

variable {m : Type*} [Fintype m]

theorem evalForm_add (y : m → ℝ) (F G : Option m → ℤ) :
    evalForm y (F + G) = evalForm y F + evalForm y G := by
  simp only [evalForm, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem evalForm_zero (y : m → ℝ) : evalForm y (0 : Option m → ℤ) = 0 := by
  simp [evalForm]

theorem normForm_add_le (F G : Option m → ℤ) : normForm (F + G) ≤ normForm F + normForm G := by
  simp only [normForm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun o _ => Int.natAbs_add_le _ _)

theorem normForm_zero : normForm (0 : Option m → ℤ) = 0 := by
  simp [normForm]

variable [DecidableEq m]

theorem normForm_single (o : Option m) (c : ℤ) : normForm (Pi.single o c) = c.natAbs := by
  unfold normForm
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'
    simp [Pi.single_eq_of_ne ho']
  · intro h; exact absurd (Finset.mem_univ o) h

theorem evalForm_single_none (y : m → ℝ) (c : ℤ) :
    evalForm y (Pi.single (none : Option m) c) = c := by
  simp [evalForm]

theorem evalForm_single_some (y : m → ℝ) (u : m) (c : ℤ) :
    evalForm y (Pi.single (some u) c) = c * y u := by
  unfold evalForm
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'
    have : (some u' : Option m) ≠ some u := fun h => hu' (Option.some.inj h)
    simp [Pi.single_eq_of_ne this]
  · intro h; exact absurd (Finset.mem_univ u) h

omit [DecidableEq m] in
/-- **Transfer for a family of difference constraints.** -/
theorem diffFamily_feasible_of_type {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a b : κ → ι) (F : κ → Option m → ℤ) (A : ℕ) (hF : ∀ k, normForm (F k) ≤ A)
    (f g : m → ℝ)
    (htype : ∀ G : Option m → ℤ, normForm G ≤ Fintype.card ι * A →
      0 ≤ evalForm g G → 0 ≤ evalForm f G)
    (hg : ∃ p : ι → ℝ, ∀ k, p (a k) - p (b k) ≤ evalForm g (F k)) :
    ∃ p : ι → ℝ, ∀ k, p (a k) - p (b k) ≤ evalForm f (F k) := by
  classical
  -- on each pair, the constraint that is tightest at `f`
  have hsel : ∀ i j : ι, ∃ G : Option m → ℤ, normForm G ≤ A ∧
      (∀ k, a k = i → b k = j → evalForm f G ≤ evalForm f (F k)) ∧
      ((∃ k, a k = i ∧ b k = j) → ∃ k, a k = i ∧ b k = j ∧ G = F k) := by
    intro i j
    by_cases hne : (Finset.univ.filter fun k => a k = i ∧ b k = j).Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image _ (fun k => evalForm f (F k)) hne
      rw [Finset.mem_filter] at hk₀
      exact ⟨F k₀, hF k₀, fun k hka hkb => hmin k (by simp [hka, hkb]),
        fun _ => ⟨k₀, hk₀.2.1, hk₀.2.2, rfl⟩⟩
    · refine ⟨0, by simp [normForm_zero], fun k hka hkb => ?_, fun ⟨k, hka, hkb⟩ => ?_⟩
      · exact absurd ⟨k, by simp [hka, hkb]⟩ hne
      · exact absurd ⟨k, by simp [hka, hkb]⟩ hne
  choose F' h1 h2 h3 using hsel
  obtain ⟨p, hp⟩ := hg
  have key := diff_feasible_of_type (Finset.univ.image fun k => (a k, b k)) F' A
    (fun e _ => h1 e.1 e.2) f g htype
    ⟨p, by
      rintro ⟨i, j⟩ he
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 he
      rw [Prod.mk.injEq] at hk
      obtain ⟨k', hka, hkb, hG⟩ := h3 i j ⟨k, hk.1, hk.2⟩
      show p i - p j ≤ evalForm g (F' i j)
      rw [hG, ← hka, ← hkb]
      exact hp k'⟩
  obtain ⟨q, hq⟩ := key
  refine ⟨q, fun k => ?_⟩
  have := hq (a k, b k) (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
  exact this.trans (h2 (a k) (b k) k rfl rfl)

end SPLP
