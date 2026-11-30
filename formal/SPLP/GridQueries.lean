import Mathlib
import SPLP.BoxSurvive

/-!
# Queries on the half-integer grid suffice for the adversary

The pinned family of `SPLP/BoxSurvive.lean`: centres `l + θ` with `l` an integer vector, an
answer only has to be right in the coordinates farthest from the centre
(`DimLogLower.Points`). Exhaustive searches of this game use queries whose coordinates lie on
the grid `θ + ½ ℤ` (the centres and the midpoints between neighbouring centres). This file
shows that nothing is lost on the adversary's side:

* `MidLower.gridRound x`: `x` itself if `2 x` is an odd integer, otherwise the integer nearest
  to `x`.
* `MidLower.points_gridRound`: an answer that is right, in the farthest coordinates of a centre
  `l + θ`, at the query rounded to the grid coordinate by coordinate, is right at the query
  itself. (Rounding only creates ties among the distances to integer points and never changes
  the side of a point that stays at a positive distance.)
* `MidLower.survives_succ_grid`: the one-query rule `MidLower.survives_succ` with the
  hypothesis required only for queries on the grid.

So a set of centres survives `q` queries as soon as it does against queries on the grid; the
converse is trivial. (That the two values agree was an observation of the searches; with this
file the adversary's half is a theorem. No exact value is derived here.)
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

open DimLogLower

/-- Rounding to the grid `½ ℤ`: a point at distance exactly `1/2` from the nearest integer
stays; every other point moves to the nearest integer. -/
noncomputable def gridRound (x : ℝ) : ℝ := if |x - round x| = 1 / 2 then x else (round x : ℝ)

/-- `gridRound x` lies on the grid `½ ℤ`. -/
theorem gridRound_mem (x : ℝ) : ∃ m : ℤ, 2 * gridRound x = m := by
  unfold gridRound
  by_cases h : |x - round x| = 1 / 2
  · rw [ite_eq_left h]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with e | e
    · exact ⟨2 * round x + 1, by push_cast; linarith⟩
    · exact ⟨2 * round x - 1, by push_cast; linarith⟩
  · rw [ite_eq_right h]
    exact ⟨2 * round x, by push_cast; ring⟩

/-- Twice the distance from an integer `l` to `gridRound x` is an integer `E`; either the point
did not move, or `E` is even and differs from twice the distance to `x` by less than one. -/
theorem gridRound_dist (x : ℝ) (l : ℤ) :
    ∃ E : ℤ, 2 * |(l : ℝ) - gridRound x| = E ∧
      (gridRound x = x ∨ (Even E ∧ |2 * |(l : ℝ) - x| - E| < 1)) := by
  unfold gridRound
  by_cases h : |x - round x| = 1 / 2
  · rw [ite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * x = m := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with e | e
      · exact ⟨2 * round x + 1, by push_cast; linarith⟩
      · exact ⟨2 * round x - 1, by push_cast; linarith⟩
    refine ⟨|2 * l - m|, ?_, Or.inl rfl⟩
    push_cast
    rw [← hm, show 2 * (l : ℝ) - 2 * x = 2 * ((l : ℝ) - x) by ring, abs_mul]
    norm_num
  · rw [ite_eq_right h]
    have hlt : |x - round x| < 1 / 2 := lt_of_le_of_ne (abs_sub_round x) h
    refine ⟨2 * |l - round x|, by push_cast; ring, Or.inr ⟨even_two_mul _, ?_⟩⟩
    push_cast
    have h1 : |(|(l : ℝ) - x| - |(l : ℝ) - round x|)|
        ≤ |((l : ℝ) - x) - ((l : ℝ) - round x)| := abs_abs_sub_abs_le_abs_sub _ _
    have h2 : ((l : ℝ) - x) - ((l : ℝ) - round x) = -(x - round x) := by ring
    rw [h2, abs_neg] at h1
    have h3 : 2 * |(l : ℝ) - x| - 2 * |(l : ℝ) - round x|
        = 2 * (|(l : ℝ) - x| - |(l : ℝ) - round x|) := by ring
    rw [h3, abs_mul, abs_two]
    linarith

/-- Rounding to the grid does not move a point across an integer. -/
theorem lt_of_gridRound_lt (x : ℝ) (l : ℤ) (h : gridRound x < l) : x < l := by
  unfold gridRound at h
  by_cases hx : |x - round x| = 1 / 2
  · rwa [ite_eq_left hx] at h
  · rw [ite_eq_right hx] at h
    have h1 : round x + 1 ≤ l := by exact_mod_cast h
    have h2 : ((round x + 1 : ℤ) : ℝ) ≤ l := by exact_mod_cast h1
    push_cast at h2
    have h3 := abs_le.1 (abs_sub_round x)
    linarith [h3.2]

theorem gt_of_gridRound_gt (x : ℝ) (l : ℤ) (h : (l : ℝ) < gridRound x) : (l : ℝ) < x := by
  unfold gridRound at h
  by_cases hx : |x - round x| = 1 / 2
  · rwa [ite_eq_left hx] at h
  · rw [ite_eq_right hx] at h
    have h1 : l + 1 ≤ round x := by exact_mod_cast h
    have h2 : ((l + 1 : ℤ) : ℝ) ≤ round x := by exact_mod_cast h1
    push_cast at h2
    have h3 := abs_le.1 (abs_sub_round x)
    linarith [h3.1]

/-- **Rounding the query to the grid.** If the answer `z` is right, in the farthest coordinates
of the centre `l + θ`, at the query rounded coordinate by coordinate to the grid `θ + ½ ℤ`, it
is right at the query `p` itself. -/
theorem points_gridRound (θ : ℝ) (l : ι → ℤ) (p : ι → ℝ) (z : ι → Bool)
    (h : Points (fun i => (l i : ℝ) + θ) (fun i => θ + gridRound (p i - θ)) z) :
    Points (fun i => (l i : ℝ) + θ) p z := by
  intro i hi
  -- a farthest coordinate stays farthest after rounding
  have hmax : IsMax (fun i => (l i : ℝ) + θ) (fun i => θ + gridRound (p i - θ)) i := by
    intro j
    have hji : |(l j : ℝ) - (p j - θ)| ≤ |(l i : ℝ) - (p i - θ)| := by
      have := hi j
      simp only at this
      rwa [show (l j : ℝ) + θ - p j = (l j : ℝ) - (p j - θ) by ring,
        show (l i : ℝ) + θ - p i = (l i : ℝ) - (p i - θ) by ring] at this
    show |(l j : ℝ) + θ - (θ + gridRound (p j - θ))| ≤ |(l i : ℝ) + θ - (θ + gridRound (p i - θ))|
    rw [show (l j : ℝ) + θ - (θ + gridRound (p j - θ)) = (l j : ℝ) - gridRound (p j - θ) by ring,
      show (l i : ℝ) + θ - (θ + gridRound (p i - θ)) = (l i : ℝ) - gridRound (p i - θ) by ring]
    obtain ⟨Ei, hEi, hi'⟩ := gridRound_dist (p i - θ) (l i)
    obtain ⟨Ej, hEj, hj'⟩ := gridRound_dist (p j - θ) (l j)
    suffices hE : Ej ≤ Ei by
      have : (Ej : ℝ) ≤ Ei := by exact_mod_cast hE
      linarith
    rcases hi' with ei | ⟨evi, bi⟩ <;> rcases hj' with ej | ⟨evj, bj⟩
    · rw [ei] at hEi
      rw [ej] at hEj
      have : (Ej : ℝ) ≤ Ei := by linarith
      exact_mod_cast this
    · rw [ei] at hEi
      have b := abs_lt.1 bj
      have : (Ej : ℝ) < Ei + 1 := by linarith [b.1]
      have : Ej < Ei + 1 := by exact_mod_cast this
      omega
    · rw [ej] at hEj
      have b := abs_lt.1 bi
      have : (Ej : ℝ) < Ei + 1 := by linarith [b.2]
      have : Ej < Ei + 1 := by exact_mod_cast this
      omega
    · have b := abs_lt.1 bi
      have b' := abs_lt.1 bj
      have : (Ej : ℝ) < Ei + 2 := by linarith [b.2, b'.1]
      have : Ej < Ei + 2 := by exact_mod_cast this
      obtain ⟨a, ha⟩ := evi
      obtain ⟨a', ha'⟩ := evj
      omega
  rcases h i hmax with ⟨hz, hlt⟩ | ⟨hz, hlt⟩
  · left
    refine ⟨hz, ?_⟩
    have h1 : gridRound (p i - θ) < l i := by linarith
    have := lt_of_gridRound_lt _ _ h1
    linarith
  · right
    refine ⟨hz, ?_⟩
    have h1 : (l i : ℝ) < gridRound (p i - θ) := by linarith
    have := gt_of_gridRound_gt _ _ h1
    linarith

/-- **The one-query rule on the grid.** `L` survives `q + 1` queries if for every query `p` on
the grid `θ + ½ ℤ` some answer `z` labels the farthest coordinates of every centre of a subset
`L'` correctly, and `L'` survives `q` queries. -/
theorem survives_succ_grid [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*} {L : Set (ι → ℤ)}
    {q : ℕ}
    (h : ∀ p : ι → ℝ, (∀ i, ∃ m : ℤ, 2 * (p i - θ) = m) →
      ∃ (z : ι → Bool) (L' : Set (ι → ℤ)), L' ⊆ L ∧ Survives θ α L' q ∧
        ∀ l ∈ L', Points (fun i => (l i : ℝ) + θ) p z) : Survives θ α L (q + 1) := by
  refine survives_succ fun p => ?_
  obtain ⟨z, L', hsub, hs, hpts⟩ := h (fun i => θ + gridRound (p i - θ)) (fun i => by
    obtain ⟨m, hm⟩ := gridRound_mem (p i - θ)
    exact ⟨m, by rw [← hm]; ring⟩)
  exact ⟨z, L', hsub, hs, fun l hl => points_gridRound θ l p z (hpts l hl)⟩

end MidLower

end SPLP
