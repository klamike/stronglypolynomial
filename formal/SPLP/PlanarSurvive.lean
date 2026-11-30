import Mathlib
import SPLP.BoxSurvive

/-!
# Two free coordinates: the walk is optimal for `2R ≤ N + 3`

`N` coordinates, integer demands in `[-R, R]`, the pinned hypotheses of `DimLogLower.pinHyp`,
the statements `MidLower.Survives` and `MidLower.BoxSurvives` of `SPLP/BoxSurvive.lean`.

With two free coordinates (all others fixed) the four answers in these two coordinates are two
questions with two sides each: for a centre `(u, v)` and a query `(p₁, p₂)`, the answer `(+, +)`
is right in the farthest coordinates if `u + v > p₁ + p₂`, the answer `(-, -)` if
`u + v < p₁ + p₂`, and `(+, -)`, `(-, +)` if `u - v > p₁ - p₂`, `u - v < p₁ - p₂`
(`MidLower.points_sum`). So the adversary may answer any query by a threshold on the sum or on
the difference of the two free coordinates.

* `MidLower.PSurv q A`: a set `A` of integer pairs survives `q` queries of this planar game.
  `MidLower.survives_of_psurv`: then the centres with these two free coordinates survive `q`
  queries; `MidLower.boxSurvives_two`: boxes with two coordinates of `w + 1` points survive
  what the square `[0, w]²` survives.
* `MidLower.psurv_square`: the square `[0, w]²` survives one query more than any set of pairs
  `(u, v)` with `u, v ≥ 0`, `u + v ≤ w - 1` (a corner; the adversary answers the first query by
  the corner farthest from it).
* `MidLower.psurv_sq_three`, `MidLower.psurv_sq_four`: the squares with 4 and 5 points per
  side survive 3 and 4 queries.
* `mid_lower_corner_intVal_misses`: for `N ≥ 2` and `2R ≤ N + 3` every decision tree of height
  at most `2R - 1` fails; `mid_exact_intVal`: so the number of queries is exactly `2R` there
  (`walk_optimal_intVal` has `2R ≤ N + 1`). The proof needs two free coordinates. For `N = 1`
  the pinned hypotheses used here cannot give `2R` when `R ≥ 2`: a binary search finds their
  centre (this remark is not formalized).
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

open DimLogLower

/-- The sign `+1` or `-1` of a label. -/
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_mul_le_abs (σ : Bool) (d : ℝ) : sg σ * d ≤ |d| := by
  cases σ
  · simpa [sg] using neg_le_abs d
  · simpa [sg] using le_abs_self d

theorem abs_eq_neg_sg (σ : Bool) (d : ℝ) (h : sg σ * d ≤ 0) : |d| = -(sg σ * d) := by
  cases σ
  · simp only [sg, Bool.false_eq_true, ite_false] at h ⊢
    rw [abs_of_nonneg (by linarith)]
    ring
  · simp only [sg, ite_true] at h ⊢
    rw [abs_of_nonpos (by linarith)]
    ring

theorem side_of_sg_pos (σ : Bool) (m p : ℝ) (h : 0 < sg σ * (m - p)) :
    (σ = true ∧ p < m) ∨ (σ = false ∧ m < p) := by
  cases σ
  · simp only [sg, Bool.false_eq_true, ite_false] at h
    exact Or.inr ⟨rfl, by linarith⟩
  · simp only [sg, ite_true] at h
    exact Or.inl ⟨rfl, by linarith⟩

theorem sg_decide_mul (x p : ℝ) : sg (decide (p < x)) * (x - p) = |x - p| := by
  by_cases h : p < x
  · simp only [sg, h, decide_true, ite_true, one_mul]
    rw [abs_of_pos (by linarith)]
  · simp only [sg, h, decide_false, Bool.false_eq_true, ite_false]
    rw [abs_of_nonpos (by linarith)]
    ring

/-- The integer vector with the values `x`, `y` in the coordinates `i₀`, `j₀` and the values
of `a` elsewhere. -/
def pt [DecidableEq ι] (a : ι → ℤ) (i₀ j₀ : ι) (x y : ℤ) : ι → ℤ :=
  fun i => if i = i₀ then x else if i = j₀ then y else a i

/-- **The two questions.** A centre with the values `x`, `y` in two coordinates and known
values elsewhere; signs `σ₁`, `σ₂`. If `σ₁ (x - p₁) + σ₂ (y - p₂) > 0`, the answer with the
labels `σ₁`, `σ₂` in the two coordinates (and the direction of the known value elsewhere) is
right in the farthest coordinates of the centre. -/
theorem points_sum [DecidableEq ι] (θ : ℝ) (a : ι → ℤ) (i₀ j₀ : ι) (hij : i₀ ≠ j₀) (x y : ℤ)
    (σ₁ σ₂ : Bool) (p : ι → ℝ)
    (h : 0 < sg σ₁ * ((x : ℝ) + θ - p i₀) + sg σ₂ * ((y : ℝ) + θ - p j₀)) :
    Points (fun i => ((pt a i₀ j₀ x y i : ℤ) : ℝ) + θ) p
      (fun i => if i = i₀ then σ₁ else if i = j₀ then σ₂ else decide (p i < (a i : ℝ) + θ)) := by
  have hji : j₀ ≠ i₀ := fun e => hij e.symm
  intro i hi
  have h1 := hi i₀
  have h2 := hi j₀
  simp only [pt, ite_true, hji, ite_false] at h1 h2
  have a1 := sg_mul_le_abs σ₁ ((x : ℝ) + θ - p i₀)
  have a2 := sg_mul_le_abs σ₂ ((y : ℝ) + θ - p j₀)
  by_cases hi1 : i = i₀
  · subst hi1
    simp only [pt, ite_true] at h2 ⊢
    refine side_of_sg_pos σ₁ _ _ ?_
    by_contra hc
    have h3 := abs_eq_neg_sg σ₁ _ (not_lt.1 hc)
    linarith
  · by_cases hi2 : i = j₀
    · subst hi2
      simp only [pt, hi1, ite_false, ite_true] at h1 ⊢
      refine side_of_sg_pos σ₂ _ _ ?_
      by_contra hc
      have h3 := abs_eq_neg_sg σ₂ _ (not_lt.1 hc)
      linarith
    · simp only [pt, hi1, hi2, ite_false] at h1 h2 ⊢
      have hne : (a i : ℝ) + θ ≠ p i := by
        intro he
        rw [he, sub_self, abs_zero] at h1 h2
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨by simp [not_lt.2 hlt.le], hlt⟩
      · exact Or.inl ⟨by simp [hgt], hgt⟩

/-- **The planar game.** `PSurv q A`: the set `A` of integer pairs survives `q` queries when
every query `(p₁, p₂)` is answered by signs `σ₁`, `σ₂` and only the pairs with
`σ₁ (u - p₁) + σ₂ (v - p₂) > 0` are kept. -/
def PSurv : ℕ → Set (ℤ × ℤ) → Prop
  | 0, A => A.Nonempty
  | q + 1, A => ∀ p₁ p₂ : ℝ, ∃ (σ₁ σ₂ : Bool) (A' : Set (ℤ × ℤ)), A' ⊆ A ∧ PSurv q A' ∧
      ∀ u v : ℤ, (u, v) ∈ A' → 0 < sg σ₁ * ((u : ℝ) - p₁) + sg σ₂ * ((v : ℝ) - p₂)

theorem PSurv.mono {q : ℕ} {A B : Set (ℤ × ℤ)} (h : PSurv q A) (hAB : A ⊆ B) : PSurv q B := by
  cases q with
  | zero => exact Set.Nonempty.mono hAB h
  | succ q =>
    intro p₁ p₂
    obtain ⟨σ₁, σ₂, A', hsub, hs, hineq⟩ := h p₁ p₂
    exact ⟨σ₁, σ₂, A', hsub.trans hAB, hs, hineq⟩

/-- Two different pairs survive one query. -/
theorem psurv_one {A : Set (ℤ × ℤ)} (u₁ v₁ u₂ v₂ : ℤ) (h₁ : (u₁, v₁) ∈ A) (h₂ : (u₂, v₂) ∈ A)
    (hne : (u₁, v₁) ≠ (u₂, v₂)) : PSurv 1 A := by
  intro p₁ p₂
  have key : ∀ u v : ℤ, (u, v) ∈ A → ¬ ((u : ℝ) = p₁ ∧ (v : ℝ) = p₂) →
      ∃ (σ₁ σ₂ : Bool) (A' : Set (ℤ × ℤ)), A' ⊆ A ∧ PSurv 0 A' ∧
        ∀ u v : ℤ, (u, v) ∈ A' → 0 < sg σ₁ * ((u : ℝ) - p₁) + sg σ₂ * ((v : ℝ) - p₂) := by
    intro u v huv hp
    refine ⟨decide (p₁ < (u : ℝ)), decide (p₂ < (v : ℝ)), {(u, v)},
      Set.singleton_subset_iff.2 huv, Set.singleton_nonempty _, ?_⟩
    intro u' v' h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h')
    rw [sg_decide_mul, sg_decide_mul]
    have n1 := abs_nonneg ((u' : ℝ) - p₁)
    have n2 := abs_nonneg ((v' : ℝ) - p₂)
    rcases lt_or_eq_of_le (add_nonneg n1 n2) with hlt | heq
    · exact hlt
    · exfalso
      apply hp
      have e1 : |(u' : ℝ) - p₁| = 0 := by linarith
      have e2 : |(v' : ℝ) - p₂| = 0 := by linarith
      exact ⟨sub_eq_zero.1 (abs_eq_zero.1 e1), sub_eq_zero.1 (abs_eq_zero.1 e2)⟩
  by_cases hp : (u₁ : ℝ) = p₁ ∧ (v₁ : ℝ) = p₂
  · refine key u₂ v₂ h₂ (fun hp2 => hne ?_)
    have e1 : (u₁ : ℝ) = u₂ := hp.1.trans hp2.1.symm
    have e2 : (v₁ : ℝ) = v₂ := hp.2.trans hp2.2.symm
    have e1' : u₁ = u₂ := by exact_mod_cast e1
    have e2' : v₁ = v₂ := by exact_mod_cast e2
    rw [e1', e2']
  · exact key u₁ v₁ h₁ hp

/-- Reflection of the square `[0, w]²` in the first coordinate (if `f₁`) and in the second
(if `f₂`). -/
def refl (f₁ f₂ : Bool) (w : ℤ) (uv : ℤ × ℤ) : ℤ × ℤ :=
  (if f₁ then w - uv.1 else uv.1, if f₂ then w - uv.2 else uv.2)

/-- The planar game is invariant under reflections. -/
theorem psurv_refl (f₁ f₂ : Bool) (w : ℤ) :
    ∀ (q : ℕ) (A : Set (ℤ × ℤ)), PSurv q A → PSurv q (refl f₁ f₂ w '' A) := by
  intro q
  induction q with
  | zero => exact fun A h => Set.Nonempty.image _ h
  | succ q ih =>
    intro A h p₁ p₂
    obtain ⟨σ₁, σ₂, A', hsub, hs, hineq⟩ :=
      h (if f₁ then (w : ℝ) - p₁ else p₁) (if f₂ then (w : ℝ) - p₂ else p₂)
    refine ⟨if f₁ then !σ₁ else σ₁, if f₂ then !σ₂ else σ₂, refl f₁ f₂ w '' A',
      Set.image_mono hsub, ih A' hs, ?_⟩
    rintro x y ⟨⟨u, v⟩, huv, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have := hineq u v huv
    cases f₁ <;> cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
      simp only [sg, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]
        at this ⊢ <;> push_cast <;> linarith

/-- The square `[0, w]²`. -/
def sq (w : ℤ) : Set (ℤ × ℤ) := {uv | 0 ≤ uv.1 ∧ uv.1 ≤ w ∧ 0 ≤ uv.2 ∧ uv.2 ≤ w}

/-- **The far corner.** If a set `B` of pairs `(u, v)` with `u, v ≥ 0` and `u + v ≤ w - 1`
survives `q` queries, the square `[0, w]²` survives `q + 1` queries: the first query is
answered by the corner of the square farthest from it, which keeps the copy of `B` at that
corner. -/
theorem psurv_square (w : ℤ) (q : ℕ) (B : Set (ℤ × ℤ))
    (hB : ∀ u v : ℤ, (u, v) ∈ B → 0 ≤ u ∧ 0 ≤ v ∧ u + v + 1 ≤ w) (h : PSurv q B) :
    PSurv (q + 1) (sq w) := by
  intro p₁ p₂
  refine ⟨decide (p₁ ≤ (w : ℝ) / 2), decide (p₂ ≤ (w : ℝ) / 2),
    refl (decide (p₁ ≤ (w : ℝ) / 2)) (decide (p₂ ≤ (w : ℝ) / 2)) w '' B, ?_,
    psurv_refl _ _ w q B h, ?_⟩
  · rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hB u v huv
    simp only [refl, sq, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · rintro x y ⟨⟨u, v⟩, huv, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨h1, h2, h3⟩ := hB u v huv
    have h3' : ((u + v + 1 : ℤ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast h3
    push_cast at h3'
    by_cases c1 : p₁ ≤ (w : ℝ) / 2 <;> by_cases c2 : p₂ ≤ (w : ℝ) / 2 <;>
      simp only [sg, c1, c2, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true] <;> push_cast <;> linarith

/-- The corner with arms of three points: `(0,0), (0,1), (0,2), (1,0), (2,0)`. -/
def cornerL : Set (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)}

/-- The corner with arms of three points survives two queries: a threshold on the sum keeps
`(0,1), (1,0)` or `(0,2), (2,0)`. -/
theorem psurv_cornerL : PSurv 2 cornerL := by
  intro p₁ p₂
  by_cases hc : 1 < p₁ + p₂
  · refine ⟨false, false, {(0, 1), (1, 0)}, ?_, psurv_one 0 1 1 0 (by simp) (by simp) (by simp),
      ?_⟩
    · intro uv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl <;> simp [cornerL]
    · intro u v huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, Bool.false_eq_true, ite_false] <;> push_cast <;> linarith
  · refine ⟨true, true, {(0, 2), (2, 0)}, ?_, psurv_one 0 2 2 0 (by simp) (by simp) (by simp),
      ?_⟩
    · intro uv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl <;> simp [cornerL]
    · intro u v huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, ite_true] <;> push_cast <;> linarith

/-- The four pairs `(0,3), (1,2), (2,1), (3,0)` survive two queries: a threshold on the
difference keeps two of them. -/
theorem psurv_anti : PSurv 2 ({(0, 3), (1, 2), (2, 1), (3, 0)} : Set (ℤ × ℤ)) := by
  intro p₁ p₂
  by_cases hc : p₁ - p₂ < 1
  · refine ⟨true, false, {(2, 1), (3, 0)}, ?_, psurv_one 2 1 3 0 (by simp) (by simp) (by simp),
      ?_⟩
    · intro uv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl <;> simp
    · intro u v huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;> linarith
  · refine ⟨false, true, {(0, 3), (1, 2)}, ?_, psurv_one 0 3 1 2 (by simp) (by simp) (by simp),
      ?_⟩
    · intro uv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl <;> simp
    · intro u v huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;> linarith

/-- The triangle `u, v ≥ 0`, `u + v ≤ 3` survives three queries: a threshold on the sum keeps
the corner `cornerL` or the four pairs with `u + v = 3`. -/
theorem psurv_tri : PSurv 3 {uv : ℤ × ℤ | 0 ≤ uv.1 ∧ 0 ≤ uv.2 ∧ uv.1 + uv.2 ≤ 3} := by
  intro p₁ p₂
  by_cases hc : 2 < p₁ + p₂
  · refine ⟨false, false, cornerL, ?_, psurv_cornerL, ?_⟩
    · intro uv huv
      simp only [cornerL, Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro u v huv
      simp only [cornerL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, Bool.false_eq_true, ite_false] <;> push_cast <;> linarith
  · refine ⟨true, true, {(0, 3), (1, 2), (2, 1), (3, 0)}, ?_, psurv_anti, ?_⟩
    · intro uv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> simp
    · intro u v huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [sg, ite_true] <;> push_cast <;> linarith

/-- The square with 4 points per side survives 3 queries. -/
theorem psurv_sq_three : PSurv 3 (sq 3) := by
  refine psurv_square 3 2 cornerL (fun u v huv => ?_) psurv_cornerL
  simp only [cornerL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The square with 5 points per side survives 4 queries. -/
theorem psurv_sq_four : PSurv 4 (sq 4) := by
  refine psurv_square 4 3 _ (fun u v huv => ?_) psurv_tri
  simp only [Set.mem_ofPred_eq] at huv
  omega

section

variable [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*}

/-- **From the planar game to centres.** If the set `A` of pairs survives `q` queries of the
planar game, the centres whose coordinates `i₀ ≠ j₀` are `a i₀ + u`, `a j₀ + v` with
`(u, v) ∈ A` and whose other coordinates are those of `a` survive `q` queries. -/
theorem survives_of_psurv (θ : ℝ) (α : Type*) (a : ι → ℤ) (i₀ j₀ : ι) (hij : i₀ ≠ j₀) :
    ∀ (q : ℕ) (A : Set (ℤ × ℤ)), PSurv q A →
      Survives (ι := ι) θ α
        {l | ∃ u v : ℤ, (u, v) ∈ A ∧ l = pt a i₀ j₀ (a i₀ + u) (a j₀ + v)} q := by
  intro q
  induction q with
  | zero =>
    intro A h
    obtain ⟨⟨u, v⟩, huv⟩ := h
    exact survives_zero ⟨_, u, v, huv, rfl⟩
  | succ q ih =>
    intro A h
    refine survives_succ fun p => ?_
    obtain ⟨σ₁, σ₂, A', hsub, hs, hineq⟩ :=
      h (p i₀ - θ - (a i₀ : ℝ)) (p j₀ - θ - (a j₀ : ℝ))
    refine ⟨fun i => if i = i₀ then σ₁ else if i = j₀ then σ₂ else decide (p i < (a i : ℝ) + θ),
      {l | ∃ u v : ℤ, (u, v) ∈ A' ∧ l = pt a i₀ j₀ (a i₀ + u) (a j₀ + v)}, ?_, ih A' hs, ?_⟩
    · rintro l ⟨u, v, huv, rfl⟩
      exact ⟨u, v, hsub huv, rfl⟩
    · rintro l ⟨u, v, huv, rfl⟩
      refine points_sum θ a i₀ j₀ hij _ _ σ₁ σ₂ p ?_
      have h1 := hineq u v huv
      have e : sg σ₁ * (((a i₀ + u : ℤ) : ℝ) + θ - p i₀)
          + sg σ₂ * (((a j₀ + v : ℤ) : ℝ) + θ - p j₀)
          = sg σ₁ * ((u : ℝ) - (p i₀ - θ - (a i₀ : ℝ)))
            + sg σ₂ * ((v : ℝ) - (p j₀ - θ - (a j₀ : ℝ))) := by
        push_cast
        ring
      rw [e]
      exact h1

/-- Boxes with two coordinates of at least `w + 1` points survive what the square `[0, w]²`
survives in the planar game. -/
theorem boxSurvives_two (θ : ℝ) (α : Type*) (w q : ℕ) (h : PSurv q (sq (w : ℤ))) :
    BoxSurvives (ι := ι) θ α 2 w q := by
  intro a b T hab hT hT'
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  refine (survives_of_psurv θ α a i₀ j₀ hij q _ h).mono ?_ le_rfl
  rintro l ⟨u, v, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩
  have h1 := hT' i₀ hi₀
  have h2 := hT' j₀ hj₀
  simp only at hu0 hu1 hv0 hv1
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show a i ≤ pt a i₀ j₀ (a i₀ + u) (a j₀ + v) i
    simp only [pt]
    split_ifs with e1 e2
    · subst e1; omega
    · subst e2; omega
    · exact le_rfl
  · show pt a i₀ j₀ (a i₀ + u) (a j₀ + v) i ≤ b i
    simp only [pt]
    split_ifs with e1 e2
    · subst e1; omega
    · subst e2; omega
    · exact hab i

end

end MidLower

/-- **At least `2R` queries for `N ≥ 2` and `2R ≤ N + 3`.** `N ≥ 2` coordinates, integer
demands in `[-R, R]` with `2R ≤ N + 3`. No decision tree of height at most `2R - 1` solves the
price problem: some hypothesis agrees (weak convention) with all answers of a branch whose
result misses one of its demands. (`walk_lower_intVal_misses` covers `2R ≤ N + 1`.) -/
theorem mid_lower_corner_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : 2 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 3)
    (hS : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  by_cases h1 : 2 * R ≤ Fintype.card ι + 1
  · exact walk_lower_intVal_misses R S (by omega) hS
  by_cases h2 : 2 * R = Fintype.card ι + 2
  · have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) 3 3
      MidLower.psurv_sq_three).freeze_iter (Fintype.card ι - 2))
    exact MidLower.misses_of_survives R (3 + (Fintype.card ι - 2))
      (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)
  · have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) 4 4
      MidLower.psurv_sq_four).freeze_iter (Fintype.card ι - 2))
    exact MidLower.misses_of_survives R (4 + (Fintype.card ι - 2))
      (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)

/-- `mid_lower_corner_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_corner_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : 2 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 3)
    (hS : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  by_cases h1 : 2 * R ≤ Fintype.card ι + 1
  · exact walk_lower_intVal_misses_nonneg R S (by omega) hS
  by_cases h2 : 2 * R = Fintype.card ι + 2
  · have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) 3 3
      MidLower.psurv_sq_three).freeze_iter (Fintype.card ι - 2))
    exact MidLower.misses_of_survives_nonneg R (3 + (Fintype.card ι - 2))
      (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)
  · have hb := ((MidLower.boxSurvives_two (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) 4 4
      MidLower.psurv_sq_four).freeze_iter (Fintype.card ι - 2))
    exact MidLower.misses_of_survives_nonneg R (4 + (Fintype.card ι - 2))
      (MidLower.survives_of_boxSurvives R _ _ _ _ hb (by omega) (by omega)) S (by omega)

/-- **For `N ≥ 2` and `2R ≤ N + 3` the number of queries is exactly `2R`.** `N ≥ 2`
coordinates, integer demands in `[-R, R]` with `2R ≤ N + 3`, weak convention. There is a
decision tree of height at most `2R` whose result meets every demand of every hypothesis that
agrees with all answers on the branch (the half-step walk, `walk_strategy_intVal`), and for
every decision tree of height at most `2R - 1` some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem mid_exact_intVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 2 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 3) :
    (∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat ι (ι → ℝ), S.height + 1 ≤ 2 * R →
      ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨walk_strategy_intVal R, fun S hS => mid_lower_corner_intVal_misses R S hN hR hS⟩

/-- `mid_exact_intVal` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem mid_exact_intVal_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 2 ≤ Fintype.card ι) (hR : 2 * R ≤ Fintype.card ι + 3) :
    (∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat ι (ι → ℝ), S.height + 1 ≤ 2 * R →
      ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := walk_strategy_intVal (ι := ι) R
  exact ⟨⟨S, hS, fun H x hx => hc H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩,
    fun S hS => mid_lower_corner_intVal_misses_nonneg R S hN hR hS⟩

/-- An instance of `mid_lower_corner_intVal_misses` outside the range of
`walk_lower_intVal_misses`: three coordinates, integer demands in `[-3, 3]`: no decision tree
of height at most 5 solves the price problem (the walk has height 6). -/
theorem mid_lower_corner_fin_three (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 5) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 3 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 3) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 3 (H.a s) ≤ sp x s :=
  mid_lower_corner_intVal_misses 3 S (by simp) (by simp) (by omega)

end SPLP
