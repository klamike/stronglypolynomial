import Mathlib
import SPLP.BoxSurvive

/-!
# A slab adversary: `N + t` queries when `(N + 2) t ≤ 2R + 1`

`N` coordinates, integer demands in `[-R, R]`, the pinned hypotheses of `DimLogLower.pinHyp`,
the statements `MidLower.Survives` and `MidLower.BoxSurvives` of `SPLP/BoxSurvive.lean`.

The adversary of `WalkLower.step` keeps one point of the coordinate whose far end is farthest
from the query. Here it keeps the `t` points of that coordinate that are farthest on the far
side (a slab). Let `τ` be the distance of the nearest of them. In every other coordinate the
points on the near side at distance at least `τ` are removed: at most `t` points, and none at
all from an interval that is short compared with the widest one.

* `MidLower.slab_step`: the step. If every coordinate has at least `t` points and one has at
  least `3t - 1`, then for every query there are an answer, a coordinate `k` and a smaller box
  in which every coordinate still has at least `t` points, every coordinate other than `k`
  lost at most `t` points, and every centre has its farthest coordinates labelled correctly.
* `MidLower.boxSurvives_slab`: if boxes with `t` points in every coordinate survive `q`
  queries, boxes with `(N + 2) t - 1` points in every coordinate survive `q + N` queries.
* `mid_lower_slab_intVal_misses`: every decision tree of height at most `N + h` with
  `h ≤ N`, `h + 1 ≤ t` and `(N + 2) t ≤ 2R + 1` fails. So at least `N + t` queries are needed
  when `t ≤ N + 1` and `(N + 2) t ≤ 2R + 1`: about `N + 2R / (N + 2)` for
  `2R ≤ (N + 1) (N + 2)`.
* `mid_lower_slab_iter_intVal_misses`: the rule applied `m` times: every decision tree of
  height at most `m N + h` with `h ≤ N`, `h + 1 ≤ t` and `(N + 2) ^ m t ≤ 2R` fails.
* `mid_lower_slab_log_intVal_misses`: slabs first, then `mid_lower_log_intVal_misses`.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

open DimLogLower

/-- **A coordinate that is not the farthest one.** An interval of integers `a ≤ l ≤ b`, a query
`x` whose distance to the far end of the interval is at most `τ + t - 1`. Removing the points
on the near side at distance at least `τ` leaves an interval `a' ≤ l ≤ b'` and a side `z` such
that every remaining point at distance at least `τ` lies on the side `z`. At most `t` points
are removed, and if any is removed, their number is at most `(b - a) / 2 - τ + 1`. -/
theorem slab_other (θ : ℝ) (a b : ℤ) (hab : a ≤ b) (x τ : ℝ) (hτ : 0 < τ) (t : ℕ)
    (hD : max (x - ((a : ℝ) + θ)) ((b : ℝ) + θ - x) ≤ τ + t - 1) :
    ∃ (z : Bool) (a' b' : ℤ), a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      ((a' = a ∧ b' = b) ∨
        ((a' : ℝ) - a + ((b : ℝ) - b') ≤ ((b : ℝ) - a) / 2 - τ + 1)) ∧
      a' - a + (b - b') ≤ t ∧
      ∀ l : ℤ, a' ≤ l → l ≤ b' → τ ≤ |(l : ℝ) + θ - x| →
        (z = true ∧ x < (l : ℝ) + θ) ∨ (z = false ∧ (l : ℝ) + θ < x) := by
  have hD1 : x - ((a : ℝ) + θ) ≤ τ + t - 1 := (le_max_left _ _).trans hD
  have hD2 : (b : ℝ) + θ - x ≤ τ + t - 1 := (le_max_right _ _).trans hD
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  by_cases hfar : x - ((a : ℝ) + θ) ≤ (b : ℝ) + θ - x
  · -- the far end is `b`; remove the points `l ≤ x - θ - τ`
    obtain ⟨f, hf⟩ : ∃ f : ℤ, f = ⌊x - θ - τ⌋ + 1 := ⟨_, rfl⟩
    have hf1 : x - θ - τ < (f : ℝ) := by
      rw [hf]
      push_cast
      exact Int.lt_floor_add_one _
    have hf2 : (f : ℝ) ≤ x - θ - τ + 1 := by
      rw [hf]
      push_cast
      linarith [Int.floor_le (x - θ - τ)]
    have hlab : ∀ l : ℤ, f ≤ l → τ ≤ |(l : ℝ) + θ - x| → x < (l : ℝ) + θ := by
      intro l hl habs
      have h1 : (f : ℝ) ≤ l := by exact_mod_cast hl
      by_contra hcon
      have h2 := not_lt.1 hcon
      rw [abs_of_nonpos (by linarith)] at habs
      linarith
    by_cases hfa : f ≤ a
    · refine ⟨true, a, b, le_rfl, hab, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_, fun l hl1 _ habs =>
        Or.inl ⟨rfl, hlab l (hfa.trans hl1) habs⟩⟩
      have : (0 : ℤ) ≤ t := Int.natCast_nonneg t
      omega
    · have hfa' : a < f := not_le.1 hfa
      have hfb : f ≤ b := by
        have h1 : (f : ℝ) < (b : ℝ) + 1 := by linarith
        have h2 : f < b + 1 := by exact_mod_cast h1
        omega
      have hft : f - a ≤ t := by
        have h1 : (f : ℝ) < (a : ℝ) + t + 1 := by linarith
        have h2 : f < a + t + 1 := by exact_mod_cast h1
        omega
      refine ⟨true, f, b, hfa'.le, hfb, le_rfl, Or.inr ?_, by omega, fun l hl1 _ habs =>
        Or.inl ⟨rfl, hlab l hl1 habs⟩⟩
      linarith
  · -- the far end is `a`; remove the points `l ≥ x - θ + τ`
    have hfar' := not_le.1 hfar
    obtain ⟨f, hf⟩ : ∃ f : ℤ, f = ⌈x - θ + τ⌉ - 1 := ⟨_, rfl⟩
    have hf1 : (f : ℝ) < x - θ + τ := by
      rw [hf]
      push_cast
      linarith [Int.ceil_lt_add_one (x - θ + τ)]
    have hf2 : x - θ + τ - 1 ≤ (f : ℝ) := by
      rw [hf]
      push_cast
      linarith [Int.le_ceil (x - θ + τ)]
    have hlab : ∀ l : ℤ, l ≤ f → τ ≤ |(l : ℝ) + θ - x| → (l : ℝ) + θ < x := by
      intro l hl habs
      have h1 : (l : ℝ) ≤ f := by exact_mod_cast hl
      by_contra hcon
      have h2 := not_lt.1 hcon
      rw [abs_of_nonneg (by linarith)] at habs
      linarith
    by_cases hfb : b ≤ f
    · refine ⟨false, a, b, le_rfl, hab, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_, fun l _ hl2 habs =>
        Or.inr ⟨rfl, hlab l (hl2.trans hfb) habs⟩⟩
      have : (0 : ℤ) ≤ t := Int.natCast_nonneg t
      omega
    · have hfb' : f < b := not_le.1 hfb
      have hfa : a ≤ f := by
        have h1 : (a : ℝ) - 1 < (f : ℝ) := by linarith
        have h2 : a - 1 < f := by exact_mod_cast h1
        omega
      have hft : b - f ≤ t := by
        have h1 : (b : ℝ) - t - 1 < (f : ℝ) := by linarith
        have h2 : b - t - 1 < f := by exact_mod_cast h1
        omega
      refine ⟨false, a, f, le_rfl, hfa, hfb'.le, Or.inr ?_, by omega, fun l _ hl2 habs =>
        Or.inr ⟨rfl, hlab l hl2 habs⟩⟩
      linarith

/-- **The farthest coordinate.** An interval of integers `a ≤ l ≤ b` with at least `t` points
and a query `x` whose distance to the far end is `τ + t - 1`. The `t` points nearest to the far
end form an interval `a' ≤ l ≤ b'` on one side `z` of the query, all at distance at least
`τ`. -/
theorem slab_far (θ : ℝ) (a b : ℤ) (x τ : ℝ) (hτ : 0 < τ) (t : ℕ) (hw : a + (t : ℤ) ≤ b + 1)
    (hD : max (x - ((a : ℝ) + θ)) ((b : ℝ) + θ - x) = τ + t - 1) :
    ∃ (z : Bool) (a' b' : ℤ), a ≤ a' ∧ b' ≤ b ∧ a' + (t : ℤ) = b' + 1 ∧
      ∀ l : ℤ, a' ≤ l → l ≤ b' → τ ≤ |(l : ℝ) + θ - x| ∧
        ((z = true ∧ x < (l : ℝ) + θ) ∨ (z = false ∧ (l : ℝ) + θ < x)) := by
  by_cases hfar : x - ((a : ℝ) + θ) ≤ (b : ℝ) + θ - x
  · rw [max_eq_right hfar] at hD
    refine ⟨true, b - t + 1, b, by omega, le_rfl, by omega, fun l hl1 _ => ?_⟩
    have h1 : ((b - t + 1 : ℤ) : ℝ) ≤ l := by exact_mod_cast hl1
    push_cast at h1
    have h2 : τ ≤ (l : ℝ) + θ - x := by linarith
    exact ⟨h2.trans (le_abs_self _), Or.inl ⟨rfl, by linarith⟩⟩
  · rw [max_eq_left (not_le.1 hfar).le] at hD
    refine ⟨false, a, a + t - 1, le_rfl, by omega, by omega, fun l _ hl2 => ?_⟩
    have h1 : (l : ℝ) ≤ ((a + t - 1 : ℤ) : ℝ) := by exact_mod_cast hl2
    push_cast at h1
    have h2 : τ ≤ -((l : ℝ) + θ - x) := by linarith
    exact ⟨h2.trans (neg_le_abs _), Or.inr ⟨rfl, by linarith⟩⟩

/-- **The slab step.** Centres `l_i + θ` with integers `a_i ≤ l_i ≤ b_i`; every interval has at
least `t ≥ 1` points and one interval has at least `3t - 1` points. For every query `p` there
are an answer `z`, a coordinate `k` and a smaller box `a' ≤ l ≤ b'` in which every interval
still has at least `t` points, every interval other than that of `k` lost at most `t` points,
and the farthest coordinates of every centre are labelled correctly by `z`. -/
theorem slab_step [Fintype ι] [DecidableEq ι] (θ : ℝ) (t : ℕ) (ht : 1 ≤ t) (a b : ι → ℤ)
    (hab : ∀ i, a i + (t : ℤ) ≤ b i + 1) (j : ι) (hj : a j + 3 * (t : ℤ) ≤ b j + 2)
    (p : ι → ℝ) :
    ∃ (z : ι → Bool) (k : ι) (a' b' : ι → ℤ),
      (∀ i, a i ≤ a' i ∧ b' i ≤ b i ∧ a' i + (t : ℤ) ≤ b' i + 1) ∧
      (∀ i, i ≠ k → b i - a i ≤ b' i - a' i + t) ∧
      ∀ l : ι → ℤ, (∀ i, a' i ≤ l i ∧ l i ≤ b' i) →
        Points (fun i => (l i : ℝ) + θ) p z := by
  classical
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hab' : ∀ i, a i ≤ b i := fun i => by have := hab i; omega
  obtain ⟨D, hD⟩ : ∃ D : ι → ℝ, ∀ i, D i = max (p i - ((a i : ℝ) + θ)) ((b i : ℝ) + θ - p i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ D ⟨j, Finset.mem_univ j⟩
  have hk : ∀ i, D i ≤ D k := fun i => hk i (Finset.mem_univ i)
  -- the widest interval makes the largest distance large
  have hDj : ((b j : ℝ) - a j) / 2 ≤ D k := by
    have h1 := hk j
    rw [hD j] at h1
    have h2 := le_max_left (p j - ((a j : ℝ) + θ)) ((b j : ℝ) + θ - p j)
    have h3 := le_max_right (p j - ((a j : ℝ) + θ)) ((b j : ℝ) + θ - p j)
    linarith
  have hwj : 3 * (t : ℝ) - 2 ≤ (b j : ℝ) - a j := by
    have h1 : ((a j + 3 * (t : ℤ) : ℤ) : ℝ) ≤ ((b j + 2 : ℤ) : ℝ) := by exact_mod_cast hj
    push_cast at h1
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = D k - t + 1 := ⟨_, rfl⟩
  have hτlow : (t : ℝ) / 2 ≤ τ := by rw [hτ]; linarith
  have hτpos : 0 < τ := by linarith
  -- the farthest coordinate keeps a slab
  obtain ⟨zk, ak, bk, hk1, hk2, hk3, hk4⟩ := slab_far θ (a k) (b k) (p k) τ hτpos t (hab k)
    (by rw [← hD k, hτ]; ring)
  -- every coordinate loses its near points at distance at least `τ`
  have hoth : ∀ i, ∃ (z : Bool) (a' b' : ℤ), a i ≤ a' ∧ a' ≤ b' ∧ b' ≤ b i ∧
      ((a' = a i ∧ b' = b i) ∨
        ((a' : ℝ) - a i + ((b i : ℝ) - b') ≤ ((b i : ℝ) - a i) / 2 - τ + 1)) ∧
      a' - a i + (b i - b') ≤ t ∧
      ∀ l : ℤ, a' ≤ l → l ≤ b' → τ ≤ |(l : ℝ) + θ - p i| →
        (z = true ∧ p i < (l : ℝ) + θ) ∨ (z = false ∧ (l : ℝ) + θ < p i) := fun i =>
    slab_other θ (a i) (b i) (hab' i) (p i) τ hτpos t (by rw [← hD i]; have := hk i; linarith)
  choose zo ao bo ho1 ho2 ho3 ho4 ho5 ho6 using hoth
  refine ⟨fun i => if i = k then zk else zo i, k, fun i => if i = k then ak else ao i,
    fun i => if i = k then bk else bo i, fun i => ?_, fun i hik => ?_, fun l hl => ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      exact ⟨hk1, hk2, hk3.le⟩
    · simp only [hik, ite_false]
      refine ⟨ho1 i, ho3 i, ?_⟩
      rcases ho4 i with ⟨e1, e2⟩ | h4
      · rw [e1, e2]
        exact hab i
      · -- some points were removed: the interval was long enough
        have hwi : (t : ℝ) - 1 ≤ (b i : ℝ) - a i := by
          have h1 : ((a i + (t : ℤ) : ℤ) : ℝ) ≤ ((b i + 1 : ℤ) : ℝ) := by exact_mod_cast hab i
          push_cast at h1
          linarith
        have h5 : (t : ℝ) - 2 < (bo i : ℝ) - ao i := by linarith
        have h6 : ((t : ℤ) - 2 : ℤ) < bo i - ao i := by exact_mod_cast h5
        omega
  · simp only [hik, ite_false]
    have := ho5 i
    omega
  · refine points_of_threshold _ p _ k τ ?_ (fun i hi => ?_)
    · have h1 := hl k
      simp only [ite_true] at h1
      exact (hk4 (l k) h1.1 h1.2).1
    · by_cases hik : i = k
      · subst hik
        have h1 := hl i
        simp only [ite_true] at h1 ⊢
        exact (hk4 (l i) h1.1 h1.2).2
      · have h1 := hl i
        simp only [hik, ite_false] at h1 ⊢
        exact ho6 i (l i) h1.1 h1.2 hi

section

variable [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*}

/-- **`h` slab steps.** If boxes with at least `t` points in every coordinate survive `q`
queries, then a box with at least `t` points in every coordinate and at least
`t h + 2 t - 1` points in at least `h` coordinates survives `q + h` queries. -/
theorem slab_phase (t q : ℕ) (ht : 1 ≤ t)
    (hP : BoxSurvives (ι := ι) θ α (Fintype.card ι) (t - 1) q) :
    ∀ (h : ℕ) (a b : ι → ℤ) (T : Finset ι), (∀ i, a i + (t : ℤ) ≤ b i + 1) → h ≤ T.card →
      (∀ i ∈ T, a i + (t : ℤ) * h + 2 * t ≤ b i + 2) →
      Survives (ι := ι) θ α (Set.Icc a b) (q + h) := by
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  intro h
  induction h with
  | zero =>
    intro a b T hab _ _
    refine hP a b Finset.univ (fun i => by have := hab i; omega)
      (by rw [Finset.card_univ]) (fun i _ => ?_)
    have := hab i
    have h1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    omega
  | succ h ih =>
    intro a b T hab hT hw
    refine survives_succ fun p => ?_
    obtain ⟨j, hjT⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hth : (0 : ℤ) ≤ (t : ℤ) * h := by positivity
    have hj : a j + 3 * (t : ℤ) ≤ b j + 2 := by
      have h1 := hw j hjT
      have h2 : (t : ℤ) * ((h + 1 : ℕ) : ℤ) = (t : ℤ) * h + t := by push_cast; ring
      rw [h2] at h1
      omega
    obtain ⟨z, k, a', b', hbox, hoth, hpts⟩ := slab_step θ t ht a b hab j hj p
    refine ⟨z, Set.Icc a' b', ?_, ?_, fun l hl => hpts l (fun i => ⟨hl.1 i, hl.2 i⟩)⟩
    · exact Set.Icc_subset_Icc (fun i => (hbox i).1) (fun i => (hbox i).2.1)
    · refine ih a' b' (T.erase k) (fun i => (hbox i).2.2) ?_ ?_
      · have := Finset.pred_card_le_card_erase (s := T) (a := k)
        omega
      · intro i hi
        obtain ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
        have h1 := hw i hiT
        have h2 : (t : ℤ) * ((h + 1 : ℕ) : ℤ) = (t : ℤ) * h + t := by push_cast; ring
        rw [h2] at h1
        have h3 := hoth i hik
        omega

/-- **The slab rule.** If boxes with at least `t ≥ 1` points in every coordinate survive `q`
queries, boxes with at least `(N + 2) t - 1` points in every coordinate survive `q + N`
queries, `N` the number of coordinates. -/
theorem boxSurvives_slab (t q w : ℕ) (ht : 1 ≤ t)
    (hP : BoxSurvives (ι := ι) θ α (Fintype.card ι) (t - 1) q)
    (hw : (Fintype.card ι + 2) * t ≤ w + 2) :
    BoxSurvives (ι := ι) θ α (Fintype.card ι) w (q + Fintype.card ι) := by
  intro a b T hab hT hT'
  have hTu : T = Finset.univ := Finset.eq_univ_of_card T (le_antisymm (Finset.card_le_univ T) hT)
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hw' : ((Fintype.card ι : ℤ) + 2) * t ≤ (w : ℤ) + 2 := by exact_mod_cast hw
  have hN : (0 : ℤ) ≤ (t : ℤ) * (Fintype.card ι : ℤ) := by positivity
  have hall : ∀ i, a i + (t : ℤ) * (Fintype.card ι : ℤ) + 2 * t ≤ b i + 2 := fun i => by
    have h1 := hT' i (hTu ▸ Finset.mem_univ i)
    have h2 : ((Fintype.card ι : ℤ) + 2) * t = (t : ℤ) * (Fintype.card ι : ℤ) + 2 * t := by ring
    rw [h2] at hw'
    omega
  refine slab_phase t q ht hP (Fintype.card ι) a b Finset.univ (fun i => ?_)
    (by rw [Finset.card_univ]) (fun i _ => hall i)
  have := hall i
  omega

/-- Boxes with at least `h + 1` points in at least `h` coordinates survive `h` queries (the
box adversary of `WalkLower.adversary`, as an instance of `BoxSurvives.freeze_iter`). -/
theorem boxSurvives_walk (θ : ℝ) (α : Type*) (h : ℕ) : BoxSurvives (ι := ι) θ α h h h := by
  have h0 : BoxSurvives (ι := ι) θ α 0 0 0 := fun a b _ hab _ _ =>
    survives_zero ⟨a, le_rfl, hab⟩
  simpa using h0.freeze_iter h

/-- The slab rule applied `m` times on top of the box adversary: boxes with at least
`(N + 2) ^ m t` points in every coordinate survive `m N + h` queries when `h ≤ N` and
`h + 1 ≤ t`. -/
theorem boxSurvives_slab_iter (θ : ℝ) (α : Type*) (t h : ℕ) (hh : h + 1 ≤ t)
    (hN : h ≤ Fintype.card ι) (m : ℕ) :
    BoxSurvives (ι := ι) θ α (Fintype.card ι) ((Fintype.card ι + 2) ^ m * t - 1)
      (m * Fintype.card ι + h) := by
  induction m with
  | zero =>
    simpa using (boxSurvives_walk (ι := ι) θ α h).mono hN (by omega) le_rfl
  | succ m ih =>
    have hpos : 1 ≤ (Fintype.card ι + 2) ^ m * t :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    have h1 := boxSurvives_slab (θ := θ) (α := α) ((Fintype.card ι + 2) ^ m * t)
      (m * Fintype.card ι + h) ((Fintype.card ι + 2) ^ (m + 1) * t - 1) hpos ih (by
        have : (Fintype.card ι + 2) ^ (m + 1) * t
            = (Fintype.card ι + 2) * ((Fintype.card ι + 2) ^ m * t) := by ring
        omega)
    exact h1.mono le_rfl le_rfl (by
      have : (m + 1) * Fintype.card ι = m * Fintype.card ι + Fintype.card ι := by ring
      omega)

end

end MidLower

/-- **At least `N + h + 1` queries when `h ≤ N`, `h + 1 ≤ t` and `(N + 2) t ≤ 2R + 1`.** `N`
coordinates, integer demands in `[-R, R]`. No decision tree of height at most `N + h` solves
the price problem: some hypothesis agrees (weak convention) with all answers of a branch whose
result misses one of its demands. With `h = t - 1 ≤ N`: at least `N + t` queries. -/
theorem mid_lower_slab_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R t h : ℕ)
    (S : Strat ι (ι → ℝ)) (hh : h + 1 ≤ t) (hN : h ≤ Fintype.card ι)
    (hR : (Fintype.card ι + 2) * t ≤ 2 * R + 1) (hS : S.height ≤ Fintype.card ι + h) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hR1 : 1 ≤ 2 * R := by
    have h3 : 3 * 1 ≤ (Fintype.card ι + 2) * t := Nat.mul_le_mul (by omega) (by omega)
    have h4 := h3.trans hR
    omega
  have h1 := MidLower.boxSurvives_slab (ι := ι) (θ := (1 : ℝ) / 2 - R) (α := ι → ℝ) t h
    (2 * R - 1) (by omega)
    ((MidLower.boxSurvives_walk (ι := ι) _ _ h).mono hN (by omega) le_rfl)
    (hR.trans (by omega))
  exact MidLower.misses_of_survives R (h + Fintype.card ι)
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S (by omega)

/-- `mid_lower_slab_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_slab_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R t h : ℕ) (S : Strat ι (ι → ℝ)) (hh : h + 1 ≤ t) (hN : h ≤ Fintype.card ι)
    (hR : (Fintype.card ι + 2) * t ≤ 2 * R + 1) (hS : S.height ≤ Fintype.card ι + h) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hR1 : 1 ≤ 2 * R := by
    have h3 : 3 * 1 ≤ (Fintype.card ι + 2) * t := Nat.mul_le_mul (by omega) (by omega)
    have h4 := h3.trans hR
    omega
  have h1 := MidLower.boxSurvives_slab (ι := ι) (θ := (1 : ℝ) / 2 - R) (α := ι → ℝ) t h
    (2 * R - 1) (by omega)
    ((MidLower.boxSurvives_walk (ι := ι) _ _ h).mono hN (by omega) le_rfl)
    (hR.trans (by omega))
  exact MidLower.misses_of_survives_nonneg R (h + Fintype.card ι)
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S (by omega)

/-- **The slab rule `m` times: at least `m N + h + 1` queries when `h ≤ N`, `h + 1 ≤ t` and
`(N + 2) ^ m t ≤ 2R`.** `N` coordinates, integer demands in `[-R, R]`. No decision tree of
height at most `m N + h` solves the price problem (weak convention). -/
theorem mid_lower_slab_iter_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R t h m : ℕ) (S : Strat ι (ι → ℝ)) (hh : h + 1 ≤ t) (hN : h ≤ Fintype.card ι)
    (hR : (Fintype.card ι + 2) ^ m * t ≤ 2 * R) (hS : S.height ≤ m * Fintype.card ι + h) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hpos : 1 ≤ (Fintype.card ι + 2) ^ m * t :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  exact MidLower.misses_of_survives R (m * Fintype.card ι + h)
    (MidLower.survives_of_boxSurvives R _ _ _ _
      (MidLower.boxSurvives_slab_iter (ι := ι) _ _ t h hh hN m) le_rfl (by omega)) S hS

/-- **Slabs, then fixing coordinates, then a binary search.** `N` coordinates, integer demands
in `[-R, R]`. No decision tree of height at most `N + j + q` with `j + 1 ≤ N` and
`(N + 2) (2 ^ q + j) ≤ 2R + 1` solves the price problem (weak convention). -/
theorem mid_lower_slab_log_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R j q : ℕ) (S : Strat ι (ι → ℝ)) (hj : j + 1 ≤ Fintype.card ι)
    (hR : (Fintype.card ι + 2) * (2 ^ q + j) ≤ 2 * R + 1)
    (hS : S.height ≤ Fintype.card ι + j + q) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hq := Nat.one_le_two_pow (n := q)
  have hR1 : 1 ≤ 2 * R := by
    have h3 : 3 * 1 ≤ (Fintype.card ι + 2) * (2 ^ q + j) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h4 := h3.trans hR
    omega
  have h0 : MidLower.BoxSurvives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ) (Fintype.card ι)
      (2 ^ q + j - 1) (j + q) :=
    (MidLower.boxSurvives_log (ι := ι) _ _ j q (2 ^ q + j - 1) (by omega)).mono hj le_rfl le_rfl
  have h1 := MidLower.boxSurvives_slab (ι := ι) (2 ^ q + j) (j + q) (2 * R - 1) (by omega) h0
    (hR.trans (by omega))
  exact MidLower.misses_of_survives R (j + q + Fintype.card ι)
    (MidLower.survives_of_boxSurvives R _ (2 * R - 1) _ _ h1 le_rfl (by omega)) S (by omega)

/-- An instance of `mid_lower_slab_intVal_misses`: ten coordinates, integer demands in
`[-66, 66]` (`2R + 1 = 133 ≥ 12 · 11`, `t = 11`, `h = 10`): no decision tree of height at
most 20 solves the price problem (`walk_lower_intVal_misses` gives height at most 10). -/
theorem mid_lower_slab_fin_ten (S : Strat (Fin 10) (Fin 10 → ℝ)) (hS : S.height ≤ 20) :
    ∃ (H : Hyp (Fin 10) (Fin (2 * 66 + 1))) (x : Fin 10 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 66) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 66 (H.a s) ≤ sp x s :=
  mid_lower_slab_intVal_misses 66 11 10 S (by omega) (by simp) (by simp) (by simpa using hS)

end SPLP
