import Mathlib
import SPLP.WalkOptimal

/-!
# Box adversaries that can be composed, and the bound `N - 1 + log₂ (2R - N + 1)`

`N` coordinates, integer demands in `[-R, R]`, the abstract query model of
`SPLP/Strategy.lean`, the pinned hypotheses `x_i ≥ l_i`, `x_i ≤ l_i - 1` of
`DimLogLower.pinHyp` with their label test `DimLogLower.cons_of_max` (an answer only has to be
right in the coordinates farthest from the centre).

* `MidLower.Survives θ α L q`: every decision tree of height at most `q` has a branch on which
  every answer labels the farthest coordinates of one centre `l + θ`, `l ∈ L`, correctly.
  `MidLower.survives_succ` is the one-query rule: `L` survives `q + 1` queries if for every
  query some answer is right for all centres of a subset that survives `q` queries.
* `MidLower.BoxSurvives θ α u w q`: every box of centres in which at least `u` coordinates
  have at least `w + 1` points survives `q` queries.
  `MidLower.BoxSurvives.freeze` is the step of `WalkLower.step` as a rule on these statements:
  from `(u, w, q)` to `(u + 1, w + 1, q + 1)`.
* `MidLower.survives_line`: one free coordinate with `2 ^ q` points (all other coordinates
  fixed) survives `q` queries: a binary search.
* `mid_lower_log_intVal_misses`: every decision tree of height `h ≤ j + q` with `j + 1 ≤ N`
  and `2 ^ q + j ≤ 2R` fails. For `q = 1` this is `walk_lower_intVal_misses`. With `j = N - 1`:
  at least `N + ⌊log₂ (2R - N + 1)⌋` queries are needed, which is more than `N + 1` as soon as
  `2R ≥ N + 3` (`mid_lower_succ_intVal_misses`). (`mid_lower_log_intVal_misses_nonneg`: the
  same in the preprint's convention.)

The adversary answers the first `j` queries as in `WalkLower.adversary` (one coordinate is
fixed per query, every other interval loses at most one point), fixes all remaining
coordinates but one, and answers the remaining queries by keeping the larger side of the last
free interval.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace MidLower

open DimLogLower

/-- `Survives θ α L q`: every decision tree of height at most `q` (with results in `α`) has a
branch on which every answer labels the farthest coordinates of one centre `l + θ` with
`l ∈ L` correctly. -/
def Survives [Fintype ι] [DecidableEq ι] (θ : ℝ) (α : Type*) (L : Set (ι → ℤ)) (q : ℕ) :
    Prop :=
  ∀ S : Strat ι α, S.height ≤ q →
    ∃ l ∈ L, ∃ x, S.Reaches (fun p z => Points (fun i => (l i : ℝ) + θ) p z) x

section

variable [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*}

theorem Survives.mono {L L' : Set (ι → ℤ)} {q q' : ℕ} (h : Survives θ α L q) (hL : L ⊆ L')
    (hq : q' ≤ q) : Survives θ α L' q' := fun S hS => by
  obtain ⟨l, hl, x, hx⟩ := h S (hS.trans hq)
  exact ⟨l, hL hl, x, hx⟩

/-- A nonempty set of centres survives no query. -/
theorem survives_zero {L : Set (ι → ℤ)} (hL : L.Nonempty) : Survives θ α L 0 := by
  intro S hS
  obtain ⟨l, hl⟩ := hL
  cases S with
  | done x => exact ⟨l, hl, x, .done x⟩
  | ask p next => simp [Strat.height] at hS

/-- **The one-query rule.** If for every query `p` some answer `z` labels the farthest
coordinates of every centre of a subset `L'` correctly, and `L'` survives `q` queries, then
`L` survives `q + 1` queries. -/
theorem survives_succ {L : Set (ι → ℤ)} {q : ℕ}
    (h : ∀ p : ι → ℝ, ∃ (z : ι → Bool) (L' : Set (ι → ℤ)), L' ⊆ L ∧ Survives θ α L' q ∧
      ∀ l ∈ L', Points (fun i => (l i : ℝ) + θ) p z) : Survives θ α L (q + 1) := by
  intro S hS
  cases S with
  | done x =>
    obtain ⟨z, L', hsub, hsurv, -⟩ := h (fun _ => 0)
    obtain ⟨l, hl, y, hy⟩ := hsurv (.done x) (by simp [Strat.height])
    exact ⟨l, hsub hl, x, .done x⟩
  | ask p next =>
    obtain ⟨z, L', hsub, hsurv, hpts⟩ := h p
    simp only [Strat.height] at hS
    have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
      Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
    obtain ⟨l, hl, x, hx⟩ := hsurv (next z) (by omega)
    exact ⟨l, hsub hl, x, .ask (hpts l hl) hx⟩

end

/-- **Threshold test.** If coordinate `k` of the centre `m` is at distance at least `τ` from
the query and every coordinate at distance at least `τ` has the label pointing to the centre,
the farthest coordinates of `m` are labelled correctly. -/
theorem points_of_threshold (m p : ι → ℝ) (z : ι → Bool) (k : ι) (τ : ℝ)
    (hk : τ ≤ |m k - p k|)
    (h : ∀ i, τ ≤ |m i - p i| → (z i = true ∧ p i < m i) ∨ (z i = false ∧ m i < p i)) :
    Points m p z := fun i hi => h i (hk.trans (hi k))

/-- A centre that differs from the query agrees with the answer that points to it in every
coordinate. -/
theorem points_self (m p : ι → ℝ) (h : m ≠ p) :
    Points m p (fun i => decide (p i < m i)) := by
  intro i hi
  have hne : m i ≠ p i := by
    intro he
    apply h
    funext j
    have := hi j
    rw [he, sub_self, abs_zero] at this
    have h0 := abs_nonneg (m j - p j)
    have : |m j - p j| = 0 := le_antisymm this h0
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ⟨by simp [not_lt.2 hlt.le], hlt⟩
  · exact Or.inl ⟨by simp [hgt], hgt⟩

/-- One free coordinate `i₀` on a known side of the query, all other coordinates of the centre
known: the answer with that side at `i₀` and the direction of the known value elsewhere labels
the farthest coordinates correctly. -/
theorem points_line [DecidableEq ι] (θ : ℝ) (l a : ι → ℤ) (p : ι → ℝ) (i₀ : ι) (s : Bool)
    (hl : ∀ i, i ≠ i₀ → l i = a i)
    (hs : (s = true ∧ p i₀ < (l i₀ : ℝ) + θ) ∨ (s = false ∧ (l i₀ : ℝ) + θ < p i₀)) :
    Points (fun i => (l i : ℝ) + θ) p
      (fun i => if i = i₀ then s else decide (p i < (a i : ℝ) + θ)) := by
  intro i hi
  by_cases hii : i = i₀
  · subst hii
    simpa using hs
  · have hne : (l i : ℝ) + θ ≠ p i := by
      intro he
      have h1 := hi i₀
      simp only [he, sub_self, abs_zero] at h1
      have h2 : (l i₀ : ℝ) + θ - p i₀ = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
      rcases hs with ⟨-, h3⟩ | ⟨-, h3⟩ <;> linarith
    simp only [hii, ite_false, hl i hii] at hne ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨by simp [not_lt.2 hlt.le], hlt⟩
    · exact Or.inl ⟨by simp [hgt], hgt⟩

section

variable [Fintype ι] [DecidableEq ι] {θ : ℝ} {α : Type*}

/-- **Binary search on one free coordinate.** A box of centres in which every coordinate other
than `i₀` is fixed and coordinate `i₀` has at least `2 ^ q` points survives `q` queries: at
each query one half of the interval lies on one side of the query. -/
theorem survives_line (θ : ℝ) (α : Type*) (i₀ : ι) :
    ∀ (q : ℕ) (a b : ι → ℤ), (∀ i, i ≠ i₀ → a i = b i) → a i₀ + 2 ^ q ≤ b i₀ + 1 →
      Survives θ α (Set.Icc a b) q := by
  intro q
  induction q with
  | zero =>
    intro a b hab h0
    refine survives_zero ⟨a, le_rfl, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [pow_zero] at h0
      show a i ≤ b i
      omega
    · exact (hab i hi).le
  | succ q ih =>
    intro a b hab hw
    have h2 : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by ring
    have hpos : (0 : ℤ) < 2 ^ q := by positivity
    refine survives_succ fun p => ?_
    by_cases hc : ((a i₀ + 2 ^ q - 1 : ℤ) : ℝ) + θ < p i₀
    · -- the lower half lies below the query
      refine ⟨fun i => if i = i₀ then false else decide (p i < (a i : ℝ) + θ),
        Set.Icc a (fun i => if i = i₀ then a i₀ + 2 ^ q - 1 else b i), ?_, ?_, ?_⟩
      · refine Set.Icc_subset_Icc le_rfl (fun i => ?_)
        by_cases hi : i = i₀
        · subst hi
          simp only [ite_true]
          omega
        · simp only [hi, ite_false]
          exact le_rfl
      · refine ih a _ (fun i hi => ?_) ?_
        · simp only [hi, ite_false]
          exact hab i hi
        · simp only [ite_true]
          omega
      · intro l hl
        refine points_line θ l a p i₀ false (fun i hi => ?_) (Or.inr ⟨rfl, ?_⟩)
        · have h1 : a i ≤ l i := hl.1 i
          have h2 := hl.2 i
          simp only [hi, ite_false] at h2
          have := hab i hi
          omega
        · have h1 := hl.2 i₀
          simp only [ite_true] at h1
          have h3 : ((l i₀ : ℤ) : ℝ) ≤ ((a i₀ + 2 ^ q - 1 : ℤ) : ℝ) := by exact_mod_cast h1
          linarith
    · -- the upper half lies above the query
      have hc' := not_lt.1 hc
      refine ⟨fun i => if i = i₀ then true else decide (p i < (a i : ℝ) + θ),
        Set.Icc (fun i => if i = i₀ then b i₀ - 2 ^ q + 1 else a i) b, ?_, ?_, ?_⟩
      · refine Set.Icc_subset_Icc (fun i => ?_) le_rfl
        by_cases hi : i = i₀
        · subst hi
          simp only [ite_true]
          omega
        · simp only [hi, ite_false]
          exact le_rfl
      · refine ih _ b (fun i hi => ?_) ?_
        · simp only [hi, ite_false]
          exact hab i hi
        · simp only [ite_true]
          omega
      · intro l hl
        refine points_line θ l a p i₀ true (fun i hi => ?_) (Or.inl ⟨rfl, ?_⟩)
        · have h1 := hl.1 i
          have h2 : l i ≤ b i := hl.2 i
          simp only [hi, ite_false] at h1
          have := hab i hi
          omega
        · have h1 := hl.1 i₀
          simp only [ite_true] at h1
          have h3 : ((a i₀ + 2 ^ q - 1 : ℤ) : ℝ) + 1 ≤ ((l i₀ : ℤ) : ℝ) := by
            exact_mod_cast (by omega : a i₀ + 2 ^ q - 1 + 1 ≤ l i₀)
          linarith

/-- `BoxSurvives θ α u w q`: every box of centres `a ≤ l ≤ b` in which at least `u` coordinates
have at least `w + 1` points survives `q` queries. -/
def BoxSurvives (θ : ℝ) (α : Type*) (u w q : ℕ) : Prop :=
  ∀ (a b : ι → ℤ) (T : Finset ι), (∀ i, a i ≤ b i) → u ≤ T.card →
    (∀ i ∈ T, a i + (w : ℤ) ≤ b i) → Survives (ι := ι) θ α (Set.Icc a b) q

theorem BoxSurvives.mono {u w q u' w' q' : ℕ} (h : BoxSurvives (ι := ι) θ α u w q)
    (hu : u ≤ u') (hw : w ≤ w') (hq : q' ≤ q) : BoxSurvives (ι := ι) θ α u' w' q' :=
  fun a b T hab hT hT' => (h a b T hab (hu.trans hT) (fun i hi => by
    have := hT' i hi
    have : (w : ℤ) ≤ w' := by exact_mod_cast hw
    omega)).mono subset_rfl hq

/-- **Fixing a coordinate.** The step of `WalkLower.step` as a rule: one query costs one of the
wide coordinates and one point of every other interval. -/
theorem BoxSurvives.freeze {u w q : ℕ} (h : BoxSurvives (ι := ι) θ α u w q) :
    BoxSurvives (ι := ι) θ α (u + 1) (w + 1) (q + 1) := by
  intro a b T hab hT hw
  refine survives_succ fun p => ?_
  obtain ⟨j, hjT⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  have hj : a j < b j := by
    have := hw j hjT
    push_cast at this
    omega
  obtain ⟨z, k, a', b', hbox, hoth, hpts⟩ := WalkLower.step θ a b hab j hj p
  refine ⟨z, Set.Icc a' b', ?_, ?_, fun l hl => hpts l (fun i => ⟨hl.1 i, hl.2 i⟩)⟩
  · exact Set.Icc_subset_Icc (fun i => (hbox i).1) (fun i => (hbox i).2.2)
  · refine h a' b' (T.erase k) (fun i => (hbox i).2.1) ?_ ?_
    · have := Finset.pred_card_le_card_erase (s := T) (a := k)
      omega
    · intro i hi
      obtain ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      obtain ⟨h1, h2⟩ := hoth i hik
      have := hw i hiT
      rw [h2]
      push_cast at this
      omega

/-- `BoxSurvives.freeze` applied `j` times. -/
theorem BoxSurvives.freeze_iter {u w q : ℕ} (h : BoxSurvives (ι := ι) θ α u w q) (j : ℕ) :
    BoxSurvives (ι := ι) θ α (u + j) (w + j) (q + j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.freeze

/-- One coordinate with at least `2 ^ q` points: `q` queries. -/
theorem boxSurvives_line (θ : ℝ) (α : Type*) (q w : ℕ) (hw : 2 ^ q ≤ w + 1) :
    BoxSurvives (ι := ι) θ α 1 w q := by
  intro a b T hab hT hT'
  obtain ⟨i₀, hi₀⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  have h1 := hT' i₀ hi₀
  have h2 : (2 : ℤ) ^ q ≤ (w : ℤ) + 1 := by exact_mod_cast hw
  refine (survives_line θ α i₀ q a (fun i => if i = i₀ then b i₀ else a i) (fun i hi => ?_)
    ?_).mono (Set.Icc_subset_Icc le_rfl (fun i => ?_)) le_rfl
  · simp only [hi, ite_false]
  · simp only [ite_true]
    omega
  · by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      exact le_rfl
    · simp only [hi, ite_false]
      exact hab i

/-- **Fixing `j` coordinates, then a binary search.** A box in which `j + 1` coordinates have
at least `2 ^ q + j` points survives `j + q` queries. -/
theorem boxSurvives_log (θ : ℝ) (α : Type*) (j q w : ℕ) (hw : 2 ^ q + j ≤ w + 1) :
    BoxSurvives (ι := ι) θ α (j + 1) w (j + q) := by
  have h1 := Nat.one_le_two_pow (n := q)
  have h := (boxSurvives_line (ι := ι) θ α q (w - j) (by omega)).freeze_iter j
  exact h.mono (by omega) (by omega) (by omega)

end

section

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] {α : Type*}

/-- **From boxes to pinned hypotheses, preprint's convention.** If the box of all centres of
the pinned hypotheses with integer demands in `[-R, R]` survives `q` queries, every decision
tree of height at most `q` has a branch all of whose answers agree, in the convention
`Hyp.ConsistentAt`, with an infeasible hypothesis. -/
theorem infeasible_of_survives (R q : ℕ)
    (h : Survives (ι := ι) ((1 : ℝ) / 2 - R) α
      (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) q)
    (S : Strat ι α) (hS : S.height ≤ q) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) a := by
  obtain ⟨l, hl, x, hx⟩ := h S hS
  have hl0 : ∀ i, 0 ≤ l i := fun i => hl.1 i
  have hl1 : ∀ i, l i ≤ 2 * (R : ℤ) - 1 := fun i => hl.2 i
  have hlt : ∀ i, (l i).toNat < 2 * R := fun i => by
    have := hl0 i
    have := hl1 i
    omega
  obtain ⟨v, hv⟩ : ∃ v : ι → Fin (2 * R), ∀ i, ((v i : ℕ) : ℤ) = l i :=
    ⟨fun i => ⟨(l i).toNat, hlt i⟩, fun i => Int.toNat_of_nonneg (hl0 i)⟩
  have hctr : (fun i => (l i : ℝ) + ((1 : ℝ) / 2 - R)) = pinCtr R v := by
    funext i
    have h2 : (((v i : ℕ) : ℤ) : ℝ) = ((l i : ℤ) : ℝ) := by rw [hv i]
    simp only [pinCtr]
    push_cast at h2
    rw [h2]
    ring
  refine ⟨pinHyp R v, pinHyp_infeasible R v, x, Strat.Reaches.weaken (fun p z h => ?_) hx⟩
  have h' : Points (pinCtr R v) p z := hctr ▸ h
  exact cons_of_max (intVal R) (pinHyp R v) (pinCtr R v) (1 / 2) (pinHyp_true R v)
    (pinHyp_false R v) (fun _ => Finset.mem_univ _) p z h'

/-- `infeasible_of_survives` for trees that return a point: the result misses a demand of the
hypothesis (preprint's convention). -/
theorem misses_of_survives_nonneg (R q : ℕ)
    (h : Survives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ)
      (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) q)
    (S : Strat ι (ι → ℝ)) (hS : S.height ≤ q) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := infeasible_of_survives R q h S hS
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- `misses_of_survives_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem misses_of_survives (R q : ℕ)
    (h : Survives (ι := ι) ((1 : ℝ) / 2 - R) (ι → ℝ)
      (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) q)
    (S : Strat ι (ι → ℝ)) (hS : S.height ≤ q) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := misses_of_survives_nonneg R q h S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

omit [Nonempty ι] in
/-- The box of all pinned centres survives what `BoxSurvives` gives for `N` coordinates of
`2R` points. -/
theorem survives_of_boxSurvives (R u w q : ℕ) (θ : ℝ)
    (h : BoxSurvives (ι := ι) θ α u w q) (hu : u ≤ Fintype.card ι) (hw : w + 1 ≤ 2 * R) :
    Survives (ι := ι) θ α (Set.Icc (fun _ => 0) (fun _ => 2 * (R : ℤ) - 1)) q :=
  h _ _ Finset.univ (fun _ => by omega) (by rw [Finset.card_univ]; exact hu)
    (fun _ _ => by omega)

end

end MidLower

/-- **At least `j + q + 1` queries when `j + 1 ≤ N` and `2 ^ q + j ≤ 2R`.** `N` coordinates,
integer demands in `[-R, R]`. No decision tree of height `h ≤ j + q` with `j + 1 ≤ N` and
`2 ^ q + j ≤ 2R` solves the price problem: some hypothesis agrees (weak convention) with all
answers of a branch whose result misses one of its demands. With `j = N - 1` the bound on the
height is `N - 1 + ⌊log₂ (2R - N + 1)⌋`; `q = 1` is `walk_lower_intVal_misses`. -/
theorem mid_lower_log_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R j q : ℕ)
    (S : Strat ι (ι → ℝ)) (hj : j + 1 ≤ Fintype.card ι) (hR : 2 ^ q + j ≤ 2 * R)
    (hS : S.height ≤ j + q) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives R (j + q)
    (MidLower.survives_of_boxSurvives R (j + 1) (2 ^ q + j - 1) (j + q) _
      (MidLower.boxSurvives_log _ _ j q _ (by have := Nat.one_le_two_pow (n := q); omega)) hj
      (by have := Nat.one_le_two_pow (n := q); omega)) S hS

/-- `mid_lower_log_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem mid_lower_log_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R j q : ℕ) (S : Strat ι (ι → ℝ)) (hj : j + 1 ≤ Fintype.card ι)
    (hR : 2 ^ q + j ≤ 2 * R) (hS : S.height ≤ j + q) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  MidLower.misses_of_survives_nonneg R (j + q)
    (MidLower.survives_of_boxSurvives R (j + 1) (2 ^ q + j - 1) (j + q) _
      (MidLower.boxSurvives_log _ _ j q _ (by have := Nat.one_le_two_pow (n := q); omega)) hj
      (by have := Nat.one_le_two_pow (n := q); omega)) S hS

/-- **More than `N + 1` queries as soon as `2R ≥ N + 3`.** `N` coordinates, integer demands in
`[-R, R]` with `N + 3 ≤ 2R`. No decision tree of height at most `N + 1` solves the price
problem (weak convention). This is `mid_lower_log_intVal_misses` with `j = N - 1`, `q = 2`;
`walk_lower_intVal_misses` has height at most `N`. -/
theorem mid_lower_succ_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hR : Fintype.card ι + 3 ≤ 2 * R)
    (hS : S.height ≤ Fintype.card ι + 1) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  exact mid_lower_log_intVal_misses R (Fintype.card ι - 1) 2 S (by omega) (by omega) (by omega)

/-- An instance of `mid_lower_log_intVal_misses` outside the range of
`walk_lower_intVal_misses`: three coordinates, integer demands in `[-5, 5]` (`2R = 10`,
`j = 2`, `q = 3`): no decision tree of height at most 5 solves the price problem. -/
theorem mid_lower_log_fin_three (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 5) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 5 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 5) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 5 (H.a s) ≤ sp x s :=
  mid_lower_log_intVal_misses 5 2 3 S (by simp) (by norm_num) (by omega)

end SPLP
