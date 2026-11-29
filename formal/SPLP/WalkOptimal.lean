import Mathlib
import SPLP.DimLogLower
import SPLP.HybridWalk

/-!
# Small ranges: the half-step walk is optimal once `N ≥ 2R - 1`

`N` coordinates, integer demands in `[-R, R]`, the abstract query model of
`SPLP/Strategy.lean`.

* `walk_strategy_intVal`: the half-step walk from the origin as a strategy of height `2R`
  that solves the price problem (weak convention `Hyp.ConsistentAtPos`), for every `N`. This
  is `walkStrat_meets` at the origin; the bound `2R` is that of `lockstep_2R_pos`.
* `walk_lower_intVal_misses`: every decision tree of height `h` with `h ≤ N` and
  `h + 1 ≤ 2R` fails. So at least `min (N, 2R - 1) + 1` queries are needed. This contains
  `dim_lower_intVal_misses` (which asks for `N + 1 ≤ R` where `N + 1 ≤ 2R` is enough) and,
  for `2R ≤ N + 1`, it shows that no tree of height `2R - 1` works.
* `walk_optimal_intVal`: both statements together for `2R ≤ N + 1`: height `2R` suffices and
  height `2R - 1` does not (`walk_optimal_intVal_nonneg`: the same in the preprint's
  convention `Hyp.ConsistentAt`). `walk_lower_intVal_nonneg`, `walk_lower_intVal`: the lower
  bound as a branch that agrees with an infeasible hypothesis, in the two conventions.

The adversary (`WalkLower.adversary`) uses the pinned hypotheses `x_i ≥ l_i`,
`x_i ≤ l_i - 1` of `DimLogLower.pinHyp`, whose label test is `DimLogLower.cons_of_max`: an
answer only has to be right in the coordinates farthest from the centre. It keeps a box of
centres, a product of integer intervals. At a query `p` it answers in every coordinate with
the direction of the end of the interval that is farther from `p_i`, and it moves one
coordinate `k`, one whose far end is farthest of all, to that far end. Every centre of the
box then has its largest distance equal to that of coordinate `k`, and a coordinate at this
distance on the wrong side must be the near end of an interval that `p_i` bisects; that one
end point is removed. So an answer costs one coordinate and at most one point of every other
interval (`WalkLower.step`), and a tree of height `h` cannot empty a box that has `h`
intervals with more than `h` points.
-/

namespace SPLP

open Finset

variable {ι : Type*}

namespace WalkLower

open DimLogLower

/-- **One answer costs one coordinate and one point per interval.** Centres `l_i + θ` with
integers `a_i ≤ l_i ≤ b_i`, and one interval `j` with at least two points. For every query
`p` there are an answer `z`, a coordinate `k` and a smaller box `a' ≤ l ≤ b'` such that
outside `k` the box lost at most its lowest point, and the farthest coordinates of every
centre of the smaller box are labelled correctly by `z`. -/
theorem step [Fintype ι] [DecidableEq ι] (θ : ℝ) (a b : ι → ℤ) (hab : ∀ i, a i ≤ b i) (j : ι)
    (hj : a j < b j) (p : ι → ℝ) :
    ∃ (z : ι → Bool) (k : ι) (a' b' : ι → ℤ),
      (∀ i, a i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ b i) ∧
      (∀ i, i ≠ k → a' i ≤ a i + 1 ∧ b' i = b i) ∧
      ∀ l : ι → ℤ, (∀ i, a' i ≤ l i ∧ l i ≤ b' i) →
        Points (fun i => (l i : ℝ) + θ) p z := by
  classical
  -- signed distances from `p` to the two ends of the intervals of centres
  obtain ⟨lo, hlo⟩ : ∃ lo : ι → ℝ, ∀ i, lo i = (a i : ℝ) + θ - p i := ⟨_, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ι → ℝ, ∀ i, hi i = (b i : ℝ) + θ - p i := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ι → ℝ, ∀ i, D i = max (-lo i) (hi i) := ⟨_, fun _ => rfl⟩
  have hlohi : ∀ i, lo i ≤ hi i := fun i => by
    have : (a i : ℝ) ≤ b i := by exact_mod_cast hab i
    rw [hlo, hhi]
    linarith
  have hDl : ∀ i, -lo i ≤ D i := fun i => by rw [hD]; exact le_max_left _ _
  have hDh : ∀ i, hi i ≤ D i := fun i => by rw [hD]; exact le_max_right _ _
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ D ⟨j, Finset.mem_univ j⟩
  have hk : ∀ i, D i ≤ D k := fun i => hk i (Finset.mem_univ i)
  have hDpos : 0 < D k := by
    have h1 : (a j : ℝ) + 1 ≤ b j := by exact_mod_cast hj
    have h2 := hk j
    have h3 := hDl j
    have h4 := hDh j
    rw [hlo] at h3
    rw [hhi] at h4
    linarith
  -- the far end of interval `k`
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = if -lo k ≤ hi k then b k else a k := ⟨_, rfl⟩
  have hek : a k ≤ e ∧ e ≤ b k := by
    rw [he]
    split_ifs
    · exact ⟨hab k, le_rfl⟩
    · exact ⟨le_rfl, hab k⟩
  refine ⟨fun i => decide (-lo i ≤ hi i), k,
    fun i => if i = k then e else if -lo i = hi i ∧ hi i = D k then a i + 1 else a i,
    fun i => if i = k then e else b i, fun i => ?_, fun i hik => ?_, fun l hl i hmax => ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      exact ⟨hek.1, le_rfl, hek.2⟩
    · simp only [hik, ite_false]
      by_cases ht : -lo i = hi i ∧ hi i = D k
      · simp only [ht, and_self, ite_true]
        have h1 : lo i < hi i := by linarith [ht.1, ht.2]
        rw [hlo, hhi] at h1
        have h2 : (a i : ℝ) < b i := by linarith
        have h3 : a i < b i := by exact_mod_cast h2
        omega
      · simp only [ht, ite_false]
        exact ⟨le_rfl, hab i, le_rfl⟩
  · simp only [hik, ite_false]
    refine ⟨?_, trivial⟩
    split_ifs <;> omega
  · -- the label test for a centre `l` of the smaller box
    obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, ∀ i, s i = (l i : ℝ) + θ - p i := ⟨_, fun _ => rfl⟩
    have hlk : l k = e := by
      have := hl k
      simp only [ite_true] at this
      omega
    have hsk : |s k| = D k ∧ (decide (-lo k ≤ hi k) = true → s k = D k) ∧
        (decide (-lo k ≤ hi k) = false → s k = -D k) := by
      by_cases hz : -lo k ≤ hi k
      · have h1 : s k = hi k := by rw [hs, hhi, hlk, he]; simp only [hz, ite_true]
        have h2 : D k = hi k := by rw [hD]; exact max_eq_right hz
        refine ⟨by rw [h1, h2, abs_of_pos (by linarith)], fun _ => by rw [h1, h2], fun h => ?_⟩
        simp [hz] at h
      · have h1 : s k = lo k := by rw [hs, hlo, hlk, he]; simp only [hz, ite_false]
        have h2 : D k = -lo k := by rw [hD]; exact max_eq_left (not_le.1 hz).le
        refine ⟨by rw [h1, h2, abs_of_neg (by linarith)], fun h => ?_,
          fun _ => by rw [h1, h2]; ring⟩
        simp [hz] at h
    have hsi : lo i ≤ s i ∧ s i ≤ hi i ∧
        (i ≠ k → -lo i = hi i → hi i = D k → lo i + 1 ≤ s i) := by
      have h1 := hl i
      have e1 := hs i
      have e2 := hlo i
      have e3 := hhi i
      by_cases hik : i = k
      · subst hik
        simp only [ite_true] at h1
        have h2 : ((a i : ℤ) : ℝ) ≤ l i := by exact_mod_cast (by omega : a i ≤ l i)
        have h3 : ((l i : ℤ) : ℝ) ≤ b i := by exact_mod_cast (by omega : l i ≤ b i)
        exact ⟨by linarith, by linarith, fun h => absurd rfl h⟩
      · simp only [hik, ite_false] at h1
        have h3 : ((l i : ℤ) : ℝ) ≤ b i := by exact_mod_cast h1.2
        by_cases ht : -lo i = hi i ∧ hi i = D k
        · simp only [ht, and_self, ite_true] at h1
          have h2 : ((a i : ℤ) : ℝ) + 1 ≤ l i := by exact_mod_cast h1.1
          exact ⟨by linarith, by linarith, fun _ _ _ => by linarith⟩
        · simp only [ht, ite_false] at h1
          have h2 : ((a i : ℤ) : ℝ) ≤ l i := by exact_mod_cast h1.1
          exact ⟨by linarith, by linarith, fun _ h4 h5 => absurd ⟨h4, h5⟩ ht⟩
    -- coordinate `i` is at the largest distance `D k`
    have hmk : |s k| ≤ |s i| := by
      have := hmax k
      simp only at this
      rw [hs k, hs i]
      exact this
    have habs : |s i| = D k := by
      refine le_antisymm ?_ (hsk.1 ▸ hmk)
      have h1 := hDl i
      have h2 := hDh i
      have h3 := hk i
      rw [abs_le]
      exact ⟨by linarith [hsi.1], by linarith [hsi.2.1]⟩
    show (decide (-lo i ≤ hi i) = true ∧ p i < (l i : ℝ) + θ) ∨
      (decide (-lo i ≤ hi i) = false ∧ (l i : ℝ) + θ < p i)
    have hsi' := hs i
    by_cases hik : i = k
    · subst hik
      by_cases hz : -lo i ≤ hi i
      · have h1 := hsk.2.1 (by simp [hz])
        exact Or.inl ⟨by simp [hz], by linarith⟩
      · have h1 := hsk.2.2 (by simp [hz])
        exact Or.inr ⟨by simp [hz], by linarith⟩
    · have h1 := hDl i
      have h2 := hDh i
      have h3 := hk i
      by_cases hz : -lo i ≤ hi i
      · refine Or.inl ⟨by simp [hz], ?_⟩
        rcases abs_cases (s i) with ⟨e1, _⟩ | ⟨e1, _⟩
        · linarith
        · -- `s i = -D k`: the interval is bisected, and its lowest point was removed
          exfalso
          have h4 : -lo i = hi i := by linarith [hsi.1]
          have h5 : hi i = D k := by linarith [hsi.1]
          have h6 := hsi.2.2 hik h4 h5
          linarith
      · refine Or.inr ⟨by simp [hz], ?_⟩
        have hz' := not_le.1 hz
        rcases abs_cases (s i) with ⟨e1, _⟩ | ⟨e1, _⟩
        · exfalso
          linarith [hsi.2.1]
        · linarith

/-- **The box adversary.** Centres `l_i + θ` with integers `a_i ≤ l_i ≤ b_i`. If `h`
coordinates have intervals with more than `h` points, a tree of height at most `h` has a
branch on which every answer labels the farthest coordinates of one centre of the box
correctly. -/
theorem adversary [Fintype ι] [DecidableEq ι] (θ : ℝ) {α : Type*} (S : Strat ι α) :
    ∀ (a b : ι → ℤ) (T : Finset ι), (∀ i, a i ≤ b i) → S.height ≤ T.card →
      (∀ i ∈ T, a i + (S.height : ℤ) ≤ b i) →
      ∃ l : ι → ℤ, (∀ i, a i ≤ l i ∧ l i ≤ b i) ∧
        ∃ x, S.Reaches (fun p z => Points (fun i => (l i : ℝ) + θ) p z) x := by
  induction S with
  | done x => exact fun a b T hab _ _ => ⟨a, fun i => ⟨le_rfl, hab i⟩, x, .done x⟩
  | ask p next ih =>
    intro a b T hab hcard hw
    simp only [Strat.height] at hcard hw
    obtain ⟨j, hjT⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hj : a j < b j := by
      have := hw j hjT
      push_cast at this
      omega
    obtain ⟨z, k, a', b', hbox, hoth, hpts⟩ := step θ a b hab j hj p
    have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
      Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
    have hcard' : (next z).height ≤ (T.erase k).card := by
      have := Finset.pred_card_le_card_erase (s := T) (a := k)
      omega
    obtain ⟨l, hl, x, hx⟩ := ih z a' b' (T.erase k) (fun i => (hbox i).2.1) hcard' (by
      intro i hi
      obtain ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      obtain ⟨h1, h2⟩ := hoth i hik
      have := hw i hiT
      rw [h2]
      push_cast at this
      omega)
    exact ⟨l, fun i => ⟨(hbox i).1.trans (hl i).1, (hl i).2.trans (hbox i).2.2⟩, x,
      .ask (hpts l hl) hx⟩

end WalkLower

open DimLogLower in
/-- **The lower bound `min (N, 2R - 1) + 1`, preprint's convention.** `N` coordinates,
integer demands in `[-R, R]`. Every decision tree of height `h` with `h ≤ N` and
`h + 1 ≤ 2R` has a branch all of whose answers agree, in the convention `Hyp.ConsistentAt`,
with an infeasible hypothesis. -/
theorem walk_lower_intVal_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    {α : Type*} (S : Strat ι α) (hN : S.height ≤ Fintype.card ι)
    (hR : S.height + 1 ≤ 2 * R) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) a := by
  obtain ⟨l, hl, x, hx⟩ := WalkLower.adversary ((1 : ℝ) / 2 - R) S (fun _ => 0)
    (fun _ => 2 * (R : ℤ) - 1) Finset.univ (fun _ => by omega)
    (by rw [Finset.card_univ]; exact hN) (fun i _ => by omega)
  have hlt : ∀ i, (l i).toNat < 2 * R := fun i => by
    have := hl i
    omega
  obtain ⟨v, hv⟩ : ∃ v : ι → Fin (2 * R), ∀ i, ((v i : ℕ) : ℤ) = l i :=
    ⟨fun i => ⟨(l i).toNat, hlt i⟩, fun i => Int.toNat_of_nonneg (hl i).1⟩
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

/-- `walk_lower_intVal_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem walk_lower_intVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ) {α : Type*}
    (S : Strat ι α) (hN : S.height ≤ Fintype.card ι) (hR : S.height + 1 ≤ 2 * R) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) a := by
  obtain ⟨H, hinf, a, ha⟩ := walk_lower_intVal_nonneg R S hN hR
  exact ⟨H, hinf, a, Strat.Reaches.weaken (fun _ _ h => h.pos) ha⟩

/-- **At least `min (N, 2R - 1) + 1` queries.** `N` coordinates, integer demands in
`[-R, R]`. No decision tree of height `h` with `h ≤ N` and `h + 1 ≤ 2R` solves the price
problem: some hypothesis agrees (weak convention) with all answers of a branch whose result
misses one of its demands. (`dim_lower_intVal_misses` is the case `h ≤ N`, `N + 1 ≤ R`.) -/
theorem walk_lower_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : S.height ≤ Fintype.card ι) (hR : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := walk_lower_intVal R S hN hR
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- `walk_lower_intVal_misses` in the preprint's convention (labels constrained also at
maximum surplus zero). -/
theorem walk_lower_intVal_misses_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (S : Strat ι (ι → ℝ)) (hN : S.height ≤ Fintype.card ι) (hR : S.height + 1 ≤ 2 * R) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := walk_lower_intVal_nonneg R S hN hR
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

/-- **The half-step walk as a strategy: `2R` queries on any number of coordinates.** Integer
demands in `[-R, R]`. The walk from the origin with `2R` label queries is a decision tree of
height at most `2R` whose result meets every demand of every hypothesis that agrees with all
answers on the branch (weak convention). -/
theorem walk_strategy_intVal [Fintype ι] [DecidableEq ι] (R : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine ⟨walkStrat (2 * R) (fun _ => 0), (walkStrat_height _ _).le, fun H x hx => ?_⟩
  refine walkStrat_meets (fun _ => 0) (intVal_intAt_origin R H) R (fun s hs => ?_) hx
  have := intVal_surplus_origin_le R H s hs
  push_cast at this
  linarith

/-- **For `N ≥ 2R - 1` the number of queries is exactly `2R`.** `N` coordinates with
`2R ≤ N + 1`, integer demands in `[-R, R]`, weak convention. There is a decision tree of
height at most `2R` whose result meets every demand of every hypothesis that agrees with all
answers on the branch (the half-step walk), and for every decision tree of height at most
`2R - 1` some hypothesis agrees with all answers of a branch whose result misses one of its
demands. -/
theorem walk_optimal_intVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 2 * R ≤ Fintype.card ι + 1) :
    (∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat ι (ι → ℝ), S.height + 1 ≤ 2 * R →
      ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨walk_strategy_intVal R, fun S hS => walk_lower_intVal_misses R S (by omega) hS⟩

/-- `walk_optimal_intVal` in the preprint's convention `Hyp.ConsistentAt` (labels constrained
also at maximum surplus zero): for `2R ≤ N + 1` the half-step walk of height `2R` is still
correct, since a branch that agrees in this convention agrees in the weak one, and every
decision tree of height at most `2R - 1` fails. -/
theorem walk_optimal_intVal_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hN : 2 * R ≤ Fintype.card ι + 1) :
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
    fun S hS => walk_lower_intVal_misses_nonneg R S (by omega) hS⟩

/-- An instance of `walk_lower_intVal_misses`: three coordinates, integer demands in
`[-2, 2]`: no decision tree of height at most 3 solves the price problem (the walk has
height 4). -/
theorem walk_lower_fin_three (S : Strat (Fin 3) (Fin 3 → ℝ)) (hS : S.height ≤ 3) :
    ∃ (H : Hyp (Fin 3) (Fin (2 * 2 + 1))) (x : Fin 3 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal 2) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal 2 (H.a s) ≤ sp x s :=
  walk_lower_intVal_misses 2 S (by simpa using hS) (by omega)

end SPLP
