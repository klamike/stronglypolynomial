import Mathlib
import SPLP.ContractionRealize
import SPLP.Amortized

/-!
# From an adversary of the price search to a contraction

The lower bounds of the price search are proved against an adversary that answers as a
pinned hypothesis allows: at a query `p` the answer has to be right only in the coordinates
farthest from a hidden centre `m` (`DimLogLower.Points m p z`); the other signs are the
adversary's choice. The signs of `f p - p` for a max-norm contraction `f` with fixed point
`m` are such answers (`points_of_lipschitz`), but not every such sequence of answers comes
from a contraction: by `signData_iff_exists_lipschitz` the answers at two different queries
constrain each other.

This file shows that the constraint between queries costs the adversary nothing.

* `fixAns γ hist p z`: the answer `z` at `p` with every sign that would contradict an earlier
  answer of `hist` (in the sense of `SignData`) reversed.
* `signData_cons_fixAns`: if the history is consistent with the centre `m` and `z` is
  admissible for `m` at `p` (`RightFor γ m p z`), the history extended by the repaired answer
  is consistent with `m`. The reason is that the cones are nested (`Apart.trans`): a sign
  that an earlier answer forces excludes no centre that the earlier answer left.
* `Strat.repair γ hist S`: the tree `S` in which every answer is repaired before it is used;
  `Strat.repair_height_le`: it is not higher than `S`.
* `repair_trace` and `transfer` (**the transfer**): for every tree `S` there is a tree `S'`,
  not higher, such that every branch of `S'` whose answers are admissible for a centre `m`
  and the factor `1 - γ` gives a branch of `S` with the same result whose queries and answers
  are `SignData γ m`.
* `contraction_of_rightFor`: hence (for `γ ≤ 1`) a map `f`, `(1 - γ)`-Lipschitz in the max
  norm with `f m = m`, such that `S` reaches that result when every query `p` is answered by
  the strict signs of `f p - p`.
* `exists_margin`: finitely many queries that are consistent for `γ = 0` are consistent for
  some `γ > 0`.
* `contraction_of_points`: for the pinned label rule `DimLogLower.Points m` itself the map
  is a contraction with some factor `1 - γ < 1`; **`γ` depends on the branch**. A statement
  with a factor fixed in advance needs an adversary for `RightFor γ`, which asks more than
  `Points` (`le_of_apart`); `SPLP/ContractionLower.lean` has one for two coordinates.
* `contraction_fails_of_survives` (**lower bounds**): if every tree of height at most
  `n + 1` has a branch admissible for some centre of a set `C` whose points are at least
  `2 ρ` apart, then for every tree `S` of height at most `n` with results in `ι → ℝ` there is
  a `(1 - γ)`-Lipschitz map with fixed point in `C` on which `S`, answered by the strict
  signs, returns a point at distance at least `ρ` from the fixed point.
  `contraction_fails_of_points`: the same from the pinned label rule, with some `γ > 0`.
-/

namespace SPLP

open Finset

variable {ι α : Type*} [Fintype ι]

/-! ### Small facts about `SignData` -/

/-- `SignData` depends only on which labelled queries occur. -/
theorem SignData.subset {γ : ℝ} {m : ι → ℝ} {D D' : List ((ι → ℝ) × (ι → Bool))}
    (h : SignData γ m D) (hsub : ∀ q ∈ D', q ∈ D) : SignData γ m D' :=
  ⟨fun q hq q' hq' => h.1 q (hsub q hq) q' (hsub q' hq'), fun q hq => h.2 q (hsub q hq)⟩

/-- No answer is admissible at the centre itself. -/
theorem not_rightFor_self [Nonempty ι] {γ : ℝ} (m : ι → ℝ) (z : ι → Bool) :
    ¬ RightFor γ m m z := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ha : Apart γ m m i := by
    unfold Apart
    simp
  cases hz : z i
  · exact (h i).2 hz ha
  · exact (h i).1 hz ha

/-! ### Repairing an answer -/

open Classical in
/-- The answer `z` at `p`, with every sign reversed that contradicts an earlier answer: `+`
in a coordinate in which `p` is apart above an earlier query labelled `-` becomes `-`, and
`-` in a coordinate in which an earlier query labelled `+` is apart above `p` becomes `+`. -/
noncomputable def fixAns (γ : ℝ) (hist : List ((ι → ℝ) × (ι → Bool))) (p : ι → ℝ)
    (z : ι → Bool) : ι → Bool := fun i =>
  if z i = true then decide (¬ ∃ q ∈ hist, q.2 i = false ∧ Apart γ p q.1 i)
  else decide (∃ q ∈ hist, q.2 i = true ∧ Apart γ q.1 p i)

theorem fixAns_true {γ : ℝ} {hist : List ((ι → ℝ) × (ι → Bool))} {p : ι → ℝ} {z : ι → Bool}
    {i : ι} (h : fixAns γ hist p z i = true) :
    (z i = true ∧ ¬ ∃ q ∈ hist, q.2 i = false ∧ Apart γ p q.1 i) ∨
      (z i = false ∧ ∃ q ∈ hist, q.2 i = true ∧ Apart γ q.1 p i) := by
  unfold fixAns at h
  cases hz : z i
  · right
    simp only [hz, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
    exact ⟨rfl, h⟩
  · left
    simp only [hz, ite_true, decide_eq_true_eq] at h
    exact ⟨rfl, h⟩

theorem fixAns_false {γ : ℝ} {hist : List ((ι → ℝ) × (ι → Bool))} {p : ι → ℝ} {z : ι → Bool}
    {i : ι} (h : fixAns γ hist p z i = false) :
    (z i = true ∧ ∃ q ∈ hist, q.2 i = false ∧ Apart γ p q.1 i) ∨
      (z i = false ∧ ¬ ∃ q ∈ hist, q.2 i = true ∧ Apart γ q.1 p i) := by
  unfold fixAns at h
  cases hz : z i
  · right
    simp only [hz, Bool.false_eq_true, ite_false, decide_eq_false_iff_not] at h
    exact ⟨rfl, h⟩
  · left
    simp only [hz, ite_true, decide_eq_false_iff_not, not_not] at h
    exact ⟨rfl, h⟩

/-- **A repaired answer keeps the history consistent and keeps the centre.** Let `γ ≤ 1`. If
the history is consistent with the centre `m` and the answer `z` at `p` is admissible for
`m`, then the history extended by `(p, fixAns γ hist p z)` is consistent with `m`. -/
theorem signData_cons_fixAns {γ : ℝ} (hγ : γ ≤ 1) {m : ι → ℝ}
    {hist : List ((ι → ℝ) × (ι → Bool))} (h : SignData γ m hist) {p : ι → ℝ} {z : ι → Bool}
    (hz : RightFor γ m p z) : SignData γ m ((p, fixAns γ hist p z) :: hist) := by
  obtain ⟨hpair, hright⟩ := h
  have hnew_true : ∀ i, fixAns γ hist p z i = true →
      ∀ q' ∈ hist, q'.2 i = false → ¬ Apart γ p q'.1 i := by
    intro i hi q' hq' hf ha
    rcases fixAns_true hi with ⟨-, hno⟩ | ⟨-, q₀, hq₀, ht, ha₀⟩
    · exact hno ⟨q', hq', hf, ha⟩
    · exact hpair q₀ hq₀ q' hq' i ht hf (ha₀.trans hγ ha)
  have hnew_false : ∀ i, fixAns γ hist p z i = false →
      ∀ q ∈ hist, q.2 i = true → ¬ Apart γ q.1 p i := by
    intro i hi q hq ht ha
    rcases fixAns_false hi with ⟨-, q₀, hq₀, hf, ha₀⟩ | ⟨-, hno⟩
    · exact hpair q hq q₀ hq₀ i ht hf (ha.trans hγ ha₀)
    · exact hno ⟨q, hq, ht, ha⟩
  refine ⟨?_, ?_⟩
  · intro q hq q' hq' i ht hf
    rcases List.mem_cons.1 hq with rfl | hq <;> rcases List.mem_cons.1 hq' with rfl | hq'
    · rw [ht] at hf
      exact Bool.noConfusion hf
    · exact hnew_true i ht q' hq' hf
    · exact hnew_false i hf q hq ht
    · exact hpair q hq q' hq' i ht hf
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · intro i
      constructor
      · intro hi ha
        rcases fixAns_true hi with ⟨hzi, -⟩ | ⟨-, q₀, hq₀, ht, ha₀⟩
        · exact (hz i).1 hzi ha
        · exact (hright q₀ hq₀ i).1 ht (ha₀.trans hγ ha)
      · intro hi ha
        rcases fixAns_false hi with ⟨-, q₀, hq₀, hf, ha₀⟩ | ⟨hzi, -⟩
        · exact (hright q₀ hq₀ i).2 hf (ha.trans hγ ha₀)
        · exact (hz i).2 hzi ha
    · exact hright q hq

/-! ### Repairing a tree -/

/-- The tree `S` with every answer repaired against the history before it is used. -/
noncomputable def Strat.repair (γ : ℝ) :
    Strat ι α → List ((ι → ℝ) × (ι → Bool)) → Strat ι α
  | .done a, _ => .done a
  | .ask p next, hist =>
    .ask p (fun z => (next (fixAns γ hist p z)).repair γ ((p, fixAns γ hist p z) :: hist))

/-- Repairing does not make a tree higher. -/
theorem Strat.repair_height_le [DecidableEq ι] (γ : ℝ) (S : Strat ι α)
    (hist : List ((ι → ℝ) × (ι → Bool))) : (S.repair γ hist).height ≤ S.height := by
  induction S generalizing hist with
  | done a => simp [Strat.repair, Strat.height]
  | ask p next ih =>
    simp only [Strat.repair, Strat.height]
    refine Nat.succ_le_succ (Finset.sup_le (fun z _ => ?_))
    exact (ih (fixAns γ hist p z) _).trans
      (Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _))

/-- **A branch of the repaired tree is a branch of the tree with consistent answers.** Let
`γ ≤ 1` and let the history be consistent with the centre `m`. If the repaired tree reaches
`r` on a branch whose answers are admissible for `m`, then `S` has a branch with result `r`
whose queries and answers, together with the history, are consistent with `m`. -/
theorem repair_trace {γ : ℝ} (hγ : γ ≤ 1) (m : ι → ℝ) (S : Strat ι α) :
    ∀ hist : List ((ι → ℝ) × (ι → Bool)), SignData γ m hist → ∀ r : α,
      (S.repair γ hist).Reaches (fun p z => RightFor γ m p z) r →
      ∃ tr, S.Trace tr r ∧ SignData γ m (tr ++ hist) := by
  induction S with
  | done a =>
    intro hist hh r hr
    simp only [Strat.repair] at hr
    cases hr
    exact ⟨[], .done a, by simpa using hh⟩
  | ask p next ih =>
    intro hist hh r hr
    simp only [Strat.repair] at hr
    cases hr with
    | @ask _ _ z _ hok rest =>
      obtain ⟨tr, ht, hd⟩ := ih (fixAns γ hist p z) _ (signData_cons_fixAns hγ hh hok) r rest
      refine ⟨(p, fixAns γ hist p z) :: tr, .ask ht, hd.subset (fun q hq => ?_)⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hq ⊢
      tauto

/-- **The transfer.** Let `γ ≤ 1`. For every tree `S` there is a tree `S'`, not higher, such
that for every centre `m`: if `S'` reaches `r` on a branch whose answers are admissible for
`m` and the factor `1 - γ`, then `S` has a branch with result `r` whose queries and answers
are consistent with `m` in the sense of `SignData γ m`. -/
theorem transfer [DecidableEq ι] {γ : ℝ} (hγ : γ ≤ 1) (S : Strat ι α) :
    ∃ S' : Strat ι α, S'.height ≤ S.height ∧ ∀ (m : ι → ℝ) (r : α),
      S'.Reaches (fun p z => RightFor γ m p z) r → ∃ tr, S.Trace tr r ∧ SignData γ m tr := by
  refine ⟨S.repair γ [], S.repair_height_le γ [], fun m r hr => ?_⟩
  obtain ⟨tr, ht, hd⟩ := repair_trace hγ m S [] ⟨by simp, by simp⟩ r hr
  exact ⟨tr, ht, by simpa using hd⟩

/-- A branch with consistent answers is a branch answered by the strict signs of a
`(1 - γ)`-Lipschitz map with fixed point `m`. -/
theorem reaches_strictSigns_of_signData {γ : ℝ} (hγ : γ ≤ 1) {m : ι → ℝ} {S : Strat ι α}
    {tr : List ((ι → ℝ) × (ι → Bool))} {r : α} (ht : S.Trace tr r) (hd : SignData γ m tr) :
    ∃ f : (ι → ℝ) → (ι → ℝ), (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f m = m ∧
      S.Reaches (fun p z => StrictSigns f p z) r := by
  obtain ⟨f, hf, hm, hs⟩ := (signData_iff_exists_lipschitz hγ m tr).1 hd
  exact ⟨f, hf, hm, Strat.reaches_iff_trace.2 ⟨tr, ht, hs⟩⟩

/-- **From admissible answers to a contraction.** Let `γ ≤ 1`. For every tree `S` there is a
tree `S'`, not higher, such that for every centre `m`: if `S'` reaches `r` on a branch whose
answers are admissible for `m` and the factor `1 - γ`, then there is a map `f` with
`dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm and `f m = m` such that
`S` reaches `r` on a branch on which every query `p` is answered by the strict signs of
`f p - p`. -/
theorem contraction_of_rightFor [DecidableEq ι] {γ : ℝ} (hγ : γ ≤ 1) (S : Strat ι α) :
    ∃ S' : Strat ι α, S'.height ≤ S.height ∧ ∀ (m : ι → ℝ) (r : α),
      S'.Reaches (fun p z => RightFor γ m p z) r →
      ∃ f : (ι → ℝ) → (ι → ℝ), (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f m = m ∧
        S.Reaches (fun p z => StrictSigns f p z) r := by
  obtain ⟨S', hS', h⟩ := transfer hγ S
  refine ⟨S', hS', fun m r hr => ?_⟩
  obtain ⟨tr, ht, hd⟩ := h m r hr
  exact reaches_strictSigns_of_signData hγ ht hd

/-! ### A margin for finitely many queries -/

theorem eventually_forall_mem_list {β : Type*} {l : Filter ℝ} (D : List β) (P : ℝ → β → Prop)
    (h : ∀ q ∈ D, ∀ᶠ γ in l, P γ q) : ∀ᶠ γ in l, ∀ q ∈ D, P γ q := by
  induction D with
  | nil => exact Filter.Eventually.of_forall (fun γ q hq => by simp at hq)
  | cons q D ih =>
    have h1 := h q List.mem_cons_self
    have h2 := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    filter_upwards [h1, h2] with γ g1 g2 q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact g1
    · exact g2 q' hq'

theorem eventually_not_apart {a b : ι → ℝ} {i : ι} (h : ¬ Apart 0 a b i) :
    ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ¬ Apart γ a b i := by
  have hlt : a i - b i < (1 - (0 : ℝ)) * dist a b := by
    unfold Apart at h
    exact not_le.1 h
  have hc : Filter.Tendsto (fun γ : ℝ => (1 - γ) * dist a b) (nhds 0)
      (nhds ((1 - (0 : ℝ)) * dist a b)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
  have he : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), a i - b i < (1 - γ) * dist a b :=
    (hc.eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with γ hγ
  unfold Apart
  exact not_le.2 hγ

/-- **A margin.** Finitely many labelled queries that are consistent with the centre `m` for
`γ = 0` are consistent with `m` for some `γ` with `0 < γ ≤ 1`. -/
theorem exists_margin {m : ι → ℝ} {D : List ((ι → ℝ) × (ι → Bool))} (h : SignData 0 m D) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ SignData γ m D := by
  obtain ⟨hpair, hright⟩ := h
  have e1 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ q ∈ D, ∀ q' ∈ D, ∀ i,
      q.2 i = true → q'.2 i = false → ¬ Apart γ q.1 q'.1 i := by
    refine eventually_forall_mem_list D _ (fun q hq => ?_)
    refine eventually_forall_mem_list D _ (fun q' hq' => ?_)
    rw [Filter.eventually_all]
    intro i
    by_cases h1 : q.2 i = true ∧ q'.2 i = false
    · filter_upwards [eventually_not_apart (hpair q hq q' hq' i h1.1 h1.2)] with γ hγ _ _
      exact hγ
    · exact Filter.Eventually.of_forall (fun γ ht hf => absurd ⟨ht, hf⟩ h1)
  have e2 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ q ∈ D, RightFor γ m q.1 q.2 := by
    refine eventually_forall_mem_list D _ (fun q hq => ?_)
    unfold RightFor
    rw [Filter.eventually_all]
    intro i
    have a1 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), q.2 i = true → ¬ Apart γ q.1 m i := by
      by_cases h1 : q.2 i = true
      · filter_upwards [eventually_not_apart ((hright q hq i).1 h1)] with γ hγ _
        exact hγ
      · exact Filter.Eventually.of_forall (fun γ ht => absurd ht h1)
    have a2 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), q.2 i = false → ¬ Apart γ m q.1 i := by
      by_cases h1 : q.2 i = false
      · filter_upwards [eventually_not_apart ((hright q hq i).2 h1)] with γ hγ _
        exact hγ
      · exact Filter.Eventually.of_forall (fun γ ht => absurd ht h1)
    filter_upwards [a1, a2] with γ g1 g2
    exact ⟨g1, g2⟩
  have e3 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < γ := self_mem_nhdsWithin
  have e4 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), γ ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨γ, g1, g2, g3, g4⟩ := (e1.and (e2.and (e3.and e4))).exists
  exact ⟨γ, g3, g4, g1, g2⟩

/-- **From the pinned label rule to a contraction.** For every tree `S` there is a tree `S'`,
not higher, such that for every centre `m`: if `S'` reaches `r` on a branch on which every
answer is right in the coordinates farthest from `m` (`DimLogLower.Points m`), then there
are `γ` with `0 < γ ≤ 1` and a map `f` with `dist (f x) (f y) ≤ (1 - γ) dist x y` for all
`x, y` in the max norm and `f m = m` such that `S` reaches `r` on a branch on which every
query `p` is answered by the strict signs of `f p - p`. The number `γ` depends on the
branch. -/
theorem contraction_of_points [DecidableEq ι] (S : Strat ι α) :
    ∃ S' : Strat ι α, S'.height ≤ S.height ∧ ∀ (m : ι → ℝ) (r : α),
      S'.Reaches (fun p z => DimLogLower.Points m p z) r →
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ f : (ι → ℝ) → (ι → ℝ),
        (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f m = m ∧
        S.Reaches (fun p z => StrictSigns f p z) r := by
  obtain ⟨S', hS', h⟩ := transfer (γ := 0) (by norm_num) S
  refine ⟨S', hS', fun m r hr => ?_⟩
  obtain ⟨tr, ht, hd⟩ := h m r
    (hr.mono (fun p z hp => (points_iff_rightFor_zero m p z).1 hp))
  obtain ⟨γ, h0, h1, hd'⟩ := exists_margin hd
  exact ⟨γ, h0, h1, reaches_strictSigns_of_signData h1 ht hd'⟩

/-! ### Lower bounds for trees that return a point -/

theorem Strat.height_ask_done [DecidableEq ι] (p : ι → ℝ) (a : α) :
    (Strat.ask p (fun _ => Strat.done a)).height = 1 := by
  simp [Strat.height]

/-- **A lower bound for the price search with admissible answers is a lower bound for
contractions.** Let `γ ≤ 1`, let `C` be a set of points any two of which are at distance at
least `2 ρ`, and suppose that every tree of height at most `n + 1` has a branch on which
every answer is admissible for one centre of `C` and the factor `1 - γ`. Then for every tree
`S` of height at most `n` whose results are points there are a centre `v` in `C` and a map
`f` with `dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm and `f v = v`
such that `S`, on a branch on which every query `p` is answered by the strict signs of
`f p - p`, returns a point `r` with `dist r v ≥ ρ`. -/
theorem contraction_fails_of_survives [DecidableEq ι] [Nonempty ι] {γ : ℝ} (hγ : γ ≤ 1)
    (C : Set (ι → ℝ)) (ρ : ℝ) (hsep : ∀ c ∈ C, ∀ c' ∈ C, dist c c' < 2 * ρ → c = c') (n : ℕ)
    (hsurv : ∀ T : Strat ι (ι → ℝ), T.height ≤ n + 1 →
      ∃ c ∈ C, ∃ r, T.Reaches (fun p z => RightFor γ c p z) r)
    (S : Strat ι (ι → ℝ)) (hS : S.height ≤ n) :
    ∃ v ∈ C, ∃ f : (ι → ℝ) → (ι → ℝ), (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧
      f v = v ∧ ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ ρ ≤ dist r v := by
  classical
  -- after the result `a`, ask at the centre of `C` nearest to `a`, if one is within `ρ`
  let near : (ι → ℝ) → (ι → ℝ) := fun a =>
    if h : ∃ c ∈ C, dist a c < ρ then h.choose else a
  let S₁ : Strat ι (ι → ℝ) := S.bind (fun a => Strat.ask (near a) (fun _ => Strat.done a))
  have hS₁ : S₁.height ≤ n + 1 :=
    (Strat.height_bind_le S _ 1 (fun a => (Strat.height_ask_done _ a).le)).trans
      (Nat.add_le_add_right hS 1)
  obtain ⟨S', hS', htr⟩ := transfer hγ S₁
  obtain ⟨c, hc, r, hr⟩ := hsurv S' (hS'.trans hS₁)
  obtain ⟨tr, ht, hd⟩ := htr c r hr
  obtain ⟨a, tr₁, tr₂, h1, h2, rfl⟩ := (Strat.trace_bind_iff S _ tr r).1 ht
  obtain ⟨z, tr', rfl, h3⟩ := Strat.trace_ask_iff.1 h2
  obtain ⟨rfl, rfl⟩ := Strat.trace_done_iff.1 h3
  -- the last query is not the centre
  have hne : near r ≠ c := by
    intro he
    have hlast : RightFor γ c (near r) z := hd.2 (near r, z) (by simp)
    rw [he] at hlast
    exact not_rightFor_self c z hlast
  have hfar : ρ ≤ dist r c := by
    by_contra hcon
    have hex : ∃ c' ∈ C, dist r c' < ρ := ⟨c, hc, not_le.1 hcon⟩
    have hnear : near r = hex.choose := by
      simp only [near, hex, ↓reduceDIte]
    obtain ⟨hc', hd'⟩ := hex.choose_spec
    have h4 := dist_triangle c r hex.choose
    rw [dist_comm c r] at h4
    have h5 := hsep c hc _ hc' (by linarith [not_le.1 hcon])
    exact hne (hnear.trans h5.symm)
  obtain ⟨f, hf, hm, hreach⟩ := reaches_strictSigns_of_signData hγ h1
    (hd.subset (fun q hq => List.mem_append_left _ hq))
  exact ⟨c, hc, f, hf, hm, r, hreach, hfar⟩

/-- **A lower bound for the price search against pinned hypotheses is a lower bound for
contractions, with a factor that depends on the tree.** Let `C` be a set of points any two of
which are at distance at least `2 ρ`, and suppose that every tree of height at most `n + 1`
has a branch on which every answer is right in the coordinates farthest from one centre of
`C` (`DimLogLower.Points`). Then for every tree `S` of height at most `n` whose results are
points there are `γ` with `0 < γ ≤ 1`, a centre `v` in `C` and a map `f` with
`dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm and `f v = v` such that
`S`, on a branch on which every query `p` is answered by the strict signs of `f p - p`,
returns a point `r` with `dist r v ≥ ρ`. -/
theorem contraction_fails_of_points [DecidableEq ι] [Nonempty ι]
    (C : Set (ι → ℝ)) (ρ : ℝ) (hsep : ∀ c ∈ C, ∀ c' ∈ C, dist c c' < 2 * ρ → c = c') (n : ℕ)
    (hsurv : ∀ T : Strat ι (ι → ℝ), T.height ≤ n + 1 →
      ∃ c ∈ C, ∃ r, T.Reaches (fun p z => DimLogLower.Points c p z) r)
    (S : Strat ι (ι → ℝ)) (hS : S.height ≤ n) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ v ∈ C, ∃ f : (ι → ℝ) → (ι → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧
      f v = v ∧ ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ ρ ≤ dist r v := by
  classical
  let near : (ι → ℝ) → (ι → ℝ) := fun a =>
    if h : ∃ c ∈ C, dist a c < ρ then h.choose else a
  let S₁ : Strat ι (ι → ℝ) := S.bind (fun a => Strat.ask (near a) (fun _ => Strat.done a))
  have hS₁ : S₁.height ≤ n + 1 :=
    (Strat.height_bind_le S _ 1 (fun a => (Strat.height_ask_done _ a).le)).trans
      (Nat.add_le_add_right hS 1)
  obtain ⟨S', hS', htr⟩ := transfer (γ := 0) (by norm_num) S₁
  obtain ⟨c, hc, r, hr⟩ := hsurv S' (hS'.trans hS₁)
  obtain ⟨tr, ht, hd⟩ := htr c r
    (hr.mono (fun p z hp => (points_iff_rightFor_zero c p z).1 hp))
  obtain ⟨a, tr₁, tr₂, h1, h2, rfl⟩ := (Strat.trace_bind_iff S _ tr r).1 ht
  obtain ⟨z, tr', rfl, h3⟩ := Strat.trace_ask_iff.1 h2
  obtain ⟨rfl, rfl⟩ := Strat.trace_done_iff.1 h3
  have hne : near r ≠ c := by
    intro he
    have hlast : RightFor 0 c (near r) z := hd.2 (near r, z) (by simp)
    rw [he] at hlast
    exact not_rightFor_self c z hlast
  have hfar : ρ ≤ dist r c := by
    by_contra hcon
    have hex : ∃ c' ∈ C, dist r c' < ρ := ⟨c, hc, not_le.1 hcon⟩
    have hnear : near r = hex.choose := by
      simp only [near, hex, ↓reduceDIte]
    obtain ⟨hc', hd'⟩ := hex.choose_spec
    have h4 := dist_triangle c r hex.choose
    rw [dist_comm c r] at h4
    have h5 := hsep c hc _ hc' (by linarith [not_le.1 hcon])
    exact hne (hnear.trans h5.symm)
  obtain ⟨γ, g0, g1, hd'⟩ := exists_margin
    (hd.subset (fun q hq => List.mem_append_left _ hq) : SignData 0 c tr₁)
  obtain ⟨f, hf, hm, hreach⟩ := reaches_strictSigns_of_signData g1 h1 hd'
  exact ⟨γ, g0, g1, c, hc, f, hf, hm, r, hreach, hfar⟩

end SPLP
