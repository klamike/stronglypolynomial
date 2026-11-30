import Mathlib
import SPLP.TieTwoRank

/-!
# One query against centres with at most two tied classes

The two cases of the adversary of `SPLP/TieTwoAdversary.lean`, for a finite set `T` of centres
`ctr c` and a query `p`, with the relations of `SPLP/TieTwoRank.lean`.

A centre is *wild* (`TieTwo.Wild`) if three of its farthest coordinates are not constant on `T`
and pairwise not linked at `p` on `T`; otherwise it is *tame*: its farthest coordinates that are
not constant on `T` fall into at most two link classes.

* `TieTwo.caseTame`: some answer at `p` is right, on all farthest coordinates, for at least a
  quarter of the tame centres other than `p`. (The labels of constant coordinates are known;
  the labels of a link class are known up to one sign; a tame centre prescribes at most two of
  these signs, and `TieTwo.quarter` finds signs that serve a quarter of the centres.)
* `TieTwo.caseWild`: the wild centres are shared among at most `4 N³` pairs of tie hyperplanes
  (an ordered triple of coordinates and two signs). The fullest pair holds a subset `T'` on
  which, by `TieTwo.spans_drop`, every spanning set loses two coordinates.
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieTwo

open DimLogLower

/-- A centre is wild at `p` on `T`: three of its farthest coordinates are not constant on `T`
and pairwise not linked at `p` on `T`. -/
def Wild (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (c : κ) : Prop :=
  ∃ i j k, IsMax (ctr c) p i ∧ IsMax (ctr c) p j ∧ IsMax (ctr c) p k ∧
    ¬ Cst ctr T i ∧ ¬ Cst ctr T j ∧ ¬ Cst ctr T k ∧
    ¬ Lnk ctr T p i j ∧ ¬ Lnk ctr T p i k ∧ ¬ Lnk ctr T p j k

/-- Prescribing two values of a function `ι → Bool` leaves at least a quarter of all
functions. -/
theorem card_univ_le_four [Fintype ι] [DecidableEq ι] (r₁ r₂ : ι) (f : ι → Bool) :
    (Finset.univ : Finset (ι → Bool)).card ≤
      4 * ((Finset.univ : Finset (ι → Bool)).filter
        fun o => o r₁ = f r₁ ∧ o r₂ = f r₂).card := by
  have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ι → Bool)))
    (t := ((Finset.univ : Finset (ι → Bool)).filter fun o => o r₁ = f r₁ ∧ o r₂ = f r₂) ×ˢ
      (Finset.univ : Finset (Bool × Bool)))
    (fun o => (Function.update (Function.update o r₁ (f r₁)) r₂ (f r₂), (o r₁, o r₂))) ?_ ?_
  · rw [Finset.card_product, h4] at h
    omega
  · intro o _
    have e1 : Function.update (Function.update o r₁ (f r₁)) r₂ (f r₂) r₁ = f r₁ := by
      by_cases h : r₁ = r₂
      · subst h
        simp
      · simp [h]
    have e2 : Function.update (Function.update o r₁ (f r₁)) r₂ (f r₂) r₂ = f r₂ := by simp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_univ,
      Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact ⟨e1, e2⟩
  · intro o _ o' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    funext x
    by_cases hx2 : x = r₂
    · subst hx2
      exact h3
    · by_cases hx1 : x = r₁
      · subst hx1
        exact h2
      · have := congrFun h1 x
        simpa [Function.update_apply, hx1, hx2] using this

open Classical in
/-- **A quarter.** Each `c ∈ G` prescribes the values of a function `o : ι → Bool` at two
points (`o (r₁ c) = f c (r₁ c)` and `o (r₂ c) = f c (r₂ c)`). Some `o` meets the prescriptions
of at least a quarter of `G`. -/
theorem quarter [Fintype ι] [DecidableEq ι] (G : Finset κ) (r₁ r₂ : κ → ι)
    (f : κ → ι → Bool) :
    ∃ o : ι → Bool,
      G.card ≤ 4 * (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    (fun o => (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card)
    Finset.univ_nonempty
  refine ⟨o, ?_⟩
  have hsw : ∑ c ∈ G, ((Finset.univ : Finset (ι → Bool)).filter
        fun o => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card
      = ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
        (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : G.card * (Finset.univ : Finset (ι → Bool)).card
      ≤ 4 * ∑ c ∈ G, ((Finset.univ : Finset (ι → Bool)).filter
        fun o => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c _ => card_univ_le_four (r₁ c) (r₂ c) (f c)
  have h2 : ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
        (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card
      ≤ (Finset.univ : Finset (ι → Bool)).card *
        (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (ι → Bool))
      (fun o => (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card) _
      (fun b hb => ho b hb)
    simpa [smul_eq_mul] using this
  have hpos : 0 < (Finset.univ : Finset (ι → Bool)).card :=
    Finset.card_pos.2 Finset.univ_nonempty
  rw [hsw] at h1
  have h3 : (Finset.univ : Finset (ι → Bool)).card * G.card
      ≤ (Finset.univ : Finset (ι → Bool)).card *
        (4 * (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card) := by
    calc (Finset.univ : Finset (ι → Bool)).card * G.card
        = G.card * (Finset.univ : Finset (ι → Bool)).card := Nat.mul_comm _ _
      _ ≤ 4 * ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
          (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card := h1
      _ ≤ 4 * ((Finset.univ : Finset (ι → Bool)).card *
          (G.filter fun c => o (r₁ c) = f c (r₁ c) ∧ o (r₂ c) = f c (r₂ c)).card) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

open Classical in
/-- **Answers by classes.** There are a choice `rep` of one coordinate in every link class and a
family of answers `zo o` at `p`, indexed by `o : ι → Bool`, such that for every centre `c ≠ p`
of `T` and every farthest coordinate `i` of `c`: the label `zo o i` is right if `i` is constant
on `T`, or if `o` points from `p` to `c` at the representative of the class of `i`. -/
theorem exists_class_answers (ctr : κ → ι → ℝ) (p : ι → ℝ) (T : Finset κ) :
    ∃ (rep : ι → ι) (zo : (ι → Bool) → ι → Bool),
      (∀ i j, Lnk ctr T p i j → rep i = rep j) ∧
      ∀ c ∈ T, ctr c ≠ p → ∀ (o : ι → Bool) (i : ι), IsMax (ctr c) p i →
        (Cst ctr T i ∨ o (rep i) = decide (p (rep i) < ctr c (rep i))) →
        (zo o i = true ∧ p i < ctr c i) ∨ (zo o i = false ∧ ctr c i < p i) := by
  obtain ⟨rep, hrep1, hrep2⟩ := exists_rep (Lnk ctr T p) (lnk_equivalence ctr T p)
  obtain ⟨zo, hzo⟩ : ∃ zo : (ι → Bool) → ι → Bool, ∀ o i, zo o i =
      if Cst ctr T i then decide (∃ c ∈ T, p i < ctr c i)
      else if (∀ c ∈ T, ctr c i - p i = ctr c (rep i) - p (rep i)) then o (rep i)
      else !o (rep i) := ⟨_, fun _ _ => rfl⟩
  refine ⟨rep, zo, hrep2, ?_⟩
  intro c hc hne o i hi hcond
  -- a farthest coordinate of a centre other than `p` is at a positive distance
  have hd : ctr c i - p i ≠ 0 := by
    intro h0
    apply hne
    funext j
    have h1 := hi j
    rw [h0, abs_zero] at h1
    have h3 : |ctr c j - p j| = 0 := le_antisymm h1 (abs_nonneg _)
    have h4 := abs_eq_zero.1 h3
    linarith
  rw [hzo]
  by_cases hcst : Cst ctr T i
  · rw [ite_eq_left hcst]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · right
      refine ⟨decide_eq_false ?_, by linarith⟩
      rintro ⟨c', hc', h'⟩
      have := hcst c hc c' hc'
      linarith
    · left
      exact ⟨decide_eq_true ⟨c, hc, by linarith⟩, by linarith⟩
  · have ho := hcond.resolve_left hcst
    rw [ite_eq_right hcst]
    by_cases hsame : ∀ c ∈ T, ctr c i - p i = ctr c (rep i) - p (rep i)
    · rw [ite_eq_left hsame, ho]
      have e := hsame c hc
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · right
        exact ⟨decide_eq_false (not_lt.2 (by linarith)), by linarith⟩
      · left
        exact ⟨decide_eq_true (by linarith), by linarith⟩
    · rw [ite_eq_right hsame, ho]
      have e : ctr c i - p i = -(ctr c (rep i) - p (rep i)) := by
        rcases hrep1 i with h | h
        · exact absurd h hsame
        · exact h c hc
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · right
        have h1 : p (rep i) < ctr c (rep i) := by linarith
        exact ⟨by rw [decide_eq_true h1]; rfl, by linarith⟩
      · left
        have h1 : ¬ p (rep i) < ctr c (rep i) := not_lt.2 (by linarith)
        exact ⟨by rw [decide_eq_false h1]; rfl, by linarith⟩

open Classical in
/-- **Answers for tame centres.** There is a family of answers `zo o` at `p`, indexed by
`o : ι → Bool`, such that every tame centre `c ≠ p` of `T` names two coordinates `r₁`, `r₂`
with: `zo o` is right on all farthest coordinates of `c` as soon as `o` points from `p` to `c`
at `r₁` and at `r₂`. -/
theorem exists_tame_answers [Nonempty ι] (ctr : κ → ι → ℝ) (p : ι → ℝ) (T : Finset κ) :
    ∃ zo : (ι → Bool) → ι → Bool, ∀ c ∈ T, ¬ Wild ctr T p c → ctr c ≠ p →
      ∃ r₁ r₂ : ι, ∀ o : ι → Bool, o r₁ = decide (p r₁ < ctr c r₁) →
        o r₂ = decide (p r₂ < ctr c r₂) → Points (ctr c) p (zo o) := by
  obtain ⟨rep, zo, hrep2, hkey⟩ := exists_class_answers ctr p T
  refine ⟨zo, ?_⟩
  intro c hc htame hne
  have key := hkey c hc hne
  by_cases h1 : ∃ i₁, IsMax (ctr c) p i₁ ∧ ¬ Cst ctr T i₁
  · obtain ⟨i₁, hi₁, hc₁⟩ := h1
    by_cases h2 : ∃ i₂, IsMax (ctr c) p i₂ ∧ ¬ Cst ctr T i₂ ∧ ¬ Lnk ctr T p i₁ i₂
    · obtain ⟨i₂, hi₂, hc₂, hl₂⟩ := h2
      refine ⟨rep i₁, rep i₂, fun o ho1 ho2 i hi => key o i hi ?_⟩
      by_cases hcst : Cst ctr T i
      · exact Or.inl hcst
      · right
        by_cases hl : Lnk ctr T p i₁ i
        · rw [← hrep2 i₁ i hl]
          exact ho1
        · by_cases hl' : Lnk ctr T p i₂ i
          · rw [← hrep2 i₂ i hl']
            exact ho2
          · exact absurd ⟨i₁, i₂, i, hi₁, hi₂, hi, hc₁, hc₂, hcst, hl₂, hl, hl'⟩ htame
    · refine ⟨rep i₁, rep i₁, fun o ho1 _ i hi => key o i hi ?_⟩
      by_cases hcst : Cst ctr T i
      · exact Or.inl hcst
      · right
        have hl : Lnk ctr T p i₁ i := by
          by_contra hl
          exact h2 ⟨i, hi, hcst, hl⟩
        rw [← hrep2 i₁ i hl]
        exact ho1
  · refine ⟨Classical.arbitrary ι, Classical.arbitrary ι, fun o _ _ i hi =>
      key o i hi (Or.inl ?_)⟩
    by_contra hcst
    exact h1 ⟨i, hi, hcst⟩

open Classical in
/-- **The tame case.** Some answer at `p` is right, on all farthest coordinates, for a subset
`T'` of `T` that contains at least a quarter of the tame centres of `T` other than `p`. -/
theorem caseTame [Fintype ι] [DecidableEq ι] [Nonempty ι] (ctr : κ → ι → ℝ)
    (hinj : Function.Injective ctr) (p : ι → ℝ) (T : Finset κ) :
    ∃ (z : ι → Bool) (T' : Finset κ), T' ⊆ T ∧ (∀ c ∈ T', Points (ctr c) p z) ∧
      (T.filter fun c => ¬ Wild ctr T p c).card ≤ 4 * T'.card + 1 := by
  obtain ⟨zo, hzo⟩ := exists_tame_answers ctr p T
  set G₀ := T.filter fun c => ¬ Wild ctr T p c with hG₀
  set G := G₀.filter fun c => ctr c ≠ p with hG
  have hone : (G₀.filter fun c => ¬ ctr c ≠ p).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    rw [not_not] at ha' hb'
    exact hinj (ha'.trans hb'.symm)
  have hsplit : G.card + (G₀.filter fun c => ¬ ctr c ≠ p).card = G₀.card :=
    Finset.card_filter_add_card_filter_not (s := G₀) (fun c => ctr c ≠ p)
  have hex : ∀ c, ∃ r₁ r₂ : ι, c ∈ G → ∀ o : ι → Bool, o r₁ = decide (p r₁ < ctr c r₁) →
      o r₂ = decide (p r₂ < ctr c r₂) → Points (ctr c) p (zo o) := by
    intro c
    by_cases hc : c ∈ G
    · have hc1 := Finset.mem_filter.1 hc
      have hc2 := Finset.mem_filter.1 hc1.1
      obtain ⟨r₁, r₂, h⟩ := hzo c hc2.1 hc2.2 hc1.2
      exact ⟨r₁, r₂, fun _ => h⟩
    · exact ⟨Classical.arbitrary ι, Classical.arbitrary ι, fun h => absurd h hc⟩
  choose r₁ r₂ hr using hex
  obtain ⟨o, ho⟩ := quarter G r₁ r₂ (fun c r => decide (p r < ctr c r))
  have ho' : G.card ≤ 4 * (G.filter fun c => o (r₁ c) = decide (p (r₁ c) < ctr c (r₁ c)) ∧
      o (r₂ c) = decide (p (r₂ c) < ctr c (r₂ c))).card := ho
  refine ⟨zo o, G.filter fun c => o (r₁ c) = decide (p (r₁ c) < ctr c (r₁ c)) ∧
      o (r₂ c) = decide (p (r₂ c) < ctr c (r₂ c)), ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · intro c hc
    have hc1 := Finset.mem_filter.1 hc
    exact hr c hc1.1 o hc1.2.1 hc1.2.2
  · omega

open Classical in
/-- **The wild case.** The wild centres of `T` are shared among at most `4 N³` pairs of tie
hyperplanes (an ordered triple of coordinates and two signs): one pair holds a subset `T'` with
at least the fraction `1 / (4 N³)` of them, and if `T'` is not empty every spanning set of `T`
yields a spanning set of `T'` with at least two coordinates fewer. -/
theorem caseWild [Fintype ι] [DecidableEq ι] [Nonempty ι] (ctr : κ → ι → ℝ) (p : ι → ℝ)
    (T : Finset κ) :
    ∃ T' : Finset κ, T' ⊆ T ∧
      (T.filter fun c => Wild ctr T p c).card ≤ 4 * Fintype.card ι ^ 3 * T'.card ∧
      (T'.Nonempty → ∀ B : Finset ι, Spans ctr T B →
        ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 2 ≤ B.card) := by
  set W := T.filter fun c => Wild ctr T p c with hW
  -- every wild centre names three coordinates and the signs of two ties
  have hex : ∀ c : κ, ∃ t : ι × ι × ι × Bool × Bool, c ∈ W →
      ¬ Cst ctr T t.1 ∧ ¬ Cst ctr T t.2.1 ∧ ¬ Cst ctr T t.2.2.1 ∧
      ¬ Lnk ctr T p t.1 t.2.1 ∧ ¬ Lnk ctr T p t.1 t.2.2.1 ∧ ¬ Lnk ctr T p t.2.1 t.2.2.1 ∧
      (ctr c t.1 - p t.1 =
        if t.2.2.2.1 then ctr c t.2.1 - p t.2.1 else -(ctr c t.2.1 - p t.2.1)) ∧
      (ctr c t.1 - p t.1 =
        if t.2.2.2.2 then ctr c t.2.2.1 - p t.2.2.1 else -(ctr c t.2.2.1 - p t.2.2.1)) := by
    intro c
    by_cases hc : c ∈ W
    · obtain ⟨i, j, k, hi, hj, hk, ci, cj, ck, nij, nik, njk⟩ := (Finset.mem_filter.1 hc).2
      have e1 : |ctr c i - p i| = |ctr c j - p j| := le_antisymm (hj i) (hi j)
      have e2 : |ctr c i - p i| = |ctr c k - p k| := le_antisymm (hk i) (hi k)
      obtain ⟨s, hs⟩ : ∃ s : Bool, ctr c i - p i =
          if s then ctr c j - p j else -(ctr c j - p j) := by
        rcases abs_eq_abs.1 e1 with h | h
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by simpa using h⟩
      obtain ⟨s', hs'⟩ : ∃ s : Bool, ctr c i - p i =
          if s then ctr c k - p k else -(ctr c k - p k) := by
        rcases abs_eq_abs.1 e2 with h | h
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by simpa using h⟩
      exact ⟨(i, j, k, s, s'), fun _ => ⟨ci, cj, ck, nij, nik, njk, hs, hs'⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hc⟩
  choose f hf using hex
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι × ι × ι × Bool × Bool))
    (fun y => (W.filter fun c => f c = y).card) Finset.univ_nonempty
  set T' := W.filter fun c => f c = y with hT'
  have hcount : W.card ≤ 4 * Fintype.card ι ^ 3 * T'.card := by
    have h1 : W.card = ∑ b ∈ (Finset.univ : Finset (ι × ι × ι × Bool × Bool)),
        (W.filter fun c => f c = b).card :=
      Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (f c))
    have h2 : ∑ b ∈ (Finset.univ : Finset (ι × ι × ι × Bool × Bool)),
        (W.filter fun c => f c = b).card
        ≤ (Finset.univ : Finset (ι × ι × ι × Bool × Bool)).card • T'.card :=
      Finset.sum_le_card_nsmul _ _ _ fun b hb => hy b hb
    have h3 : (Finset.univ : Finset (ι × ι × ι × Bool × Bool)).card
        = 4 * Fintype.card ι ^ 3 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_bool]
      ring
    rw [h1]
    rw [h3, smul_eq_mul] at h2
    exact h2
  have hsub : T' ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  refine ⟨T', hsub, hcount, ?_⟩
  intro hne B hB
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀' := Finset.mem_filter.1 hc₀
  have h0 := hf c₀ hc₀'.1
  rw [hc₀'.2] at h0
  obtain ⟨ci, cj, ck, nij, nik, njk, -, -⟩ := h0
  have lij : Lnk ctr T' p y.1 y.2.1 := by
    cases hs : y.2.2.2.1
    · right
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      have h := (hf c hc'.1).2.2.2.2.2.2.1
      rw [hc'.2, hs] at h
      simpa using h
    · left
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      have h := (hf c hc'.1).2.2.2.2.2.2.1
      rw [hc'.2, hs] at h
      simpa using h
  have lik : Lnk ctr T' p y.1 y.2.2.1 := by
    cases hs : y.2.2.2.2
    · right
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      have h := (hf c hc'.1).2.2.2.2.2.2.2
      rw [hc'.2, hs] at h
      simpa using h
    · left
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      have h := (hf c hc'.1).2.2.2.2.2.2.2
      rw [hc'.2, hs] at h
      simpa using h
  exact spans_drop hsub ⟨c₀, hc₀⟩ ci cj ck nij nik njk lij lik B hB

end TieTwo

end SPLP
