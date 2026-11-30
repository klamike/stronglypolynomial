import Mathlib
import SPLP.Halving
import SPLP.TranscriptCount

/-!
# The weighted count: the hard-core partition function

`SPLP/TranscriptCount.lean` counts independent sets with a transcript whose survivors have
all their demands fixed. Without the query `lowI` the demand on a vertex slot is free, and
the count becomes weighted. `weightedTranscript R es` is the pinning query followed by one
query `edgeI R e` for every pair in `es` (`1 + es.length` queries).

* `survives_weightedTranscript_iff`: a hypothesis is normal, infeasible and agrees with every
  answer of the transcript if and only if it is `partHyp R g` for a partial assignment
  `g : V → Option (Fin (2R + 1))` of demands to vertices that is defined at an end of every
  pair in `es`.
* `card_infeasible_survivors_weighted` (headline): when the pairs are the edges of a graph
  `G`, the number of these hypotheses is `∑ I, (2R + 1) ^ (|V| - |I|)` over the independent
  sets `I` of `G`. Divided by `(2R + 1) ^ |V|` this is the partition function
  `∑ I, μ ^ |I|` of the hard-core model on `G` at fugacity `μ = 1 / (2R + 1)`.
* `card_partial_eq_sum`: the count of partial assignments behind it.

Recalled from the literature and not formalized: approximating the hard-core partition
function at a fixed fugacity is NP-hard on graphs whose maximum degree puts that fugacity
above the uniqueness threshold (Sly 2010; Sly and Sun 2014; Galanis, Štefankovič and Vigoda
2016). The theorem here is the identity only.
-/

namespace SPLP

open Finset

variable {V : Type*} [DecidableEq V]

/-- The pinning query and one query for every pair in `es`. -/
def weightedTranscript (R : ℕ) (es : List (V × V)) : Transcript (Option V) :=
  castQ (pinI V R) :: es.map (fun e => castQ (edgeI R e))

/-- The hypothesis of a partial assignment `g` of demands to vertices: `x ≥ R` and
`x ≤ R - 1` on the anchor, and the slot `(u, +)` with the demand `g u` wherever `g` is
defined. It stores `-R` on the slots it does not carry. -/
def partHyp [Fintype V] (R : ℕ) (g : V → Option (Fin (2 * R + 1))) :
    Hyp (Option V) (Fin (2 * R + 1)) where
  S := insert (none, true) (insert (none, false)
    ((univ.filter fun u => (g u).isSome).image fun u => (some u, true)))
  ne := ⟨(none, true), by simp⟩
  a := fun s => match s with
    | (none, true) => mkDem R R
    | (none, false) => mkDem R (1 - R)
    | (some u, true) => (g u).getD (mkDem R (-R))
    | (some _, false) => mkDem R (-R)

theorem some_mem_partHyp [Fintype V] (R : ℕ) (g : V → Option (Fin (2 * R + 1))) (u : V) :
    (some u, true) ∈ (partHyp R g).S ↔ (g u).isSome := by
  simp [partHyp]

theorem partHyp_pinned [Fintype V] (R : ℕ) (hR : 1 ≤ R) (g : V → Option (Fin (2 * R + 1))) :
    Pinned R (partHyp R g) where
  pos := by simp [partHyp]
  neg := by simp [partHyp]
  apos := by
    have : (partHyp R g).a (none, true) = mkDem R R := rfl
    rw [this, dem_mkDem] <;> omega
  aneg := by
    have : (partHyp R g).a (none, false) = mkDem R (1 - R) := rfl
    rw [this, dem_mkDem] <;> omega
  noNeg := by
    intro w hw
    simp [partHyp] at hw

theorem partHyp_normal [Fintype V] (R : ℕ) (g : V → Option (Fin (2 * R + 1))) :
    (partHyp R g).Normal (mkDem R (-R)) := by
  rintro ⟨i, b⟩ hs
  cases i with
  | none => cases b <;> simp [partHyp] at hs
  | some u =>
    cases b with
    | false => rfl
    | true =>
      rw [some_mem_partHyp] at hs
      have hg : g u = none := by simpa using hs
      show (g u).getD (mkDem R (-R)) = mkDem R (-R)
      rw [hg]
      rfl

theorem partHyp_injective [Fintype V] (R : ℕ) : Function.Injective (partHyp (V := V) R) := by
  intro g g' h
  funext u
  have hS : (g u).isSome ↔ (g' u).isSome := by
    rw [← some_mem_partHyp R g u, ← some_mem_partHyp R g' u, h]
  have ha : (g u).getD (mkDem R (-R)) = (g' u).getD (mkDem R (-R)) :=
    congrArg (fun H : Hyp (Option V) (Fin (2 * R + 1)) => H.a (some u, true)) h
  cases hg : g u with
  | none =>
    cases hg' : g' u with
    | none => rfl
    | some y => simp [hg, hg'] at hS
  | some x =>
    cases hg' : g' u with
    | none => simp [hg, hg'] at hS
    | some y => simpa [hg, hg'] using ha

/-- **The survivors without the query `lowI`.** Range `R ≥ 1`, any list `es` of pairs. A
hypothesis is normal, infeasible and agrees with every answer of `weightedTranscript R es`
if and only if it is `partHyp R g` for a partial assignment `g` that is defined at an end of
every pair in `es`. -/
theorem survives_weightedTranscript_iff [Fintype V] {R : ℕ} (hR : 1 ≤ R) (es : List (V × V))
    (H : Hyp (Option V) (Fin (2 * R + 1))) :
    (H.Normal (mkDem R (-R)) ∧ ¬ H.Feasible (intVal R) ∧
        H.Survives (intVal R) (weightedTranscript R es)) ↔
      ∃ g : V → Option (Fin (2 * R + 1)),
        (∀ e ∈ es, (g e.1).isSome ∨ (g e.2).isSome) ∧ H = partHyp R g := by
  constructor
  · rintro ⟨hn, hinf, hs⟩
    have hp : Pinned R H := pinned_of_consistent hinf (hs _ (by simp [weightedTranscript]))
    let g : V → Option (Fin (2 * R + 1)) :=
      fun u => if (some u, true) ∈ H.S then some (H.a (some u, true)) else none
    have hg : ∀ u, (g u).isSome ↔ (some u, true) ∈ H.S := by
      intro u
      by_cases h : (some u, true) ∈ H.S <;> simp [g, h]
    refine ⟨g, fun e he => ?_, ?_⟩
    · have := (consistent_edgeI_iff hR hp e).1
        (hs _ (by simp only [weightedTranscript, List.mem_cons, List.mem_map]
                  exact Or.inr ⟨e, he, rfl⟩))
      rwa [hg, hg]
    · have hS : H.S = (partHyp R g).S := by
        ext s
        constructor
        · intro hs'
          rcases hp.slot_cases hs' with rfl | rfl | ⟨w, rfl⟩
          · simp [partHyp]
          · simp [partHyp]
          · exact (some_mem_partHyp R g w).2 ((hg w).2 hs')
        · intro hs'
          rcases (partHyp_pinned R hR g).slot_cases hs' with rfl | rfl | ⟨w, rfl⟩
          · exact hp.pos
          · exact hp.neg
          · exact (hg w).1 ((some_mem_partHyp R g w).1 hs')
      refine Hyp.ext' hS (funext fun s => ?_)
      by_cases hsS : s ∈ H.S
      · rcases hp.slot_cases hsS with rfl | rfl | ⟨w, rfl⟩
        · rw [← mkDem_dem R (H.a (none, true)), hp.apos]
          rfl
        · rw [← mkDem_dem R (H.a (none, false)), hp.aneg]
          rfl
        · show _ = (g w).getD (mkDem R (-R))
          simp [g, hsS]
      · rw [hn s hsS, partHyp_normal R g s (hS ▸ hsS)]
  · rintro ⟨g, hg, rfl⟩
    have hp := partHyp_pinned R hR g
    refine ⟨partHyp_normal R g, hp.infeasible, ?_⟩
    intro q hq
    simp only [weightedTranscript, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨e, he, rfl⟩
    · exact hp.consistent_pin
    · refine (consistent_edgeI_iff hR hp e).2 ?_
      rw [some_mem_partHyp, some_mem_partHyp]
      exact hg e he

/-- The infeasible normal survivors correspond to the partial assignments that are defined
at an end of every pair. -/
noncomputable def survivorsEquivPartial [Fintype V] {R : ℕ} (hR : 1 ≤ R) (es : List (V × V)) :
    {g : V → Option (Fin (2 * R + 1)) // ∀ e ∈ es, (g e.1).isSome ∨ (g e.2).isSome} ≃
      {H : Hyp (Option V) (Fin (2 * R + 1)) // H.Normal (mkDem R (-R)) ∧
        ¬ H.Feasible (intVal R) ∧ H.Survives (intVal R) (weightedTranscript R es)} :=
  Equiv.ofBijective
    (fun g => ⟨partHyp R g.1, (survives_weightedTranscript_iff hR es _).2 ⟨g.1, g.2, rfl⟩⟩)
    ⟨fun g g' h => Subtype.ext (partHyp_injective R (congrArg Subtype.val h)),
     fun H => by
      obtain ⟨g, hg, h⟩ := (survives_weightedTranscript_iff hR es H.1).1 H.2
      exact ⟨⟨g, hg⟩, Subtype.ext h.symm⟩⟩

open Classical in
/-- Partial assignments with values in a type of `m` elements whose undefined set is
independent: `m ^ (|V| - |I|)` for every independent set `I`. -/
theorem card_partial_eq_sum [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Nat.card {g : V → Option (Fin m) // G.IsIndepSet {u | g u = none}}
      = ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          m ^ (Fintype.card V - I.card) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : V → Option (Fin m) =>
      univ.filter (fun u => g u = none))
    (t := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)))]
  · refine Finset.sum_congr rfl (fun I hI => ?_)
    have hI' : G.IsIndepSet (I : Set V) := (mem_filter.1 hI).2
    have hfib : (univ.filter (fun g : V → Option (Fin m) => G.IsIndepSet {u | g u = none})).filter
        (fun g => univ.filter (fun u => g u = none) = I)
        = Fintype.piFinset (fun u => if u ∈ I then ({none} : Finset (Option (Fin m)))
            else univ.image some) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, rfl⟩ u
        by_cases hu : g u = none
        · simp [hu]
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hu
          simp [hy]
      · intro h
        have hset : univ.filter (fun u => g u = none) = I := by
          ext u
          have := h u
          by_cases hu : u ∈ I
          · simp only [hu, ↓reduceIte, mem_singleton] at this
            simp [hu, this]
          · simp only [hu, ↓reduceIte, mem_image, mem_univ, true_and] at this
            obtain ⟨y, hy⟩ := this
            simp [hu, ← hy]
        refine ⟨?_, hset⟩
        have : {u | g u = none} = (I : Set V) := by
          rw [← hset]
          ext u
          simp
        rw [this]
        exact hI'
    have h1 : (Finset.image (some : Fin m → Option (Fin m)) univ).card = m := by
      rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
        Fintype.card_fin]
    have h2 : (univ.filter (fun u => u ∉ I)).card = Fintype.card V - I.card := by
      rw [← Finset.card_compl]
      congr 1
      ext u
      simp
    have h3 : ∀ u, (if u ∈ I then ({none} : Finset (Option (Fin m)))
        else univ.image some).card = if u ∈ I then 1 else m := by
      intro u
      by_cases hu : u ∈ I <;> simp [hu, h1]
    rw [hfib, Fintype.card_piFinset, Finset.prod_congr rfl (fun u _ => h3 u), Finset.prod_ite,
      Finset.prod_const, Finset.prod_const, h2]
    simp
  · intro g hg
    have hg' : G.IsIndepSet {u | g u = none} := by simpa using hg
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : ((univ.filter (fun u => g u = none) : Finset V) : Set V) = {u | g u = none} := by
      ext u
      simp
    rw [this]
    exact hg'

open Classical in
/-- **The weighted count.** `G` a simple graph on a finite vertex type, `es` a list of
ordered pairs containing each edge in at least one direction and no other pair, `R ≥ 1`.
The number of infeasible hypotheses on the coordinates `Option V` with integer demands in
`[-R, R]` that agree with every answer of `weightedTranscript R es` (weak convention), each
counted once through its normal representative, is the sum of `(2R + 1) ^ (|V| - |I|)` over
the independent sets `I` of `G`. -/
theorem card_infeasible_survivors_weighted [Fintype V] (G : SimpleGraph V) {R : ℕ}
    (hR : 1 ≤ R) (es : List (V × V)) (hes : ∀ u v, G.Adj u v ↔ (u, v) ∈ es ∨ (v, u) ∈ es) :
    Nat.card {H : Hyp (Option V) (Fin (2 * R + 1)) // H.Normal (mkDem R (-R)) ∧
        ¬ H.Feasible (intVal R) ∧ H.Survives (intVal R) (weightedTranscript R es)}
      = ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (2 * R + 1) ^ (Fintype.card V - I.card) := by
  rw [← Nat.card_congr (survivorsEquivPartial hR es), ← card_partial_eq_sum]
  refine Nat.card_congr ((Equiv.refl _).subtypeEquiv ?_)
  intro g
  have h := cover_iff_isIndepSet_compl G es hes (univ.filter fun u => (g u).isSome)
  have hset : (((univ.filter fun u => (g u).isSome)ᶜ : Finset V) : Set V) = {u | g u = none} := by
    ext u
    simp
  rw [hset] at h
  rw [Equiv.refl_apply, ← h]
  simp

end SPLP
