import Mathlib
import SPLP.Halving
import SPLP.TranscriptPin

/-!
# Counting the infeasible hypotheses that survive a transcript counts independent sets

For a finite simple graph `G` on the vertex type `V`, given by a list `es` of ordered pairs
that contains every edge in at least one direction and nothing else, and for every range
`R ≥ 1`, `countTranscript R es` is a transcript of `2 + es.length` queries on the coordinates
`Option V` (`none` is an anchor coordinate, `some u` the coordinate of the vertex `u`), with
integer prices between `-(2R + 1)` and `R + 1` (so outside the box `[-R, R]`):

* `pinI V R`: price `R - 1` on the anchor, `R + 1` on every vertex, all labels `+`;
* `lowI V R`: price `0` on the anchor with label `+`, price `-(2R - 1)` on every vertex with
  label `-`;
* `edgeI R (u, v)` for each pair in `es`: price `0` on the anchor with label `-`, price
  `-(2R + 1)` on `u` and on `v`, price `0` on the other vertices, with label `+`.

`survives_countTranscript_iff`: a hypothesis with integer demands in `[-R, R]` is infeasible,
stores `-R` on the slots it does not carry (`Hyp.Normal`, one representative of each
hypothesis) and agrees with every answer of the transcript (weak convention) if and only if
it is `coverHyp R X` for a set `X` of vertices that meets every pair in `es`: the demands
`x ≥ R` and `x ≤ R - 1` on the anchor and `x_u ≥ -R` for `u ∈ X`.

`card_infeasible_survivors_eq_card_indepSets` (headline): the number of such hypotheses is
the number of independent sets of `G`. `card_infeasible_survivors_graphTranscript`: the same
for the transcript `graphTranscript G R` built from the list of all adjacent ordered pairs.

Counting the independent sets of a graph is #P-complete (Valiant 1979, as counting the
satisfying assignments of a monotone 2-CNF formula; Provan and Ball 1983). That is a fact
recalled from the literature: it is not formalized here, the references were not checked,
and no complexity class is defined in this library. The theorem is the identity only. It
concerns transcripts given from outside: nothing is shown about the transcripts that a
search produces itself, and the prices leave the box `[-R, R]`.

By `Hyp.survives_iff_consistentAt_of_infeasible` the same holds with the preprint's
convention for labels. The identity was checked by enumeration of all hypotheses for graphs
on up to 4 vertices and `R ≤ 3` before it was formalized (`notes/fd/check_fd.py`).
-/

namespace SPLP

open Finset

variable {V : Type*} [DecidableEq V]

/-- Price `0` on the anchor with label `+`; price `-(2R - 1)` on every vertex with label
`-`. A pinned hypothesis agrees exactly when its slots `(u, +)` have the demand `-R`. -/
def lowI (V : Type*) (R : ℕ) : (Option V → ℤ) × (Option V → Bool) :=
  (fun i => i.elim 0 (fun _ => -(2 * (R : ℤ) - 1)), fun i => i.elim true (fun _ => false))

/-- Price `0` on the anchor with label `-`; price `-(2R + 1)` on the two ends of the pair
and `0` on the other vertices, with label `+`. -/
def edgeI (R : ℕ) (e : V × V) : (Option V → ℤ) × (Option V → Bool) :=
  (fun i => i.elim 0 (fun w => if w = e.1 ∨ w = e.2 then -(2 * (R : ℤ) + 1) else 0),
   fun i => i.elim false (fun _ => true))

/-- The transcript of a list of pairs of vertices: `2 + es.length` queries. -/
def countTranscript (R : ℕ) (es : List (V × V)) : Transcript (Option V) :=
  castQ (pinI V R) :: castQ (lowI V R) :: es.map (fun e => castQ (edgeI R e))

/-- The hypothesis of a set `X` of vertices: `x ≥ R` and `x ≤ R - 1` on the anchor, and
`x_u ≥ -R` for every `u ∈ X`. It stores `-R` on the slots it does not carry. -/
def coverHyp (R : ℕ) (X : Finset V) : Hyp (Option V) (Fin (2 * R + 1)) where
  S := insert (none, true) (insert (none, false) (X.image fun u => (some u, true)))
  ne := ⟨(none, true), by simp⟩
  a := fun s => if s = (none, true) then mkDem R R else
    if s = (none, false) then mkDem R (1 - R) else mkDem R (-R)

theorem mem_coverHyp (R : ℕ) (X : Finset V) (s : Slot (Option V)) :
    s ∈ (coverHyp R X).S ↔ s = (none, true) ∨ s = (none, false) ∨ ∃ u ∈ X, s = (some u, true) := by
  simp only [coverHyp, mem_insert, mem_image]
  constructor
  · rintro (h | h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
  · rintro (h | h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)

theorem some_mem_coverHyp (R : ℕ) (X : Finset V) (u : V) :
    (some u, true) ∈ (coverHyp R X).S ↔ u ∈ X := by
  rw [mem_coverHyp]
  constructor
  · rintro (h | h | ⟨w, hw, h⟩)
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h
      exact h ▸ hw
  · exact fun h => Or.inr (Or.inr ⟨u, h, rfl⟩)

theorem coverHyp_a_some (R : ℕ) (X : Finset V) (u : V) (b : Bool) :
    (coverHyp R X).a (some u, b) = mkDem R (-R) := by
  simp [coverHyp]

theorem coverHyp_pinned (R : ℕ) (hR : 1 ≤ R) (X : Finset V) : Pinned R (coverHyp R X) where
  pos := by simp [coverHyp]
  neg := by simp [coverHyp]
  apos := by
    have : (coverHyp R X).a (none, true) = mkDem R R := by simp [coverHyp]
    rw [this, dem_mkDem] <;> omega
  aneg := by
    have : (coverHyp R X).a (none, false) = mkDem R (1 - R) := by simp [coverHyp]
    rw [this, dem_mkDem] <;> omega
  noNeg := by
    intro w hw
    rw [mem_coverHyp] at hw
    simp at hw

theorem coverHyp_normal (R : ℕ) (X : Finset V) : (coverHyp R X).Normal (mkDem R (-R)) := by
  intro s hs
  have h1 : s ≠ (none, true) := fun h => hs (h ▸ (mem_coverHyp R X _).2 (Or.inl rfl))
  have h2 : s ≠ (none, false) := fun h => hs (h ▸ (mem_coverHyp R X _).2 (Or.inr (Or.inl rfl)))
  simp [coverHyp, h1, h2]

theorem coverHyp_injective (R : ℕ) : Function.Injective (coverHyp (V := V) R) := by
  intro X Y h
  ext u
  rw [← some_mem_coverHyp R X u, ← some_mem_coverHyp R Y u, h]

omit [DecidableEq V] in
/-- A pinned hypothesis agrees with `lowI` exactly when each of its slots `(u, +)` has the
demand `-R`. -/
theorem consistent_lowI_iff {R : ℕ} (hR : 1 ≤ R) {H : Hyp (Option V) (Fin (2 * R + 1))}
    (hp : Pinned R H) :
    H.ConsistentAtPos (intVal R) (castQ (lowI V R)).1 (castQ (lowI V R)).2 ↔
      ∀ u, (some u, true) ∈ H.S → dem R (H.a (some u, true)) = -R := by
  constructor
  · intro hc u hu
    have hpos : ∃ s ∈ H.S, 0 < isur R H (lowI V R).1 s := by
      refine ⟨_, hp.pos, ?_⟩
      rw [isur_true, hp.apos]
      simp only [lowI, Option.elim_none]
      omega
    obtain ⟨r, hr, hrz, hab⟩ := exists_right_above_wrong_int hc hpos
    have h1 := hab _ hu (by simp [lowI])
    have h2 := dem_ge R (H.a (some u, true))
    rcases hp.slot_cases hr with rfl | rfl | ⟨w, rfl⟩
    · rw [isur_true, isur_true, hp.apos] at h1
      simp only [lowI, Option.elim_none, Option.elim_some] at h1
      omega
    · simp [lowI] at hrz
    · simp [lowI] at hrz
  · intro h
    refine consistentAtPos_of_above_int hp.pos (fun w hw hwz => ?_)
    rcases hp.slot_cases hw with rfl | rfl | ⟨u, rfl⟩
    · simp [lowI] at hwz
    · rw [isur_true, isur_false, hp.apos, hp.aneg]
      simp only [lowI, Option.elim_none]
      omega
    · rw [isur_true, isur_true, hp.apos, h u hw]
      simp only [lowI, Option.elim_none, Option.elim_some]
      omega

/-- A pinned hypothesis agrees with `edgeI R e` exactly when it carries `(e.1, +)` or
`(e.2, +)`, whatever its demands on the vertex slots. -/
theorem consistent_edgeI_iff {R : ℕ} (hR : 1 ≤ R) {H : Hyp (Option V) (Fin (2 * R + 1))}
    (hp : Pinned R H) (e : V × V) :
    H.ConsistentAtPos (intVal R) (castQ (edgeI R e)).1 (castQ (edgeI R e)).2 ↔
      ((some e.1, true) ∈ H.S ∨ (some e.2, true) ∈ H.S) := by
  constructor
  · intro hc
    have hpos : ∃ s ∈ H.S, 0 < isur R H (edgeI R e).1 s := by
      refine ⟨_, hp.pos, ?_⟩
      rw [isur_true, hp.apos]
      simp only [edgeI, Option.elim_none]
      omega
    obtain ⟨r, hr, hrz, hab⟩ := exists_right_above_wrong_int hc hpos
    have h1 := hab _ hp.pos (by simp [edgeI])
    rcases hp.slot_cases hr with rfl | rfl | ⟨w, rfl⟩
    · simp [edgeI] at hrz
    · rw [isur_true, isur_false, hp.apos, hp.aneg] at h1
      simp only [edgeI, Option.elim_none] at h1
      omega
    · have hdw := dem_le R (H.a (some w, true))
      rw [isur_true, isur_true, hp.apos] at h1
      simp only [edgeI, Option.elim_none, Option.elim_some] at h1
      by_cases hw : w = e.1 ∨ w = e.2
      · rcases hw with rfl | rfl
        · exact Or.inl hr
        · exact Or.inr hr
      · simp only [hw, ↓reduceIte] at h1
        omega
  · intro h
    obtain ⟨x, hx, hxS⟩ : ∃ x, (x = e.1 ∨ x = e.2) ∧ (some x, true) ∈ H.S := by
      rcases h with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    have hdx := dem_ge R (H.a (some x, true))
    refine consistentAtPos_of_above_int hxS (fun w hw hwz => ?_)
    rcases hp.slot_cases hw with rfl | rfl | ⟨u, rfl⟩
    · rw [isur_true, isur_true, hp.apos]
      simp only [edgeI, Option.elim_none, Option.elim_some, hx, ↓reduceIte]
      omega
    · simp [edgeI] at hwz
    · simp [edgeI] at hwz

/-- **The survivors of the transcript.** Range `R ≥ 1`, any list `es` of pairs. A hypothesis
is normal, infeasible and agrees with every answer of `countTranscript R es` if and only if
it is `coverHyp R X` for a set `X` that contains an end of every pair in `es`. -/
theorem survives_countTranscript_iff [Fintype V] {R : ℕ} (hR : 1 ≤ R) (es : List (V × V))
    (H : Hyp (Option V) (Fin (2 * R + 1))) :
    (H.Normal (mkDem R (-R)) ∧ ¬ H.Feasible (intVal R) ∧
        H.Survives (intVal R) (countTranscript R es)) ↔
      ∃ X : Finset V, (∀ e ∈ es, e.1 ∈ X ∨ e.2 ∈ X) ∧ H = coverHyp R X := by
  constructor
  · rintro ⟨hn, hinf, hs⟩
    have hp : Pinned R H := pinned_of_consistent hinf (hs _ (by simp [countTranscript]))
    have hlow := (consistent_lowI_iff hR hp).1 (hs _ (by simp [countTranscript]))
    refine ⟨univ.filter (fun u => (some u, true) ∈ H.S), fun e he => ?_, ?_⟩
    · have := (consistent_edgeI_iff hR hp e).1
        (hs _ (by simp only [countTranscript, List.mem_cons, List.mem_map]
                  exact Or.inr (Or.inr ⟨e, he, rfl⟩)))
      simpa using this
    · have hS : H.S = (coverHyp R (univ.filter (fun u => (some u, true) ∈ H.S))).S := by
        ext s
        rw [mem_coverHyp]
        constructor
        · intro hs'
          rcases hp.slot_cases hs' with rfl | rfl | ⟨w, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨w, by simpa using hs', rfl⟩)
        · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
          · exact hp.pos
          · exact hp.neg
          · simpa using hu
      refine Hyp.ext' hS (funext fun s => ?_)
      by_cases hsS : s ∈ H.S
      · rcases hp.slot_cases hsS with rfl | rfl | ⟨w, rfl⟩
        · rw [← mkDem_dem R (H.a (none, true)), hp.apos]
          simp [coverHyp]
        · rw [← mkDem_dem R (H.a (none, false)), hp.aneg]
          simp [coverHyp]
        · rw [← mkDem_dem R (H.a (some w, true)), hlow w hsS, coverHyp_a_some]
      · rw [hn s hsS, coverHyp_normal R _ s (hS ▸ hsS)]
  · rintro ⟨X, hX, rfl⟩
    have hp := coverHyp_pinned R hR X
    have hlow : ∀ u, (some u, true) ∈ (coverHyp R X).S →
        dem R ((coverHyp R X).a (some u, true)) = -R := by
      intro u _
      rw [coverHyp_a_some, dem_mkDem] <;> omega
    refine ⟨coverHyp_normal R X, hp.infeasible, ?_⟩
    intro q hq
    simp only [countTranscript, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨e, he, rfl⟩
    · exact hp.consistent_pin
    · exact (consistent_lowI_iff hR hp).2 hlow
    · refine (consistent_edgeI_iff hR hp e).2 ?_
      rcases hX e he with h | h
      · exact Or.inl ((some_mem_coverHyp R X _).2 h)
      · exact Or.inr ((some_mem_coverHyp R X _).2 h)

/-- The infeasible normal survivors of the transcript correspond to the sets of vertices
that contain an end of every pair. -/
noncomputable def survivorsEquivCovers [Fintype V] {R : ℕ} (hR : 1 ≤ R) (es : List (V × V)) :
    {X : Finset V // ∀ e ∈ es, e.1 ∈ X ∨ e.2 ∈ X} ≃
      {H : Hyp (Option V) (Fin (2 * R + 1)) // H.Normal (mkDem R (-R)) ∧
        ¬ H.Feasible (intVal R) ∧ H.Survives (intVal R) (countTranscript R es)} :=
  Equiv.ofBijective
    (fun X => ⟨coverHyp R X.1, (survives_countTranscript_iff hR es _).2 ⟨X.1, X.2, rfl⟩⟩)
    ⟨fun X Y h => Subtype.ext (coverHyp_injective R (congrArg Subtype.val h)),
     fun H => by
      obtain ⟨X, hX, h⟩ := (survives_countTranscript_iff hR es H.1).1 H.2
      exact ⟨⟨X, hX⟩, Subtype.ext h.symm⟩⟩

/-- Complements of independent sets are the sets that contain an end of every pair, when the
pairs in `es` are the edges of `G`. -/
theorem cover_iff_isIndepSet_compl [Fintype V] (G : SimpleGraph V) (es : List (V × V))
    (hes : ∀ u v, G.Adj u v ↔ (u, v) ∈ es ∨ (v, u) ∈ es) (X : Finset V) :
    (∀ e ∈ es, e.1 ∈ X ∨ e.2 ∈ X) ↔ G.IsIndepSet ((Xᶜ : Finset V) : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv _ hadj
    have hu' : u ∉ X := by simpa using hu
    have hv' : v ∉ X := by simpa using hv
    rcases (hes u v).1 hadj with he | he
    · rcases h _ he with h1 | h1
      · exact hu' h1
      · exact hv' h1
    · rcases h _ he with h1 | h1
      · exact hv' h1
      · exact hu' h1
  · intro h e he
    by_contra hcon
    rw [not_or] at hcon
    have hadj : G.Adj e.1 e.2 := (hes e.1 e.2).2 (Or.inl he)
    exact h (by simpa using hcon.1) (by simpa using hcon.2) (G.ne_of_adj hadj) hadj

/-- **Counting infeasible survivors counts independent sets.** `G` a simple graph on a finite
vertex type, `es` a list of ordered pairs containing each edge in at least one direction and
no other pair, `R ≥ 1`. The number of infeasible hypotheses on the coordinates `Option V`
with integer demands in `[-R, R]` that agree with every answer of `countTranscript R es`
(weak convention), each hypothesis counted once (through its normal representative), equals
the number of independent sets of `G`. -/
theorem card_infeasible_survivors_eq_card_indepSets [Fintype V] (G : SimpleGraph V) {R : ℕ}
    (hR : 1 ≤ R) (es : List (V × V)) (hes : ∀ u v, G.Adj u v ↔ (u, v) ∈ es ∨ (v, u) ∈ es) :
    Nat.card {H : Hyp (Option V) (Fin (2 * R + 1)) // H.Normal (mkDem R (-R)) ∧
        ¬ H.Feasible (intVal R) ∧ H.Survives (intVal R) (countTranscript R es)}
      = Nat.card {I : Finset V // G.IsIndepSet (I : Set V)} := by
  rw [← Nat.card_congr (survivorsEquivCovers hR es)]
  refine Nat.card_congr ((Function.Involutive.toPerm compl compl_involutive).subtypeEquiv ?_)
  intro X
  exact cover_iff_isIndepSet_compl G es hes X

/-- The transcript of a graph: the pairs are all adjacent ordered pairs, in the order of an
enumeration of `V × V`. -/
noncomputable def graphTranscript [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : ℕ) : Transcript (Option V) :=
  countTranscript R (univ.filter (fun e : V × V => G.Adj e.1 e.2)).toList

/-- The number of queries of `graphTranscript`: two more than the number of ordered pairs of
adjacent vertices. -/
theorem graphTranscript_length [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℕ) :
    (graphTranscript G R).length = 2 + (univ.filter (fun e : V × V => G.Adj e.1 e.2)).card := by
  simp [graphTranscript, countTranscript]
  omega

/-- `card_infeasible_survivors_eq_card_indepSets` for the transcript `graphTranscript G R`. -/
theorem card_infeasible_survivors_graphTranscript [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : ℕ} (hR : 1 ≤ R) :
    Nat.card {H : Hyp (Option V) (Fin (2 * R + 1)) // H.Normal (mkDem R (-R)) ∧
        ¬ H.Feasible (intVal R) ∧ H.Survives (intVal R) (graphTranscript G R)}
      = Nat.card {I : Finset V // G.IsIndepSet (I : Set V)} := by
  refine card_infeasible_survivors_eq_card_indepSets G hR _ (fun u v => ?_)
  simp only [mem_toList, mem_filter, mem_univ, true_and]
  exact ⟨Or.inl, fun h => h.elim id (fun h => h.symm)⟩

end SPLP
