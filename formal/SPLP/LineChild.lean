import Mathlib
import SPLP.RankChild

/-!
# Queries on the coordinate lines through the proposal do not give rank 2 (three coordinates)

A natural cheap child search asks its labels only at points that differ from the proposal `y`
in one coordinate (line searches from `y`: doubling, bisection, in any order and adaptively).
For three coordinates no such child has the rank-2 feedback guarantee `FeedbackRank _ 2`,
whatever the number of its queries.

* `Hyp.consistentAtPos_of_dominated`: a hypothesis agrees with a label vector at a point as
  soon as every slot whose sign the vector does not carry has a slot of strictly larger
  surplus.
* `Strat.exists_reaches_of_forall`: if every query of a tree lies in a set `L` and at every
  point of `L` some answer satisfies `ok`, the tree has a branch all of whose answers
  satisfy `ok`.
* `linePlus`, `lineMinus`: two infeasible hypotheses on three coordinates with demands in
  `{-1, 0, 1}`. At the proposal `lineY = (0, -1, -1)` the first has surpluses
  `1, -1 | 0, -2 | 2, -1` (slots `(0,+), (0,-) | (1,+), (1,-) | (2,+), (2,-)`), so its two
  largest slots are `(2,+)` and `(0,+)`; the second has `-1, 1 | 2, -2 | 1, 0`, so `(0,-)` is
  among its two largest. `line_joint`: at every point of the three coordinate lines through
  `lineY` some label vector agrees with both.
* `lines_not_rank_two`: for integer demands in `[-R, R]`, `R ≥ 1`, a child search on three
  coordinates all of whose queries lie on the coordinate lines through `lineY` does not have
  the rank-2 guarantee at `lineY`.

The guarantee itself can be met at `lineY`: the walk from the origin has it
(`feedbackRank_walk`, `2R + 1` queries, not on the lines).

For two coordinates an exhaustive search (not formalized, `notes/child/`) finds that
bisections along the two coordinate lines do separate rank 2 for `R ≤ 6`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace SPLP

open Finset

variable {ι V : Type*}

/-- A hypothesis agrees with `z` at `p` (weak convention) if every slot whose sign `z` does
not carry has a slot of strictly larger surplus. -/
theorem Hyp.consistentAtPos_of_dominated (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ)
    (z : ι → Bool)
    (h : ∀ s ∈ H.S, z s.1 ≠ s.2 → ∃ u ∈ H.S, H.surplus val p s < H.surplus val p u) :
    H.ConsistentAtPos val p z := by
  intro s hs hmax _
  by_contra hne
  obtain ⟨u, hu, hlt⟩ := h s hs hne
  exact absurd (hmax u hu) (not_le.2 hlt)

/-- If every query of a tree lies in `L` and at every point of `L` some answer satisfies `ok`,
the tree has a branch all of whose answers satisfy `ok`. -/
theorem Strat.exists_reaches_of_forall {α : Type*} (L : (ι → ℝ) → Prop)
    (ok : (ι → ℝ) → (ι → Bool) → Prop) (h : ∀ p, L p → ∃ z, ok p z) :
    ∀ T : Strat ι α, T.Forall L (fun _ => True) → ∃ a, T.Reaches ok a := by
  intro T
  induction T with
  | done a => intro _; exact ⟨a, .done a⟩
  | ask x next ih =>
    intro hT
    rw [Strat.forall_ask_iff] at hT
    obtain ⟨z, hz⟩ := h x hT.1
    obtain ⟨a, ha⟩ := ih z (hT.2 z)
    exact ⟨a, .ask hz ha⟩

/-- A branch stays a branch when the condition on the answers is weakened. -/
theorem Strat.reaches_imp {α : Type*} {ok ok' : (ι → ℝ) → (ι → Bool) → Prop}
    (h : ∀ p z, ok p z → ok' p z) {T : Strat ι α} {a : α} (hr : T.Reaches ok a) :
    T.Reaches ok' a := by
  induction hr with
  | done a => exact .done a
  | ask hok _ ih => exact .ask (h _ _ hok) ih

/-! ### The two hypotheses -/

section Lines

variable (val : V → ℝ) (vm v0 v1 : V)

/-- Demands `x₀ ≥ 1, x₀ ≤ 1, x₁ ≥ -1, x₁ ≤ 1, x₂ ≥ 1, x₂ ≤ 0`
(`vm`, `v0`, `v1` stand for the demand values `-1`, `0`, `1`). -/
def linePlus : Hyp (Fin 3) V where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.2 then ![v1, vm, v1] s.1 else ![vm, vm, v0] s.1

/-- Demands `x₀ ≥ -1, x₀ ≤ -1, x₁ ≥ 1, x₁ ≤ 1, x₂ ≥ 0, x₂ ≤ -1`. -/
def lineMinus : Hyp (Fin 3) V where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.2 then ![vm, v1, v0] s.1 else ![v1, vm, v1] s.1

/-- The proposal `(0, -1, -1)`. -/
def lineY : Fin 3 → ℝ := ![0, -1, -1]

variable {val vm v0 v1}

/-- At every point of the first coordinate line through `lineY` some label agrees with both
hypotheses. -/
theorem line_joint_zero (hm : val vm = -1) (h0 : val v0 = 0) (h1 : val v1 = 1) (t : ℝ) :
    ∃ z : Fin 3 → Bool, (linePlus vm v0 v1).ConsistentAtPos val ![t, -1, -1] z ∧
      (lineMinus vm v0 v1).ConsistentAtPos val ![t, -1, -1] z := by
  by_cases ht : t < 0
  · refine ⟨![true, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
  · have ht' : 0 ≤ t := not_lt.1 ht
    refine ⟨![false, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)

/-- The same on the second coordinate line. -/
theorem line_joint_one (hm : val vm = -1) (h0 : val v0 = 0) (h1 : val v1 = 1) (t : ℝ) :
    ∃ z : Fin 3 → Bool, (linePlus vm v0 v1).ConsistentAtPos val ![0, t, -1] z ∧
      (lineMinus vm v0 v1).ConsistentAtPos val ![0, t, -1] z := by
  by_cases ht : t < 1
  · refine ⟨![false, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
  · have ht' : 1 ≤ t := not_lt.1 ht
    refine ⟨![false, false, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)

/-- The same on the third coordinate line. -/
theorem line_joint_two (hm : val vm = -1) (h0 : val v0 = 0) (h1 : val v1 = 1) (t : ℝ) :
    ∃ z : Fin 3 → Bool, (linePlus vm v0 v1).ConsistentAtPos val ![0, -1, t] z ∧
      (lineMinus vm v0 v1).ConsistentAtPos val ![0, -1, t] z := by
  by_cases ht : t < 0
  · refine ⟨![false, true, true], ?_, ?_⟩ <;>
    · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
      rintro ⟨i, b⟩ - hne
      fin_cases i <;> cases b <;> simp at hne <;>
        first
        | (refine ⟨(2, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
        | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
           simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
  · have ht' : 0 ≤ t := not_lt.1 ht
    by_cases ht2 : t < 1 / 2
    · refine ⟨![true, true, true], ?_, ?_⟩ <;>
      · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
        rintro ⟨i, b⟩ - hne
        fin_cases i <;> cases b <;> simp at hne <;>
          first
          | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
          | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
    · have ht3 : 1 / 2 ≤ t := not_lt.1 ht2
      refine ⟨![true, true, false], ?_, ?_⟩ <;>
      · refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
        rintro ⟨i, b⟩ - hne
        fin_cases i <;> cases b <;> simp at hne <;>
          first
          | (refine ⟨(0, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)
          | (refine ⟨(1, true), Finset.mem_univ _, ?_⟩
             simp [Hyp.surplus, sp, sgn, linePlus, lineMinus, hm, h0, h1] <;> linarith)

/-- The points that differ from `lineY` in at most one coordinate. -/
def OnLines (p : Fin 3 → ℝ) : Prop := ∃ i : Fin 3, ∀ j, j ≠ i → p j = lineY j

/-- Witness: the child that asks one label at `lineY` has all its queries on the lines. -/
theorem labelChild_onLines : (labelChild lineY).Forall OnLines (fun _ => True) :=
  .ask ⟨0, fun _ _ => rfl⟩ (fun _ => .done trivial)

/-- **The two hypotheses are not told apart on the coordinate lines.** At every point that
differs from `lineY` in at most one coordinate some label vector agrees with both. -/
theorem line_joint (hm : val vm = -1) (h0 : val v0 = 0) (h1 : val v1 = 1) (p : Fin 3 → ℝ)
    (hp : OnLines p) :
    ∃ z : Fin 3 → Bool, (linePlus vm v0 v1).ConsistentAtPos val p z ∧
      (lineMinus vm v0 v1).ConsistentAtPos val p z := by
  obtain ⟨i, hi⟩ := hp
  fin_cases i
  · have e : p = ![p 0, -1, -1] := by
      funext j
      fin_cases j
      · rfl
      · simpa [lineY] using hi 1 (by decide)
      · simpa [lineY] using hi 2 (by decide)
    rw [e]
    exact line_joint_zero hm h0 h1 (p 0)
  · have e : p = ![0, p 1, -1] := by
      funext j
      fin_cases j
      · simpa [lineY] using hi 0 (by decide)
      · rfl
      · simpa [lineY] using hi 2 (by decide)
    rw [e]
    exact line_joint_one hm h0 h1 (p 1)
  · have e : p = ![0, -1, p 2] := by
      funext j
      fin_cases j
      · simpa [lineY] using hi 0 (by decide)
      · simpa [lineY] using hi 1 (by decide)
      · rfl
    rw [e]
    exact line_joint_two hm h0 h1 (p 2)

/-- **Line searches do not give rank 2.** A valuation with the values `-1`, `0`, `1`. A child
search on three coordinates all of whose queries differ from the proposal `lineY` in at most
one coordinate does not have the rank-2 feedback guarantee at `lineY`: some branch agrees
with `linePlus` and with `lineMinus`, the first needs the feedback `+` on the coordinate `0`
and the second needs `-`. -/
theorem lines_not_rank_two_val (hm : val vm = -1) (h0 : val v0 = 0) (h1 : val v1 = 1)
    (C : Strat (Fin 3) ((Fin 3 → ℝ) × (Fin 3 → Bool)))
    (hq : C.Forall OnLines (fun _ => True)) : ¬ FeedbackRank val 2 C lineY := by
  classical
  intro hC
  obtain ⟨xz, hreach⟩ := Strat.exists_reaches_of_forall OnLines
    (fun p z => (linePlus vm v0 v1).ConsistentAtPos val p z ∧
      (lineMinus vm v0 v1).ConsistentAtPos val p z)
    (fun p hp => line_joint hm h0 h1 p hp) C hq
  have hr1 : C.Reaches (fun p z => (linePlus vm v0 v1).ConsistentAtPos val p z) xz :=
    Strat.reaches_imp (fun _ _ h => h.1) hreach
  have hr2 : C.Reaches (fun p z => (lineMinus vm v0 v1).ConsistentAtPos val p z) xz :=
    Strat.reaches_imp (fun _ _ h => h.2) hreach
  have hinf1 : ¬ (linePlus vm v0 v1).Feasible val := by
    intro hf
    have := hf 2 (Finset.mem_univ _) (Finset.mem_univ _)
    simp [linePlus, h0, h1] at this
    linarith
  have hinf2 : ¬ (lineMinus vm v0 v1).Feasible val := by
    intro hf
    have := hf 2 (Finset.mem_univ _) (Finset.mem_univ _)
    simp [lineMinus, h0, h1] at this
    linarith
  -- `linePlus` needs `+` on the coordinate `0`
  have t : feedback lineY xz.1 xz.2 0 = true := by
    refine hC (linePlus vm v0 v1) hinf1 xz hr1 (0, true) (Finset.mem_univ _) ?_ ?_
    · simp [Hyp.surplus, sp, sgn, linePlus, lineY, h1]
    · have hsub : (linePlus vm v0 v1).S.filter (fun u =>
          (linePlus vm v0 v1).surplus val lineY (0, true)
            < (linePlus vm v0 v1).surplus val lineY u) ⊆ {(2, true)} := by
        rintro ⟨i, b⟩ hu
        have hlt := (Finset.mem_filter.1 hu).2
        fin_cases i <;> cases b <;>
          simp [Hyp.surplus, sp, sgn, linePlus, lineY, hm, h0, h1] at hlt ⊢ <;> linarith
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  -- `lineMinus` needs `-` on the coordinate `0`
  have f : feedback lineY xz.1 xz.2 0 = false := by
    refine hC (lineMinus vm v0 v1) hinf2 xz hr2 (0, false) (Finset.mem_univ _) ?_ ?_
    · simp [Hyp.surplus, sp, sgn, lineMinus, lineY, h1]
    · have hsub : (lineMinus vm v0 v1).S.filter (fun u =>
          (lineMinus vm v0 v1).surplus val lineY (0, false)
            < (lineMinus vm v0 v1).surplus val lineY u) ⊆ {(1, true)} := by
        rintro ⟨i, b⟩ hu
        have hlt := (Finset.mem_filter.1 hu).2
        fin_cases i <;> cases b <;>
          simp [Hyp.surplus, sp, sgn, lineMinus, lineY, hm, h0, h1] at hlt ⊢ <;> linarith
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  rw [t] at f
  exact absurd f (by decide)

end Lines

/-- **Line searches do not give rank 2, integer demands.** Demands in `[-R, R]` with
`R ≥ 1`, three coordinates. A child search all of whose queries differ from the proposal
`lineY = (0, -1, -1)` in at most one coordinate does not have the rank-2 feedback guarantee
at `lineY`, whatever its height. -/
theorem lines_not_rank_two (R : ℕ) (hR : 1 ≤ R)
    (C : Strat (Fin 3) ((Fin 3 → ℝ) × (Fin 3 → Bool)))
    (hq : C.Forall OnLines (fun _ => True)) : ¬ FeedbackRank (intVal R) 2 C lineY := by
  have e : ∀ k : ℕ, k ≤ 2 →
      intVal R (⟨min (R - 1 + k) (2 * R), by omega⟩ : Fin (2 * R + 1)) = (k : ℝ) - 1 := by
    intro k hk
    have e1 : min (R - 1 + k) (2 * R) = R - 1 + k := by omega
    have e2 : ((R - 1 + k : ℕ) : ℝ) = (R : ℝ) - 1 + k := by
      rw [Nat.cast_add, Nat.cast_sub hR]
      simp
    simp only [intVal, e1, e2]
    ring
  exact lines_not_rank_two_val (val := intVal R)
    (vm := ⟨min (R - 1 + 0) (2 * R), by omega⟩) (v0 := ⟨min (R - 1 + 1) (2 * R), by omega⟩)
    (v1 := ⟨min (R - 1 + 2) (2 * R), by omega⟩)
    (by have := e 0 (by norm_num); simpa using this)
    (by have := e 1 (by norm_num); simpa using this)
    (by have := e 2 (by norm_num); norm_num at this ⊢; linarith) C hq

end SPLP
