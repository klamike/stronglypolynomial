import Mathlib
import SPLP.AvgQueries

/-!
# Trees with half-integer queries in two coordinates, and their answers

Two coordinates, integer demands in `[-2, 2]`: the `16` pinned hypotheses
`DimLogLower.pinHyp 2 v` have the centres `(± 1/2 or ± 3/2, ± 1/2 or ± 3/2)`. This file sets
up trees whose queries are half-integer points, in a form on which `decide` can compute.
It is used by `SPLP/HalfGridCount.lean` and `SPLP/AvgSmall.lean`.

* `AvgSmall.T2`: trees whose queries are half-integer points, with one child per answer;
  `T2.toStrat`: the corresponding `Strat (Fin 2) Unit`. The query `node a b …` is at the
  point `pt a b = ((a - 3) / 2, (b - 3) / 2)`; the centre `pinCtr 2 v` is `pt (2 v₀) (2 v₁)`
  (`pinCtr_eq_pt`).
* `T2.ht`, `T2.queries`, `T2.noRep` and `T2.toStrat_height_le`, `T2.mem_queries_toStrat`,
  `T2.toStrat_noRepeat`: height, query points and absence of repeated queries, computed on
  the codes.
* `cAns`, `tieAns_pt`: the answer `DimLogLower.tieAns` at such points, computed with natural
  numbers. With two coordinates (`tieAns_two_tie`, `tieAns_two_fst`, `tieAns_two_snd`): both
  labels are true if the two distances are equal; otherwise the label of the farther
  coordinate is true and the other label is true flipped by the coin of its coordinate.
-/

namespace SPLP

open Finset DimLogLower

namespace AvgSmall

/-- Choose by two labels: `(+, +)`, `(+, -)`, `(-, +)`, `(-, -)`. -/
def pick {β : Sort*} (pp pm mp mm : β) : Bool → Bool → β
  | true, true => pp
  | true, false => pm
  | false, true => mp
  | false, false => mm

theorem pick_forall {β : Sort*} {P : β → Prop} (pp pm mp mm : β) (z0 z1 : Bool) (h1 : P pp)
    (h2 : P pm) (h3 : P mp) (h4 : P mm) : P (pick pp pm mp mm z0 z1) := by
  cases z0 <;> cases z1 <;> assumption

theorem pick_exists {β : Sort*} {P : β → Prop} (pp pm mp mm : β) (z0 z1 : Bool)
    (h : P (pick pp pm mp mm z0 z1)) : P pp ∨ P pm ∨ P mp ∨ P mm := by
  cases z0 <;> cases z1
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-- A tree for two coordinates with queries at half-integer points: `node a b pp pm mp mm`
asks at `pt a b` and continues with the child of the answer. -/
inductive T2 where
  | leaf : T2
  | node (a b : ℕ) (pp pm mp mm : T2) : T2

/-- The point with code `(a, b)`: `((a - 3) / 2, (b - 3) / 2)`. -/
noncomputable def pt (a b : ℕ) : Fin 2 → ℝ := ![((a : ℝ) - 3) / 2, ((b : ℝ) - 3) / 2]

theorem pt_inj {a b a' b' : ℕ} (h : pt a b = pt a' b') : a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  constructor
  · have : (a : ℝ) = a' := by linarith
    exact_mod_cast this
  · have : (b : ℝ) = b' := by linarith
    exact_mod_cast this

/-- The centres of the pinned hypotheses for `R = 2` are the points with even codes. -/
theorem pinCtr_eq_pt (v : Fin 2 → Fin (2 * 2)) :
    pinCtr 2 v = pt (2 * (v 0 : ℕ)) (2 * (v 1 : ℕ)) := by
  funext i
  fin_cases i <;> simp [pinCtr, pt] <;> ring

namespace T2

/-- The strategy of a tree. -/
noncomputable def toStrat : T2 → Strat (Fin 2) Unit
  | .leaf => .done ()
  | .node a b pp pm mp mm =>
    .ask (pt a b) fun z => pick pp.toStrat pm.toStrat mp.toStrat mm.toStrat (z 0) (z 1)

/-- The height. -/
def ht : T2 → ℕ
  | .leaf => 0
  | .node _ _ pp pm mp mm => max (max pp.ht pm.ht) (max mp.ht mm.ht) + 1

/-- The codes of the queries. -/
def queries : T2 → List (ℕ × ℕ)
  | .leaf => []
  | .node a b pp pm mp mm => (a, b) :: (pp.queries ++ pm.queries ++ mp.queries ++ mm.queries)

/-- No query is repeated below itself. -/
def noRep : T2 → Bool
  | .leaf => true
  | .node a b pp pm mp mm =>
    !((pp.queries ++ pm.queries ++ mp.queries ++ mm.queries).contains (a, b))
      && pp.noRep && pm.noRep && mp.noRep && mm.noRep

theorem toStrat_height_le (T : T2) : T.toStrat.height ≤ T.ht := by
  induction T with
  | leaf => exact le_rfl
  | node a b pp pm mp mm ihpp ihpm ihmp ihmm =>
    simp only [toStrat, Strat.height, ht]
    refine Nat.succ_le_succ (Finset.sup_le fun z _ => ?_)
    exact pick_forall
      (P := fun S : Strat (Fin 2) Unit => S.height ≤ max (max pp.ht pm.ht) (max mp.ht mm.ht))
      _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem mem_queries_toStrat (T : T2) :
    ∀ y ∈ T.toStrat.Queries, ∃ q ∈ T.queries, y = pt q.1 q.2 := by
  induction T with
  | leaf => exact fun y hy => absurd hy (by simp [toStrat, Strat.Queries])
  | node a b pp pm mp mm ihpp ihpm ihmp ihmm =>
    intro y hy
    rcases hy with hy | hy
    · exact ⟨(a, b), by simp [queries], hy⟩
    · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hy
      rcases pick_exists (P := fun S : Strat (Fin 2) Unit => y ∈ S.Queries) _ _ _ _ _ _ hz
        with h | h | h | h
      · obtain ⟨q, hq, he⟩ := ihpp y h
        exact ⟨q, by simp [queries, hq], he⟩
      · obtain ⟨q, hq, he⟩ := ihpm y h
        exact ⟨q, by simp [queries, hq], he⟩
      · obtain ⟨q, hq, he⟩ := ihmp y h
        exact ⟨q, by simp [queries, hq], he⟩
      · obtain ⟨q, hq, he⟩ := ihmm y h
        exact ⟨q, by simp [queries, hq], he⟩

theorem toStrat_noRepeat (T : T2) (h : T.noRep = true) : T.toStrat.NoRepeat := by
  induction T with
  | leaf => exact trivial
  | node a b pp pm mp mm ihpp ihpm ihmp ihmm =>
    simp only [noRep, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨hq, hpp⟩, hpm⟩, hmp⟩, hmm⟩ := h
    intro z
    constructor
    · intro hx
      have hsub : ∃ q ∈ pp.queries ++ pm.queries ++ mp.queries ++ mm.queries,
          pt a b = pt q.1 q.2 := by
        rcases pick_exists (P := fun S : Strat (Fin 2) Unit => pt a b ∈ S.Queries)
          _ _ _ _ _ _ hx with h | h | h | h
        · obtain ⟨q, hq', he⟩ := mem_queries_toStrat pp _ h
          exact ⟨q, by simp [hq'], he⟩
        · obtain ⟨q, hq', he⟩ := mem_queries_toStrat pm _ h
          exact ⟨q, by simp [hq'], he⟩
        · obtain ⟨q, hq', he⟩ := mem_queries_toStrat mp _ h
          exact ⟨q, by simp [hq'], he⟩
        · obtain ⟨q, hq', he⟩ := mem_queries_toStrat mm _ h
          exact ⟨q, by simp [hq'], he⟩
      obtain ⟨q, hq', he⟩ := hsub
      obtain ⟨h1, h2⟩ := pt_inj he
      have hab : (a, b) = q := Prod.ext h1 h2
      exact hq (hab ▸ hq')
    · exact pick_forall (P := fun S : Strat (Fin 2) Unit => S.NoRepeat) _ _ _ _ _ _
        (ihpp hpp) (ihpm hpm) (ihmp hmp) (ihmm hmm)

end T2

/-! ### The answers, computed with natural numbers -/

/-- The answer at the point with code `(a, b)` for the centre with code `(c0, c1)` and the
coins `w0, w1`. The distance in coordinate `0` is `|c0 - a| / 2`. -/
def cAns (c0 c1 a b : ℕ) (w0 w1 : Bool) : Bool × Bool :=
  if (c0 - a) + (a - c0) = (c1 - b) + (b - c1) then (decide (a < c0), decide (b < c1))
  else if (c1 - b) + (b - c1) < (c0 - a) + (a - c0) then
    (decide (a < c0), xor (decide (b < c1)) w1)
  else (xor (decide (a < c0)) w0, decide (b < c1))

theorem abs_pt_sub (c a : ℕ) :
    |((c : ℝ) - 3) / 2 - ((a : ℝ) - 3) / 2| = (((c - a) + (a - c) : ℕ) : ℝ) / 2 := by
  rcases le_total c a with h | h
  · have hr : (c : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have hr : (a : ℝ) ≤ c := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
    ring

theorem isMax_zero_iff (m x : Fin 2 → ℝ) : DimLogLower.IsMax m x 0 ↔ |m 1 - x 1| ≤ |m 0 - x 0| := by
  unfold DimLogLower.IsMax
  rw [Fin.forall_fin_two]
  simp

theorem isMax_one_iff (m x : Fin 2 → ℝ) : DimLogLower.IsMax m x 1 ↔ |m 0 - x 0| ≤ |m 1 - x 1| := by
  unfold DimLogLower.IsMax
  rw [Fin.forall_fin_two]
  simp

/-- A coordinate that is strictly nearer than the other is alone in its distance class. -/
theorem repOf_one (m x : Fin 2 → ℝ) (h : |m 1 - x 1| < |m 0 - x 0|) :
    repOf (SameDist m x) 1 = 1 := by
  have hrel : |m 1 - x 1| = |m (repOf (SameDist m x) 1) - x (repOf (SameDist m x) 1)| :=
    repOf_rel (sameDist_equivalence m x) (1 : Fin 2)
  by_contra hne
  have h0 : repOf (SameDist m x) 1 = 0 := by
    generalize repOf (SameDist m x) 1 = r at hne
    fin_cases r
    · rfl
    · exact absurd rfl hne
  rw [h0] at hrel
  rw [hrel] at h
  exact lt_irrefl _ h

theorem repOf_zero (m x : Fin 2 → ℝ) (h : |m 0 - x 0| < |m 1 - x 1|) :
    repOf (SameDist m x) 0 = 0 := by
  have hrel : |m 0 - x 0| = |m (repOf (SameDist m x) 0) - x (repOf (SameDist m x) 0)| :=
    repOf_rel (sameDist_equivalence m x) (0 : Fin 2)
  by_contra hne
  have h1 : repOf (SameDist m x) 0 = 1 := by
    generalize repOf (SameDist m x) 0 = r at hne
    fin_cases r
    · exact absurd rfl hne
    · rfl
  rw [h1] at hrel
  rw [hrel] at h
  exact lt_irrefl _ h

/-- `tieAns` with two coordinates, equal distances: both labels are true. -/
theorem tieAns_two_tie (m x : Fin 2 → ℝ) (w : Fin 2 → Bool) (h : |m 0 - x 0| = |m 1 - x 1|) :
    tieAns m x w 0 = decide (x 0 < m 0) ∧ tieAns m x w 1 = decide (x 1 < m 1) := by
  have h0 : DimLogLower.IsMax m x 0 := (isMax_zero_iff m x).2 h.ge
  have h1 : DimLogLower.IsMax m x 1 := (isMax_one_iff m x).2 h.le
  constructor <;> simp [tieAns, h0, h1]

/-- `tieAns` with two coordinates, coordinate `0` farther: its label is true, the other one
is flipped by its coin. -/
theorem tieAns_two_fst (m x : Fin 2 → ℝ) (w : Fin 2 → Bool) (h : |m 1 - x 1| < |m 0 - x 0|) :
    tieAns m x w 0 = decide (x 0 < m 0) ∧
      tieAns m x w 1 = xor (decide (x 1 < m 1)) (w 1) := by
  have h0 : DimLogLower.IsMax m x 0 := (isMax_zero_iff m x).2 h.le
  have h1 : ¬ DimLogLower.IsMax m x 1 := fun h' => absurd ((isMax_one_iff m x).1 h') (not_le.2 h)
  constructor
  · simp [tieAns, h0]
  · simp [tieAns, h1, repOf_one m x h]

theorem tieAns_two_snd (m x : Fin 2 → ℝ) (w : Fin 2 → Bool) (h : |m 0 - x 0| < |m 1 - x 1|) :
    tieAns m x w 0 = xor (decide (x 0 < m 0)) (w 0) ∧
      tieAns m x w 1 = decide (x 1 < m 1) := by
  have h1 : DimLogLower.IsMax m x 1 := (isMax_one_iff m x).2 h.le
  have h0 : ¬ DimLogLower.IsMax m x 0 := fun h' => absurd ((isMax_zero_iff m x).1 h') (not_le.2 h)
  constructor
  · simp [tieAns, h0, repOf_zero m x h]
  · simp [tieAns, h1]

/-- **The answer at half-integer points.** -/
theorem tieAns_pt (c0 c1 a b : ℕ) (w : Fin 2 → Bool) :
    (tieAns (pt c0 c1) (pt a b) w 0, tieAns (pt c0 c1) (pt a b) w 1) =
      cAns c0 c1 a b (w 0) (w 1) := by
  have e0 : |pt c0 c1 0 - pt a b 0| = (((c0 - a) + (a - c0) : ℕ) : ℝ) / 2 := by
    exact abs_pt_sub c0 a
  have e1 : |pt c0 c1 1 - pt a b 1| = (((c1 - b) + (b - c1) : ℕ) : ℝ) / 2 := by
    exact abs_pt_sub c1 b
  have d0 : decide (pt a b 0 < pt c0 c1 0) = decide (a < c0) := by
    refine decide_eq_decide.2 ?_
    show ((a : ℝ) - 3) / 2 < ((c0 : ℝ) - 3) / 2 ↔ a < c0
    constructor
    · intro h
      have : (a : ℝ) < c0 := by linarith
      exact_mod_cast this
    · intro h
      have : (a : ℝ) < c0 := by exact_mod_cast h
      linarith
  have d1 : decide (pt a b 1 < pt c0 c1 1) = decide (b < c1) := by
    refine decide_eq_decide.2 ?_
    show ((b : ℝ) - 3) / 2 < ((c1 : ℝ) - 3) / 2 ↔ b < c1
    constructor
    · intro h
      have : (b : ℝ) < c1 := by linarith
      exact_mod_cast this
    · intro h
      have : (b : ℝ) < c1 := by exact_mod_cast h
      linarith
  unfold cAns
  rcases lt_trichotomy ((c0 - a) + (a - c0)) ((c1 - b) + (b - c1)) with hlt | heq | hgt
  · have h' : |pt c0 c1 0 - pt a b 0| < |pt c0 c1 1 - pt a b 1| := by
      rw [e0, e1]
      have : (((c0 - a) + (a - c0) : ℕ) : ℝ) < (((c1 - b) + (b - c1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      linarith
    obtain ⟨r0, r1⟩ := tieAns_two_snd (pt c0 c1) (pt a b) w h'
    rw [r0, r1, d0, d1]
    simp only [ne_of_lt hlt, not_lt.2 hlt.le, ↓reduceIte]
  · have h' : |pt c0 c1 0 - pt a b 0| = |pt c0 c1 1 - pt a b 1| := by
      rw [e0, e1, heq]
    obtain ⟨r0, r1⟩ := tieAns_two_tie (pt c0 c1) (pt a b) w h'
    rw [r0, r1, d0, d1]
    simp only [heq, ↓reduceIte]
  · have h' : |pt c0 c1 1 - pt a b 1| < |pt c0 c1 0 - pt a b 0| := by
      rw [e0, e1]
      have : (((c1 - b) + (b - c1) : ℕ) : ℝ) < (((c0 - a) + (a - c0) : ℕ) : ℝ) := by
        exact_mod_cast hgt
      linarith
    obtain ⟨r0, r1⟩ := tieAns_two_fst (pt c0 c1) (pt a b) w h'
    rw [r0, r1, d0, d1]
    simp only [ne_of_gt hgt, hgt, ↓reduceIte]

end AvgSmall

end SPLP
