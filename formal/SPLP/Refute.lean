import Mathlib
import SPLP.Strategy
import SPLP.Strict
import SPLP.DescentScope

/-!
# The price problem is the problem of refuting the infeasible hypotheses

Labels are judged with the weak convention `Hyp.ConsistentAtPos`.

* `Hyp.join`: the hypothesis that carries, on every slot of either of two hypotheses, the
  larger of the demands. `Hyp.join_consistentAtPos`: if both hypotheses agree with a label at
  a point, so does their join. So the hypotheses consistent with a set of answers are closed
  under joins.
* `Hyp.Feasible`: no coordinate carries two demands that contradict each other.
  `exists_meets_of_feasible`: if a family of hypotheses is closed under joins, has demands
  bounded above and contains only feasible hypotheses, one point meets every demand of every
  member. `not_meets_of_infeasible` is the trivial converse for one hypothesis.
* `Strat.exists_of_refuter`: a decision tree on whose every branch each infeasible hypothesis
  disagrees with some answer can be given results (not constructively) so that the result of a
  branch meets every demand of every hypothesis that agrees with all answers on the branch. The
  tree and its height are unchanged.
* `Strat.exists_reaches_of_feasible`: every tree has a branch that agrees with a given
  feasible hypothesis, so the statements about such branches are not empty; by
  `Strat.no_reaches_of_refuter_correct` a correct tree has no branch agreeing with an
  infeasible one.
* `Hyp.exists_right_above_wrong`: where a consistent hypothesis has positive maximum surplus,
  some slot that carries its own sign as label lies strictly above every slot that does not.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-- No coordinate carries a lower and an upper demand that contradict each other. -/
def Hyp.Feasible (val : V → ℝ) (H : Hyp ι V) : Prop :=
  ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S → val (H.a (i, true)) + val (H.a (i, false)) ≤ 0

/-- A point that meets every demand of a hypothesis shows that it is feasible. -/
theorem not_meets_of_infeasible (val : V → ℝ) (H : Hyp ι V) (h : ¬ H.Feasible val)
    (x : ι → ℝ) : ¬ ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  intro hx
  apply h
  intro i hp hm
  have h1 := hx _ hp
  have h2 := hx _ hm
  simp only [sp, sgn] at h1 h2
  norm_num at h1 h2
  linarith

open Classical in
/-- The join of two hypotheses: all slots of both, with the larger demand on a common slot. -/
noncomputable def Hyp.join [DecidableEq ι] (val : V → ℝ) (H H' : Hyp ι V) : Hyp ι V where
  S := H.S ∪ H'.S
  ne := H.ne.mono subset_union_left
  a := fun s => if s ∈ H.S ∧ (s ∈ H'.S → val (H'.a s) ≤ val (H.a s)) then H.a s else H'.a s

section Join

variable [DecidableEq ι] (val : V → ℝ) (H H' : Hyp ι V)

theorem Hyp.join_val_left {s : Slot ι} (hs : s ∈ H.S) :
    val (H.a s) ≤ val ((H.join val H').a s) := by
  classical
  simp only [Hyp.join]
  split_ifs with h
  · exact le_rfl
  · have : s ∈ H'.S ∧ ¬ val (H'.a s) ≤ val (H.a s) := by
      by_contra hc
      exact h ⟨hs, fun h' => by_contra fun hn => hc ⟨h', hn⟩⟩
    exact (not_le.1 this.2).le

theorem Hyp.join_val_right {s : Slot ι} (hs : s ∈ H'.S) :
    val (H'.a s) ≤ val ((H.join val H').a s) := by
  classical
  simp only [Hyp.join]
  split_ifs with h
  · exact h.2 hs
  · exact le_rfl

theorem Hyp.join_cases {s : Slot ι} (hs : s ∈ (H.join val H').S) :
    (s ∈ H.S ∧ (H.join val H').a s = H.a s) ∨ (s ∈ H'.S ∧ (H.join val H').a s = H'.a s) := by
  classical
  simp only [Hyp.join] at hs ⊢
  split_ifs with h
  · exact Or.inl ⟨h.1, rfl⟩
  · refine Or.inr ⟨?_, rfl⟩
    by_contra hn
    rcases Finset.mem_union.1 hs with h1 | h1
    · exact h ⟨h1, fun h' => absurd h' hn⟩
    · exact hn h1

theorem Hyp.mem_join_left {s : Slot ι} (hs : s ∈ H.S) : s ∈ (H.join val H').S :=
  Finset.mem_union_left _ hs

theorem Hyp.mem_join_right {s : Slot ι} (hs : s ∈ H'.S) : s ∈ (H.join val H').S :=
  Finset.mem_union_right _ hs

/-- **Joins keep consistency.** If two hypotheses agree with the label `z` at the point `x`
(weak convention), so does their join. -/
theorem Hyp.join_consistentAtPos {x : ι → ℝ} {z : ι → Bool}
    (h : H.ConsistentAtPos val x z) (h' : H'.ConsistentAtPos val x z) :
    (H.join val H').ConsistentAtPos val x z := by
  intro s hs hmax hpos
  rcases Hyp.join_cases val H H' hs with ⟨hsH, ha⟩ | ⟨hsH, ha⟩
  · refine h s hsH (fun u hu => ?_) ?_
    · have h1 := hmax u (Hyp.mem_join_left val H H' hu)
      have h2 := Hyp.join_val_left val H H' hu
      simp only [Hyp.surplus, ha] at h1 hpos ⊢
      linarith
    · simpa only [Hyp.surplus, ha] using hpos
  · refine h' s hsH (fun u hu => ?_) ?_
    · have h1 := hmax u (Hyp.mem_join_right val H H' hu)
      have h2 := Hyp.join_val_right val H H' hu
      simp only [Hyp.surplus, ha] at h1 hpos ⊢
      linarith
    · simpa only [Hyp.surplus, ha] using hpos

end Join

/-- **Feasible families closed under joins have a common point.** If a family `P` of
hypotheses is closed under joins, all demand values are at most `B`, and every member is
feasible, then one point meets every demand of every member. -/
theorem exists_meets_of_feasible [DecidableEq ι] (val : V → ℝ) (B : ℝ) (hB : ∀ v, val v ≤ B)
    (P : Hyp ι V → Prop) (hjoin : ∀ H H', P H → P H' → P (H.join val H'))
    (hfeas : ∀ H, P H → H.Feasible val) :
    ∃ x : ι → ℝ, ∀ H, P H → ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  let T : ι → Set ℝ := fun i =>
    insert (-B) {r | ∃ H, P H ∧ (i, true) ∈ H.S ∧ val (H.a (i, true)) = r}
  have hbdd : ∀ i, BddAbove (T i) := by
    intro i
    refine ⟨|B|, ?_⟩
    rintro r (rfl | ⟨H, -, -, rfl⟩)
    · exact neg_le_abs B
    · exact (hB _).trans (le_abs_self B)
  have hne : ∀ i, (T i).Nonempty := fun i => ⟨-B, Set.mem_insert _ _⟩
  refine ⟨fun i => sSup (T i), ?_⟩
  rintro H hH ⟨i, b⟩ hs
  cases b
  · -- upper demand: `x i ≤ - val`
    have : sSup (T i) ≤ -val (H.a (i, false)) := by
      refine csSup_le (hne i) ?_
      rintro r (rfl | ⟨H', hH', hs', rfl⟩)
      · exact neg_le_neg (hB _)
      · have hJ := hfeas _ (hjoin H' H hH' hH) i (Hyp.mem_join_left val H' H hs')
          (Hyp.mem_join_right val H' H hs)
        have h1 := Hyp.join_val_left val H' H hs'
        have h2 := Hyp.join_val_right val H' H hs
        linarith
    simp only [sp, sgn]
    norm_num
    linarith
  · have : val (H.a (i, true)) ≤ sSup (T i) :=
      le_csSup (hbdd i) (Set.mem_insert_of_mem _ ⟨H, hH, hs, rfl⟩)
    simp only [sp, sgn]
    norm_num
    exact this

/-! ### From a refuting tree to a strategy -/

namespace Strat

variable {α β : Type*}

/-- Replace the results of a tree by a function of the queries and answers of the branch.
`pre` is the part of the branch above the current node. -/
def withResult (out : List ((ι → ℝ) × (ι → Bool)) → β) :
    Strat ι α → List ((ι → ℝ) × (ι → Bool)) → Strat ι β
  | .done _, pre => .done (out pre)
  | .ask x next, pre => .ask x (fun z => withResult out (next z) (pre ++ [(x, z)]))

theorem withResult_height [Fintype ι] [DecidableEq ι]
    (out : List ((ι → ℝ) × (ι → Bool)) → β) (S : Strat ι α) :
    ∀ pre, (withResult out S pre).height = S.height := by
  induction S with
  | done a => intro pre; rfl
  | ask x next ih =>
    intro pre
    simp only [withResult, height, ih]

theorem withResult_reaches {ok : (ι → ℝ) → (ι → Bool) → Prop}
    (out : List ((ι → ℝ) × (ι → Bool)) → β) (S : Strat ι α) :
    ∀ pre b, (withResult out S pre).Reaches ok b →
      ∃ tr a, Trace S tr a ∧ (∀ p ∈ tr, ok p.1 p.2) ∧ b = out (pre ++ tr) := by
  induction S with
  | done a =>
    intro pre b h
    cases h
    exact ⟨[], a, .done a, by simp, by simp⟩
  | ask x next ih =>
    intro pre b h
    cases h with
    | ask hok rest =>
      obtain ⟨tr, a, ht, hall, rfl⟩ := ih _ _ _ rest
      refine ⟨_ :: tr, a, .ask ht, ?_, by simp⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hok
      · exact hall p hp

end Strat

/-- **A refuting tree is a price strategy.** Let all demand values be at most `B`. If on
every branch of the tree `K` each infeasible hypothesis disagrees with some answer (weak
convention), then there is a tree of the same height whose result on every branch meets every
demand of every hypothesis that agrees with all answers on that branch. -/
theorem Strat.exists_of_refuter [Fintype ι] [DecidableEq ι] {α : Type*} (val : V → ℝ) (B : ℝ)
    (hB : ∀ v, val v ≤ B) (K : Strat ι α)
    (hK : ∀ H : Hyp ι V, ¬ H.Feasible val →
      ∀ a, ¬ K.Reaches (fun p z => H.ConsistentAtPos val p z) a) :
    ∃ S : Strat ι (ι → ℝ), S.height = K.height ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  classical
  let good : List ((ι → ℝ) × (ι → Bool)) → (ι → ℝ) → Prop := fun tr x =>
    ∀ H : Hyp ι V, (∀ p ∈ tr, H.ConsistentAtPos val p.1 p.2) → ∀ s ∈ H.S, val (H.a s) ≤ sp x s
  let out : List ((ι → ℝ) × (ι → Bool)) → (ι → ℝ) := fun tr =>
    if h : ∃ x, good tr x then h.choose else fun _ => 0
  refine ⟨Strat.withResult out K [], Strat.withResult_height out K [], ?_⟩
  intro H x hx
  obtain ⟨tr, a, ht, hall, rfl⟩ := Strat.withResult_reaches out K [] x hx
  have hex : ∃ x, good tr x := by
    refine exists_meets_of_feasible val B hB
      (fun H => ∀ p ∈ tr, H.ConsistentAtPos val p.1 p.2) ?_ ?_
    · intro H₁ H₂ h₁ h₂ p hp
      exact Hyp.join_consistentAtPos val H₁ H₂ (h₁ p hp) (h₂ p hp)
    · intro H' hH'
      by_contra hinf
      exact hK H' hinf a (Strat.reaches_iff_trace.2 ⟨tr, ht, hH'⟩)
  have : good tr (out ([] ++ tr)) := by
    simp only [List.nil_append, out, hex, ↓reduceDIte]
    exact hex.choose_spec
  exact this H hall

/-- A point that meets every demand shows feasibility. -/
theorem Hyp.feasible_of_meets (val : V → ℝ) (H : Hyp ι V) (x : ι → ℝ)
    (hx : ∀ s ∈ H.S, val (H.a s) ≤ sp x s) : H.Feasible val :=
  by_contra fun h => not_meets_of_infeasible val H h x hx

/-- **The branches in question exist.** Every tree has a branch all of whose answers agree
with a given feasible hypothesis (the truthful labels `Hyp.truthfulPos`). -/
theorem Strat.exists_reaches_of_feasible {α : Type*} (val : V → ℝ) (H : Hyp ι V)
    (hF : H.Feasible val) (S : Strat ι α) :
    ∃ a, S.Reaches (fun p z => H.ConsistentAtPos val p z) a := by
  induction S with
  | done a => exact ⟨a, .done a⟩
  | ask x next ih =>
    obtain ⟨a, ha⟩ := ih (H.truthfulPos val x)
    exact ⟨a, .ask (truthfulPos_consistent val H hF x) ha⟩

/-- A tree whose results meet the demands of every hypothesis agreeing with the branch has no
branch that agrees with an infeasible hypothesis: it refutes all of them. -/
theorem Strat.no_reaches_of_refuter_correct (val : V → ℝ) (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
      ∀ s ∈ H.S, val (H.a s) ≤ sp x s)
    (H : Hyp ι V) (hH : ¬ H.Feasible val) (x : ι → ℝ) :
    ¬ S.Reaches (fun p z => H.ConsistentAtPos val p z) x :=
  fun h => not_meets_of_infeasible val H hH x (hS H x h)

/-! ### A slot with the right label lies strictly above every slot with a wrong label -/

/-- Where a hypothesis that agrees with the label `z` has a slot of positive surplus, some
slot carrying its own sign as label has positive surplus and lies strictly above every slot
that does not carry its own sign. -/
theorem Hyp.exists_right_above_wrong {val : V → ℝ} {H : Hyp ι V} {x : ι → ℝ} {z : ι → Bool}
    (h : H.ConsistentAtPos val x z) (hpos : ∃ s ∈ H.S, 0 < H.surplus val x s) :
    ∃ s ∈ H.S, z s.1 = s.2 ∧ 0 < H.surplus val x s ∧
      ∀ w ∈ H.S, z w.1 ≠ w.2 → H.surplus val x w < H.surplus val x s := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image H.S (fun s => H.surplus val x s) H.ne
  obtain ⟨s₀, hs₀, hpos₀⟩ := hpos
  have hspos : 0 < H.surplus val x s := lt_of_lt_of_le hpos₀ (hmax s₀ hs₀)
  refine ⟨s, hs, h s hs hmax hspos, hspos, fun w hw hwz => ?_⟩
  by_contra hnot
  have hle : H.surplus val x s ≤ H.surplus val x w := not_lt.1 hnot
  exact hwz (h w hw (fun u hu => (hmax u hu).trans hle) (lt_of_lt_of_le hspos hle))

end SPLP
