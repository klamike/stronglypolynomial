import Mathlib
import SPLP.TwoDimLabels

/-!
# Full integer hypotheses on any finite set of coordinates

`SPLP/TwoDimLabels.lean` and `SPLP/TwoDim.lean` reduce the price problem for two coordinates to
hypotheses that carry an integer demand on every slot. This file does the same for an arbitrary
finite nonempty set of coordinates `ι`, so that a refuting tree only has to be checked against
functions `d : Slot ι → ℤ`. Labels are judged with the weak convention.

* `Full.hyp d`, `Full.Cons d`: the hypothesis with all slots and demands `d`, and agreement of
  it with a label vector at a point. `Full.surplus_hyp` computes its surpluses.
* `Full.step_strong`: **what one answer says.** If an infeasible `d` agrees with the answer `z`
  at `p`, there is a coordinate `i` (the one on top) with, for every coordinate `j`
  (including `j = i`),
  `sgn (z i) * p i + sgn (z j) * p j < d (i, z i) - d (j, ! z j)`.
  For two coordinates this is `TwoDim.rot_step_strong`.
* `Full.fill`, `Full.fill_cons`: missing slots are filled with a very low demand without
  changing the labels the hypothesis agrees with, at points of bounded size.
* `Full.strategy_of_refuter`: a tree on whose every branch each infeasible `d` with demands at
  most `R` disagrees with some answer gives a strategy of the same height for integer demands
  of absolute value at most `R`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

namespace Full

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The hypothesis with all slots and integer demands `d`. -/
def hyp (d : Slot ι → ℤ) : Hyp ι ℤ where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := d

/-- Agreement of the full hypothesis `d` with a label vector at a point (weak convention). -/
def Cons (d : Slot ι → ℤ) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  (hyp d).ConsistentAtPos TwoDim.icast p z

theorem surplus_hyp (d : Slot ι → ℤ) (p : ι → ℝ) (i : ι) (b : Bool) :
    (hyp d).surplus TwoDim.icast p (i, b) = (d (i, b) : ℝ) - (if b then p i else -p i) := by
  cases b <;> simp [Hyp.surplus, hyp, TwoDim.icast, sp, sgn]

/-- An infeasible full hypothesis has a slot of positive surplus at every point. -/
theorem exists_pos (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (p : ι → ℝ) : ∃ s ∈ (hyp d).S, 0 < (hyp d).surplus TwoDim.icast p s := by
  obtain ⟨i, h⟩ := hinf
  have h' : (0 : ℝ) < d (i, true) + d (i, false) := by exact_mod_cast h
  by_cases hc : (0 : ℝ) < d (i, true) - p i
  · exact ⟨(i, true), Finset.mem_univ _, by rw [surplus_hyp]; simpa using hc⟩
  · refine ⟨(i, false), Finset.mem_univ _, ?_⟩
    rw [surplus_hyp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **One answer, every inequality.** If the infeasible full hypothesis `d` agrees with the
answer `z` at the point `p`, some coordinate `i` has its slot `(i, z i)` strictly above the
slot `(j, ! z j)` of every coordinate `j`: with `s i = 1` for the label `+` and `-1` for the
label `-`, `s i * p i + s j * p j < d (i, z i) - d (j, ! z j)` for all `j`. -/
theorem step_strong (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) :
    ∃ i, ∀ j, sgn (z i) * p i + sgn (z j) * p j < (d (i, z i) : ℝ) - d (j, !z j) := by
  obtain ⟨⟨i, b⟩, -, hz, -, hw⟩ := Hyp.exists_right_above_wrong h (exists_pos d hinf p)
  simp only at hz
  subst hz
  refine ⟨i, fun j => ?_⟩
  have := hw (j, !z j) (Finset.mem_univ _) (by simp)
  rw [surplus_hyp, surplus_hyp] at this
  cases hi : z i <;> cases hj : z j <;> simp only [hi, hj, sgn, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> linarith

/-! ### From arbitrary hypotheses to full integer hypotheses -/

open Classical in
/-- Fill the missing slots of a hypothesis with the demand `-M` and read the demands as
integers. -/
noncomputable def fill {V : Type*} (val : V → ℝ) (H : Hyp ι V) (M : ℤ) : Slot ι → ℤ :=
  fun s => if s ∈ H.S then ⌊val (H.a s)⌋ else -M

theorem fill_mem {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (H : Hyp ι V) (M : ℤ) {s : Slot ι} (hs : s ∈ H.S) :
    (fill val H M s : ℝ) = val (H.a s) := by
  obtain ⟨n, hn⟩ := hint (H.a s)
  simp [fill, hs, hn]

theorem abs_sp_le {p : ι → ℝ} {Q : ℝ} (hp : ∀ i, |p i| ≤ Q) (s : Slot ι) : |sp p s| ≤ Q := by
  obtain ⟨i, b⟩ := s
  cases b <;> simpa [sp, sgn] using hp i

/-- If `-M` lies below every demand by more than twice the size of the query point, the
filled hypothesis agrees with every label the original one agrees with. -/
theorem fill_cons {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n) (R : ℝ)
    (hlow : ∀ v, -R ≤ val v) (H : Hyp ι V) (M : ℤ) {p : ι → ℝ} {z : ι → Bool}
    {Q : ℝ} (hp : ∀ i, |p i| ≤ Q) (hM : R + 2 * Q < M) (h : H.ConsistentAtPos val p z) :
    Cons (fill val H M) p z := by
  intro s _ hmax hpos
  have hsur : ∀ u ∈ H.S,
      (hyp (fill val H M)).surplus TwoDim.icast p u = H.surplus val p u := by
    intro u hu
    simp only [Hyp.surplus, hyp, TwoDim.icast, fill_mem val hint H M hu]
  by_cases hs : s ∈ H.S
  · refine h s hs (fun u hu => ?_) ?_
    · rw [← hsur u hu, ← hsur s hs]
      exact hmax u (Finset.mem_univ _)
    · rw [← hsur s hs]
      exact hpos
  · exfalso
    obtain ⟨s', hs'⟩ := H.ne
    have h1 := hmax s' (Finset.mem_univ _)
    rw [hsur s' hs'] at h1
    have h2 : (hyp (fill val H M)).surplus TwoDim.icast p s = -(M : ℝ) - sp p s := by
      simp [Hyp.surplus, hyp, TwoDim.icast, fill, hs]
    rw [h2] at h1
    have h3 := abs_le.1 (abs_sp_le hp s)
    have h4 := abs_le.1 (abs_sp_le hp s')
    have h5 := hlow (H.a s')
    simp only [Hyp.surplus] at h1
    linarith

/-- **From a refuter of full integer hypotheses to a strategy.** Let `K` be a tree on whose
every branch each infeasible full hypothesis with integer demands at most `R` disagrees with
some answer. Then for demand values that are integers of absolute value at most `R` there is a
tree of the same height whose result on every branch meets every demand of every hypothesis
that agrees with all answers on that branch. -/
theorem strategy_of_refuter {V α : Type*} (R : ℕ) (val : V → ℝ)
    (hint : ∀ v, ∃ n : ℤ, val v = n) (hrange : ∀ v, |val v| ≤ R) (K : Strat ι α)
    (hK : ∀ d : Slot ι → ℤ, (∀ s, d s ≤ R) → (∃ i, 0 < d (i, true) + d (i, false)) →
      ∀ a, ¬ K.Reaches (Cons d) a) :
    ∃ S : Strat ι (ι → ℝ), S.height = K.height ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  have hK' : ∀ H : Hyp ι V, ¬ H.Feasible val →
      ∀ a, ¬ K.Reaches (fun p z => H.ConsistentAtPos val p z) a := by
    intro H hH a hreach
    obtain ⟨Q, hQ0, hQ⟩ := Strat.exists_query_bound K
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (R : ℝ) + 2 * Q < M :=
      ⟨⌈(R : ℝ) + 2 * Q⌉ + 1, by push_cast; linarith [Int.le_ceil ((R : ℝ) + 2 * Q)]⟩
    have hM0 : (0 : ℤ) < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    refine hK (fill val H M) ?_ ?_ a
      (Strat.Reaches.mono_of_forall hQ
        (fun p z hp hc => fill_cons val hint R (fun v => (abs_le.1 (hrange v)).1) H M hp hM hc)
        hreach)
    · intro s
      by_cases hs : s ∈ H.S
      · have h1 := fill_mem val hint H M hs
        have h2 := (abs_le.1 (hrange (H.a s))).2
        have : (fill val H M s : ℝ) ≤ (R : ℤ) := by rw [h1]; simpa using h2
        exact_mod_cast this
      · have : fill val H M s = -M := by simp [fill, hs]
        omega
    · unfold Hyp.Feasible at hH
      obtain ⟨i, hH⟩ := not_forall.1 hH
      obtain ⟨hp, hH⟩ := Classical.not_imp.1 hH
      obtain ⟨hm, hlt⟩ := Classical.not_imp.1 hH
      have hlt := not_le.1 hlt
      rw [← fill_mem val hint H M hp, ← fill_mem val hint H M hm] at hlt
      exact ⟨i, by exact_mod_cast hlt⟩
  exact Strat.exists_of_refuter val R (fun v => (le_abs_self _).trans (hrange v)) K hK'

end Full

end SPLP
