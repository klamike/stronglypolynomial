import Mathlib
import SPLP.Strict
import SPLP.Summary
import SPLP.Strategy

/-!
# The price search under labels constrained only at positive surplus

`Exec.ConsistentPos` is `Exec.Consistent` with `Hyp.ConsistentAtPos` at every query: a label
is constrained only while some demand of the hypothesis is unmet. The headline theorems do
not hold verbatim under this weaker assumption (`SPLP/StrictFail.lean` has a run of the
algorithm with good constants that misses a demand). This file proves what does hold.

* `Hyp.ConsistentAtPos.shift`: labels that agree with `H` in the weak sense agree in the
  preprint's sense with the same hypothesis read through demand values lowered by any
  `μ > 0`. So the algorithm run on the lowered demand values is covered by the existing
  theorems.
* `Consts.price_search_pos`, `price_search_k4_pos_margin`: every valid run of the algorithm
  on the demand values `val - μ` returns prices that meet every demand of every weakly
  consistent hypothesis up to `μ`, with the same query bound.
* `price_search_k4_total_pos`: for integer demand values, run the algorithm on `val - 1/3`
  and round the returned prices to the nearest integers. The rounded prices meet every demand
  of every weakly consistent hypothesis (pinned coordinates included), within the same bound
  `2 r₀ (2N)^46`.
* `exists_strategy_k4_pos`: the same as one adaptive strategy.
* `price_search_k4_pinned`: for a hypothesis whose demands are tight at an integer point there
  is a labelling rule defined everywhere with which every run is weakly consistent, and the
  rounded prices equal the pinned coordinates.
* `Exec.consistentPos_cases`, `price_search_k4_pos_or_query`: for the unchanged algorithm, a
  weakly consistent hypothesis has all its demands met by the returned prices or by one of
  the queried points.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### Weak consistency of a run -/

/-- The hypothesis agrees with every label recorded in the run, where a label is constrained
only at a query point of positive maximum surplus. -/
def Exec.ConsistentPos {E : Type*} (val : V → ℝ) (H : Hyp ι V) : Exec ι E → Prop
  | .leaf _ _ => True
  | .node T _ z child _ _ =>
      ∀ τ : Fin T, H.ConsistentAtPos val (child τ).x (z τ) ∧ (child τ).ConsistentPos val H

/-- Consistency in the preprint's sense implies weak consistency. -/
theorem Exec.Consistent.pos {E : Type*} {val : V → ℝ} {H : Hyp ι V} (X : Exec ι E) :
    X.Consistent val H → X.ConsistentPos val H := by
  induction X with
  | leaf x wOut => intro _; trivial
  | node T y z child w x ih =>
    intro h τ
    exact ⟨(h τ).1.pos, ih τ (h τ).2⟩

/-- Some point queried in the run meets every demand of `H`. -/
def Exec.QueryMeets {E : Type*} (val : V → ℝ) (H : Hyp ι V) : Exec ι E → Prop
  | .leaf _ _ => False
  | .node T _ _ child _ _ =>
      ∃ τ : Fin T, (∀ s ∈ H.S, H.surplus val (child τ).x s ≤ 0) ∨ (child τ).QueryMeets val H

/-- A weakly consistent hypothesis is consistent in the preprint's sense, unless one of the
queried points already meets all its demands. -/
theorem Exec.consistentPos_cases {E : Type*} {val : V → ℝ} {H : Hyp ι V} (X : Exec ι E) :
    X.ConsistentPos val H → X.Consistent val H ∨ X.QueryMeets val H := by
  induction X with
  | leaf x wOut => intro _; exact Or.inl trivial
  | node T y z child w x ih =>
    intro h
    by_cases hq : ∃ τ : Fin T, (∀ s ∈ H.S, H.surplus val (child τ).x s ≤ 0) ∨
        (child τ).QueryMeets val H
    · exact Or.inr hq
    · left
      intro τ
      refine ⟨?_, ?_⟩
      · intro s hs hmax h0
        rcases h0.lt_or_eq with hpos | hzero
        · exact (h τ).1 s hs hmax hpos
        · exact absurd ⟨τ, Or.inl (fun u hu => (hmax u hu).trans hzero.symm.le)⟩ hq
      · rcases ih τ (h τ).2 with hc | hm
        · exact hc
        · exact absurd ⟨τ, Or.inr hm⟩ hq

/-! ### Lowering the demand values -/

/-- **Shift.** Labels that agree with `H` wherever its maximum surplus is positive agree, in
the preprint's sense, with `H` read through demand values lowered by `μ > 0`. -/
theorem Hyp.ConsistentAtPos.shift {val : V → ℝ} {H : Hyp ι V} {x : ι → ℝ} {z : ι → Bool}
    {μ : ℝ} (hμ : 0 < μ) (h : H.ConsistentAtPos val x z) :
    H.ConsistentAt (fun v => val v - μ) x z := by
  intro s hs hmax h0
  refine h s hs (fun u hu => ?_) ?_
  · have := hmax u hu
    simp only [Hyp.surplus] at this ⊢
    linarith
  · simp only [Hyp.surplus] at h0 ⊢
    linarith

theorem Exec.ConsistentPos.shift {E : Type*} {val : V → ℝ} {H : Hyp ι V} {μ : ℝ}
    (hμ : 0 < μ) (X : Exec ι E) :
    X.ConsistentPos val H → X.Consistent (fun v => val v - μ) H := by
  induction X with
  | leaf x wOut => intro _; trivial
  | node T y z child w x ih =>
    intro h τ
    exact ⟨(h τ).1.shift hμ, ih τ (h τ).2⟩

/-! ### Rounding the returned prices -/

/-- The prices rounded to the nearest integers. -/
noncomputable def roundPt (x : ι → ℝ) : ι → ℝ := fun i => (round (x i) : ℝ)

/-- An integer demand met up to `1/3` is met by the rounded prices. -/
theorem sp_roundPt_ge {n : ℤ} {x : ι → ℝ} {s : Slot ι} (h : (n : ℝ) - 1 / 3 ≤ sp x s) :
    (n : ℝ) ≤ sp (roundPt x) s := by
  obtain ⟨i, b⟩ := s
  have habs := abs_le.1 (abs_sub_round (x i))
  cases b with
  | true =>
    have hx : (n : ℝ) - 1 / 3 ≤ x i := by simpa [sp, sgn] using h
    have hlt : (n : ℝ) < (round (x i) : ℝ) + 1 := by linarith [habs.2]
    have hint : n < round (x i) + 1 := by exact_mod_cast hlt
    have hle : n ≤ round (x i) := by omega
    have : (n : ℝ) ≤ (round (x i) : ℝ) := by exact_mod_cast hle
    simpa [sp, sgn, roundPt] using this
  | false =>
    have hx : (n : ℝ) - 1 / 3 ≤ -x i := by simpa [sp, sgn] using h
    have hlt : (n : ℝ) < -(round (x i) : ℝ) + 1 := by linarith [habs.1]
    have hint : n < -round (x i) + 1 := by exact_mod_cast hlt
    have hle : n ≤ -round (x i) := by omega
    have : (n : ℝ) ≤ -(round (x i) : ℝ) := by exact_mod_cast hle
    simpa [sp, sgn, roundPt] using this

/-! ### The theorems -/

variable [Fintype ι] [DecidableEq ι] [Fintype V]

/-- **Price search under weak consistency, with a margin.** Let `K` be good constants and
`μ > 0`. Every valid run of the algorithm on the demand values `val - μ`

* returns prices `x` with `val (a s) - μ ≤ ± x_i` for every slot `s = (i, ±)` of every
  hypothesis that agrees with the labels wherever its maximum surplus (for `val`) is positive;
* makes at most `2 · r₀ · (2N)^e` label queries. -/
theorem Consts.price_search_pos {k : ℕ} (K : Consts k) (hK : K.Good) (e : ℕ)
    (he : ((K.r : ℚ)) ^ 2 ≤ (K.ρ ^ 2 / K.β) ^ e) [Nonempty ι] (val : V → ℝ) {μ : ℝ}
    (hμ : 0 < μ)
    (X : Exec ι (Expert ι V k (K.depth hK (Fintype.card ι)))) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid (K.alg hK ι V (fun v => val v - μ)) 0 hist₀ (fun _ => 1)) :
    (∀ H : Hyp ι V, X.ConsistentPos val H → ∀ s ∈ H.S, val (H.a s) - μ ≤ sp X.x s) ∧
    X.queries ≤ 2 * K.r₀ ι V (K.depth hK (Fintype.card ι)) * (2 * Fintype.card ι) ^ e := by
  obtain ⟨h1, h2⟩ := K.price_search hK e he (fun v => val v - μ) X hist₀ hX
  exact ⟨fun H hH s hs => h1 H (Exec.ConsistentPos.shift hμ X hH) s hs, h2⟩

variable [Nonempty ι]

/-- **Arity 4 under weak consistency, with a margin `μ > 0`**: every valid run on the demand
values `val - μ` meets every demand of every weakly consistent hypothesis up to `μ`, with at
most `2 r₀ (2N)^46` label queries. -/
theorem price_search_k4_pos_margin (val : V → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι)))) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid (K4.alg K4_good ι V (fun v => val v - μ)) 0 hist₀ (fun _ => 1)) :
    (∀ H : Hyp ι V, X.ConsistentPos val H → ∀ s ∈ H.S, val (H.a s) - μ ≤ sp X.x s) ∧
    X.queries ≤ 2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι)) * (2 * Fintype.card ι) ^ 46 :=
  K4.price_search_pos K4_good 46 K4_exp val hμ X hist₀ hX

/-- **The unchanged arity-4 algorithm under weak consistency**: for every valid run and every
weakly consistent hypothesis, all demands are met by the returned prices or by one of the
queried points. -/
theorem price_search_k4_pos_or_query (val : V → ℝ)
    (X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι)))) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid (K4.alg K4_good ι V val) 0 hist₀ (fun _ => 1)) (H : Hyp ι V)
    (hH : X.ConsistentPos val H) :
    (∀ s ∈ H.S, val (H.a s) ≤ sp X.x s) ∨ X.QueryMeets val H := by
  rcases X.consistentPos_cases hH with hc | hq
  · exact Or.inl ((price_search_k4 val X hist₀ hX).1 H hc)
  · exact Or.inr hq

variable [Nonempty V]

/-- **Arity 4, end to end, under weak consistency.** Let the demand values be integers. Run
the algorithm on the demand values `val - 1/3` and round the returned prices to the nearest
integers. Against any rule answering label queries there is a run, and for every run the
rounded prices meet every demand of every hypothesis that agrees with the labels wherever
its maximum surplus is positive; the run makes at most `2 r₀ (2N)^46` label queries. -/
theorem price_search_k4_total_pos (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (hist₀ : ℕ → ι → ℝ) :
    (∀ oracle : List ℕ → (ι → ℝ) → (ι → Bool),
      ∃ X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))),
        X.Valid (K4.alg K4_good ι V (fun v => val v - 1 / 3)) 0 hist₀ (fun _ => 1) ∧
          X.LabelsFrom oracle []) ∧
    (∀ X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))),
      X.Valid (K4.alg K4_good ι V (fun v => val v - 1 / 3)) 0 hist₀ (fun _ => 1) →
        (∀ H : Hyp ι V, X.ConsistentPos val H →
          ∀ s ∈ H.S, val (H.a s) ≤ sp (roundPt X.x) s) ∧
        X.queries ≤ 2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι))
          * (2 * Fintype.card ι) ^ 46) := by
  refine ⟨(price_search_k4_total (fun v => val v - 1 / 3) hist₀).1, fun X hX => ?_⟩
  obtain ⟨h1, h2⟩ := price_search_k4_pos_margin val (by norm_num : (0 : ℝ) < 1 / 3) X hist₀ hX
  refine ⟨fun H hH s hs => ?_, h2⟩
  obtain ⟨n, hn⟩ := hint (H.a s)
  rw [hn]
  exact sp_roundPt_ge (by rw [← hn]; exact h1 H hH s hs)

/-- **Tight hypotheses are found, and the weak assumption is satisfiable for them.** Let the
demand values be integers and let every demand of `H` be tight at the integer point `a`
(`val (a s) = ± a_i`; a coordinate carrying both slots is pinned to `a_i`). The labelling
rule "`true` at coordinate `i` iff `x_i < a_i`" is defined at every point, every run whose
labels come from it is weakly consistent with `H`, and the algorithm on `val - 1/3` with
rounding returns exactly `a_i` on every pinned coordinate. (Under the preprint's convention
no label is consistent with a pinned coordinate at a point meeting the demands.) -/
theorem price_search_k4_pinned (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (hist₀ : ℕ → ι → ℝ) (H : Hyp ι V) (a : ι → ℤ)
    (hH : ∀ s ∈ H.S, val (H.a s) = sgn s.2 * a s.1)
    (X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))))
    (hX : X.Valid (K4.alg K4_good ι V (fun v => val v - 1 / 3)) 0 hist₀ (fun _ => 1))
    (hlab : X.LabelsFrom (fun _ x i => decide (x i < a i)) []) :
    X.ConsistentPos val H ∧
      ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S → roundPt X.x i = a i := by
  have hcons : ∀ (E : Type _) (Y : Exec ι E) (pos : List ℕ),
      Y.LabelsFrom (fun _ x i => decide (x i < a i)) pos → Y.ConsistentPos val H := by
    intro E Y
    induction Y with
    | leaf x wOut => intro _ _; trivial
    | node T y z child w x ih =>
      intro pos h τ
      refine ⟨?_, ih τ _ (h τ).2⟩
      rintro ⟨i, b⟩ hs _ hpos
      rw [(h τ).1]
      have hpos' : 0 < sgn b * (a i : ℝ) - sgn b * (child τ).x i := by
        have := hH _ hs
        simp only [Hyp.surplus, sp] at hpos
        simp only at this
        rw [this] at hpos
        exact hpos
      cases b with
      | true =>
        have hlt : (child τ).x i < a i := by
          simp only [sgn, ↓reduceIte, one_mul] at hpos'
          linarith
        simp [hlt]
      | false =>
        have hge : ¬ (child τ).x i < a i := by
          simp only [sgn] at hpos'
          simp at hpos'
          linarith
        simp [hge]
  have hc := hcons _ X [] hlab
  refine ⟨hc, fun i hp hm => ?_⟩
  have hall := ((price_search_k4_total_pos val hint hist₀).2 X hX).1 H hc
  have h1 := hall _ hp
  have h2 := hall _ hm
  rw [hH _ hp] at h1
  rw [hH _ hm] at h2
  simp only [sp, sgn, ↓reduceIte, one_mul] at h1
  simp only [sp, sgn] at h2
  simp at h2
  linarith

/-- **One adaptive strategy under weak consistency (arity 4).** For integer demand values
there is a decision tree that asks at most `2 r₀ (2N)^46` label vectors on every branch and
whose result meets every demand of every hypothesis that agrees with the answers on its
branch wherever its maximum surplus is positive. -/
theorem exists_strategy_k4_pos (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι))
        * (2 * Fintype.card ι) ^ 46 ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  refine ⟨(strategyK4 (ι := ι) (fun v => val v - 1 / 3)).map roundPt, ?_, ?_⟩
  · refine Strat.height_le_of_trace _ _ (fun tr a h => ?_)
    obtain ⟨a', h', -⟩ := (Strat.trace_map_iff _ _ _ _).1 h
    exact h'.length_le_height.trans (strategyK4_height _)
  · intro H x h s hs
    obtain ⟨tr, htr, hok⟩ := Strat.reaches_iff_trace.1 h
    obtain ⟨a, ha, rfl⟩ := (Strat.trace_map_iff _ _ _ _).1 htr
    have hreach : (strategyK4 (ι := ι) (fun v => val v - 1 / 3)).Reaches
        (fun p z => H.ConsistentAt (fun v => val v - 1 / 3) p z) a :=
      Strat.reaches_iff_trace.2
        ⟨tr, ha, fun p hp => (hok p hp).shift (by norm_num : (0 : ℝ) < 1 / 3)⟩
    have hm := strategyK4_correct (fun v => val v - 1 / 3) H a hreach s hs
    obtain ⟨n, hn⟩ := hint (H.a s)
    rw [hn]
    exact sp_roundPt_ge (by rw [← hn]; exact hm)

end SPLP
