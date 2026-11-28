import SPLP.Summary

/-!
# The number of cells at a probe depends only on the probes made so far

`cells_at_every_probe` (`SPLP/Cells.lean`) and `probe_cost` (`SPLP/Cost.lean`) bound the
number of cells at a probe by `classBound N k D Q` with `Q` the number of probes of the whole
run (or an upper bound for it). The cell map at a probe takes values in sign vectors indexed by
the `pre.length` probes completed before it and by the test point, so the same proofs give the
bound with `pre.length + 1` in place of `Q`:

* `cells_at_every_probe_local`: at most `classBound N k D (pre.length + 1)` cells at the probe
  that follows the completed probes `pre`, for every valid run from the root with unit wealth
  and any rounding map.
* `probe_cost_local`, `Consts.probe_cost_local`, `probe_cost_k4_local`: the statements of
  `probe_cost`, `Consts.probe_cost`, `probe_cost_k4` with this cell bound; nothing else in them
  changes.
* `classBound_local_le`: since fewer than `Q` probes precede any probe, the local bound is at
  most the old one, so the old theorems follow from these.

The old theorems are kept. The sum of the local bounds over the probes of a run is not
estimated here beyond `sum_classBound_local_le` (at most `Q · classBound N k D Q`, the
quantity bounded by `total_cells_le`).
-/

namespace SPLP

open Finset

variable {ι V : Type*} {k D : ℕ} [Fintype ι] [DecidableEq ι] [Fintype V]

/-- If fewer than `Q` probes were completed, the local cell bound is at most the bound in terms
of `Q`. -/
theorem classBound_local_le (N k D : ℕ) {t Q : ℕ} (h : t < Q) :
    classBound N k D (t + 1) ≤ classBound N k D Q :=
  classBound_mono N k D h

/-- The local cell bounds of `Q` consecutive probes sum to at most `Q · classBound N k D Q`. -/
theorem sum_classBound_local_le (N k D Q : ℕ) :
    ∑ t ∈ range Q, classBound N k D (t + 1) ≤ Q * classBound N k D Q := by
  calc ∑ t ∈ range Q, classBound N k D (t + 1)
      ≤ ∑ _t ∈ range Q, classBound N k D Q :=
        Finset.sum_le_sum (fun t ht => classBound_local_le N k D (Finset.mem_range.1 ht))
    _ = Q * classBound N k D Q := by simp

/-- **Cells at every probe, in terms of the probes made so far.** In a valid run from the root
with unit wealth, at the probe that follows the completed probes `pre` and for every test point
`y'` of the market step (in particular the proposal), the experts fall into at most
`classBound N k D (pre.length + 1)` cells such that experts of one cell have the same wealth
before the probe, the same maximizing options at `y'`, and the same gain at `y'` whatever the
feedback. This is `cells_at_every_probe` with the total number of probes of the run replaced by
the number of probes completed so far plus one. -/
theorem cells_at_every_probe_local (A : Alg V) (X : Exec ι (Expert ι V k D))
    (hist₀ : ℕ → ι → ℝ) (hX : X.Valid A 0 hist₀ (fun _ => 1)) :
    X.ForallProbes (fun pre l hist _ w => ∀ y' : ι → ℝ,
      ∃ cell : Expert ι V k D →
          GroupKey ι k D × (Fin (pre ++ [(⟨l, hist, y'⟩ : Ctx ι)]).length × Pair k → SignType),
        (Set.range cell).ncard ≤ classBound (Fintype.card ι) k D (pre.length + 1) ∧
        ∀ e e', cell e = cell e' →
          w e = w e' ∧
          (∀ o, util (bidOf A.val l hist) (dirOf A.val l hist) e o y'
                = best (bidOf A.val l hist) (dirOf A.val l hist) e y' ↔
              util (bidOf A.val l hist) (dirOf A.val l hist) e' o y'
                = best (bidOf A.val l hist) (dirOf A.val l hist) e' y') ∧
          ∀ v, gain A.val l hist y' v e = gain A.val l hist y' v e') 0 hist₀ [] := by
  have h1 := (X.wealth_agree A 0 hist₀ (fun _ => 1) [] hX (fun _ _ _ => rfl)).1
  refine Exec.ForallProbes.mono ?_ X 0 hist₀ [] h1
  intro pre l hist y w hw y'
  refine ⟨ty A.val (pre ++ [(⟨l, hist, y'⟩ : Ctx ι)]), ?_, ?_⟩
  · refine (card_types_le A.val _).trans (le_of_eq ?_)
    unfold classBound
    rw [card_groupKey]
    simp only [List.length_append, List.length_cons, List.length_nil]
  · intro e e' h
    have hag := agree_of_ty_eq A.val _ h
    have hpre : Agree A.val pre e e' :=
      hag.mono (fun c hc => List.mem_append.2 (Or.inl hc))
    have hord : SameOrder A.val ⟨l, hist, y'⟩ e e' := hag.2 _ (by simp)
    exact ⟨hw e e' hpre, fun o => argmax_congr hord o, fun v => gain_congr hag.1 hord v⟩

/-- **Cost of every probe, with the local cell bound.** The statement of `probe_cost` with at
most `classBound N k D (pre.length + 1)` cells at the probe that follows the completed probes
`pre`. The bound `pre.length < X.queries` and the statement about the wealth values are those
of `probe_cost`. -/
theorem probe_cost_local (A : Alg V) (hc0 : 0 < A.c) (hc1 : A.c < 1) (hη0 : 0 < A.η)
    (hη1 : A.η < 1) {ep : ℝ} (hep0 : 0 ≤ ep) (hep1 : ep < 1)
    (hrnd : ∀ x : ℝ, 0 < x → (1 - ep) * x ≤ A.rnd x ∧ A.rnd x ≤ x)
    (p a : ℕ) (hc : A.c = 1 / (2 : ℝ) ^ a) (hfl : ∀ x : ℝ, 0 < x → IsFloat p (A.rnd x))
    (X : Exec ι (Expert ι V k D)) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid A 0 hist₀ (fun _ => 1)) :
    X.ForallProbes
      (fun pre l hist y w =>
        ProbeCost A.val p ((1 - ep) * (1 - A.c) * (1 - A.η)) A.c
          (classBound (Fintype.card ι) k D (pre.length + 1)) X.queries pre l hist y w)
      0 hist₀ [] := by
  have h1 := cells_at_every_probe_local A X hist₀ hX
  have h2 := probe_cost A hc0 hc1 hη0 hη1 hep0 hep1 hrnd p a hc hfl X hist₀ hX
  refine Exec.ForallProbes.mono ?_ X 0 hist₀ [] (Exec.ForallProbes.and X 0 hist₀ [] h1 h2)
  rintro pre l hist y w ⟨hcell, hcost⟩
  exact ⟨hcost.early, hcell, hcost.size⟩

namespace Consts

variable {k : ℕ}

/-- **Cost of every probe for good constants, with the local cell bound.** The statement of
`Consts.probe_cost` with at most `classBound N k D (pre.length + 1)` cells at the probe that
follows the completed probes `pre`; `pre.length < 2 r₀ (2N)^e` as before. -/
theorem probe_cost_local (K : Consts k) (hK : K.Good) (e : ℕ)
    (he : ((K.r : ℚ)) ^ 2 ≤ (K.ρ ^ 2 / K.β) ^ e)
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [Nonempty ι] (val : V → ℝ)
    (X : Exec ι (Expert ι V k (K.depth hK (Fintype.card ι)))) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid (K.alg hK ι V val) 0 hist₀ (fun _ => 1)) :
    X.ForallProbes
      (fun pre l hist y w =>
        ProbeCost val K.p ((1 - (K.ep : ℝ)) * (1 - (K.c : ℝ)) * (1 - (K.η : ℝ))) (K.c : ℝ)
          (classBound (Fintype.card ι) k (K.depth hK (Fintype.card ι)) (pre.length + 1))
          (2 * K.r₀ ι V (K.depth hK (Fintype.card ι)) * (2 * Fintype.card ι) ^ e)
          pre l hist y w)
      0 hist₀ [] := by
  have h1 := cells_at_every_probe_local (K.alg hK ι V val) X hist₀ hX
  have h2 := K.probe_cost hK e he val X hist₀ hX
  refine Exec.ForallProbes.mono ?_ X 0 hist₀ [] (Exec.ForallProbes.and X 0 hist₀ [] h1 h2)
  rintro pre l hist y w ⟨hcell, hcost⟩
  exact ⟨hcost.early, hcell, hcost.size⟩

end Consts

/-- **Arity 4: every probe, with the local cell bound.** The statement of `probe_cost_k4` with
at most `classBound N 4 D (t + 1)` cells at a probe preceded by `t` completed probes, where
`t < 2 r₀ (2N)^46`. The statement about the wealth values is that of `probe_cost_k4`. -/
theorem probe_cost_k4_local [Nonempty ι] (val : V → ℝ)
    (X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι)))) (hist₀ : ℕ → ι → ℝ)
    (hX : X.Valid (K4.alg K4_good ι V val) 0 hist₀ (fun _ => 1)) :
    X.ForallProbes
      (fun pre l hist y w =>
        ProbeCost val K4.p
          ((1 - (K4.ep : ℝ)) * (1 - (K4.c : ℝ)) * (1 - (K4.η : ℝ))) (K4.c : ℝ)
          (classBound (Fintype.card ι) 4 (K4.depth K4_good (Fintype.card ι)) (pre.length + 1))
          (2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι)) * (2 * Fintype.card ι) ^ 46)
          pre l hist y w)
      0 hist₀ [] :=
  K4.probe_cost_local K4_good 46 K4_exp val X hist₀ hX

end SPLP
