import Mathlib
import SPLP.StrictMain
import SPLP.Margin

/-!
# The price search from a prediction

Everything in this file is a statement in the **abstract query model** of the library
(`SPLP/Defs.lean`, `SPLP/Strategy.lean`): a hypothesis is a set of slots with demands, a query
at a point returns a label vector, and a strategy is a decision tree of label queries. Nothing
is said about the cost of producing a label or of the market step inside the search, and
nothing about any linear program.

Given are predicted prices `p⁰ : ι → ℤ` and a radius `E : ℕ`. The true hypothesis `H` has
integer demand values in an arbitrary type `V` (not assumed finite: no global range occurs)
and the prediction has **one-sided error at most `E`**: every surplus of `H` at `p⁰` is at
most `E`, that is, no demand is unmet at `p⁰` by more than `E`. Demands that are over-met at
`p⁰`, by any amount, are allowed.

## The algorithm

`hybridSearch p⁰ E` runs the arity-4 search of `exists_strategy_k4_pos` on the problem
recentred at `p⁰` with demand values in `{-E, …, E}` (the type `Fin (2E + 1)` read through
`intVal E`): the search works with local points `q`, the label query is asked at `q + p⁰`,
and the answer `z` is replaced by `overrideLabel p⁰ E (q + p⁰) z` before the search sees it:
`false` on a coordinate with `p⁰ᵢ + E ≤ (q + p⁰)ᵢ`, `true` on a coordinate with
`(q + p⁰)ᵢ ≤ p⁰ᵢ - E`, and `zᵢ` otherwise. This post-processing uses only `p⁰`, the query
point and `E`; it does not use `H`. The result of the local search is shifted back by `p⁰`.

## What is proved

* `Hyp.recentre`, `Hyp.recentre_val`, `Hyp.recentre_surplus`: the hypothesis the local search
  is analysed with. Its demand on a slot `s` is `max (a_s - p⁰_s) (-E)`: the demand of `H` in
  local coordinates, raised to `-E` if it is lower. If the prediction has two-sided error at
  most `E` nothing is raised (`Hyp.recentre_val_of_two_sided`); the proofs do not need this.
  It is `Hyp.localize` of `SPLP/Margin.lean` with `τ = 0`, `r = E`, centre `p⁰`
  (`Hyp.recentre_surplus_eq_localize`).
* `Hyp.recentre_consistentAtPos`: labels that agree with `H` at `q + p⁰` in the weak sense
  (`Hyp.ConsistentAtPos`) agree, after the override, with the recentred hypothesis at `q`.
  This is the weak-convention counterpart of `Hyp.localize_consistentAt` with `τ = 0` and
  `r = E`, where the surpluses at `p⁰` may equal `E`. (Under the preprint's convention
  `Hyp.ConsistentAt` the radius `E` is not enough: `Hyp.localize_consistentAt` asks for
  surpluses below `r`. A scripted search finds violations for `r = E`; that is not formalized.
  Since `Hyp.ConsistentAt` implies `Hyp.ConsistentAtPos`, the theorems here cover answers
  consistent in the preprint's sense.)
* `Hyp.recentre_meets`: a local point meeting the recentred hypothesis, shifted by `p⁰`, meets
  every demand of `H`. The raised demands only ask for more.
* `hybridSearch_height`, `hybridSearch_correct`: the strategy asks at most
  `hybridQ ι E = 2 r₀(E) (2N)^46` label vectors on every branch, where `r₀(E) = hybridR₀ ι E`
  is the root probe count for the pool with `2E + 1` demand values, and on every branch whose
  answers agree with `H` in the weak sense its result meets every demand of `H`, provided
  every surplus of `H` at `p⁰` is at most `E`. If some surplus at `p⁰` exceeds `E` the theorem
  says nothing about the result (the height bound still holds).

The closed form of `r₀(E)`, the one-statement version `hybrid_search` and a witness for the
assumptions are in `SPLP/HybridBound.lean`.

Not proved: any lower bound; anything for a prediction with non-integer coordinates; any
statement about a hypothesis with a surplus above `E` at `p⁰`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### Transforming the queries and the answers of a strategy -/

namespace Strat

variable {ι α β : Type*}

/-- Ask at `g x` instead of `x` and pass the answer `z` on as `f x z`. -/
def relabel (g : (ι → ℝ) → (ι → ℝ)) (f : (ι → ℝ) → (ι → Bool) → (ι → Bool)) :
    Strat ι α → Strat ι α
  | .done a => .done a
  | .ask x next => .ask (g x) (fun z => relabel g f (next (f x z)))

/-- A branch of the transformed strategy is a branch of the original one on which every answer
is the transform of an answer allowed at the transformed query. -/
theorem reaches_relabel {g : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → (ι → Bool) → (ι → Bool)}
    {ok : (ι → ℝ) → (ι → Bool) → Prop} {S : Strat ι α} {a : α}
    (h : (S.relabel g f).Reaches ok a) :
    S.Reaches (fun x z' => ∃ z, ok (g x) z ∧ z' = f x z) a := by
  induction S with
  | done b =>
    cases h
    exact .done _
  | ask x next ih =>
    cases h with
    | ask hok rest => exact .ask ⟨_, hok, rfl⟩ (ih _ rest)

/-- Following a rule that answers every query gives a branch. -/
theorem exists_reaches_of_rule (S : Strat ι α) (rule : (ι → ℝ) → (ι → Bool)) :
    ∃ a, S.Reaches (fun x z => z = rule x) a := by
  induction S with
  | done a => exact ⟨a, .done a⟩
  | ask x next ih =>
    obtain ⟨a, h⟩ := ih (rule x)
    exact ⟨a, .ask rfl h⟩

theorem Reaches.mono {ok ok' : (ι → ℝ) → (ι → Bool) → Prop} {S : Strat ι α} {a : α}
    (hok : ∀ x z, ok x z → ok' x z) (h : S.Reaches ok a) : S.Reaches ok' a := by
  induction h with
  | done a => exact .done a
  | ask h _ ih => exact .ask (hok _ _ h) ih

/-- The result of a branch of `S.map f` is `f` of the result of the same branch of `S`. -/
theorem reaches_map {ok : (ι → ℝ) → (ι → Bool) → Prop} {S : Strat ι α} {f : α → β} {b : β}
    (h : (S.map f).Reaches ok b) : ∃ a, S.Reaches ok a ∧ b = f a := by
  obtain ⟨tr, ht, hok⟩ := reaches_iff_trace.1 h
  obtain ⟨a, ha, rfl⟩ := (trace_map_iff _ _ _ _).1 ht
  exact ⟨a, reaches_iff_trace.2 ⟨tr, ha, hok⟩, rfl⟩

section Height

variable [Fintype ι] [DecidableEq ι]

theorem height_relabel_le (g : (ι → ℝ) → (ι → ℝ)) (f : (ι → ℝ) → (ι → Bool) → (ι → Bool))
    (S : Strat ι α) : (S.relabel g f).height ≤ S.height := by
  induction S with
  | done a => exact le_rfl
  | ask x next ih =>
    simp only [relabel, height]
    refine Nat.succ_le_succ (Finset.sup_le fun z _ => (ih (f x z)).trans ?_)
    exact Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _)

theorem height_map_le (f : α → β) (S : Strat ι α) : (S.map f).height ≤ S.height := by
  refine height_le_of_trace _ _ (fun tr b h => ?_)
  obtain ⟨a, ha, -⟩ := (trace_map_iff _ _ _ _).1 h
  exact ha.length_le_height

end Height

end Strat

/-! ### The recentred hypothesis -/

/-- The integer `m` clipped to `[-E, E]`, as an element of the demand type `Fin (2E + 1)`. -/
def clipFin (E : ℕ) (m : ℤ) : Fin (2 * E + 1) :=
  ⟨(max (min m E) (-E) + E).toNat, by omega⟩

theorem intVal_clipFin (E : ℕ) (m : ℤ) :
    intVal E (clipFin E m) = max (min (m : ℝ) E) (-(E : ℝ)) := by
  have h : (((max (min m E) (-E) + E).toNat : ℕ) : ℤ) = max (min m E) (-E) + E :=
    Int.toNat_of_nonneg (by omega)
  have h' : (((max (min m E) (-E) + E).toNat : ℕ) : ℝ) = ((max (min m E) (-E) + E : ℤ) : ℝ) := by
    rw [← h]
    push_cast
    rfl
  simp only [intVal, clipFin]
  rw [h']
  push_cast
  ring

theorem intVal_int (E : ℕ) (v : Fin (2 * E + 1)) : ∃ n : ℤ, intVal E v = n :=
  ⟨(v : ℤ) - E, by simp [intVal]⟩

variable {ι V : Type*}

/-- The integer point `p⁰` as a real point. -/
def toReal (p : ι → ℤ) : ι → ℝ := fun i => (p i : ℝ)

/-- The hypothesis `H` in coordinates centred at `p⁰`, with demand values clipped to
`[-E, E]`. -/
noncomputable def Hyp.recentre (val : V → ℝ) (H : Hyp ι V) (p : ι → ℤ) (E : ℕ) :
    Hyp ι (Fin (2 * E + 1)) where
  S := H.S
  ne := H.ne
  a := fun s => clipFin E ⌊val (H.a s) - sp (toReal p) s⌋

theorem sp_add (q p : ι → ℝ) (s : Slot ι) : sp (fun i => q i + p i) s = sp q s + sp p s := by
  simp only [sp]
  ring

theorem sp_toReal_int (p : ι → ℤ) (s : Slot ι) : ∃ n : ℤ, sp (toReal p) s = n := by
  obtain ⟨i, b⟩ := s
  cases b with
  | true => exact ⟨p i, by simp [sp, sgn, toReal]⟩
  | false => exact ⟨-p i, by simp [sp, sgn, toReal]⟩

/-- For integer demand values and surpluses at `p⁰` at most `E`, the recentred demand on `s`
is `max (a_s - p⁰_s) (-E)`. -/
theorem Hyp.recentre_val {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) (E : ℕ) {s : Slot ι} (hs : H.surplus val (toReal p) s ≤ E) :
    intVal E ((H.recentre val p E).a s) = max (val (H.a s) - sp (toReal p) s) (-(E : ℝ)) := by
  obtain ⟨n, hn⟩ := hint (H.a s)
  obtain ⟨m, hm⟩ := sp_toReal_int p s
  have hfl : ⌊val (H.a s) - sp (toReal p) s⌋ = n - m := by
    rw [hn, hm, ← Int.cast_sub, Int.floor_intCast]
  have hcast : (((n - m : ℤ)) : ℝ) = val (H.a s) - sp (toReal p) s := by
    rw [hn, hm]
    push_cast
    ring
  simp only [Hyp.recentre]
  have hs' : val (H.a s) - sp (toReal p) s ≤ E := hs
  rw [intVal_clipFin, hfl, hcast, min_eq_left hs']

/-- If the prediction has two-sided error at most `E` on the slot, nothing is clipped. -/
theorem Hyp.recentre_val_of_two_sided {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n)
    (H : Hyp ι V) (p : ι → ℤ) (E : ℕ) {s : Slot ι} (hs : H.surplus val (toReal p) s ≤ E)
    (hs' : -(E : ℝ) ≤ H.surplus val (toReal p) s) :
    intVal E ((H.recentre val p E).a s) = val (H.a s) - sp (toReal p) s := by
  rw [H.recentre_val hint p E hs]
  exact max_eq_left hs'

/-- The surplus of the recentred hypothesis at the local point `q` is the surplus of `H` at
`q + p⁰`, raised to `-E - q_s` if it is lower. -/
theorem Hyp.recentre_surplus {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) (E : ℕ) (q : ι → ℝ) {s : Slot ι} (hs : H.surplus val (toReal p) s ≤ E) :
    (H.recentre val p E).surplus (intVal E) q s
      = max (H.surplus val (fun i => q i + toReal p i) s) (-(E : ℝ) - sp q s) := by
  simp only [Hyp.surplus]
  rw [H.recentre_val hint p E hs, sp_add, ← max_sub_sub_right]
  congr 1
  ring

/-- The recentred hypothesis is `Hyp.localize` with `τ = 0`, `r = E` and centre `p⁰`
(`SPLP/Margin.lean`), read in coordinates centred at `p⁰`. -/
theorem Hyp.recentre_surplus_eq_localize {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n)
    (H : Hyp ι V) (p : ι → ℤ) (E : ℕ) (q : ι → ℝ) {s : Slot ι}
    (hs : H.surplus val (toReal p) s ≤ E) :
    (H.recentre val p E).surplus (intVal E) q s
      = (H.localize val 0 E (toReal p)).surplus id (fun i => q i + toReal p i) s := by
  rw [H.recentre_surplus hint p E q hs, Hyp.localize_surplus, sp_add]
  congr 1 <;> ring

/-- **Meeting the recentred hypothesis meets `H`.** -/
theorem Hyp.recentre_meets {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) (E : ℕ) (hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E) {q : ι → ℝ}
    (hmeet : ∀ s ∈ (H.recentre val p E).S, intVal E ((H.recentre val p E).a s) ≤ sp q s) :
    ∀ s ∈ H.S, val (H.a s) ≤ sp (fun i => q i + toReal p i) s := by
  intro s hs
  have h := hmeet s hs
  rw [H.recentre_val hint p E (hE s hs)] at h
  rw [sp_add]
  linarith [le_max_left (val (H.a s) - sp (toReal p) s) (-(E : ℝ))]

/-- **Labels for the recentred hypothesis.** Let every surplus of `H` at `p⁰` be at most `E`.
If `z` agrees with `H` at `q + p⁰` in the weak sense, then `overrideLabel p⁰ E (q + p⁰) z`
agrees with the recentred hypothesis at `q` in the weak sense. -/
theorem Hyp.recentre_consistentAtPos {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n)
    (H : Hyp ι V) (p : ι → ℤ) (E : ℕ) (hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E)
    {q : ι → ℝ} {z : ι → Bool}
    (h : H.ConsistentAtPos val (fun i => q i + toReal p i) z) :
    (H.recentre val p E).ConsistentAtPos (intVal E) q
      (overrideLabel (toReal p) E (fun i => q i + toReal p i) z) := by
  rintro ⟨i, b⟩ hs hmax h0
  have hs' : (i, b) ∈ H.S := hs
  rw [H.recentre_surplus hint p E q (hE _ hs')] at h0
  by_cases hart : H.surplus val (fun i => q i + toReal p i) (i, b) ≤ -(E : ℝ) - sp q (i, b)
  · -- the clipping is active: the query is outside the cube on this side
    rw [max_eq_right hart] at h0
    cases b with
    | true =>
      have h1 : q i + toReal p i ≤ toReal p i - E := by
        simp only [sp, sgn, ite_true, one_mul] at h0
        linarith
      have h2 : ¬ toReal p i + E ≤ q i + toReal p i := by
        intro h2
        simp only [sp, sgn, ite_true, one_mul] at h0
        linarith
      simp [overrideLabel, h1, h2]
    | false =>
      have h1 : toReal p i + E ≤ q i + toReal p i := by
        simp only [sp, sgn, Bool.false_eq_true, ite_false] at h0
        linarith
      simp [overrideLabel, h1]
  · -- the true demand is active: the slot has maximum surplus for `H`, and it is positive
    have hgt := not_le.1 hart
    rw [max_eq_left hgt.le] at h0
    have hz : z i = b := by
      refine h (i, b) hs' (fun u hu => ?_) h0
      have hu' := hmax u hu
      rw [H.recentre_surplus hint p E q (hE _ hu), H.recentre_surplus hint p E q (hE _ hs'),
        max_eq_left hgt.le] at hu'
      exact (le_max_left _ _).trans hu'
    have hyb := hE (i, b) hs'
    cases b with
    | true =>
      have h2 : ¬ toReal p i + E ≤ q i + toReal p i := by
        intro h2
        simp only [Hyp.surplus, sp, sgn, ite_true, one_mul] at h0 hyb
        linarith
      by_cases h1 : q i + toReal p i ≤ toReal p i - E
      · simp [overrideLabel, h1, h2]
      · simp [overrideLabel, h1, h2, hz]
    | false =>
      by_cases h1 : toReal p i + E ≤ q i + toReal p i
      · simp [overrideLabel, h1]
      · have h2 : ¬ q i + toReal p i ≤ toReal p i - E := by
          intro h2
          simp only [Hyp.surplus, sp, sgn, Bool.false_eq_true, ite_false] at h0 hyb
          linarith
        simp [overrideLabel, h1, h2, hz]

/-! ### The search -/

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Root probe count of the arity-4 search for demand values in `{-E, …, E}`. -/
noncomputable def hybridR₀ (ι : Type*) [Fintype ι] [DecidableEq ι] (E : ℕ) : ℕ :=
  K4.r₀ ι (Fin (2 * E + 1)) (K4.depth K4_good (Fintype.card ι))

/-- Query bound of the arity-4 search for demand values in `{-E, …, E}`:
`2 r₀(E) (2N)^46`. -/
noncomputable def hybridQ (ι : Type*) [Fintype ι] [DecidableEq ι] (E : ℕ) : ℕ :=
  2 * hybridR₀ ι E * (2 * Fintype.card ι) ^ 46

/-- The arity-4 search for demand values in `{-E, …, E}` under weak consistency: the search on
the values `intVal E - 1/3`, with the result rounded (the strategy of
`exists_strategy_k4_pos`). -/
noncomputable def localSearch (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : ℕ) :
    Strat ι (ι → ℝ) :=
  (strategyK4 (ι := ι) (V := Fin (2 * E + 1)) (fun v => intVal E v - 1 / 3)).map roundPt

theorem localSearch_height (E : ℕ) : (localSearch ι E).height ≤ hybridQ ι E :=
  (Strat.height_map_le _ _).trans (strategyK4_height _)

theorem localSearch_correct (E : ℕ) (H : Hyp ι (Fin (2 * E + 1))) (x : ι → ℝ)
    (h : (localSearch ι E).Reaches (fun p z => H.ConsistentAtPos (intVal E) p z) x) :
    ∀ s ∈ H.S, intVal E (H.a s) ≤ sp x s := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Strat.reaches_map h
  have hreach : (strategyK4 (ι := ι) (fun v => intVal E v - 1 / 3)).Reaches
      (fun p z => H.ConsistentAt (fun v => intVal E v - 1 / 3) p z) a :=
    ha.mono (fun p z hz => hz.shift (by norm_num : (0 : ℝ) < 1 / 3))
  have hm := strategyK4_correct (fun v => intVal E v - 1 / 3) H a hreach s hs
  obtain ⟨n, hn⟩ := intVal_int E (H.a s)
  rw [hn]
  exact sp_roundPt_ge (by rw [← hn]; exact hm)

/-- **The search from the prediction `p⁰` with radius `E`.** The local search for demand
values in `{-E, …, E}`; a local query `q` is asked at `q + p⁰`, the answer is overridden
outside the cube of radius `E` around `p⁰`, and the result is shifted back by `p⁰`. -/
noncomputable def hybridSearch (p : ι → ℤ) (E : ℕ) : Strat ι (ι → ℝ) :=
  ((localSearch ι E).relabel (fun q i => q i + toReal p i)
    (fun q z => overrideLabel (toReal p) E (fun i => q i + toReal p i) z)).map
    (fun q i => q i + toReal p i)

/-- The search from a prediction asks at most `2 r₀(E) (2N)^46` label vectors on every branch,
whatever the prediction and whatever the answers. -/
theorem hybridSearch_height (p : ι → ℤ) (E : ℕ) : (hybridSearch p E).height ≤ hybridQ ι E :=
  (Strat.height_map_le _ _).trans ((Strat.height_relabel_le _ _ _).trans (localSearch_height E))

/-- **Correctness of the search from a prediction.** Integer demand values, an integral
prediction `p⁰`, every surplus of `H` at `p⁰` at most `E`. On every branch whose answers agree
with `H` wherever its maximum surplus is positive, the result meets every demand of `H`. -/
theorem hybridSearch_correct {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) (E : ℕ) (hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E) (x : ι → ℝ)
    (h : (hybridSearch p E).Reaches (fun y z => H.ConsistentAtPos val y z) x) :
    ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨q, hq, rfl⟩ := Strat.reaches_map h
  have hq' := Strat.reaches_relabel hq
  refine H.recentre_meets hint p E hE (localSearch_correct E (H.recentre val p E) q ?_)
  refine hq'.mono ?_
  rintro y z' ⟨z, hz, rfl⟩
  exact H.recentre_consistentAtPos hint p E hE hz

end SPLP
