import Mathlib
import SPLP.HybridSearch
import SPLP.UpstreamModel

/-!
# The search from a prediction: closed form, one statement, a witness

Continues `SPLP/HybridSearch.lean` (abstract query model; nothing about the cost of a label
or of the market step).

* `hybridR₀_le`: `r₀(E) ≤ 125801 + 10112 · log (1 + (2N)^4 (2E+1)^4 (8N² · 2N(2E+1) + 1))`,
  from `K4_r₀_le`, `card_expert` and the crude depth bound `K4_depth_le`. `hybridQ_le`: the
  query bound `Q(N, E) = 2 r₀(E) (2N)^46` in the same closed form.
  `hybridR₀_mono`, `hybridQ_mono`: both counts are monotone in `E`.
* `hybrid_search`: for an integral prediction `p⁰` and a radius `E` there is a decision tree
  with at most `2 r₀(E) (2N)^46` label queries on every branch whose result meets every demand
  of every hypothesis with integer demand values and surpluses at `p⁰` at most `E`, on every
  branch whose answers agree with it wherever its maximum surplus is positive. No range of
  the demands occurs.
* `hybridSearch_witness`: the assumptions can hold. For a hypothesis whose demands are tight
  at an integer point `a` within `E` of `p⁰`, the rule "`true` at `i` iff `x_i < a_i`" answers
  every query in agreement with `H`, the strategy has a branch following it, and its result
  equals `a` on every coordinate carrying both slots.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-! ### Closed form of the probe count -/

omit [Nonempty ι] in
/-- The pool for demand values in `{-E, …, E}` has
`(2N)^4 (2E+1)^4 (D · 2N(2E+1) + 1)` experts. -/
theorem card_expert_fin (E D : ℕ) :
    Fintype.card (Expert ι (Fin (2 * E + 1)) 4 D)
      = (2 * Fintype.card ι) ^ 4 * (2 * E + 1) ^ 4
        * (D * ((2 * Fintype.card ι) * (2 * E + 1)) + 1) := by
  rw [card_expert, Fintype.card_fin]

omit [Nonempty ι] in
theorem card_expert_fin_mono {E E' : ℕ} (h : E ≤ E') (D : ℕ) :
    Fintype.card (Expert ι (Fin (2 * E + 1)) 4 D)
      ≤ Fintype.card (Expert ι (Fin (2 * E' + 1)) 4 D) := by
  rw [card_expert_fin, card_expert_fin]
  gcongr

omit [Nonempty ι] in
/-- The root probe count is monotone in the radius. -/
theorem hybridR₀_mono {E E' : ℕ} (h : E ≤ E') : hybridR₀ ι E ≤ hybridR₀ ι E' := by
  have hc : (Fintype.card (Expert ι (Fin (2 * E + 1)) 4 (K4.depth K4_good (Fintype.card ι))) : ℝ)
      ≤ Fintype.card (Expert ι (Fin (2 * E' + 1)) 4 (K4.depth K4_good (Fintype.card ι))) := by
    exact_mod_cast card_expert_fin_mono h _
  have hκ := Consts.κ_pos K4_good
  have hPm := Consts.Pm_pos_real K4_good
  have hσ := Consts.σ_pos_real K4_good
  have h0 : (0 : ℝ) ≤ Fintype.card (Expert ι (Fin (2 * E + 1)) 4
      (K4.depth K4_good (Fintype.card ι))) := Nat.cast_nonneg _
  unfold hybridR₀ Consts.r₀
  refine max_le_max le_rfl (Nat.succ_le_succ (Nat.floor_le_floor ?_))
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hPm.le) hσ.le
  refine Real.log_le_log (by nlinarith) ?_
  have := mul_le_mul_of_nonneg_left hc hκ.le
  linarith

omit [Nonempty ι] in
/-- The query bound is monotone in the radius. -/
theorem hybridQ_mono {E E' : ℕ} (h : E ≤ E') : hybridQ ι E ≤ hybridQ ι E' := by
  unfold hybridQ
  have := hybridR₀_mono (ι := ι) h
  gcongr

/-- **The probe count in closed form**: with `N` coordinates,
`r₀(E) ≤ 125801 + 10112 · log (1 + (2N)^4 (2E+1)^4 (8N² · 2N(2E+1) + 1))`. The factor `8N²`
is the crude bound `K4_depth_le` on the depth of the recursion. -/
theorem hybridR₀_le (E : ℕ) :
    (hybridR₀ ι E : ℝ) ≤ 125801 + 10112 * Real.log (1 + ((2 * Fintype.card ι) ^ 4
      * (2 * E + 1) ^ 4 * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1)
        : ℕ)) := by
  have h1 := K4_r₀_le (ι := ι) (V := Fin (2 * E + 1)) (K4.depth K4_good (Fintype.card ι))
  have hD := K4_depth_le (Fintype.card ι) Fintype.card_pos
  have hcard : Fintype.card (Expert ι (Fin (2 * E + 1)) 4 (K4.depth K4_good (Fintype.card ι)))
      ≤ (2 * Fintype.card ι) ^ 4 * (2 * E + 1) ^ 4
        * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1) := by
    rw [card_expert_fin]
    gcongr
  have hcard' : (Fintype.card (Expert ι (Fin (2 * E + 1)) 4
      (K4.depth K4_good (Fintype.card ι))) : ℝ)
      ≤ (((2 * Fintype.card ι) ^ 4 * (2 * E + 1) ^ 4
        * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have h0 : (0 : ℝ) ≤ Fintype.card (Expert ι (Fin (2 * E + 1)) 4
      (K4.depth K4_good (Fintype.card ι))) := Nat.cast_nonneg _
  have hlog : Real.log (1 + (Fintype.card (Expert ι (Fin (2 * E + 1)) 4
      (K4.depth K4_good (Fintype.card ι))) : ℝ))
      ≤ Real.log (1 + (((2 * Fintype.card ι) ^ 4 * (2 * E + 1) ^ 4
        * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1) : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold hybridR₀
  linarith

/-- The query bound in closed form:
`Q(N, E) ≤ 2 (125801 + 10112 · log (1 + (2N)^4 (2E+1)^4 (8N² · 2N(2E+1) + 1))) (2N)^46`. -/
theorem hybridQ_le (E : ℕ) :
    (hybridQ ι E : ℝ) ≤ 2 * (125801 + 10112 * Real.log (1 + ((2 * Fintype.card ι) ^ 4
      * (2 * E + 1) ^ 4 * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1)
        : ℕ))) * (2 * (Fintype.card ι : ℝ)) ^ 46 := by
  have h := hybridR₀_le (ι := ι) E
  unfold hybridQ
  push_cast at h ⊢
  gcongr

/-- **The search from a prediction, in one statement.** For an integral prediction `p⁰` and a
radius `E` there is a decision tree of label queries that

* asks at most `2 r₀(E) (2N)^46` label vectors on every branch, where
  `r₀(E) ≤ 125801 + 10112 · log (1 + (2N)^4 (2E+1)^4 (8N² · 2N(2E+1) + 1))`;
* for every hypothesis `H` with integer demand values (in any type `W`; the tree does not
  depend on `W`) all of whose
  surpluses at `p⁰` are at most `E`, returns prices meeting every demand of `H` on every
  branch whose answers agree with `H` wherever its maximum surplus is positive.

No range of the demands of `H` occurs. -/
theorem hybrid_search (p : ι → ℤ) (E : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * hybridR₀ ι E * (2 * Fintype.card ι) ^ 46 ∧
      (hybridR₀ ι E : ℝ) ≤ 125801 + 10112 * Real.log (1 + ((2 * Fintype.card ι) ^ 4
        * (2 * E + 1) ^ 4 * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * E + 1)) + 1)
          : ℕ)) ∧
      ∀ (W : Type*) (val : W → ℝ), (∀ v, ∃ n : ℤ, val v = n) → ∀ H : Hyp ι W,
        (∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E) →
        ∀ x, S.Reaches (fun y z => H.ConsistentAtPos val y z) x →
          ∀ s ∈ H.S, val (H.a s) ≤ sp x s :=
  ⟨hybridSearch p E, hybridSearch_height p E, hybridR₀_le E,
    fun _ _ hint H hE x h => hybridSearch_correct hint H p E hE x h⟩

/-! ### A witness -/

/-- The rule "`true` at `i` iff `x_i < a_i`" agrees with every hypothesis whose demands are
tight at `a`, at every point, in the weak sense. -/
theorem consistentAtPos_tight {val : V → ℝ} (H : Hyp ι V) (a : ι → ℤ)
    (hH : ∀ s ∈ H.S, val (H.a s) = sgn s.2 * a s.1) (x : ι → ℝ) :
    H.ConsistentAtPos val x (fun i => decide (x i < a i)) := by
  rintro ⟨i, b⟩ hs _ hpos
  have hv := hH _ hs
  simp only [Hyp.surplus, sp] at hpos
  simp only at hv
  rw [hv] at hpos
  cases b with
  | true =>
    have hlt : x i < a i := by
      simp only [sgn, ↓reduceIte, one_mul] at hpos
      linarith
    simp [hlt]
  | false =>
    have hge : ¬ x i < a i := by
      simp only [sgn] at hpos
      simp at hpos
      linarith
    simp [hge]

/-- **The assumptions of `hybridSearch_correct` can hold.** Let the demands of `H` be tight at
an integer point `a` (`val (a s) = ± a_i`) with `|a_i - p⁰_i| ≤ E` for all `i`. Then every
surplus of `H` at `p⁰` is at most `E`, the rule "`true` at `i` iff `x_i < a_i`" answers every
query in agreement with `H`, the strategy has a branch following this rule, and on every such
branch the result meets every demand and equals `a_i` on every coordinate carrying both
slots. -/
theorem hybridSearch_witness {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (a p : ι → ℤ) (E : ℕ) (hH : ∀ s ∈ H.S, val (H.a s) = sgn s.2 * a s.1)
    (hp : ∀ i, |a i - p i| ≤ E) :
    (∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E) ∧
    (∃ x, (hybridSearch p E).Reaches (fun y z => z = fun i => decide (y i < a i)) x) ∧
    ∀ x, (hybridSearch p E).Reaches (fun y z => z = fun i => decide (y i < a i)) x →
      (hybridSearch p E).Reaches (fun y z => H.ConsistentAtPos val y z) x ∧
      (∀ s ∈ H.S, val (H.a s) ≤ sp x s) ∧
      ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S → x i = a i := by
  have hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E := by
    rintro ⟨i, b⟩ hs
    have hv := hH _ hs
    simp only at hv
    have habs := abs_le.1 (hp i)
    have h1 : ((a i - p i : ℤ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast habs.2
    have h2 : (-(E : ℤ) : ℝ) ≤ ((a i - p i : ℤ) : ℝ) := by exact_mod_cast habs.1
    push_cast at h1 h2
    simp only [Hyp.surplus, sp, toReal]
    rw [hv]
    cases b with
    | true => simp only [sgn, ↓reduceIte, one_mul]; linarith
    | false => simp only [sgn]; simp; linarith
  refine ⟨hE, Strat.exists_reaches_of_rule _ _, fun x hx => ?_⟩
  have hx' : (hybridSearch p E).Reaches (fun y z => H.ConsistentAtPos val y z) x :=
    hx.mono (fun y z hz => by rw [hz]; exact consistentAtPos_tight H a hH y)
  have hall := hybridSearch_correct hint H p E hE x hx'
  refine ⟨hx', hall, fun i hp' hm => ?_⟩
  have h1 := hall _ hp'
  have h2 := hall _ hm
  rw [hH _ hp'] at h1
  rw [hH _ hm] at h2
  simp only [sp, sgn, ↓reduceIte, one_mul] at h1
  simp only [sp, sgn] at h2
  simp at h2
  linarith

end SPLP
