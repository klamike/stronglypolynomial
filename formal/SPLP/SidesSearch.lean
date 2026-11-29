import SPLP.SidesWalk
import SPLP.HybridBound
import SPLP.Halving
import SPLP.TwoDim

/-!
# Any price search, run with ideal labels, decides the sides of a subspace

`SPLP/SidesWalk.lean` feeds ideal labels of a subspace `C` to the half-step walk and reads the
sides off the point reached after `2R` queries (`sides_of_ideal_walk`). The walk is the weakest
of the searches of the library. This file replaces it by an arbitrary strategy (`Strat`,
`SPLP/Strategy.lean`) that is correct for integer demands in `[-R, R]`, and then by the three
strategies the library has.

## The bridge

* `sides_of_ideal_strategy`: let `R ≥ 1` and let `S` be a strategy such that every result
  reached under answers consistent, in the preprint's sense (`Hyp.ConsistentAt`), with a
  hypothesis `H` over the values `Fin (2R+1)` read through `intVal R` meets all demands of
  `H`. If `x` is a result of `S` on a branch **all of whose answers are ideal label vectors of
  `C` at the queried points** (`S.Reaches (fun p z => IdealLabel C p z) x`), then for every
  coordinate `i`: `x i ≥ 1` if `i` has a `+` witness of entry ratio at most `2 ^ (R - 1)`
  (`PlusWitness C R i`), and `x i ≤ -1` if it has such a `-` witness. One run, all coordinates
  and all witnesses at once.
* `sides_of_ideal_strategy_pos`: the same for a strategy whose correctness theorem uses the
  weak convention `Hyp.ConsistentAtPos` (such a strategy satisfies the assumption above).
* `sides_of_ideal_strategy_trace`: the same with the branch given as its list of queries and
  answers, which has at most `S.height` entries.
* `sign_eq_side_of_ideal_strategy`: if every coordinate has a witness on some side, the sign
  of `x i` is the side of `i`.

## The three searches

* `sideSearch ι R`: the arity-4 recursive search (`strategyK4`) for the demand values
  `-R, …, R`. `sideSearch_height`: at most `2 r₀ (2N)^46` label queries on every branch, with
  `r₀ = hybridR₀ ι R` the root probe count for `2R + 1` demand values;
  `hybridR₀_le_log`: `r₀ ≤ 125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)`;
  `sideSearch_height_le`: the product in closed form. `sideSearch_allRational`: queries and
  results are rational. `sides_of_ideal_search`: the bridge for it.
* `sides_of_ideal_halving`: for `1 ≤ R ≤ 2 ^ k` there is a strategy with at most
  `2N(k + 3) + 1` label queries on every branch with the same conclusion, for every subspace.
  It comes from `halving_strategy_intVal`, whose query points are chosen by
  `Classical.epsilon`: **non-constructive**.
* `sides_of_ideal_two_dim`: for two coordinates, at most `4k + 7` label queries.
* `figure1_search`, `figure1_halving`, `figure1_two_dim`: the subspace `span {(1/16, 1)}` of the
  preprint's Figure 1 with `R = 5`; a branch with ideal answers exists, and on every such
  branch both prices end at `≥ 1`.

## What is assumed, and what this does not say

The labels are **assumed** ideal at every queried point: correct on every coordinate visible
there, arbitrary elsewhere. All counts are numbers of label vectors asked. Nothing is said
about the cost of producing a label, nor about the cost of computing the next query: for
`sideSearch` that is one market step of the recursive search (a minimizer of a market
potential), for the halving strategy it is a minimizer over all hypotheses still in play, of
which there are exponentially many, and no procedure is given. The dependence on `R` is
logarithmic for the three strategies (`ln (2R + 1)`, respectively `k ≥ log₂ R`), against `2R`
for the walk; for `R = 5` the walk asks `10` label vectors and the bounds here are larger.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The bridge -/

/-- A strategy that is correct for demands in `[-R, R]` meets the demands of a witness
hypothesis whose demands lie in `[1, R]`: if the branch ending in `x` is consistent, in the
preprint's sense, with every witness hypothesis of `c` on the side `h` with shift `b`, then
every coordinate of the support of `c` is at least `1` at `x` on that side. -/
theorem strategy_meets_witness (R : ℕ) (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    (h : Bool) {c : ι → ℝ} {b : ℤ}
    (hrange : ∀ j, 0 < c j →
      1 ≤ ⌊Real.logb 2 (c j)⌋ + b ∧ ⌊Real.logb 2 (c j)⌋ + b ≤ R)
    {x : ι → ℝ}
    (hx : ∀ H : Hyp ι (Fin (2 * R + 1)), H.IsWitness (intVal R) h c b →
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x) :
    ∀ j, 0 < c j → 1 ≤ sgn h * x j := by
  intro j hj
  have hw := witnessHyp_isWitness R h c b ⟨j, hj⟩
    (fun k hk => ⟨by have := (hrange k hk).1; omega, (hrange k hk).2⟩)
  have hmem : (j, h) ∈ (witnessHyp R h c b ⟨j, hj⟩).S := (hw.1 _).2 ⟨rfl, hj⟩
  have hm := hS _ x (hx _ hw) (j, h) hmem
  rw [hw.2 _ hmem] at hm
  have h1 : (1 : ℝ) ≤ ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) := by exact_mod_cast (hrange j hj).1
  exact h1.trans hm

/-- **The bridge: any correct search, run with ideal labels, decides sides.** Let `R ≥ 1` and
let `S` be a strategy such that every result reached under answers consistent (in the
preprint's sense) with a hypothesis `H` with demand values in `Fin (2R+1)`, read through
`intVal R`, meets all demands of `H`. Let `x` be a result of `S` on a branch on which every
answer `z` to a query `p` is an ideal label vector of the subspace `C` at `p`. Then for every
coordinate `i`: if `i` has a `+` witness with entry ratio at most `2 ^ (R - 1)` then
`x i ≥ 1`, and if it has such a `-` witness then `x i ≤ -1`. The labels are assumed ideal;
nothing is said about producing them. -/
theorem sides_of_ideal_strategy (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => IdealLabel C p z) x) :
    ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) := by
  intro i
  constructor
  · rintro ⟨c, hC, hc, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := strategy_meets_witness R S hS true hb
      (fun H hw => hx.mono (fun p z hz => hz.consistentAt_plus hw hC hc)) i hi
    simpa [sgn] using h
  · rintro ⟨u, hU, hu, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := strategy_meets_witness R S hS false hb
      (fun H hw => hx.mono (fun p z hz => hz.consistentAt_minus hw hU hu)) i hi
    simp only [sgn, Bool.false_eq_true, ite_false] at h
    linarith

/-- **The bridge for a strategy stated with the weak convention.** The same as
`sides_of_ideal_strategy` when the correctness of `S` is known on the larger set of branches
whose answers agree with `H` wherever its maximum surplus is positive
(`Hyp.ConsistentAtPos`). -/
theorem sides_of_ideal_strategy_pos (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => IdealLabel C p z) x) :
    ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) :=
  sides_of_ideal_strategy C R hR S
    (fun H x h => hS H x (h.mono (fun _ _ hz => hz.pos))) hx

/-- **The bridge, with the branch written out.** Let `tr` be the list of the queries and
answers of a branch of `S` ending with the result `x`. The branch has at most `S.height`
queries, and if every answer on it is an ideal label vector of `C` at its query, the
conclusion of `sides_of_ideal_strategy` holds for `x`. -/
theorem sides_of_ideal_strategy_trace [DecidableEq ι] (C : Submodule ℝ (ι → ℝ)) (R : ℕ)
    (hR : 1 ≤ R) (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {tr : List ((ι → ℝ) × (ι → Bool))} {x : ι → ℝ} (ht : S.Trace tr x)
    (hideal : ∀ q ∈ tr, IdealLabel C q.1 q.2) :
    tr.length ≤ S.height ∧
      ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) :=
  ⟨ht.length_le_height,
    sides_of_ideal_strategy C R hR S hS (Strat.reaches_iff_trace.2 ⟨tr, ht, hideal⟩)⟩

/-- A point that is `≥ 1` on every coordinate with a `+` witness and `≤ -1` on every
coordinate with a `-` witness, when every coordinate has one of the two: it is `≥ 1` on the
`+` side and `≤ -1` on the `-` side, and its sign is the side. -/
theorem sign_eq_side_of_witnesses (C : Submodule ℝ (ι → ℝ)) {R : ℕ} {x : ι → ℝ}
    (hx : ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1))
    (hall : ∀ i, PlusWitness C R i ∨ MinusWitness C R i) (i : ι) :
    (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
      (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨hp, hm⟩ := hx i
  have hnot := not_plusSide_and_minusSide C i
  rcases hall i with h | h
  · have h1 := hp h
    exact ⟨fun _ => h1, fun hs => absurd ⟨h.plusSide, hs⟩ hnot,
      ⟨fun _ => h.plusSide, fun _ => by linarith⟩,
      ⟨fun h0 => by linarith, fun hs => absurd ⟨h.plusSide, hs⟩ hnot⟩⟩
  · have h1 := hm h
    exact ⟨fun hs => absurd ⟨hs, h.minusSide⟩ hnot, fun _ => h1,
      ⟨fun h0 => by linarith, fun hs => absurd ⟨hs, h.minusSide⟩ hnot⟩,
      ⟨fun _ => h.minusSide, fun _ => by linarith⟩⟩

/-- **Signs are sides.** Under the assumptions of `sides_of_ideal_strategy`, if every
coordinate has a witness of ratio at most `2 ^ (R - 1)` on one of the two sides, then the
result `x` of a branch with ideal answers has `x i ≥ 1` on the `+` side, `x i ≤ -1` on the `-`
side, `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-` side. -/
theorem sign_eq_side_of_ideal_strategy (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    (hall : ∀ i, PlusWitness C R i ∨ MinusWitness C R i)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => IdealLabel C p z) x) (i : ι) :
    (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
      (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  sign_eq_side_of_witnesses C (sides_of_ideal_strategy C R hR S hS hx) hall i

/-- **The assumption on the answers can be met**: every strategy has a branch all of whose
answers are ideal label vectors of `C`. -/
theorem exists_ideal_branch {α : Type*} (C : Submodule ℝ (ι → ℝ)) (S : Strat ι α) :
    ∃ a, S.Reaches (fun p z => IdealLabel C p z) a := by
  obtain ⟨a, ha⟩ := Strat.exists_reaches_of_rule S
    (fun p => Classical.choose (exists_idealLabel C p))
  exact ⟨a, ha.mono (fun p z hz => by
    rw [hz]; exact Classical.choose_spec (exists_idealLabel C p))⟩

/-! ### The recursive search -/

section Search

variable [DecidableEq ι] [Nonempty ι]

/-- The arity-4 recursive price search for the demand values `-R, …, R`. -/
noncomputable def sideSearch (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ) :
    Strat ι (ι → ℝ) :=
  strategyK4 (ι := ι) (V := Fin (2 * R + 1)) (intVal R)

/-- The recursive search asks at most `2 r₀ (2N)^46` label vectors on every branch, `r₀` the
root probe count for `2R + 1` demand values. -/
theorem sideSearch_height (R : ℕ) :
    (sideSearch ι R).height ≤ 2 * hybridR₀ ι R * (2 * Fintype.card ι) ^ 46 :=
  strategyK4_height (intVal R)

/-- The recursive search asks and returns only rational points. -/
theorem sideSearch_allRational (R : ℕ) : (sideSearch ι R).AllRational :=
  strategyK4_allRational (intVal R) (intVal_int R)

/-- **The root probe count is logarithmic in `N` and in `R`:**
`r₀ ≤ 125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)`. A weakening of `hybridR₀_le`, by
`1 + (2N)^4 (2R+1)^4 (16 N³ (2R+1) + 1) ≤ (2N)^9 (2R+1)^5`. -/
theorem hybridR₀_le_log (R : ℕ) :
    (hybridR₀ ι R : ℝ) ≤ 125801 + 91008 * Real.log (2 * Fintype.card ι)
      + 50560 * Real.log (2 * R + 1) := by
  have h := hybridR₀_le (ι := ι) R
  have hN : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set a : ℝ := 2 * Fintype.card ι with ha
  set m : ℝ := 2 * R + 1 with hm
  have ha2 : (2 : ℝ) ≤ a := by rw [ha]; linarith
  have hm1 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rw [hm]; linarith
  have hcast : (((2 * Fintype.card ι) ^ 4 * (2 * R + 1) ^ 4
      * (8 * Fintype.card ι ^ 2 * ((2 * Fintype.card ι) * (2 * R + 1)) + 1) : ℕ) : ℝ)
      = a ^ 4 * m ^ 4 * (2 * a ^ 3 * m + 1) := by
    push_cast
    rw [ha, hm]
    ring
  rw [hcast] at h
  have ha0 : (0 : ℝ) < a := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h4 : (1 : ℝ) ≤ a ^ 4 * m ^ 4 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ hm1)
  have h7 : a ^ 4 * m ^ 4 ≤ a ^ 7 * m ^ 5 := by
    have e : a ^ 7 * m ^ 5 = a ^ 4 * m ^ 4 * (a ^ 3 * m) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hm1)
  have h9 : 4 * (a ^ 7 * m ^ 5) ≤ a ^ 9 * m ^ 5 := by
    have e : a ^ 9 * m ^ 5 = a ^ 2 * (a ^ 7 * m ^ 5) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hle : 1 + a ^ 4 * m ^ 4 * (2 * a ^ 3 * m + 1) ≤ a ^ 9 * m ^ 5 := by
    have e : a ^ 4 * m ^ 4 * (2 * a ^ 3 * m + 1) = 2 * (a ^ 7 * m ^ 5) + a ^ 4 * m ^ 4 := by
      ring
    rw [e]
    linarith
  have hlog : Real.log (1 + a ^ 4 * m ^ 4 * (2 * a ^ 3 * m + 1))
      ≤ 9 * Real.log a + 5 * Real.log m := by
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    exact_mod_cast h1
  linarith

/-- **The query bound of the recursive search in closed form:** at most
`2 (125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)) (2N)^46` label vectors on every branch. -/
theorem sideSearch_height_le (R : ℕ) :
    ((sideSearch ι R).height : ℝ) ≤ 2 * (125801 + 91008 * Real.log (2 * Fintype.card ι)
      + 50560 * Real.log (2 * R + 1)) * (2 * (Fintype.card ι : ℝ)) ^ 46 := by
  have h1 : ((sideSearch ι R).height : ℝ)
      ≤ ((2 * hybridR₀ ι R * (2 * Fintype.card ι) ^ 46 : ℕ) : ℝ) := by
    exact_mod_cast sideSearch_height (ι := ι) R
  have h2 := hybridR₀_le_log (ι := ι) R
  push_cast at h1
  refine h1.trans ?_
  gcongr

/-- Correctness of the recursive search for the demand values `-R, …, R`, in the form the
bridge uses. -/
theorem sideSearch_correct (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ)
    (h : (sideSearch ι R).Reaches (fun p z => H.ConsistentAt (intVal R) p z) x) :
    ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  strategyK4_correct (intVal R) H x h

/-- **The recursive search with ideal labels decides sides.** Let `R ≥ 1` and let `x` be the
result of the arity-4 recursive search for the demand values `-R, …, R` on a branch all of
whose answers are ideal label vectors of `C` at the queried points. Then `x i ≥ 1` for every
coordinate with a `+` witness of entry ratio at most `2 ^ (R - 1)` and `x i ≤ -1` for every
coordinate with such a `-` witness. The branch has at most `2 r₀ (2N)^46` queries
(`sideSearch_height`, `sideSearch_height_le`). The labels are assumed ideal. -/
theorem sides_of_ideal_search (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R) {x : ι → ℝ}
    (hx : (sideSearch ι R).Reaches (fun p z => IdealLabel C p z) x) :
    ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) :=
  sides_of_ideal_strategy C R hR _ (sideSearch_correct R) hx

end Search

/-! ### The halving strategy and the two-coordinate strategy -/

/-- **Flat halving with ideal labels decides sides: `2N(k + 3) + 1` label queries** for
`1 ≤ R ≤ 2 ^ k`. There is a strategy with at most `2N(k + 3) + 1` queries on every branch
such that, for every subspace `C`, the result `x` of a branch all of whose answers are ideal
label vectors of `C` has `x i ≥ 1` for every coordinate with a `+` witness of entry ratio at
most `2 ^ (R - 1)` and `x i ≤ -1` for every coordinate with such a `-` witness. The strategy
is that of `halving_strategy_intVal`: its query points are not computed. -/
theorem sides_of_ideal_halving [DecidableEq ι] (R k : ℕ) (hR : 1 ≤ R) (hRk : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (k + 3) + 1 ∧
      ∀ (C : Submodule ℝ (ι → ℝ)) (x : ι → ℝ),
        S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) := by
  obtain ⟨S, hS, hcorr⟩ := halving_strategy_intVal (ι := ι) R k hRk
  exact ⟨S, hS, fun C x hx => sides_of_ideal_strategy_pos C R hR S hcorr hx⟩

/-- **Two coordinates: `4k + 7` label queries** for `1 ≤ R ≤ 2 ^ k`. There is a strategy on
two coordinates with at most `4k + 7` queries on every branch such that, for every subspace
`C` of `ℝ²`, the result `x` of a branch all of whose answers are ideal label vectors of `C`
has `x i ≥ 1` for every coordinate with a `+` witness of entry ratio at most `2 ^ (R - 1)` and
`x i ≤ -1` for every coordinate with such a `-` witness. -/
theorem sides_of_ideal_two_dim (R k : ℕ) (hR : 1 ≤ R) (hRk : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 7 ∧
      ∀ (C : Submodule ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (PlusWitness C R i → 1 ≤ x i) ∧ (MinusWitness C R i → x i ≤ -1) := by
  obtain ⟨S, hS, hcorr⟩ := two_dim_strategy_intVal R k hRk
  exact ⟨S, hS, fun C x hx => sides_of_ideal_strategy_pos C R hR S hcorr hx⟩

/-! ### The instance of the preprint's Figure 1 -/

/-- **Figure 1, recursive search.** For `C = span {(1/16, 1)}` and `R = 5` the recursive
search has a branch with ideal answers, and on every such branch both prices end at `≥ 1`. -/
theorem figure1_search :
    (∃ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x) ∧
    ∀ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x → ∀ i, 1 ≤ x i :=
  ⟨exists_ideal_branch _ _, fun _ hx i =>
    (sides_of_ideal_search _ 5 (by norm_num) hx i).1 (fig1_plusWitness i)⟩

/-- **Figure 1, halving.** For `R = 5 ≤ 2 ^ 3` on two coordinates there is a strategy with at
most `25` queries on every branch which has a branch with ideal answers for
`C = span {(1/16, 1)}`, and on every such branch both prices end at `≥ 1`. -/
theorem figure1_halving :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 25 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x →
        ∀ i, 1 ≤ x i := by
  obtain ⟨S, hS, h⟩ := sides_of_ideal_halving (ι := Fin 2) 5 3 (by norm_num) (by norm_num)
  exact ⟨S, by simpa using hS, exists_ideal_branch _ _,
    fun x hx i => (h _ x hx i).1 (fig1_plusWitness i)⟩

/-- **Figure 1, two-coordinate strategy.** The same with at most `4 · 3 + 7 = 19` queries. -/
theorem figure1_two_dim :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 19 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel (Submodule.span ℝ {fig1}) p z) x →
        ∀ i, 1 ≤ x i := by
  obtain ⟨S, hS, h⟩ := sides_of_ideal_two_dim 5 3 (by norm_num) (by norm_num)
  exact ⟨S, hS, exists_ideal_branch _ _,
    fun x hx i => (h _ x hx i).1 (fig1_plusWitness i)⟩

end SPLP
