import Mathlib
import SPLP.NestedChain

/-!
# Explicit nested strategies for every number of coordinates

Integer demands of absolute value at most `R ≤ 2 ^ k` on `N` coordinates. The trees of this
file are given by explicit recursions (`Nested.liftAt`, `Nested.liftList`, `TwoDim.fast`); the
state of a run is the state of the two-coordinate tree and one integer interval for each
further coordinate. The number of queries is a polynomial in `k` of degree `N - 1` (first
strategy) or `N` (second strategy) for each fixed `N`; it is **not** polynomial in `N`.

* `nested_strategy`, `nested_strategy_intVal`: for `N = n + 2 ≥ 2` coordinates a decision tree
  with at most `⌈N/2⌉ (2k + 3) ∏ i < N - 2, (k + i + 4)` queries on every branch, that is
  `⌈N/2⌉ (2k + 3)(k + 4)(k + 5) ⋯ (k + N + 1)`. For `N = 2` this is the count `2k + 3` of
  `two_dim_fast_strategy`, for `N = 3` the count `2 (2k + 3)(k + 4)` of
  `three_dim_nested_strategy`. The tree is `Nested.refuter n k`: for each of `⌈N/2⌉` pairs of
  coordinates that together cover all coordinates, the tree `TwoDim.fastRefuter k` on the pair
  lifted through the other `N - 2` coordinates (`Nested.chain`), one chain after the other.
* `nested_single_strategy`, `nested_single_strategy_intVal`: for any finite nonempty set of
  `N` coordinates a decision tree with at most `∏ i < N, (k + i + 3)` queries, that is
  `(k + 3)(k + 4) ⋯ (k + N + 2)`. The tree is a single chain `Nested.strongTree`: the tree with
  one query lifted through all coordinates.
* `Nested.strongTree_feasible_point`: on every branch of the single chain that agrees with a
  full integer hypothesis with demands at most `R`, feasible or not, some query has no slot of
  positive surplus, i.e. it meets every demand of the hypothesis.

`SPLP/NestedSingle.lean` has a single chain over a strong two-coordinate tree with
`(2k + 7)(k + 4) ⋯ (k + N + 1)` queries (`nested_chain_strategy`), which is below the count of
`nested_strategy` for `N ≥ 5`, and for `N = 3, 4` when `k ≥ 1`.

In all statements a label is constrained only at a slot of maximum surplus and only when that
maximum is positive (weak convention), and the results at the leaves are attached by
`Strat.exists_of_refuter` (not constructively).
-/

namespace SPLP

open Finset

namespace Nested

/-- The pair of coordinates number `m` among `n + 2` coordinates: `(2m, 2m + 1)`, moved down to
`(n, n + 1)` when it would leave the range. -/
def pairIdx (n m : ℕ) : Fin (n + 2) × Fin (n + 2) :=
  (⟨min (2 * m) n, by omega⟩, ⟨min (2 * m) n + 1, by omega⟩)

/-- The refuting tree for `n + 2` coordinates and demands at most `2 ^ k`: the chains over the
pairs `pairIdx n m`, `m < ⌈(n + 2) / 2⌉`, one after the other. -/
noncomputable def refuter (n k : ℕ) : Strat (Fin (n + 2)) Unit :=
  seqAll ((List.range ((n + 3) / 2)).map fun m => chain (pairIdx n m).1 (pairIdx n m).2 k)

theorem pairIdx_ne (n m : ℕ) : (pairIdx n m).1 ≠ (pairIdx n m).2 := by
  intro h
  have := congrArg Fin.val h
  simp [pairIdx] at this

/-- The refuting tree asks at most `⌈N/2⌉ (2k + 3) ∏ i < N - 2, (k + i + 4)` queries on every
branch, `N = n + 2`. -/
theorem refuter_height (n k : ℕ) :
    (refuter n k).height
      ≤ (n + 3) / 2 * ((2 * k + 3) * ∏ i ∈ Finset.range n, (k + i + 4)) := by
  unfold refuter
  refine (seqAll_height ((2 * k + 3) * ∏ i ∈ Finset.range n, (k + i + 4)) _ ?_).trans ?_
  · intro T hT
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hT
    have h := chain_height (pairIdx_ne n m) k
    simpa using h
  · simp

/-- **Every infeasible full hypothesis is refuted on every branch.** Integer demands at most
`R ≤ 2 ^ k` on all slots of `n + 2` coordinates, two of them contradicting each other on some
coordinate: no branch of `refuter n k` agrees with the hypothesis at every query. -/
theorem refuter_no_reach (n R k : ℕ) (hR : R ≤ 2 ^ k) (D : Slot (Fin (n + 2)) → ℤ)
    (hD : ∀ s, D s ≤ R) (hinf : ∃ i, 0 < D (i, true) + D (i, false)) (a : Unit) :
    ¬ (refuter n k).Reaches (Full.Cons D) a := by
  intro h
  obtain ⟨i, hi⟩ := hinf
  have hmem : chain (pairIdx n (i.val / 2)).1 (pairIdx n (i.val / 2)).2 k ∈
      (List.range ((n + 3) / 2)).map fun m => chain (pairIdx n m).1 (pairIdx n m).2 k :=
    List.mem_map.2 ⟨i.val / 2, List.mem_range.2 (by have := i.2; omega), rfl⟩
  have h1 := seqAll_reaches _ a h _ hmem
  have h2 : (chain (pairIdx n (i.val / 2)).1 (pairIdx n (i.val / 2)).2 k).Reaches
      (ConsOn Finset.univ D) () := h1.mono fun p z hc => (consOn_univ D p z).2 hc
  have hcase : i = (pairIdx n (i.val / 2)).1 ∨ i = (pairIdx n (i.val / 2)).2 := by
    have := i.2
    by_cases hc : i.val = min (2 * (i.val / 2)) n
    · exact Or.inl (Fin.ext hc)
    · refine Or.inr (Fin.ext ?_)
      simp only [pairIdx]
      omega
  refine chain_no_reach (pairIdx_ne n _) R k hR D hD ?_ () h2
  rcases hcase with hc | hc
  · exact Or.inl (hc ▸ hi)
  · exact Or.inr (hc ▸ hi)

/-- **The single chain visits a feasible point.** For every full integer hypothesis with
demands at most `R ≤ 2 ^ k` on a finite set of coordinates, feasible or not: no branch of the
single chain agrees with the hypothesis at every query and has a slot of positive surplus at
every query. -/
theorem strongTree_feasible_point {ι : Type*} [Fintype ι] [DecidableEq ι] (R k : ℕ)
    (hR : R ≤ 2 ^ k) (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R) (a : Unit) :
    ¬ (strongTree k (Finset.univ : Finset ι).toList).Reaches
      (fun p z => ConsOn Finset.univ D p z ∧ ∃ s : Slot ι, 0 < sur D p s) a := by
  intro h
  refine strongTree_no_reach R k hR (Finset.univ : Finset ι).toList (Finset.nodup_toList _) D hD
    a ?_
  rw [Finset.toList_toFinset]
  exact h.mono fun p z hc => ⟨hc.1, fun _ => by
    obtain ⟨⟨i, b⟩, hs⟩ := hc.2
    exact ⟨i, Finset.mem_univ _, b, hs⟩⟩

end Nested

open Nested in
/-- **`N = n + 2` coordinates, an explicit strategy with
`⌈N/2⌉ (2k + 3)(k + 4)(k + 5) ⋯ (k + N + 1)` queries.** Integer demands of absolute value at
most `R ≤ 2 ^ k` on `n + 2` coordinates. There is a decision tree that asks at most
`⌈N/2⌉ (2k + 3) ∏ i < n, (k + i + 4)` label vectors on every branch and whose result meets
every demand of every hypothesis that agrees with all answers on the branch (weak convention).
The tree is `Nested.refuter n k` with results attached to its leaves; its queries are given by
an explicit recursion, its results by `Strat.exists_of_refuter` (not constructively). -/
theorem nested_strategy {V : Type*} (n R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ m : ℤ, val v = m) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (n + 3) / 2 * ((2 * k + 3) * ∏ i ∈ Finset.range n, (k + i + 4)) ∧
      ∀ H : Hyp (Fin (n + 2)) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hcorr⟩ := Full.strategy_of_refuter R val hint hrange (refuter n k)
    (fun d hd hinf a => refuter_no_reach n R k hR d hd hinf a)
  exact ⟨S, hS ▸ refuter_height n k, hcorr⟩

/-- `nested_strategy` for the demand values `-R, …, R` of the library. -/
theorem nested_strategy_intVal (n R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (n + 3) / 2 * ((2 * k + 3) * ∏ i ∈ Finset.range n, (k + i + 4)) ∧
      ∀ H : Hyp (Fin (n + 2)) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine nested_strategy n R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

open Nested in
/-- **`N` coordinates, a single chain with `(k + 3)(k + 4) ⋯ (k + N + 2)` queries.** Integer
demands of absolute value at most `R ≤ 2 ^ k` on a finite nonempty set of `N` coordinates.
There is a decision tree that asks at most `∏ i < N, (k + i + 3)` label vectors on every branch
and whose result meets every demand of every hypothesis that agrees with all answers on the
branch (weak convention). The tree is `Nested.strongTree k` over all coordinates with results
attached to its leaves (`Strat.exists_of_refuter`, not constructively). -/
theorem nested_single_strategy {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ m : ℤ, val v = m) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ ∏ i ∈ Finset.range (Fintype.card ι), (k + i + 3) ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hcorr⟩ := Full.strategy_of_refuter R val hint hrange
    (strongTree k (Finset.univ : Finset ι).toList)
    (fun d hd hinf a => strongTree_refutes R k hR d hd hinf a)
  refine ⟨S, ?_, hcorr⟩
  have h := strongTree_height k (Finset.univ : Finset ι).toList
  rw [Finset.length_toList, Finset.card_univ] at h
  exact hS ▸ h

/-- `nested_single_strategy` for the demand values `-R, …, R` of the library. -/
theorem nested_single_strategy_intVal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ ∏ i ∈ Finset.range (Fintype.card ι), (k + i + 3) ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine nested_single_strategy R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

end SPLP
