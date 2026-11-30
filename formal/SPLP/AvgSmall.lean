import Mathlib
import SPLP.HalfGridCount
import SPLP.PlanarSurvive

/-!
# Two coordinates, range `[-2, 2]`: the average is below the adaptive worst case

Two coordinates, integer demands in `[-2, 2]`: the `16` pinned hypotheses
`DimLogLower.pinHyp 2 v`. By `mid_exact_intVal` the adaptive worst case is exactly `4`
queries. Here an explicit tree `AvgSmall.smallTree` of height `5` is run against the
instances fixed in advance of `SPLP/PointRule.lean` (a centre and a table of coins indexed by
the points of `Q`, the rule a function of the query point alone): it refutes every instance,
and the average over the instances of the number of queries until refutation is exactly
`97 / 32 = 3.03125`.

* `AvgSmall.smallTree`: the tree (codes as in `SPLP/HalfGrid.lean`); `smallTree_noRep`,
  `smallTree_ht`, `smallTree_all`, `smallTree_tails`: no repeated query, height `5`, every
  centre reached with every sequence of `5` coins, and the numbers of pairs (centre, coins)
  reached within `0, …, 4` queries.
* `AvgSmall.avg_small`: the tree has height at most `5`, refutes every instance, and
  `32 · (sum of the numbers of queries) = 97 · (number of instances)`.
* `avg_below_worst_fin_two`: the same together with `mid_exact_intVal` for two coordinates
  and `R = 2`.

The tree was found by an exhaustive search outside Lean; that `97 / 32` is the least average
over all trees is **not** proved here. The numbers `chit` of the tree are evaluated by
`decide`.
-/

namespace SPLP

open Finset DimLogLower

namespace AvgSmall


/-- A tree of height `5` for the `16` centres, found by exhaustive search outside Lean. It
starts at the origin `pt 3 3`. -/
def smallTree : T2 :=
  (.node 3 3
      (.node 4 4
        (.node 6 6
          .leaf
          (.node 6 4 .leaf .leaf .leaf .leaf)
          (.node 4 6 .leaf .leaf .leaf .leaf)
          (.node 4 6
            .leaf
            (.node 6 4 .leaf .leaf .leaf .leaf)
            .leaf
            .leaf))
        (.node 6 2
          (.node 6 4 .leaf .leaf .leaf .leaf)
          .leaf
          (.node 6 4 .leaf .leaf .leaf .leaf)
          .leaf)
        (.node 2 6
          (.node 4 6 .leaf .leaf .leaf .leaf)
          (.node 4 6 .leaf .leaf .leaf .leaf)
          .leaf
          .leaf)
        .leaf)
      (.node 4 2
        (.node 6 4
          .leaf
          (.node 6 2 .leaf .leaf .leaf .leaf)
          .leaf
          (.node 6 2 .leaf .leaf .leaf .leaf))
        (.node 6 0
          (.node 6 2 .leaf .leaf .leaf .leaf)
          .leaf
          (.node 4 0
            (.node 6 2 .leaf .leaf .leaf .leaf)
            .leaf
            .leaf
            .leaf)
          (.node 4 0 .leaf .leaf .leaf .leaf))
        .leaf
        (.node 2 0
          (.node 4 0 .leaf .leaf .leaf .leaf)
          (.node 4 0 .leaf .leaf .leaf .leaf)
          .leaf
          .leaf))
      (.node 2 4
        (.node 4 6
          .leaf
          .leaf
          (.node 2 6 .leaf .leaf .leaf .leaf)
          (.node 2 6 .leaf .leaf .leaf .leaf))
        .leaf
        (.node 0 6
          (.node 2 6 .leaf .leaf .leaf .leaf)
          (.node 0 4
            (.node 2 6 .leaf .leaf .leaf .leaf)
            .leaf
            .leaf
            .leaf)
          .leaf
          (.node 0 4 .leaf .leaf .leaf .leaf))
        (.node 0 2
          (.node 0 4 .leaf .leaf .leaf .leaf)
          .leaf
          (.node 0 4 .leaf .leaf .leaf .leaf)
          .leaf))
      (.node 2 2
        .leaf
        (.node 4 0
          .leaf
          .leaf
          (.node 2 0 .leaf .leaf .leaf .leaf)
          (.node 2 0 .leaf .leaf .leaf .leaf))
        (.node 0 4
          .leaf
          (.node 0 2 .leaf .leaf .leaf .leaf)
          .leaf
          (.node 0 2 .leaf .leaf .leaf .leaf))
        (.node 0 0
          (.node 0 2
            .leaf
            (.node 2 0 .leaf .leaf .leaf .leaf)
            .leaf
            .leaf)
          (.node 2 0 .leaf .leaf .leaf .leaf)
          (.node 0 2 .leaf .leaf .leaf .leaf)
          .leaf)))

theorem smallTree_noRep : smallTree.noRep = true := by decide

theorem smallTree_ht : smallTree.ht = 5 := by decide

/-- Every centre is reached with every sequence of `5` coins. -/
theorem smallTree_all : csum (fun c0 c1 => chit c0 c1 smallTree 5) = 16 * 4 ^ 5 := by
  decide

/-- The tails: within `0, 1, 2, 3, 4` queries the tree reaches the centre for
`0, 0, 64, 768, 3968` of the `16 · 4 ^ t` pairs (centre, sequence of `t` coins). -/
theorem smallTree_tails :
    csum (fun c0 c1 => chit c0 c1 smallTree 0) = 0 ∧
    csum (fun c0 c1 => chit c0 c1 smallTree 1) = 0 ∧
    csum (fun c0 c1 => chit c0 c1 smallTree 2) = 64 ∧
    csum (fun c0 c1 => chit c0 c1 smallTree 3) = 768 ∧
    csum (fun c0 c1 => chit c0 c1 smallTree 4) = 3968 := by
  decide

open Classical in
/-- **Two coordinates, `R = 2`: an average of `97 / 32` queries.** Integer demands in
`[-2, 2]`, the `16` pinned hypotheses, `Q` any finite set of points containing the queries of
the tree `smallTree`, the instances `(v, τ)` with the rules `pointRule 2 Q` (functions of the
query point alone). The tree has height at most `5`, its run refutes every instance, and the
sum over the instances of the number of queries until refutation is `97 / 32` times the
number of instances. -/
theorem avg_small (Q : Finset (Fin 2 → ℝ))
    (hQ : smallTree.toStrat.Queries ⊆ (Q : Set (Fin 2 → ℝ))) :
    smallTree.toStrat.height ≤ 5 ∧
    (∀ j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool),
      smallTree.toStrat.Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j)) ∧
    32 * ∑ j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool),
      smallTree.toStrat.queriesUntil (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j) 5 =
      97 * Fintype.card ((Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool)) := by
  refine ⟨(T2.toStrat_height_le _).trans smallTree_ht.le,
    refutes_all smallTree smallTree_noRep 5 smallTree_ht.le smallTree_all Q hQ, ?_⟩
  have h := sum_queriesUntil_toStrat smallTree smallTree_noRep Q hQ 5
  obtain ⟨t0, t1, t2, t3, t4⟩ := smallTree_tails
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0, t1, t2, t3, t4] at h
  rw [card_instances_two]
  norm_num at h
  omega

end AvgSmall

open AvgSmall in
/-- **The average can be below the adaptive worst case.** Two coordinates, integer demands
in `[-2, 2]`. (1) There is a tree of height at most `5` whose queries lie in a finite set
and such that, for every finite set `Q` of points containing its queries, it refutes every
instance `(v, τ)` of the family of `SPLP/PointRule.lean` on `Q`, and the average over the
instances of its number of queries until refutation is `97 / 32`. (2) `mid_exact_intVal`: a
tree of height at most `4` meets every demand of every hypothesis that agrees with the
answers on a branch, and every tree of height at most `3` fails on some hypothesis that
agrees with all answers of a branch. -/
theorem avg_below_worst_fin_two :
    (∃ S : Strat (Fin 2) Unit, S.height ≤ 5 ∧
      (∃ Q : Finset (Fin 2 → ℝ), S.Queries ⊆ (Q : Set (Fin 2 → ℝ))) ∧
      ∀ Q : Finset (Fin 2 → ℝ), S.Queries ⊆ (Q : Set (Fin 2 → ℝ)) →
        (∀ j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool),
          S.Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j)) ∧
        32 * ∑ j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool),
          S.queriesUntil (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j) 5 =
          97 * Fintype.card ((Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool))) ∧
    ((∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 2 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 2) p z) x →
        ∀ s ∈ H.S, intVal 2 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 3 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 2 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 2) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 2 (H.a s) ≤ sp x s) := by
  refine ⟨⟨smallTree.toStrat, (T2.toStrat_height_le _).trans smallTree_ht.le,
    Strat.exists_queries_subset _, fun Q hQ => (avg_small Q hQ).2⟩, ?_⟩
  obtain ⟨hup, hlow⟩ := mid_exact_intVal (ι := Fin 2) 2 (by simp) (by simp)
  exact ⟨hup, fun S hS => hlow S (by omega)⟩

end SPLP
