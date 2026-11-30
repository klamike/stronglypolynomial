import Mathlib
import SPLP.HalfGrid

/-!
# Trees with half-integer queries: counting, and the sum of the numbers of queries

Two coordinates, integer demands in `[-2, 2]`, the trees `AvgSmall.T2` of
`SPLP/HalfGrid.lean`, the instances fixed in advance of `SPLP/PointRule.lean`.

* `chit c₀ c₁ T t`, `hitCount_toStrat`: the number of sequences of `t` coins with which `T`
  queries the centre `pt c₀ c₁` within `t` queries, by recursion on the tree. `csum`,
  `sum_centres`: the sum over the `16` centres.
* `card_refutes_trunc`: the number of instances refuted within `t` queries by a tree without
  repeated queries; `refutes_all`: if every centre is reached with every sequence of `h`
  coins, every instance is refuted.
* `sum_queriesUntil_toStrat`: for a tree `T` without repeated queries and a finite set `Q`
  containing its queries, the sum over the instances of the number of queries until
  refutation (capped at `h`), times `4 ^ h`, is
  `(∑ over t < h of (16 · 4 ^ h - (∑ over the centres of chit … T t) · 4 ^ (h - t))) · 4 ^ |Q|`.
-/

namespace SPLP

open Finset DimLogLower

namespace AvgSmall


/-- The number of sequences of `t` coins (pairs of labels) with which the tree queries the
centre with code `(c0, c1)` within its first `t` queries. -/
def chit (c0 c1 : ℕ) : T2 → ℕ → ℕ
  | .leaf, _ => 0
  | .node _ _ _ _ _ _, 0 => 0
  | .node a b pp pm mp mm, t + 1 =>
    if a = c0 ∧ b = c1 then 4 ^ (t + 1)
    else
      pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
          (cAns c0 c1 a b true true).1 (cAns c0 c1 a b true true).2
        + pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
          (cAns c0 c1 a b true false).1 (cAns c0 c1 a b true false).2
        + pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
          (cAns c0 c1 a b false true).1 (cAns c0 c1 a b false true).2
        + pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
          (cAns c0 c1 a b false false).1 (cAns c0 c1 a b false false).2

theorem sum_coins (F : Bool → Bool → ℕ) :
    ∑ w : Fin 2 → Bool, F (w 0) (w 1) =
      F true true + F true false + F false true + F false false := by
  rw [← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm (fun p : Bool × Bool => F p.1 p.2)
    (fun w => F (w 0) (w 1)) (fun p => by simp [finTwoArrowEquiv])]
  rw [Fintype.sum_prod_type]
  simp
  ring

/-- The sum over the `16` centres. -/
def csum (F : ℕ → ℕ → ℕ) : ℕ :=
  F 0 0 + F 0 2 + F 0 4 + F 0 6 + (F 2 0 + F 2 2 + F 2 4 + F 2 6)
    + (F 4 0 + F 4 2 + F 4 4 + F 4 6) + (F 6 0 + F 6 2 + F 6 4 + F 6 6)

theorem sum_centres (F : ℕ → ℕ → ℕ) :
    ∑ v : Fin 2 → Fin (2 * 2), F (2 * (v 0 : ℕ)) (2 * (v 1 : ℕ)) = csum F := by
  rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin (2 * 2))).symm
    (fun p : Fin (2 * 2) × Fin (2 * 2) => F (2 * (p.1 : ℕ)) (2 * (p.2 : ℕ)))
    (fun v => F (2 * (v 0 : ℕ)) (2 * (v 1 : ℕ))) (fun p => by simp [finTwoArrowEquiv])]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, csum]

theorem hitCount_pick {C : Type*} [Fintype C] (ans : (Fin 2 → ℝ) → C → (Fin 2 → Bool))
    (m : Fin 2 → ℝ) (A B D E : Strat (Fin 2) Unit) (t : ℕ) (z0 z1 : Bool) :
    Strat.hitCount ans m (pick A B D E z0 z1) t =
      pick (Strat.hitCount ans m A t) (Strat.hitCount ans m B t) (Strat.hitCount ans m D t)
        (Strat.hitCount ans m E t) z0 z1 := by
  cases z0 <;> cases z1 <;> rfl

/-- **The count of `Strat.hitCount` for a tree with half-integer queries, by recursion.** -/
theorem hitCount_toStrat (c0 c1 : ℕ) (T : T2) (t : ℕ) :
    Strat.hitCount (tieAns (pt c0 c1)) (pt c0 c1) T.toStrat t = chit c0 c1 T t := by
  induction T generalizing t with
  | leaf =>
    simp only [T2.toStrat, Strat.hitCount_done]
    cases t <;> rfl
  | node a b pp pm mp mm ihpp ihpm ihmp ihmm =>
    cases t with
    | zero => exact Strat.hitCount_ask_zero _ _ _ _
    | succ t =>
      by_cases hx : a = c0 ∧ b = c1
      · obtain ⟨rfl, rfl⟩ := hx
        have hc : chit a b (.node a b pp pm mp mm) (t + 1) = 4 ^ (t + 1) := by simp [chit]
        rw [hc]
        simp only [T2.toStrat]
        rw [Strat.hitCount_ask_self]
        simp
      · have hne : pt a b ≠ pt c0 c1 := fun h => hx (pt_inj h)
        simp only [T2.toStrat]
        rw [Strat.hitCount_ask_sum _ _ _ _ _ hne]
        have hterm : ∀ w : Fin 2 → Bool,
            Strat.hitCount (tieAns (pt c0 c1)) (pt c0 c1)
              (pick pp.toStrat pm.toStrat mp.toStrat mm.toStrat
                (tieAns (pt c0 c1) (pt a b) w 0) (tieAns (pt c0 c1) (pt a b) w 1)) t =
            pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
              (cAns c0 c1 a b (w 0) (w 1)).1 (cAns c0 c1 a b (w 0) (w 1)).2 := by
          intro w
          rw [← tieAns_pt c0 c1 a b w, hitCount_pick, ihpp, ihpm, ihmp, ihmm]
        rw [Finset.sum_congr rfl fun w _ => hterm w]
        rw [sum_coins (fun w0 w1 =>
          pick (chit c0 c1 pp t) (chit c0 c1 pm t) (chit c0 c1 mp t) (chit c0 c1 mm t)
            (cAns c0 c1 a b w0 w1).1 (cAns c0 c1 a b w0 w1).2)]
        simp [chit, hx]

/-! ### The instances fixed in advance -/

open Classical in
/-- The instances refuted within `t` queries. -/
theorem card_refutes_trunc (T : T2) (hrep : T.noRep = true) (Q : Finset (Fin 2 → ℝ))
    (hQ : T.toStrat.Queries ⊆ (Q : Set (Fin 2 → ℝ))) (t : ℕ) :
    (univ.filter fun j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool) =>
      (T.toStrat.trunc t).Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j)).card
        * 4 ^ t = csum (fun c0 c1 => chit c0 c1 T t) * 4 ^ Q.card := by
  have h := card_refutes_point_mul (ι := Fin 2) 2 t Q (T.toStrat.trunc t)
    (Strat.trunc_noRepeat _ _ (T2.toStrat_noRepeat T hrep)) (Strat.trunc_height_le _ _)
    ((Strat.trunc_queries _ _).trans hQ)
  have e4 : 2 ^ Fintype.card (Fin 2) = 4 := by simp
  rw [e4] at h
  have hsum : ∑ v : Fin 2 → Fin (2 * 2),
      Strat.hitCount (tieAns (pinCtr 2 v)) (pinCtr 2 v) (T.toStrat.trunc t) t =
      csum (fun c0 c1 => chit c0 c1 T t) := by
    rw [← sum_centres]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Strat.hitCount_trunc, pinCtr_eq_pt, hitCount_toStrat]
  rw [h, hsum]

theorem card_instances_two (Q : Finset (Fin 2 → ℝ)) :
    Fintype.card ((Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool)) = 16 * 4 ^ Q.card := by
  rw [card_point_instances]
  simp only [Fintype.card_fin]
  norm_num

open Classical in
/-- If every centre is reached with every sequence of `h` coins, every instance is refuted. -/
theorem refutes_all (T : T2) (hrep : T.noRep = true) (h : ℕ) (hht : T.ht ≤ h)
    (hall : csum (fun c0 c1 => chit c0 c1 T h) = 16 * 4 ^ h) (Q : Finset (Fin 2 → ℝ))
    (hQ : T.toStrat.Queries ⊆ (Q : Set (Fin 2 → ℝ)))
    (j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool)) :
    T.toStrat.Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j) := by
  have h1 := card_refutes_point_mul (ι := Fin 2) 2 h Q T.toStrat (T2.toStrat_noRepeat T hrep)
    ((T2.toStrat_height_le T).trans hht) hQ
  have e4 : 2 ^ Fintype.card (Fin 2) = 4 := by simp
  rw [e4] at h1
  have h2 : ∑ v : Fin 2 → Fin (2 * 2),
      Strat.hitCount (tieAns (pinCtr 2 v)) (pinCtr 2 v) T.toStrat h =
      csum (fun c0 c1 => chit c0 c1 T h) := by
    rw [← sum_centres]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pinCtr_eq_pt, hitCount_toStrat]
  rw [h2, hall] at h1
  have hpos : 0 < 4 ^ h := by positivity
  have h3 : (univ.filter fun j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool) =>
      T.toStrat.Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j)).card =
      (univ : Finset ((Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool))).card := by
    rw [Finset.card_univ, card_instances_two]
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [h1]
    ring
  exact Finset.filter_card_eq h3 j (Finset.mem_univ j)

open Classical in
/-- **The sum of the numbers of queries of a tree with half-integer queries.** For a tree
`T` without repeated queries and a finite set `Q` containing its queries, the sum over the
`16 · 4 ^ |Q|` instances of the number of queries until refutation (capped at `h`), times
`4 ^ h`, is `(∑ over t < h of (16 · 4 ^ h - (∑ over the centres of chit … T t) · 4 ^ (h - t)))
· 4 ^ |Q|`. -/
theorem sum_queriesUntil_toStrat (T : T2) (hrep : T.noRep = true) (Q : Finset (Fin 2 → ℝ))
    (hQ : T.toStrat.Queries ⊆ (Q : Set (Fin 2 → ℝ))) (h : ℕ) :
    (∑ j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool),
      T.toStrat.queriesUntil (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j) h) * 4 ^ h =
      (∑ t ∈ range h, (16 * 4 ^ h - csum (fun c0 c1 => chit c0 c1 T t) * 4 ^ (h - t)))
        * 4 ^ Q.card := by
  rw [Strat.sum_queriesUntil, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ h := (Finset.mem_range.1 ht).le
  have h1 := card_refutes_trunc T hrep Q hQ t
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool))))
    (fun j => (T.toStrat.trunc t).Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j))
  rw [Finset.card_univ, card_instances_two] at h2
  have e : 4 ^ h = 4 ^ t * 4 ^ (h - t) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (univ.filter fun j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool) =>
      (T.toStrat.trunc t).Refutes (intVal 2) (pinHyp 2 j.1) (fun _ => pointRule 2 Q j)).card
        * 4 ^ h = csum (fun c0 c1 => chit c0 c1 T t) * 4 ^ (h - t) * 4 ^ Q.card := by
    rw [e, ← mul_assoc, h1]
    ring
  have h4 : csum (fun c0 c1 => chit c0 c1 T t) * 4 ^ (h - t) * 4 ^ Q.card
      + (univ.filter fun j : (Fin 2 → Fin (2 * 2)) × (Q → Fin 2 → Bool) =>
        ¬ (T.toStrat.trunc t).Refutes (intVal 2) (pinHyp 2 j.1)
          (fun _ => pointRule 2 Q j)).card * 4 ^ h = 16 * 4 ^ h * 4 ^ Q.card := by
    rw [← h3, ← add_mul, h2]
    ring
  rw [Nat.sub_mul]
  exact Nat.eq_sub_of_add_eq' h4

end AvgSmall

end SPLP
