import Mathlib
import SPLP.DimLogLower

/-!
# The run of a strategy against a rule fixed in advance

Every lower bound so far is against an adaptive adversary: a branch of the tree is chosen
after the whole tree is known (`Strat.Reaches`). Here the answers come from a rule fixed
before the strategy is chosen: `r t x` is the label vector returned to the query number `t`
when it is made at the point `x`. A rule that does not depend on `t` is a function of the
query point alone.

* `Strat.run r t S`: the list of queries with their answers and the result, when the queries
  of `S` are numbered from `t` and answered by `r`.
* `Strat.run_trace`: the run is a branch of `S`; `Strat.run_length_le`: it has at most
  `S.height` queries; `Strat.run_answer`: its `k`-th answer is `r (t + k)` at its `k`-th
  query.
* `Strat.Refutes val H r S`: some answer of the run from `0` disagrees with `H` (weak
  convention `Hyp.ConsistentAtPos`).
* `Strat.reaches_of_not_refutes`, `Strat.misses_of_not_refutes`: if the run does not refute an
  infeasible `H`, the run is a branch all of whose answers agree with `H`, and its result
  misses a demand of `H`. So on such an instance the strategy fails in the sense of the
  adaptive lower bounds.
* `Strat.Queries S`: the points queried anywhere in `S`; `Strat.run_queries`.
* `Strat.run_shift`: numbering the queries from `t + 1` is the same as shifting the rule.
* `Strat.run_done`, `Strat.run_ask`, `Strat.refutes_single`: the definitions unfold as
  expected (the last one is a witness that `Refutes` can hold: one query at the centre of a
  pinned hypothesis refutes it under every rule).
-/

namespace SPLP

open Finset

variable {ι V α : Type*}

namespace Strat

/-- The run of `S` when query number `t'` at the point `x` is answered `r t' x` and the
queries of `S` are numbered from `t`: the queries with their answers, in order, and the
result. -/
def run (r : ℕ → (ι → ℝ) → (ι → Bool)) :
    ℕ → Strat ι α → List ((ι → ℝ) × (ι → Bool)) × α
  | _, .done a => ([], a)
  | t, .ask x next =>
    ((x, r t x) :: (run r (t + 1) (next (r t x))).1, (run r (t + 1) (next (r t x))).2)

@[simp] theorem run_done (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (a : α) :
    run r t (.done a : Strat ι α) = ([], a) := rfl

theorem run_ask (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) :
    run r t (.ask x next) =
      ((x, r t x) :: (run r (t + 1) (next (r t x))).1, (run r (t + 1) (next (r t x))).2) := rfl

/-- **The run is a branch.** -/
theorem run_trace (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (S : Strat ι α) :
    Trace S (S.run r t).1 (S.run r t).2 := by
  induction S generalizing t with
  | done a => exact .done a
  | ask x next ih => exact .ask (ih (r t x) (t + 1))

/-- The run has at most `S.height` queries. -/
theorem run_length_le [Fintype ι] [DecidableEq ι] (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ)
    (S : Strat ι α) : (S.run r t).1.length ≤ S.height :=
  (run_trace r t S).length_le_height

/-- The `k`-th answer of the run is the rule's answer to query number `t + k`. -/
theorem run_answer (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (S : Strat ι α) (k : ℕ)
    (e : (ι → ℝ) × (ι → Bool)) (h : (S.run r t).1[k]? = some e) : e.2 = r (t + k) e.1 := by
  induction S generalizing t k with
  | done a => simp at h
  | ask x next ih =>
    rw [run_ask] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have := ih (r t x) (t + 1) k h
      rw [this]
      congr 1
      omega

/-- Numbering the queries from `t + 1` is the same as shifting the rule by one. -/
theorem run_shift (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (S : Strat ι α) :
    S.run r (t + 1) = S.run (fun s => r (s + 1)) t := by
  induction S generalizing t with
  | done a => rfl
  | ask x next ih =>
    rw [run_ask, run_ask, ih]

/-- If every answer of the run satisfies `ok`, the result is reached under `ok`. -/
theorem reaches_run {ok : (ι → ℝ) → (ι → Bool) → Prop} (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ)
    (S : Strat ι α) (h : ∀ e ∈ (S.run r t).1, ok e.1 e.2) : Reaches ok S (S.run r t).2 :=
  reaches_iff_trace.2 ⟨_, run_trace r t S, h⟩

/-- The points queried anywhere in the tree. -/
def Queries : Strat ι α → Set (ι → ℝ)
  | .done _ => ∅
  | .ask x next => {x} ∪ ⋃ z, Queries (next z)

/-- Every query of a run is a query of the tree. -/
theorem run_queries (r : ℕ → (ι → ℝ) → (ι → Bool)) (t : ℕ) (S : Strat ι α) :
    ∀ e ∈ (S.run r t).1, e.1 ∈ S.Queries := by
  induction S generalizing t with
  | done a => simp
  | ask x next ih =>
    intro e he
    rw [run_ask] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, ih _ _ e he⟩)

/-- The run of `S` from query number `0` under the rule `r` refutes `H`: some answer of the
run disagrees with `H` (weak convention). -/
def Refutes (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι α) :
    Prop :=
  ∃ e ∈ (S.run r 0).1, ¬ H.ConsistentAtPos val e.1 e.2

/-- If the run does not refute `H`, its result is reached on a branch all of whose answers
agree with `H`. -/
theorem reaches_of_not_refutes (val : V → ℝ) (H : Hyp ι V) (r : ℕ → (ι → ℝ) → (ι → Bool))
    (S : Strat ι α) (h : ¬ S.Refutes val H r) :
    S.Reaches (fun p z => H.ConsistentAtPos val p z) (S.run r 0).2 := by
  refine reaches_run r 0 S fun e he => ?_
  by_contra hc
  exact h ⟨e, he, hc⟩

/-- **A run that does not refute an infeasible hypothesis fails on it.** The result of the run
is reached on a branch all of whose answers agree with `H`, and it misses a demand of `H`. -/
theorem misses_of_not_refutes (val : V → ℝ) (H : Hyp ι V) (hinf : ¬ H.Feasible val)
    (r : ℕ → (ι → ℝ) → (ι → Bool)) (S : Strat ι (ι → ℝ)) (h : ¬ S.Refutes val H r) :
    S.Reaches (fun p z => H.ConsistentAtPos val p z) (S.run r 0).2 ∧
      ¬ ∀ s ∈ H.S, val (H.a s) ≤ sp (S.run r 0).2 s :=
  ⟨reaches_of_not_refutes val H r S h, not_meets_of_infeasible val H hinf _⟩

end Strat

namespace DimLogLower

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- At the centre of a pinned hypothesis no label vector is consistent, in either
convention. -/
theorem pinHyp_no_label [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) (z : ι → Bool) :
    ¬ (pinHyp R v).ConsistentAtPos (intVal R) (pinCtr R v) z := by
  intro hc
  have st : ∀ s ∈ (pinHyp R v).S, (pinHyp R v).surplus (intVal R) (pinCtr R v) s = 1 / 2 := by
    rintro ⟨j, b⟩ -
    cases b
    · rw [Hyp.surplus_false, pinHyp_false]; ring
    · rw [Hyp.surplus_true, pinHyp_true]; ring
  have hall : ∀ s ∈ (pinHyp R v).S, z s.1 = s.2 := fun s hs =>
    hc s hs (fun u hu => by rw [st u hu, st s hs]) (by rw [st s hs]; norm_num)
  let i := Classical.arbitrary ι
  have h1 := hall (i, true) (Finset.mem_univ _)
  have h2 := hall (i, false) (Finset.mem_univ _)
  simp only at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

omit [DecidableEq ι] in
/-- Away from the centre, a label vector that points to the centre in every farthest
coordinate is consistent with the pinned hypothesis, in the preprint's convention. -/
theorem pinHyp_consistent_of_points [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R)) (p : ι → ℝ)
    (z : ι → Bool) (h : Points (pinCtr R v) p z) :
    (pinHyp R v).ConsistentAt (intVal R) p z :=
  cons_of_max (intVal R) (pinHyp R v) (pinCtr R v) (1 / 2) (pinHyp_true R v) (pinHyp_false R v)
    (fun _ => Finset.mem_univ _) p z h

end DimLogLower

namespace Strat

open DimLogLower

/-- A witness for `Refutes`: one query at the centre of a pinned hypothesis refutes it under
every rule. -/
theorem refutes_single [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ) (v : ι → Fin (2 * R))
    (r : ℕ → (ι → ℝ) → (ι → Bool)) (a : α) :
    (Strat.ask (pinCtr R v) (fun _ => .done a) : Strat ι α).Refutes (intVal R) (pinHyp R v) r :=
  ⟨(pinCtr R v, r 0 (pinCtr R v)), by simp [run_ask], pinHyp_no_label R v _⟩

end Strat

end SPLP
