import Mathlib
import SPLP.NormalizedHalving

/-!
# Weighted halving: a hypothesis of weight `w` is refuted after `log₂ (W / w) + 1` queries

A tool, not a new query bound. `halving` (in `SPLP/Halving.lean`) counts hypotheses; here
every member of a finite indexed family of infeasible hypotheses carries a weight `w a ≥ 0`
and the query point minimizes the weighted sum of the maximum surpluses. Labels are judged
with the weak convention `Hyp.ConsistentAtPos`.

* `weighted_halving`: whatever label vector is returned at such a minimizer, the members that
  agree with it carry at most half of the total weight.
* `exists_min_weighted_top`: a minimizer exists when the demand values are bounded above.
* `halveW`: the tree that asks at the point chosen for the current set and keeps the members
  that agree with the answer, `n` times. The tree of depth `n + 1` extends that of depth `n`
  (`halveW_succ`).
* `halveW_no_reach`: a member `a` of the starting set `A` with
  `∑ b ∈ A, w b < 2 ^ n * w a` agrees with no branch of the tree of depth `n`. So one and the
  same sequence of trees refutes each member after a number of queries that depends on its
  own weight: `⌊log₂ (W / w a)⌋ + 1` for total weight `W`.
* `weighted_halving_tree`: the three statements together, for demand values bounded above.
* `weighted_cover_no_reach`: the same for any hypothesis (over another demand type) that
  agrees only with answers some member `a` agrees with.
* `weighted_normalized_refuter`: the same for integer demands in `[-R, R]` and any weights on
  the codes of the normalized hypotheses.

With all weights equal this is `halve_no_reach`. With unequal weights the worst case over the
family is `log₂ (W / min w) + 1`, which is never below `log₂ (number of members)`: no choice
of weights lowers the bound `(2N - 1)(k + 2) + log₂ N + 2` of
`normalized_halving_strategy_intVal`. What the weights buy is the dependence on the member.
-/

namespace SPLP

open Finset

variable {ι V V' α : Type*}

open Classical in
/-- **Weighted halving.** Let `p` minimize the weighted sum of the maximum surpluses of a
finite indexed family of infeasible hypotheses with weights `w a ≥ 0`. Whatever label vector
`z` is returned at `p`, the members that agree with it carry at most half of the weight. -/
theorem weighted_halving (val : V → ℝ) (hyp : α → Hyp ι V) (w : α → ℝ) (A : Finset α)
    (hw : ∀ a ∈ A, 0 ≤ w a) (hinf : ∀ a ∈ A, ¬ (hyp a).Feasible val) (p : ι → ℝ)
    (hmin : ∀ q, ∑ a ∈ A, w a * (hyp a).top val p ≤ ∑ a ∈ A, w a * (hyp a).top val q)
    (z : ι → Bool) :
    2 * ∑ a ∈ A.filter (fun a => (hyp a).ConsistentAtPos val p z), w a ≤ ∑ a ∈ A, w a := by
  have key : ∀ a ∈ A, ∃ e > 0, ∀ ε, 0 ≤ ε → ε ≤ e → (hyp a).ConsistentAtPos val p z →
      (hyp a).top val (descentStep ε p z) ≤ (hyp a).top val p - ε := by
    intro a ha
    by_cases hc : (hyp a).ConsistentAtPos val p z
    · obtain ⟨e, he0, he⟩ := (hyp a).exists_step_decrease val p z
        ((hyp a).top_pos_of_infeasible val (hinf a ha) p) hc
      exact ⟨e, he0, fun ε h1 h2 _ => he ε h1 h2⟩
    · exact ⟨1, one_pos, fun _ _ _ h => absurd h hc⟩
  choose! e he0 he using key
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε > 0, ∀ a ∈ A, ε ≤ e a := by
    by_cases hA : A.Nonempty
    · obtain ⟨a₀, ha₀, hm⟩ := A.exists_min_image e hA
      exact ⟨e a₀, he0 a₀ ha₀, hm⟩
    · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hA⟩
  have hterm : ∀ a ∈ A, w a * (hyp a).top val (descentStep ε p z)
      ≤ w a * (hyp a).top val p
        + (if (hyp a).ConsistentAtPos val p z then -(ε * w a) else ε * w a) := by
    intro a ha
    have hwa := hw a ha
    split_ifs with hc
    · have := he a ha ε hε0.le (hεle a ha) hc
      nlinarith
    · have := (hyp a).top_step_le val p z hε0.le
      nlinarith
  have h2 := (hmin (descentStep ε p z)).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h2
  have hsplit := Finset.sum_filter_add_sum_filter_not A
    (fun a => (hyp a).ConsistentAtPos val p z) w
  have h3 : ∑ a ∈ A.filter (fun a => (hyp a).ConsistentAtPos val p z), w a
      ≤ ∑ a ∈ A.filter (fun a => ¬ (hyp a).ConsistentAtPos val p z), w a := by
    by_contra hcon
    have hcon := not_le.1 hcon
    nlinarith
  linarith

/-- The weighted sum of the maximum surpluses of finitely many infeasible hypotheses with
demand values bounded above attains its minimum over all points. -/
theorem exists_min_weighted_top [Fintype ι] (val : V → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ v, val v ≤ B) (hyp : α → Hyp ι V) (w : α → ℝ) (A : Finset α)
    (hw : ∀ a ∈ A, 0 ≤ w a) (hinf : ∀ a ∈ A, ¬ (hyp a).Feasible val) :
    ∃ p : ι → ℝ, ∀ q,
      ∑ a ∈ A, w a * (hyp a).top val p ≤ ∑ a ∈ A, w a * (hyp a).top val q := by
  have hcont : Continuous fun q : ι → ℝ => ∑ a ∈ A, w a * (hyp a).top val q :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul ((hyp a).top_continuous val))
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn
    ⟨fun _ => 0, fun i _ => ⟨by linarith, hB0⟩⟩ hcont.continuousOn
  refine ⟨p, fun q => ?_⟩
  have hc : (fun i => max (-B) (min (q i) B)) ∈ Set.univ.pi fun _ : ι => Set.Icc (-B) B :=
    fun i _ => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  exact (isMinOn_iff.1 hp _ hc).trans
    (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      ((hyp a).top_clamp_le val B hB0 hB (hinf a ha) q) (hw a ha))

open Classical in
/-- The weighted halving tree over an indexed family: ask at the point `c A` chosen for the
current set `A` of indices, keep the members that agree with the answer, `n` times. -/
noncomputable def halveW (val : V → ℝ) (hyp : α → Hyp ι V) (c : Finset α → ι → ℝ) :
    ℕ → Finset α → Strat ι Unit
  | 0, _ => .done ()
  | n + 1, A => .ask (c A)
      (fun z => halveW val hyp c n (A.filter (fun a => (hyp a).ConsistentAtPos val (c A) z)))

open Classical in
/-- The tree of depth `n + 1` asks at `c A` and continues with the tree of depth `n` on the
members that agree with the answer: the trees for increasing depth extend one another. -/
theorem halveW_succ (val : V → ℝ) (hyp : α → Hyp ι V) (c : Finset α → ι → ℝ) (n : ℕ)
    (A : Finset α) :
    halveW val hyp c (n + 1) A = .ask (c A)
      (fun z => halveW val hyp c n
        (A.filter (fun a => (hyp a).ConsistentAtPos val (c A) z))) := by
  rw [halveW]

theorem halveW_height [Fintype ι] [DecidableEq ι] (val : V → ℝ) (hyp : α → Hyp ι V)
    (c : Finset α → ι → ℝ) : ∀ n A, (halveW val hyp c n A).height ≤ n := by
  intro n
  induction n with
  | zero => intro A; simp [halveW, Strat.height]
  | succ n ih =>
    intro A
    rw [halveW]
    simp only [Strat.height]
    exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih _)

open Classical in
/-- **A member of weight `w a` is refuted within `log₂ (W / w a) + 1` queries.** If the
chosen points minimize the weighted sums, a member `a` of a set `A` of infeasible hypotheses
with `∑ b ∈ A, w b < 2 ^ n * w a` agrees with no whole branch of the tree of depth `n`. -/
theorem halveW_no_reach (val : V → ℝ) (hyp : α → Hyp ι V) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (c : Finset α → ι → ℝ)
    (hc : ∀ A : Finset α, (∀ a ∈ A, ¬ (hyp a).Feasible val) →
      ∀ q, ∑ a ∈ A, w a * (hyp a).top val (c A) ≤ ∑ a ∈ A, w a * (hyp a).top val q) :
    ∀ n (A : Finset α), (∀ a ∈ A, ¬ (hyp a).Feasible val) → ∀ a ∈ A,
      ∑ b ∈ A, w b < 2 ^ n * w a →
      ∀ r, ¬ (halveW val hyp c n A).Reaches
        (fun p z => (hyp a).ConsistentAtPos val p z) r := by
  intro n
  induction n with
  | zero =>
    intro A _ a ha hlt r _
    have h1 : w a ≤ ∑ b ∈ A, w b := Finset.single_le_sum (fun b _ => hw b) ha
    simp only [pow_zero, one_mul] at hlt
    linarith
  | succ n ih =>
    intro A hinf a ha hlt r h
    rw [halveW] at h
    cases h with
    | @ask x next z r hok rest =>
      have hhalf := weighted_halving val hyp w A (fun b _ => hw b) hinf (c A) (hc A hinf) z
      refine ih (A.filter (fun b => (hyp b).ConsistentAtPos val (c A) z))
        (fun b hb => hinf b (Finset.mem_filter.1 hb).1) a
        (Finset.mem_filter.2 ⟨ha, hok⟩) ?_ r rest
      have h2 : (2 : ℝ) ^ (n + 1) * w a = 2 * (2 ^ n * w a) := by ring
      rw [h2] at hlt
      linarith

/-- **The weighted halving trees.** Finitely many coordinates, demand values bounded above,
an indexed family of hypotheses with weights `w a ≥ 0`. There is a choice `c` of query
points such that for every depth `n` and every finite set `A` of indices the tree
`halveW val hyp c n A` has height at most `n`, and if all members of `A` are infeasible, no
member `a` of `A` with `∑ b ∈ A, w b < 2 ^ n * w a` agrees with a whole branch of it. -/
theorem weighted_halving_tree [Fintype ι] [DecidableEq ι] (val : V → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B) (hyp : α → Hyp ι V) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) :
    ∃ c : Finset α → ι → ℝ, ∀ n (A : Finset α),
      (halveW val hyp c n A).height ≤ n ∧
      ((∀ a ∈ A, ¬ (hyp a).Feasible val) → ∀ a ∈ A, ∑ b ∈ A, w b < 2 ^ n * w a →
        ∀ r, ¬ (halveW val hyp c n A).Reaches
          (fun p z => (hyp a).ConsistentAtPos val p z) r) := by
  classical
  let c : Finset α → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ =>
      ∀ q, ∑ a ∈ A, w a * (hyp a).top val p ≤ ∑ a ∈ A, w a * (hyp a).top val q
  have hc : ∀ A : Finset α, (∀ a ∈ A, ¬ (hyp a).Feasible val) →
      ∀ q, ∑ a ∈ A, w a * (hyp a).top val (c A) ≤ ∑ a ∈ A, w a * (hyp a).top val q :=
    fun A hA => Classical.epsilon_spec
      (exists_min_weighted_top val B hB0 hB hyp w A (fun a _ => hw a) hA)
  exact ⟨c, fun n A => ⟨halveW_height val hyp c n A,
    halveW_no_reach val hyp w hw c hc n A⟩⟩

/-- The same for a hypothesis `H` over another demand type that agrees only with answers
some member `a` of `A` agrees with: `H` agrees with no whole branch of the tree of depth `n`
when `∑ b ∈ A, w b < 2 ^ n * w a`. -/
theorem weighted_cover_no_reach (val : V → ℝ) (val' : V' → ℝ) (hyp : α → Hyp ι V)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (c : Finset α → ι → ℝ)
    (hc : ∀ A : Finset α, (∀ a ∈ A, ¬ (hyp a).Feasible val) →
      ∀ q, ∑ a ∈ A, w a * (hyp a).top val (c A) ≤ ∑ a ∈ A, w a * (hyp a).top val q)
    (n : ℕ) (A : Finset α) (hinf : ∀ a ∈ A, ¬ (hyp a).Feasible val) (a : α) (ha : a ∈ A)
    (hlt : ∑ b ∈ A, w b < 2 ^ n * w a) (H : Hyp ι V')
    (hcov : ∀ p z, H.ConsistentAtPos val' p z → (hyp a).ConsistentAtPos val p z) (r : Unit) :
    ¬ (halveW val hyp c n A).Reaches (fun p z => H.ConsistentAtPos val' p z) r :=
  fun h => halveW_no_reach val hyp w hw c hc n A hinf a ha hlt r (h.mono hcov)

open Classical in
/-- **Weighted halving over the normalized hypotheses.** Integer demands in `[-R, R]` on `N`
coordinates, and any weights `w x ≥ 0` on the codes of the normalized hypotheses
(`NormCode`, `normDecode` in `SPLP/NormalizedHalving.lean`). There are trees `K n` of height
at most `n` such that an infeasible hypothesis `H` whose normalized form has the code `x`
(`exists_normCode` provides one for every infeasible `H`) agrees with no whole branch of
`K n` as soon as `∑ y, w y < 2 ^ n * w x`. The tree `K n` is `halveW … n A` for one choice
of query points and the set `A` of infeasible codes, so `K (n + 1)` extends `K n`. -/
theorem weighted_normalized_refuter [Fintype ι] [DecidableEq ι] (R : ℕ)
    (w : NormCode ι R → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ K : ℕ → Strat ι Unit, (∀ n, (K n).height ≤ n) ∧
      ∀ n (H : Hyp ι (Fin (2 * R + 1))) (x : NormCode ι R) (c : ℝ), 0 ≤ c →
        ¬ (normDecode R x).Feasible (lowVal R) → (normDecode R x).S = H.S →
        (∀ s ∈ H.S, lowVal R ((normDecode R x).a s) = intVal R (H.a s) - c) →
        ∑ y, w y < 2 ^ n * w x →
        ∀ r, ¬ (K n).Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) r := by
  obtain ⟨c0, hc0⟩ := weighted_halving_tree (ι := ι) (lowVal R) R (Nat.cast_nonneg R)
    (lowVal_le R) (normDecode R) w hw
  let A : Finset (NormCode ι R) :=
    Finset.univ.filter (fun y => ¬ (normDecode R y).Feasible (lowVal R))
  refine ⟨fun n => halveW (lowVal R) (normDecode R) c0 n A, fun n => (hc0 n A).1, ?_⟩
  intro n H x c hc hinf hS ha hlt r hreach
  have hxA : x ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ x, hinf⟩
  have hsum : ∑ y ∈ A, w y ≤ ∑ y, w y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => hw y)
  exact (hc0 n A).2 (fun y hy => (Finset.mem_filter.1 hy).2) x hxA (lt_of_le_of_lt hsum hlt) r
    (hreach.mono fun p z h =>
      Hyp.consistentAtPos_of_shift_val (intVal R) (lowVal R) H (normDecode R x) hS c hc ha p z h)

end SPLP
