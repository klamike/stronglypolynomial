import Mathlib
import SPLP.Halving

/-!
# Robust halving: how accurate the query point must be

`halving` (in `SPLP/Halving.lean`) needs an exact minimizer of the summed maximum surplus
`F(p) = ∑ H ∈ A, H.top val p`. This file says what an approximate point still gives. Labels
are judged with the weak convention `Hyp.ConsistentAtPos`; members of `A` carry nonnegative
weights `w` (take `w = 1` for counts).

The right notion is the balance of the maximizing slots, not the value of `F`.

* `netMass A w lam i`: for a choice `lam H` of a probability vector on the maximizing slots of
  every member (a subgradient of `F`), the weight selected on `(i, +)` minus the weight
  selected on `(i, -)`.
* `halving_of_selection`: for every label vector `z`, twice the weight that agrees with `z` at
  `p` is at most the total weight plus `∑ i, sgn (z i) * netMass A w lam i`.
  `halving_of_balance`: if `∑ i, |netMass A w lam i| ≤ β * (total weight)`, every answer keeps
  at most the fraction `(1 + β) / 2`. So an imbalance of at most `β / N` of the weight on each
  of `N` coordinates loses `β`, and nothing else is lost.
* `card_consistent_of_unique`, `exists_label_card_eq`: at a point where every member has one
  maximizing slot the bound is an identity: twice the number agreeing with `z` equals
  `|A| + ∑ i, sgn (z i) * imbalance A σ i`, and some `z` attains `|A| + ∑ i, |imbalance A σ i|`.
  The 1-norm of the imbalance is therefore exactly what an answer can exploit.
* `sum_top_ge_of_selection`, `min_of_balanced_selection`: the selection is a subgradient; a
  selection with zero net mass on every coordinate certifies a minimizer of `F`.
* `halving_weighted`: `halving` with weights. `halving_of_near_weights`: a minimizer for
  weights `w'` with `∑ |w - w'| ≤ ζ * ∑ w` keeps at most `(1 + ζ) / 2` of the weight `w`.
  `halving_of_sample`: a minimizer for another finite set `B` keeps at most `(1 + 2γ) / 2` of
  `A` for every answer on which the agreeing fractions of `A` and `B` differ by at most `γ`.
* `value_approx_keeps_all`: closeness in value alone gives nothing: for every `α > 0` there
  are a one-element set, a point within `α` of the minimum of `F` and an answer that keeps
  the member. `halving_of_value_margin`, `halving_of_value_grid`: closeness in value works
  relative to the margin: if all surpluses are integer multiples of `g` and
  `F(p) ≤ F(q) + α * (g / 2) * |A|` for all `q`, every answer keeps at most `(1 + α) / 2`.
* `Shrinks`, `halve_no_reach_of_shrink`, `strategy_of_shrinks`, `strategy_of_shrinks_intVal`:
  a rule that picks, for every set of infeasible hypotheses, a point at which every answer
  keeps at most the fraction `ρ`, gives a tree of height `n` as soon as
  `(number of hypotheses) * ρ ^ n < 1`; for integer demands in `[-R, R]`, `R ≤ 2 ^ k`, and
  `ρ = 3/4` (imbalance at most half the weight) the height is at most `5N(k + 3) + 1`.
  `exists_shrinks_half` and `shrinks_of_balance` supply such rules.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### Weighted halving -/

open Classical in
/-- A common step: for a finite set of infeasible hypotheses there is a positive step that
lowers the maximum surplus of every member agreeing with `z` at `p` by the step, and raises
that of every other member by at most the step. -/
theorem exists_common_step (val : V → ℝ) (A : Finset (Hyp ι V))
    (hinf : ∀ H ∈ A, ¬ H.Feasible val) (p : ι → ℝ) (z : ι → Bool) :
    ∃ ε > 0, ∀ H ∈ A, H.top val (descentStep ε p z)
      ≤ H.top val p + (if H.ConsistentAtPos val p z then -ε else ε) := by
  have key : ∀ H ∈ A, ∃ e > 0, ∀ ε, 0 ≤ ε → ε ≤ e → H.ConsistentAtPos val p z →
      H.top val (descentStep ε p z) ≤ H.top val p - ε := by
    intro H hH
    by_cases hc : H.ConsistentAtPos val p z
    · obtain ⟨e, he0, he⟩ :=
        H.exists_step_decrease val p z (H.top_pos_of_infeasible val (hinf H hH) p) hc
      exact ⟨e, he0, fun ε h1 h2 _ => he ε h1 h2⟩
    · exact ⟨1, one_pos, fun _ _ _ h => absurd h hc⟩
  choose! e he0 he using key
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε > 0, ∀ H ∈ A, ε ≤ e H := by
    by_cases hA : A.Nonempty
    · obtain ⟨H₀, hH₀, hm⟩ := A.exists_min_image e hA
      exact ⟨e H₀, he0 H₀ hH₀, hm⟩
    · exact ⟨1, one_pos, fun H hH => absurd ⟨H, hH⟩ hA⟩
  refine ⟨ε, hε0, fun H hH => ?_⟩
  split_ifs with hc
  · linarith [he H hH ε hε0.le (hεle H hH) hc]
  · exact H.top_step_le val p z hε0.le

open Classical in
/-- Twice the agreeing weight minus the total weight, as one sum of signed weights. -/
theorem two_mul_sum_filter_sub (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ)
    (P : Hyp ι V → Prop) :
    2 * ∑ H ∈ A.filter P, w H - ∑ H ∈ A, w H = ∑ H ∈ A, w H * (if P H then 1 else -1) := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  split_ifs <;> ring

open Classical in
/-- **Weighted halving.** Let `p` minimize the weighted sum of the maximum surpluses of a
finite set `A` of infeasible hypotheses, with nonnegative weights. Whatever label vector is
returned at `p`, the members that agree with it carry at most half of the weight. -/
theorem halving_weighted (val : V → ℝ) (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ)
    (hw : ∀ H ∈ A, 0 ≤ w H) (hinf : ∀ H ∈ A, ¬ H.Feasible val) (p : ι → ℝ)
    (hmin : ∀ q, ∑ H ∈ A, w H * H.top val p ≤ ∑ H ∈ A, w H * H.top val q) (z : ι → Bool) :
    2 * ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H ≤ ∑ H ∈ A, w H := by
  obtain ⟨ε, hε0, hstep⟩ := exists_common_step val A hinf p z
  have h1 : ∑ H ∈ A, w H * H.top val (descentStep ε p z)
      ≤ ∑ H ∈ A, (w H * H.top val p
          - ε * (w H * (if H.ConsistentAtPos val p z then 1 else -1))) := by
    refine Finset.sum_le_sum (fun H hH => ?_)
    have h := mul_le_mul_of_nonneg_left (hstep H hH) (hw H hH)
    refine h.trans (le_of_eq ?_)
    split_ifs <;> ring
  have h2 := (hmin (descentStep ε p z)).trans h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← two_mul_sum_filter_sub] at h2
  have h3 : 0 ≤ ε * (∑ H ∈ A, w H
      - 2 * ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H) := by linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hε0
  linarith

/-! ### The balance certificate -/

/-- The net signed weight on coordinate `i` of a selection `lam` of slots: weight selected on
`(i, +)` minus weight selected on `(i, -)`. -/
noncomputable def netMass [DecidableEq ι] (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ)
    (lam : Hyp ι V → Slot ι → ℝ) (i : ι) : ℝ :=
  ∑ H ∈ A, w H * ∑ s ∈ H.S, lam H s * (if s.1 = i then sgn s.2 else 0)

theorem sum_sgn_mul_netMass [Fintype ι] [DecidableEq ι] (A : Finset (Hyp ι V))
    (w : Hyp ι V → ℝ) (lam : Hyp ι V → Slot ι → ℝ) (c : ι → ℝ) :
    ∑ i, c i * netMass A w lam i
      = ∑ H ∈ A, w H * ∑ s ∈ H.S, lam H s * (sgn s.2 * c s.1) := by
  simp only [netMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have : ∀ i, c i * (w H * (lam H s * (if s.1 = i then sgn s.2 else 0)))
      = if s.1 = i then w H * (lam H s * (sgn s.2 * c i)) else 0 := by
    intro i
    split_ifs <;> ring
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

open Classical in
/-- **Halving from a selection of maximizing slots.** Let every member of `A` have positive
maximum surplus at `p`, and let `lam H` be a probability vector on the slots of `H` supported
on slots of maximum surplus. For every label vector `z`, twice the weight of the members that
agree with `z` at `p` is at most the total weight plus `∑ i, sgn (z i) * netMass A w lam i`. -/
theorem halving_of_selection [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ) (hw : ∀ H ∈ A, 0 ≤ w H) (p : ι → ℝ)
    (hpos : ∀ H ∈ A, 0 < H.top val p) (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (z : ι → Bool) :
    2 * ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H
      ≤ ∑ H ∈ A, w H + ∑ i, sgn (z i) * netMass A w lam i := by
  rw [sum_sgn_mul_netMass]
  have hterm : ∀ H ∈ A, w H * (if H.ConsistentAtPos val p z then 1 else -1)
      ≤ w H * ∑ s ∈ H.S, lam H s * (sgn s.2 * sgn (z s.1)) := by
    intro H hH
    refine mul_le_mul_of_nonneg_left ?_ (hw H hH)
    split_ifs with hc
    · rw [← hlam1 H hH]
      refine le_of_eq (Finset.sum_congr rfl (fun s hs => ?_))
      by_cases h0 : lam H s = 0
      · simp [h0]
      · have htop := hsupp H hH s hs h0
        have hz : z s.1 = s.2 := hc s hs
          (fun u hu => by rw [htop]; exact H.surplus_le_top val p hu)
          (by rw [htop]; exact hpos H hH)
        rw [sgn_mul_sgn_ite]
        simp [hz]
    · have : ∑ s ∈ H.S, lam H s * (-1) ≤ ∑ s ∈ H.S, lam H s * (sgn s.2 * sgn (z s.1)) := by
        refine Finset.sum_le_sum (fun s hs => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hlam0 H hH s hs)
        rw [sgn_mul_sgn_ite]
        split_ifs <;> norm_num
      rw [← Finset.sum_mul, hlam1 H hH] at this
      linarith
  have h := Finset.sum_le_sum hterm
  rw [← two_mul_sum_filter_sub] at h
  linarith

open Classical in
/-- **Robust halving, balance form.** If the net selected weight on the coordinates has
1-norm at most `β` times the total weight, every answer at `p` keeps at most the fraction
`(1 + β) / 2` of the weight. -/
theorem halving_of_balance [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ) (hw : ∀ H ∈ A, 0 ≤ w H) (p : ι → ℝ)
    (hpos : ∀ H ∈ A, 0 < H.top val p) (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (β : ℝ) (hbal : ∑ i, |netMass A w lam i| ≤ β * ∑ H ∈ A, w H) (z : ι → Bool) :
    2 * ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H
      ≤ (1 + β) * ∑ H ∈ A, w H := by
  have h := halving_of_selection val A w hw p hpos lam hlam0 hlam1 hsupp z
  have h2 : ∑ i, sgn (z i) * netMass A w lam i ≤ ∑ i, |netMass A w lam i| := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc sgn (z i) * netMass A w lam i ≤ |sgn (z i) * netMass A w lam i| := le_abs_self _
      _ = |netMass A w lam i| := by rw [abs_mul, abs_sgn, one_mul]
  linarith

open Classical in
/-- `halving_of_balance` for counts and infeasible hypotheses: if the net number of selected
slots has 1-norm at most `β |A|`, every answer keeps at most `(1 + β) / 2` of `A`. -/
theorem halving_of_balance_card [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (hinf : ∀ H ∈ A, ¬ H.Feasible val) (p : ι → ℝ)
    (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (β : ℝ) (hbal : ∑ i, |netMass A (fun _ => 1) lam i| ≤ β * A.card) (z : ι → Bool) :
    2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) ≤ (1 + β) * A.card := by
  have h := halving_of_balance val A (fun _ => 1) (fun _ _ => zero_le_one) p
    (fun H hH => H.top_pos_of_infeasible val (hinf H hH) p) lam hlam0 hlam1 hsupp β
    (by simpa using hbal) z
  simpa using h

/-! ### The selection is a subgradient -/

/-- **Subgradient inequality.** For a selection `lam` of maximizing slots at `p`, the weighted
sum of maximum surpluses at any `q` is at least its value at `p` minus
`∑ i, netMass A w lam i * (q i - p i)`. -/
theorem sum_top_ge_of_selection [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ) (hw : ∀ H ∈ A, 0 ≤ w H) (p : ι → ℝ)
    (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (q : ι → ℝ) :
    ∑ H ∈ A, w H * H.top val p - ∑ i, (q i - p i) * netMass A w lam i
      ≤ ∑ H ∈ A, w H * H.top val q := by
  rw [sum_sgn_mul_netMass, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun H hH => ?_)
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw H hH)
  have hp : H.top val p = ∑ s ∈ H.S, lam H s * H.surplus val p s := by
    rw [← one_mul (H.top val p), ← hlam1 H hH, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    by_cases h0 : lam H s = 0
    · simp [h0]
    · rw [hsupp H hH s hs h0]
  have hq : ∑ s ∈ H.S, lam H s * H.surplus val q s ≤ H.top val q := by
    calc ∑ s ∈ H.S, lam H s * H.surplus val q s
        ≤ ∑ s ∈ H.S, lam H s * H.top val q :=
          Finset.sum_le_sum (fun s hs =>
            mul_le_mul_of_nonneg_left (H.surplus_le_top val q hs) (hlam0 H hH s hs))
      _ = H.top val q := by rw [← Finset.sum_mul, hlam1 H hH, one_mul]
  have hdiff : ∑ s ∈ H.S, lam H s * H.surplus val p s
      - ∑ s ∈ H.S, lam H s * (sgn s.2 * (q s.1 - p s.1))
      = ∑ s ∈ H.S, lam H s * H.surplus val q s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Hyp.surplus, sp]
    ring
  rw [hp, hdiff]
  exact hq

/-- **A balanced selection certifies a minimizer.** If some selection of maximizing slots at
`p` has zero net weight on every coordinate, `p` minimizes the weighted sum of the maximum
surpluses. -/
theorem min_of_balanced_selection [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (w : Hyp ι V → ℝ) (hw : ∀ H ∈ A, 0 ≤ w H) (p : ι → ℝ)
    (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (hbal : ∀ i, netMass A w lam i = 0) (q : ι → ℝ) :
    ∑ H ∈ A, w H * H.top val p ≤ ∑ H ∈ A, w H * H.top val q := by
  have h := sum_top_ge_of_selection val A w hw p lam hlam0 hlam1 hsupp q
  simpa [hbal] using h

/-! ### Points without ties: the bound is an identity -/

/-- The signed count of maximizing slots on coordinate `i`, for a choice `σ` of one slot per
hypothesis. -/
noncomputable def imbalance [DecidableEq ι] (A : Finset (Hyp ι V)) (σ : Hyp ι V → Slot ι)
    (i : ι) : ℝ :=
  ∑ H ∈ A, if (σ H).1 = i then sgn (σ H).2 else 0

open Classical in
/-- The imbalance is the number of members whose slot is `(i, +)` minus the number whose slot
is `(i, -)`. -/
theorem imbalance_eq_card_sub [DecidableEq ι] (A : Finset (Hyp ι V)) (σ : Hyp ι V → Slot ι)
    (i : ι) :
    imbalance A σ i = ((A.filter (fun H => σ H = (i, true))).card : ℝ)
      - ((A.filter (fun H => σ H = (i, false))).card : ℝ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [imbalance, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rcases hσ : σ H with ⟨j, b⟩
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [sgn]
  · simp [hj]

open Classical in
/-- **Exact count at a point without ties.** If every member of `A` has positive maximum
surplus at `p`, attained at the single slot `σ H`, then for every label vector `z` twice the
number of members agreeing with `z` equals `|A| + ∑ i, sgn (z i) * imbalance A σ i`. -/
theorem card_consistent_of_unique [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (p : ι → ℝ) (hpos : ∀ H ∈ A, 0 < H.top val p)
    (σ : Hyp ι V → Slot ι) (hσ : ∀ H ∈ A, σ H ∈ H.S)
    (huniq : ∀ H ∈ A, ∀ s ∈ H.S, s ≠ σ H → H.surplus val p s < H.surplus val p (σ H))
    (z : ι → Bool) :
    2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      = A.card + ∑ i, sgn (z i) * imbalance A σ i := by
  have hiff : ∀ H ∈ A, (H.ConsistentAtPos val p z ↔ z (σ H).1 = (σ H).2) := by
    intro H hH
    have hmax : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p (σ H) := by
      intro u hu
      by_cases hu' : u = σ H
      · rw [hu']
      · exact (huniq H hH u hu hu').le
    constructor
    · intro hc
      exact hc (σ H) (hσ H hH) hmax (lt_of_lt_of_le (hpos H hH) (Hyp.top_le hmax))
    · intro hz s hs hsmax _
      by_cases hs' : s = σ H
      · rw [hs']; exact hz
      · exact absurd (hsmax (σ H) (hσ H hH)) (not_le.2 (huniq H hH s hs hs'))
  have hsum : ∑ i, sgn (z i) * imbalance A σ i
      = ∑ H ∈ A, sgn (z (σ H).1) * sgn (σ H).2 := by
    simp only [imbalance, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    have : ∀ i, sgn (z i) * (if (σ H).1 = i then sgn (σ H).2 else 0)
        = if (σ H).1 = i then sgn (z i) * sgn (σ H).2 else 0 := by
      intro i
      split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcard : ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      = ∑ H ∈ A, if z (σ H).1 = (σ H).2 then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun H hH => ?_)
    simp only [hiff H hH]
  have hA : (A.card : ℝ) = ∑ _H ∈ A, (1 : ℝ) := by simp
  rw [hsum, hcard, hA, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [sgn_mul_sgn_ite]
  split_ifs <;> norm_num

open Classical in
/-- **The 1-norm of the imbalance is attained.** At a point without ties some label vector is
agreed with by exactly `(|A| + ∑ i, |imbalance A σ i|) / 2` members. -/
theorem exists_label_card_eq [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (p : ι → ℝ) (hpos : ∀ H ∈ A, 0 < H.top val p)
    (σ : Hyp ι V → Slot ι) (hσ : ∀ H ∈ A, σ H ∈ H.S)
    (huniq : ∀ H ∈ A, ∀ s ∈ H.S, s ≠ σ H → H.surplus val p s < H.surplus val p (σ H)) :
    ∃ z : ι → Bool, 2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      = A.card + ∑ i, |imbalance A σ i| := by
  refine ⟨fun i => decide (0 ≤ imbalance A σ i), ?_⟩
  rw [card_consistent_of_unique val A p hpos σ hσ huniq]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : 0 ≤ imbalance A σ i
  · simp [sgn, h, abs_of_nonneg h]
  · simp [sgn, h, abs_of_neg (not_le.1 h)]

/-! ### Other weights, other sets -/

open Classical in
/-- **Robust halving, weight form.** If `p` minimizes the sum weighted by `w'` and the
weights `w` differ from `w'` by at most `ζ` times the total of `w` in 1-norm, every answer at
`p` keeps at most the fraction `(1 + ζ) / 2` of the weight `w`. -/
theorem halving_of_near_weights (val : V → ℝ) (A : Finset (Hyp ι V)) (w w' : Hyp ι V → ℝ)
    (hw' : ∀ H ∈ A, 0 ≤ w' H) (hinf : ∀ H ∈ A, ¬ H.Feasible val) (p : ι → ℝ)
    (hmin : ∀ q, ∑ H ∈ A, w' H * H.top val p ≤ ∑ H ∈ A, w' H * H.top val q)
    (ζ : ℝ) (hζ : ∑ H ∈ A, |w H - w' H| ≤ ζ * ∑ H ∈ A, w H) (z : ι → Bool) :
    2 * ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H
      ≤ (1 + ζ) * ∑ H ∈ A, w H := by
  have h := halving_weighted val A w' hw' hinf p hmin z
  have e1 := two_mul_sum_filter_sub A w (fun H => H.ConsistentAtPos val p z)
  have e2 := two_mul_sum_filter_sub A w' (fun H => H.ConsistentAtPos val p z)
  have hle : ∑ H ∈ A, w H * (if H.ConsistentAtPos val p z then 1 else -1)
      ≤ ∑ H ∈ A, (w' H * (if H.ConsistentAtPos val p z then 1 else -1) + |w H - w' H|) := by
    refine Finset.sum_le_sum (fun H _ => ?_)
    have h1 := le_abs_self (w H - w' H)
    have h2 := neg_abs_le (w H - w' H)
    split_ifs <;> linarith
  rw [Finset.sum_add_distrib] at hle
  linarith

open Classical in
/-- **Robust halving, sample form.** Let `p` minimize the sum over a nonempty finite set `B`
of infeasible hypotheses. For a label vector `z` on which the fraction of `A` agreeing with
`z` exceeds the fraction of `B` agreeing with `z` by at most `γ`, at most the fraction
`(1 + 2γ) / 2` of `A` agrees with `z`. -/
theorem halving_of_sample (val : V → ℝ) (A B : Finset (Hyp ι V))
    (hinf : ∀ H ∈ B, ¬ H.Feasible val) (hB : B.Nonempty) (p : ι → ℝ)
    (hmin : ∀ q, ∑ H ∈ B, H.top val p ≤ ∑ H ∈ B, H.top val q) (z : ι → Bool) (γ : ℝ)
    (hrep : ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) * B.card
      ≤ ((B.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) * A.card
        + γ * A.card * B.card) :
    2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) ≤ (1 + 2 * γ) * A.card := by
  have h := halving val B hinf p hmin z
  have h' : (2 * (B.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast h
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h3 : (2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)) * B.card
      ≤ ((1 + 2 * γ) * A.card) * B.card := by nlinarith
  exact le_of_mul_le_mul_right h3 hBpos

/-! ### Closeness in value -/

/-- The hypothesis on one coordinate with the demands `x ≥ 1` and `x ≤ 0`. -/
def pinHyp : Hyp Unit Bool where
  S := {((), true), ((), false)}
  ne := ⟨((), true), by simp⟩
  a := fun s => s.2

/-- Demand values for `pinHyp`: `1` on the slot `+`, `0` on the slot `-`. -/
def pinVal : Bool → ℝ := fun b => if b then 1 else 0

theorem pinHyp_top (p : Unit → ℝ) : pinHyp.top pinVal p = max (1 - p ()) (p ()) := by
  have h1 : pinHyp.surplus pinVal p ((), true) = 1 - p () := by
    simp [Hyp.surplus, sp, sgn, pinHyp, pinVal]
  have h2 : pinHyp.surplus pinVal p ((), false) = p () := by
    simp [Hyp.surplus, sp, sgn, pinHyp, pinVal]
  refine le_antisymm (Hyp.top_le ?_) (max_le ?_ ?_)
  · intro s hs
    simp only [pinHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [h1]; exact le_max_left _ _
    · rw [h2]; exact le_max_right _ _
  · rw [← h1]; exact pinHyp.surplus_le_top pinVal p (by simp [pinHyp])
  · rw [← h2]; exact pinHyp.surplus_le_top pinVal p (by simp [pinHyp])

theorem pinHyp_infeasible : ¬ pinHyp.Feasible pinVal := by
  intro h
  have := h () (by simp [pinHyp]) (by simp [pinHyp])
  simp [pinHyp, pinVal] at this
  linarith

/-- **Closeness in value alone gives nothing.** For every `α > 0` there are a set `A` with one
infeasible hypothesis, a point whose sum of maximum surpluses is within `α |A|` of the value
at every other point, and a label vector with which every member of `A` agrees there. -/
theorem value_approx_keeps_all (α : ℝ) (hα : 0 < α) :
    ∃ (A : Finset (Hyp Unit Bool)) (p : Unit → ℝ) (z : Unit → Bool),
      A.card = 1 ∧ (∀ H ∈ A, ¬ H.Feasible pinVal) ∧
      (∀ q, ∑ H ∈ A, H.top pinVal p ≤ ∑ H ∈ A, H.top pinVal q + α * A.card) ∧
      ∀ H ∈ A, H.ConsistentAtPos pinVal p z := by
  refine ⟨{pinHyp}, fun _ => 1 / 2 + α, fun _ => false, by simp, ?_, ?_, ?_⟩
  · intro H hH
    rw [Finset.mem_singleton.1 hH]
    exact pinHyp_infeasible
  · intro q
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one,
      pinHyp_top]
    have h1 : max (1 - (1 / 2 + α)) (1 / 2 + α) = 1 / 2 + α := max_eq_right (by linarith)
    rw [h1]
    rcases le_total (q ()) (1 / 2) with h | h
    · have := le_max_left (1 - q ()) (q ())
      linarith
    · have := le_max_right (1 - q ()) (q ())
      linarith
  · intro H hH
    rw [Finset.mem_singleton.1 hH]
    rintro ⟨⟨⟩, b⟩ hs hmax _
    cases b
    · rfl
    · exfalso
      have h := hmax ((), false) (by simp [pinHyp])
      simp [Hyp.surplus, sp, sgn, pinHyp, pinVal] at h
      linarith

/-- Agreement with a margin: every slot whose label differs from its sign lies at least `G`
below the maximum surplus. -/
def Hyp.AgreesWithMargin (val : V → ℝ) (H : Hyp ι V) (G : ℝ) (p : ι → ℝ) (z : ι → Bool) :
    Prop :=
  ∀ s ∈ H.S, z s.1 ≠ s.2 → H.surplus val p s + G ≤ H.top val p

/-- A step of half the margin lowers the maximum surplus by the step. -/
theorem Hyp.AgreesWithMargin.top_step {val : V → ℝ} {H : Hyp ι V} {ε : ℝ} {p : ι → ℝ}
    {z : ι → Bool} (h : H.AgreesWithMargin val (2 * ε) p z) :
    H.top val (descentStep ε p z) ≤ H.top val p - ε := by
  refine Hyp.top_le (fun s hs => ?_)
  rw [surplus_descentStep]
  by_cases hz : z s.1 = s.2
  · simp only [hz, ↓reduceIte]; linarith [H.surplus_le_top val p hs]
  · simp only [hz, ↓reduceIte]; linarith [h s hs hz]

/-- **On a grid, agreement has a margin.** If all surpluses of `H` at `p` are integer
multiples of `g > 0`, the maximum surplus is positive and `H` agrees with `z` at `p`, then
`H` agrees with margin `g`. -/
theorem Hyp.agreesWithMargin_of_grid {val : V → ℝ} {H : Hyp ι V} {g : ℝ} (hg : 0 < g)
    {p : ι → ℝ} {z : ι → Bool} (hgrid : ∀ s ∈ H.S, ∃ n : ℤ, H.surplus val p s = n * g)
    (hpos : 0 < H.top val p) (hc : H.ConsistentAtPos val p z) :
    H.AgreesWithMargin val g p z := by
  intro s hs hz
  obtain ⟨t, ht, htop⟩ := Finset.exists_mem_eq_sup' H.ne (fun s => H.surplus val p s)
  have htop' : H.top val p = H.surplus val p t := htop
  obtain ⟨r, hr, -, -, habove⟩ := Hyp.exists_right_above_wrong hc ⟨t, ht, by linarith⟩
  have hlt : H.surplus val p s < H.top val p :=
    (habove s hs hz).trans_le (H.surplus_le_top val p hr)
  obtain ⟨m, hm⟩ := hgrid s hs
  obtain ⟨n, hn⟩ := hgrid t ht
  rw [htop', hm, hn] at hlt ⊢
  have hmn : m < n := by
    by_contra hcon
    have : (n : ℝ) ≤ m := by exact_mod_cast not_lt.1 hcon
    nlinarith
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  nlinarith

open Classical in
/-- **Robust halving, value form.** If the sum of the maximum surpluses at `p` exceeds its
value one step of size `ε` along the labels `z` by at most `α ε |A|`, at most the fraction
`(1 + α) / 2` of `A` agrees with `z` at `p` with margin `2 ε`. -/
theorem halving_of_value_margin (val : V → ℝ) (A : Finset (Hyp ι V)) (p : ι → ℝ)
    (z : ι → Bool) (ε α : ℝ) (hε : 0 < ε)
    (hval : ∑ H ∈ A, H.top val p
      ≤ ∑ H ∈ A, H.top val (descentStep ε p z) + α * ε * A.card) :
    2 * ((A.filter (fun H => H.AgreesWithMargin val (2 * ε) p z)).card : ℝ)
      ≤ (1 + α) * A.card := by
  have hterm : ∀ H ∈ A, H.top val (descentStep ε p z)
      ≤ H.top val p - ε * (if H.AgreesWithMargin val (2 * ε) p z then 1 else -1) := by
    intro H _
    split_ifs with hc
    · linarith [hc.top_step]
    · linarith [H.top_step_le val p z hε.le]
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have e := two_mul_sum_filter_sub A (fun _ => (1 : ℝ))
    (fun H => H.AgreesWithMargin val (2 * ε) p z)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at e
  rw [← e] at h1
  have h3 : ε * (2 * ((A.filter (fun H => H.AgreesWithMargin val (2 * ε) p z)).card : ℝ)
      - A.card) ≤ ε * (α * A.card) := by linarith
  have h4 := le_of_mul_le_mul_left h3 hε
  linarith

open Classical in
/-- **Robust halving on a grid.** Let all surpluses of the members of `A` at `p` be integer
multiples of `g > 0`, and let the sum of the maximum surpluses at `p` be within
`α (g / 2) |A|` of its value at every point. Then every answer at `p` keeps at most the
fraction `(1 + α) / 2` of `A`. -/
theorem halving_of_value_grid (val : V → ℝ) (A : Finset (Hyp ι V))
    (hinf : ∀ H ∈ A, ¬ H.Feasible val) (p : ι → ℝ) (g α : ℝ) (hg : 0 < g)
    (hgrid : ∀ H ∈ A, ∀ s ∈ H.S, ∃ n : ℤ, H.surplus val p s = n * g)
    (hval : ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q + α * (g / 2) * A.card)
    (z : ι → Bool) :
    2 * ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) ≤ (1 + α) * A.card := by
  have h := halving_of_value_margin val A p z (g / 2) α (by linarith)
    (hval (descentStep (g / 2) p z))
  have hsub : A.filter (fun H => H.ConsistentAtPos val p z)
      ⊆ A.filter (fun H => H.AgreesWithMargin val (2 * (g / 2)) p z) := by
    intro H hH
    rw [Finset.mem_filter] at hH ⊢
    refine ⟨hH.1, ?_⟩
    have : 2 * (g / 2) = g := by ring
    rw [this]
    exact Hyp.agreesWithMargin_of_grid hg (hgrid H hH.1)
      (H.top_pos_of_infeasible val (hinf H hH.1) p) hH.2
  have hcard : ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      ≤ ((A.filter (fun H => H.AgreesWithMargin val (2 * (g / 2)) p z)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end SPLP
