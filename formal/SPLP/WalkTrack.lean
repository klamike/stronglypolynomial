import Mathlib
import SPLP.WalkFrom

/-!
# Tracking a sequence of hypotheses with the half-step walk ("parametric")

Everything in this file is a statement in the **abstract query model** of the library
(hypotheses, queries, labels consistent in the weak sense `Hyp.ConsistentAtPos`). Nothing is
said about the cost of producing a label, and nothing about any parametric linear program: a
"parametric family" is modelled as a sequence of hypotheses `H 0, H 1, …, H T` on the same
coordinates and value type, with integer demands.

The walk is one half-step run `halfRun z p₀` from an integral point `p₀`. It is cut into
stages: stage `t` consists of `2 * b t` half-steps, during which the labels are assumed
consistent with `H t`. "Continue from the point reached" is literal: the run is not restarted
(`halfRun_add` in `SPLP/WalkFrom.lean`). Stage `t` occupies the steps
`stageStart b t ≤ m < stageStart b (t + 1)`, where `stageStart b t = 2 * (b 0 + … + b (t-1))`.

## What is proved

* `track_meets_at` (weakest hypothesis): if the surpluses of `H 0` at `p₀` are at most `b 0`,
  and for each `t < T` the surpluses of `H (t + 1)` **at the point where stage `t` ended** are at
  most `b (t + 1)` provided that point meets `H t`, then for every `t ≤ T` the point at the end
  of stage `t` meets every demand of `H t`.
* `track_meets`: the same with the hypothesis on `H (t + 1)` stated without the run, for all
  integral points that meet `H t` and lie within `b 0 + … + b t` of `p₀` in every coordinate.
* `track_demand_increase`: the form with `B₀` and `Δ t`. `B₀` bounds the surpluses of `H 0` at
  `p₀`; on the slots shared by `H t` and `H (t + 1)` no demand increases by more than `Δ t`;
  every slot of `H (t + 1)` that is not a slot of `H t` has surplus at most `Δ t` at the integral
  points that meet `H t` and lie within `B₀ + Δ 0 + … + Δ (t-1)` of `p₀`. Then after
  `trackEnd B₀ Δ t = 2 * (B₀ + Δ 0 + … + Δ (t-1))` half-steps the point meets every demand of
  `H t`, for every `t ≤ T`. The total number of queries is `2 * (B₀ + Δ 0 + … + Δ (T-1))`.
  The hypotheses are one-sided: demands that decrease, and slots that disappear, cost
  nothing, and a stage with `Δ t = 0` has no steps.
* `track_dist_le`: at the end of stage `t` each price is within `B₀ + Δ 0 + … + Δ (t-1)` of
  its starting value, whatever the labels. `stageStart_int`: every stage boundary is an
  integral point, whatever the labels (each stage has an even number of half-steps); this is
  what lets the next stage start.
* `track_demand_increase_witness`: the hypotheses of `track_demand_increase` hold for the
  demands `x ≥ a t` on one coordinate, for every integer sequence with `a 0 ≤ B₀` and
  `a (t + 1) ≤ a t + Δ t`, with the labels `+`. `track_new_slot_witness`: a slot that appears
  and satisfies `hnew`, and would not without the restriction to points near the start.

## Stopping a stage early

The budgets `b t` are upper bounds: a stage may be given more than it needs. A stage cannot be
cut short on the evidence of the labels, because the labels do not show whether the demands
are met (`walk_no_early_stop` in `SPLP/WalkFrom.lean`: the answers `+, +, …` are consistent
with `x ≥ a` for every `a`), and after the demands are met only the even steps are safe
(`walkFrom_later_fails`). What is true is `track_meets_at` itself: its stage lengths `2 * b t`
are arbitrary, and it needs only that the point where the previous stage ended, if it meets
`H t`, has surpluses at most `b (t + 1)` for `H (t + 1)`. So a stage may end at any even step
at which the demands are known to be met by some other means.
-/

namespace SPLP

variable {ι V : Type*}

/-! ### Stages -/

/-- The step at which stage `t` starts: twice the sum of the budgets of the earlier stages.
Stage `t` ends at `stageStart b (t + 1)`. -/
def stageStart (b : ℕ → ℕ) (t : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range t, b j

theorem stageStart_zero (b : ℕ → ℕ) : stageStart b 0 = 0 := by simp [stageStart]

theorem stageStart_succ (b : ℕ → ℕ) (t : ℕ) :
    stageStart b (t + 1) = stageStart b t + 2 * b t := by
  simp [stageStart, Finset.sum_range_succ, mul_add]

theorem stageStart_even (b : ℕ → ℕ) (t : ℕ) : Even (stageStart b t) := even_two_mul _

/-- **Stage boundaries are integral.** From an integral starting point, the point at the start
of every stage is integral, whatever the labels. -/
theorem stageStart_int (b : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (t : ℕ) (i : ι) :
    ∃ k : ℤ, halfRun z p₀ (stageStart b t) i = k :=
  halfRun_even_int z p₀ hp _ (stageStart_even b t) i

/-- At the start of stage `t` each price is within the sum of the earlier budgets of its
starting value, whatever the labels. -/
theorem stageStart_dist_le (b : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (t : ℕ) (i : ι) :
    |halfRun z p₀ (stageStart b t) i - p₀ i| ≤ ((∑ j ∈ Finset.range t, b j : ℕ) : ℝ) := by
  have h := halfRun_dist_le z p₀ (stageStart b t) i
  have h2 : ((stageStart b t : ℕ) : ℝ) = 2 * ((∑ j ∈ Finset.range t, b j : ℕ) : ℝ) := by
    simp [stageStart]
  rw [h2] at h
  linarith

/-- One stage: from the integral point reached at an even step `N`, at which the surpluses of
`K` are at most `B`, `2B` further half-steps with labels consistent with `K` reach a point that
meets every demand of `K`. -/
theorem stage_meets {val : V → ℝ} (hval : ∀ v, ∃ n : ℤ, val v = n) (K : Hyp ι V)
    (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (N : ℕ) (hN : Even N)
    (B : ℕ) (hB : ∀ s ∈ K.S, K.surplus val (halfRun z p₀ N) s ≤ B)
    (hcons : ∀ m, N ≤ m → m < N + 2 * B → K.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ s ∈ K.S, K.surplus val (halfRun z p₀ (N + 2 * B)) s ≤ 0 := by
  have hint : K.IntAt val (halfRun z p₀ N) :=
    K.intAt_of_int val _ hval (halfRun_even_int z p₀ hp N hN)
  rw [halfRun_add]
  refine walkFrom_meets (fun k => z (N + k)) (halfRun z p₀ N) hint B hB (fun m hm => ?_)
  rw [← halfRun_add]
  exact hcons (N + m) (Nat.le_add_right N m) (by omega)

/-! ### Tracking -/

/-- **Tracking, weakest hypothesis.** Integer demands (`hval`), an integral start `p₀`, a
sequence of hypotheses `H 0, …, H T` and budgets `b 0, …, b T`. Assume: the surpluses of `H 0`
at `p₀` are at most `b 0`; for `t < T`, if the point at the end of stage `t` meets `H t`, then
the surpluses of `H (t + 1)` at that point are at most `b (t + 1)`; and during stage `t ≤ T`
(the steps `stageStart b t ≤ m < stageStart b (t + 1)`) the labels are consistent with `H t`
in the weak sense. Then for every `t ≤ T` the point at the end of stage `t` meets every demand
of `H t`. Abstract query model; nothing about the cost of a label. -/
theorem track_meets_at {val : V → ℝ} (hval : ∀ v, ∃ n : ℤ, val v = n) (H : ℕ → Hyp ι V)
    (b : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (h0 : ∀ s ∈ (H 0).S, (H 0).surplus val p₀ s ≤ b 0)
    (hstep : ∀ t, t < T →
      (∀ s ∈ (H t).S, (H t).surplus val (halfRun z p₀ (stageStart b (t + 1))) s ≤ 0) →
      ∀ s ∈ (H (t + 1)).S,
        (H (t + 1)).surplus val (halfRun z p₀ (stageStart b (t + 1))) s ≤ b (t + 1))
    (hcons : ∀ t, t ≤ T → ∀ m, stageStart b t ≤ m → m < stageStart b (t + 1) →
      (H t).ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ s ∈ (H t).S,
      (H t).surplus val (halfRun z p₀ (stageStart b (t + 1))) s ≤ 0 := by
  intro t
  induction t with
  | zero =>
    intro hT
    rw [stageStart_succ]
    refine stage_meets hval (H 0) z p₀ hp _ (stageStart_even b 0) (b 0) ?_ (fun m h1 h2 => ?_)
    · rw [stageStart_zero]
      exact h0
    · exact hcons 0 hT m h1 (by rw [stageStart_succ]; exact h2)
  | succ t ih =>
    intro hT
    have hprev := ih (Nat.le_of_succ_le hT)
    rw [stageStart_succ b (t + 1)]
    exact stage_meets hval (H (t + 1)) z p₀ hp _ (stageStart_even b (t + 1)) (b (t + 1))
      (hstep t hT hprev)
      (fun m h1 h2 => hcons (t + 1) hT m h1 (by rw [stageStart_succ b (t + 1)]; exact h2))

/-- **Tracking, hypothesis on points.** As `track_meets_at`, with the hypothesis on
`H (t + 1)` stated without reference to the run: at every integral point `x` that lies within
`b 0 + … + b t` of `p₀` in every coordinate and meets every demand of `H t`, the surpluses of
`H (t + 1)` are at most `b (t + 1)`. -/
theorem track_meets {val : V → ℝ} (hval : ∀ v, ∃ n : ℤ, val v = n) (H : ℕ → Hyp ι V)
    (b : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (h0 : ∀ s ∈ (H 0).S, (H 0).surplus val p₀ s ≤ b 0)
    (hstep : ∀ t, t < T → ∀ x : ι → ℝ, (∀ i, ∃ n : ℤ, x i = n) →
      (∀ i, |x i - p₀ i| ≤ ((∑ j ∈ Finset.range (t + 1), b j : ℕ) : ℝ)) →
      (∀ s ∈ (H t).S, (H t).surplus val x s ≤ 0) →
      ∀ s ∈ (H (t + 1)).S, (H (t + 1)).surplus val x s ≤ b (t + 1))
    (hcons : ∀ t, t ≤ T → ∀ m, stageStart b t ≤ m → m < stageStart b (t + 1) →
      (H t).ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ s ∈ (H t).S,
      (H t).surplus val (halfRun z p₀ (stageStart b (t + 1))) s ≤ 0 :=
  track_meets_at hval H b z p₀ hp T h0
    (fun t ht hmeet => hstep t ht _ (stageStart_int b z p₀ hp (t + 1))
      (stageStart_dist_le b z p₀ (t + 1)) hmeet)
    hcons

/-! ### The form with `B₀` and `Δ` -/

/-- The budgets `B₀, Δ 0, Δ 1, …`. -/
def trackBudget (B₀ : ℕ) (Δ : ℕ → ℕ) : ℕ → ℕ
  | 0 => B₀
  | t + 1 => Δ t

/-- The step at which stage `t` ends when stage `0` has `2 * B₀` half-steps and stage `j + 1`
has `2 * Δ j`: the number of queries made up to the end of stage `t`. -/
def trackEnd (B₀ : ℕ) (Δ : ℕ → ℕ) (t : ℕ) : ℕ := 2 * (B₀ + ∑ j ∈ Finset.range t, Δ j)

theorem sum_trackBudget (B₀ : ℕ) (Δ : ℕ → ℕ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), trackBudget B₀ Δ j = B₀ + ∑ j ∈ Finset.range t, Δ j := by
  rw [Finset.sum_range_succ', add_comm]
  rfl

theorem stageStart_trackBudget (B₀ : ℕ) (Δ : ℕ → ℕ) (t : ℕ) :
    stageStart (trackBudget B₀ Δ) (t + 1) = trackEnd B₀ Δ t := by
  simp only [stageStart, trackEnd, sum_trackBudget]

theorem trackEnd_zero (B₀ : ℕ) (Δ : ℕ → ℕ) : trackEnd B₀ Δ 0 = 2 * B₀ := by simp [trackEnd]

theorem trackEnd_succ (B₀ : ℕ) (Δ : ℕ → ℕ) (t : ℕ) :
    trackEnd B₀ Δ (t + 1) = trackEnd B₀ Δ t + 2 * Δ t := by
  simp only [trackEnd, Finset.sum_range_succ]
  ring

/-- **Tracking along a path of hypotheses.** Integer demands (`hval`), an integral start `p₀`,
hypotheses `H 0, …, H T`, numbers `B₀` and `Δ 0, …, Δ (T-1)`. Assume:

* every surplus of `H 0` at `p₀` is at most `B₀`;
* for `t < T`, every slot shared by `H t` and `H (t + 1)` has a demand in `H (t + 1)` at most
  `Δ t` above its demand in `H t` (`hshare`; decreases are unrestricted);
* for `t < T`, every slot of `H (t + 1)` that is not a slot of `H t` has surplus at most `Δ t`
  at every integral point that lies within `B₀ + Δ 0 + … + Δ (t-1)` of `p₀` in every coordinate
  and meets every demand of `H t` (`hnew`);
* the labels are consistent in the weak sense with `H 0` at the steps before `2 * B₀` and with
  `H (t + 1)` at the steps `trackEnd B₀ Δ t ≤ m < trackEnd B₀ Δ (t + 1)`.

Then for every `t ≤ T` the point of the half-step run from `p₀` at step
`trackEnd B₀ Δ t = 2 * (B₀ + Δ 0 + … + Δ (t-1))` meets every demand of `H t`. Stage `t + 1`
uses `2 * Δ t` queries; the total is `2 * (B₀ + Δ 0 + … + Δ (T-1))`. Abstract query model;
nothing about the cost of a label. -/
theorem track_demand_increase {val : V → ℝ} (hval : ∀ v, ∃ n : ℤ, val v = n)
    (H : ℕ → Hyp ι V) (B₀ : ℕ) (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (h0 : ∀ s ∈ (H 0).S, (H 0).surplus val p₀ s ≤ B₀)
    (hshare : ∀ t, t < T → ∀ s ∈ (H (t + 1)).S, s ∈ (H t).S →
      val ((H (t + 1)).a s) ≤ val ((H t).a s) + Δ t)
    (hnew : ∀ t, t < T → ∀ s ∈ (H (t + 1)).S, s ∉ (H t).S →
      ∀ x : ι → ℝ, (∀ i, ∃ n : ℤ, x i = n) →
        (∀ i, |x i - p₀ i| ≤ ((B₀ + ∑ j ∈ Finset.range t, Δ j : ℕ) : ℝ)) →
        (∀ u ∈ (H t).S, (H t).surplus val x u ≤ 0) →
        (H (t + 1)).surplus val x s ≤ Δ t)
    (hcons0 : ∀ m, m < 2 * B₀ → (H 0).ConsistentAtPos val (halfRun z p₀ m) (z m))
    (hcons : ∀ t, t < T → ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
      (H (t + 1)).ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ s ∈ (H t).S,
      (H t).surplus val (halfRun z p₀ (trackEnd B₀ Δ t)) s ≤ 0 := by
  intro t ht
  rw [← stageStart_trackBudget]
  refine track_meets hval H (trackBudget B₀ Δ) z p₀ hp T h0 ?_ ?_ t ht
  · intro t ht x hx hdist hmeet s hs
    rw [sum_trackBudget] at hdist
    show (H (t + 1)).surplus val x s ≤ (Δ t : ℝ)
    by_cases hmem : s ∈ (H t).S
    · have h1 := hshare t ht s hs hmem
      have h2 := hmeet s hmem
      simp only [Hyp.surplus] at h2 ⊢
      linarith
    · exact hnew t ht s hs hmem x hx hdist hmeet
  · intro t ht m h1 h2
    cases t with
    | zero =>
      rw [stageStart_trackBudget, trackEnd_zero] at h2
      exact hcons0 m h2
    | succ t =>
      rw [stageStart_trackBudget] at h1 h2
      exact hcons t ht m h1 h2

/-- **The tracked point stays close.** At step `trackEnd B₀ Δ t` each price is within
`B₀ + Δ 0 + … + Δ (t-1)` of its starting value, whatever the labels. -/
theorem track_dist_le (B₀ : ℕ) (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (t : ℕ) (i : ι) :
    |halfRun z p₀ (trackEnd B₀ Δ t) i - p₀ i|
      ≤ ((B₀ + ∑ j ∈ Finset.range t, Δ j : ℕ) : ℝ) := by
  have h := stageStart_dist_le (trackBudget B₀ Δ) z p₀ (t + 1) i
  rwa [stageStart_trackBudget, sum_trackBudget] at h

/-- **Stage boundaries are integral**, in the form with `B₀` and `Δ`: from an integral start,
the point at step `trackEnd B₀ Δ t` is integral, whatever the labels. -/
theorem trackEnd_int (B₀ : ℕ) (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (t : ℕ) (i : ι) :
    ∃ k : ℤ, halfRun z p₀ (trackEnd B₀ Δ t) i = k :=
  halfRun_even_int z p₀ hp _ (even_two_mul _) i

/-! ### The hypotheses can be met -/

open WalkFrom in
/-- **Witness for `track_demand_increase`.** One coordinate, the demands `x ≥ a t` for an
integer sequence with `a 0 ≤ B₀` and `a (t + 1) ≤ a t + Δ t` (increases bounded, decreases
free), start at the origin, labels `+` throughout: every hypothesis of
`track_demand_increase` holds, for every `T`. -/
theorem track_demand_increase_witness (a : ℕ → ℤ) (B₀ : ℕ) (Δ : ℕ → ℕ) (ha0 : a 0 ≤ B₀)
    (ha : ∀ t, a (t + 1) ≤ a t + Δ t) (T : ℕ) :
    (∀ v : ℤ, ∃ n : ℤ, ival v = n) ∧
    (∀ i : Unit, ∃ n : ℤ, (fun _ : Unit => (0 : ℝ)) i = n) ∧
    (∀ s ∈ (geZ (a 0)).S, (geZ (a 0)).surplus ival (fun _ => 0) s ≤ B₀) ∧
    (∀ t, t < T → ∀ s ∈ (geZ (a (t + 1))).S, s ∈ (geZ (a t)).S →
      ival ((geZ (a (t + 1))).a s) ≤ ival ((geZ (a t)).a s) + Δ t) ∧
    (∀ t, t < T → ∀ s ∈ (geZ (a (t + 1))).S, s ∉ (geZ (a t)).S → False) ∧
    (∀ t m, (geZ (a t)).ConsistentAtPos ival
      (halfRun (fun _ _ => true) (fun _ => 0) m) (fun _ => true)) := by
  refine ⟨fun v => ⟨v, rfl⟩, fun _ => ⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [geZ_mem hs, geZ_surplus]
    have : (a 0 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast ha0
    linarith
  · intro t _ s _ _
    have : (a (t + 1) : ℝ) ≤ (a t : ℝ) + (Δ t : ℝ) := by exact_mod_cast ha t
    simpa [geZ, ival] using this
  · intro t _ s hs hns
    rw [geZ_mem hs] at hns
    exact hns (geZ_mem_true _)
  · intro t m
    exact (geZ_consistent_true (a t) _).pos

open WalkFrom Scope in
/-- **A slot that appears, and why `hnew` restricts the points.** `H 0` is `x ≥ 0` and `H 1`
is `0 ≤ x ≤ 1` (`Scope.boxH`), with start at the origin and `B₀ = Δ 0 = 0`. The new slot
`-x ≥ -1` satisfies the hypothesis `hnew` of `track_demand_increase` (its surplus is at most
`0` at every point within `0` of the origin), while at the integral point `2`, which meets
`H 0`, its surplus is positive: without the restriction to points near the start the
hypothesis would fail. -/
theorem track_new_slot_witness :
    (∀ s ∈ boxH.S, s ∉ (geZ 0).S → ∀ x : Unit → ℝ, (∀ i, ∃ n : ℤ, x i = n) →
      (∀ i, |x i - 0| ≤ ((0 + ∑ j ∈ Finset.range 0, (fun _ => 0 : ℕ → ℕ) j : ℕ) : ℝ)) →
      (∀ u ∈ (geZ 0).S, (geZ 0).surplus ival x u ≤ 0) →
      boxH.surplus ival x s ≤ ((0 : ℕ) : ℝ)) ∧
    ((∀ u ∈ (geZ 0).S, (geZ 0).surplus ival (fun _ => 2) u ≤ 0) ∧
      0 < boxH.surplus ival (fun _ => 2) ((), false)) := by
  refine ⟨fun s hs hns x _ hdist _ => ?_, fun u hu => ?_, ?_⟩
  · rcases boxH_mem s hs with rfl | rfl
    · exact absurd (geZ_mem_true 0) hns
    · have h := hdist ()
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, sub_zero] at h
      have hx : x () = 0 := abs_nonpos_iff.1 h
      rw [boxH_surplus_false, hx]
      norm_num
  · rw [geZ_mem hu, geZ_surplus]
    norm_num
  · rw [boxH_surplus_false]
    norm_num

end SPLP
