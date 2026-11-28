import Mathlib
import SPLP.DescentScope
import SPLP.RoundingLower

/-!
# The half-step walk from an arbitrary starting point ("walk with predictions")

Everything in this file is a statement in the **abstract query model** of the library: a
hypothesis `H : Hyp ι V` is a set of slots with demands, a query at a point returns a label
vector, and the labels are assumed consistent with `H` in the weak sense
(`Hyp.ConsistentAtPos`, `SPLP/Strict.lean`: a slot of maximum surplus carries its own sign
whenever that maximum is positive). Nothing is said about the cost of producing a label, and
nothing about any linear program.

The walk is `halfRun z p₀` (`SPLP/Descent.lean`): every price moves by `1/2` in the direction
of its label. `lockstep_2R_pos` (`SPLP/DescentScope.lean`) starts it at the origin and pays
`2R` queries for demands in `[-R, R]`. Here the start `p₀` is arbitrary, subject to all
surpluses of `H` at `p₀` being integers (`Hyp.IntAt`; for integer demands, `p₀` integral), and
`B : ℕ` bounds the surpluses of `H` at `p₀`. Only unmet demands count: a slot whose demand is
met at `p₀` has surplus `≤ 0`, so `B` is a one-sided error of the prediction `p₀`.

## What is proved

* `walkFrom_surplus_le`: with labels consistent at the steps before `n ≤ 2B`, every surplus at
  step `n` is at most `B - n/2`.
* `walkFrom_meets`: with labels consistent at the steps `0, …, 2B - 1`, the point after exactly
  `2B` half-steps meets every demand. For `B = 0` this is zero queries.
* `walkFrom_later`: with labels consistent at the steps before `n`, an even `n ≥ 2B` meets every
  demand and any `n ≥ 2B` has all surpluses at most `1/2`.
* `walkFrom_later_fails`: odd later steps can fail. For every `B` there are a one-sided
  hypothesis on one coordinate, a start with maximum surplus exactly `B` and labels consistent
  at every step, such that no odd step after `2B` meets the demand. So `2B + 1` is not a valid
  stopping time, and "at every later step" is false.
* `halfRun_dist_le`, `walkFrom_dist_le`: the walk moves each price by at most `n/2` in `n`
  steps, for any labels; the output of `walkFrom_meets` is within `B` of `p₀` in every
  coordinate. `halfRun_even_int`: after an even number of steps from an integral point the
  point is integral, for any labels.
* Lower bound for the walk, `walkFrom_not_met_before`: a slot with surplus at least `B` at `p₀`
  is unmet at every step `n < 2B`, for **any** labels (consistent or not); more generally at
  every point closer than its surplus (`not_met_of_near`). With `walkFrom_surplus_le` this
  gives `walkFrom_surplus_eq`: a slot of surplus exactly `B` has surplus exactly `B - n/2` at
  every step `n ≤ 2B`. `walkFrom_2B_sharp` exhibits, for every `B`, a hypothesis, a start and
  labels consistent at every step (also in the preprint's convention `Hyp.ConsistentAt`) for
  which the bound `B` holds and no step before `2B` meets the demand. So the constant is
  exactly `2B` for the walk.
* `walk_no_early_stop`: the labels `+, +, +, …` are consistent (also in the preprint's
  convention) with the demand `x ≥ a` for every integer `a`, at every point, and the walk from
  the origin meets `x ≥ a` at step `n` exactly when `n ≥ 2a`. The answers therefore do not
  reveal whether the demands are met: a rule that stops on the answers alone stops at the same
  step for every `a`.
* Lower bound for arbitrary rules, `any_rule_lower_bound`: a corollary of
  `RoundingLower.phase_lower_bound`. If `2 ^ (q + 1) ≤ B`, then for every deterministic rule
  making `q` queries at real points of its choice and returning a point there are a hypothesis
  on two coordinates with integer demands, all surpluses at the origin at most `B`, and a
  label rule consistent with it at every point, such that the returned point leaves a demand
  unmet. This bound is logarithmic in `B`; a linear lower bound for arbitrary rules is not
  proved here and is not expected (the recursive market is polylogarithmic in the range).

Not proved: anything for starting points with non-integer surpluses (a scripted check finds
half-integral starts where step `2B` fails); anything about randomized rules.
-/

namespace SPLP

variable {ι V : Type*}

/-! ### Displacement of the half-step run, for arbitrary labels -/

/-- After `n` half-steps each price has moved by `m/2`, where `m` is an integer of the parity
of `n` with `|m| ≤ n`. No assumption on the labels. -/
theorem halfRun_displacement (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (n : ℕ) (i : ι) :
    ∃ m : ℤ, 2 * (halfRun z p₀ n i - p₀ i) = m ∧ (2 : ℤ) ∣ m - n ∧ -(n : ℤ) ≤ m ∧ m ≤ n := by
  induction n with
  | zero => exact ⟨0, by simp [halfRun], by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, ⟨c, hc⟩, h1, h2⟩ := ih
    rw [halfRun_succ_apply]
    by_cases hz : z n i = true
    · have hs : sgn (z n i) = 1 := by simp [sgn, hz]
      refine ⟨m + 1, ?_, ⟨c, by push_cast; omega⟩, by push_cast; omega, by push_cast; omega⟩
      rw [hs]; push_cast; linarith
    · have hs : sgn (z n i) = -1 := by simp [sgn, hz]
      refine ⟨m - 1, ?_, ⟨c - 1, by push_cast; omega⟩, by push_cast; omega, by push_cast; omega⟩
      rw [hs]; push_cast; linarith

/-- **The walk is local.** In `n` half-steps each price moves by at most `n/2`, whatever the
labels. -/
theorem halfRun_dist_le (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (n : ℕ) (i : ι) :
    |halfRun z p₀ n i - p₀ i| ≤ (n : ℝ) / 2 := by
  obtain ⟨m, hm, -, h1, h2⟩ := halfRun_displacement z p₀ n i
  have h1' : -(n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- **Even steps keep integrality.** After an even number of half-steps from an integral point
the point is integral, whatever the labels. -/
theorem halfRun_even_int (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ k : ℤ, p₀ i = k)
    (n : ℕ) (hn : Even n) (i : ι) : ∃ k : ℤ, halfRun z p₀ n i = k := by
  obtain ⟨m, hm, ⟨c, hc⟩, -, -⟩ := halfRun_displacement z p₀ n i
  obtain ⟨k, hk⟩ := hp i
  obtain ⟨e, he⟩ := hn
  have hm' : m = 2 * (c + e) := by omega
  refine ⟨k + (c + e), ?_⟩
  have h2 : (m : ℝ) = 2 * ((c : ℝ) + (e : ℝ)) := by exact_mod_cast hm'
  push_cast
  linarith

/-- Continuing a run: the run from `p₀` at step `N + n` is the run from the point reached at
step `N`, with the labels shifted by `N`. -/
theorem halfRun_add (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (N n : ℕ) :
    halfRun z p₀ (N + n) = halfRun (fun k => z (N + k)) (halfRun z p₀ N) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show descentStep (1 / 2) (halfRun z p₀ (N + n)) (z (N + n))
      = descentStep (1 / 2) (halfRun (fun k => z (N + k)) (halfRun z p₀ N) n) (z (N + n))
    rw [ih]

/-- The surplus of a slot changes by at most the distance moved in its coordinate. -/
theorem abs_surplus_sub_le (val : V → ℝ) (H : Hyp ι V) (x p : ι → ℝ) (s : Slot ι) :
    |H.surplus val x s - H.surplus val p s| ≤ |x s.1 - p s.1| := by
  have h : H.surplus val x s - H.surplus val p s = -(sgn s.2 * (x s.1 - p s.1)) := by
    simp only [Hyp.surplus, sp]; ring
  have hs : |sgn s.2| = 1 := by cases s.2 <;> simp [sgn]
  rw [h, abs_neg, abs_mul, hs, one_mul]

/-- **A point closer than the surplus leaves the demand unmet.** If the price of the slot's
coordinate at `x` differs from that at `p₀` by less than the surplus of the slot at `p₀`, the
slot has positive surplus at `x`. -/
theorem not_met_of_near (val : V → ℝ) (H : Hyp ι V) (x p₀ : ι → ℝ) (s : Slot ι)
    (h : |x s.1 - p₀ s.1| < H.surplus val p₀ s) : 0 < H.surplus val x s := by
  have h1 := abs_surplus_sub_le val H x p₀ s
  have h2 := (abs_le.1 h1).1
  linarith

/-- In `n` half-steps the surplus of a slot drops by at most `n/2`, whatever the labels. -/
theorem surplus_halfRun_ge (val : V → ℝ) (H : Hyp ι V) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (n : ℕ)
    (s : Slot ι) : H.surplus val p₀ s - (n : ℝ) / 2 ≤ H.surplus val (halfRun z p₀ n) s := by
  have h1 := abs_surplus_sub_le val H (halfRun z p₀ n) p₀ s
  have h2 := halfRun_dist_le z p₀ n s.1
  have h3 := (abs_le.1 (h1.trans h2)).1
  linarith

/-! ### The walk from an arbitrary start -/

/-- **Progress of the walk.** All surpluses of `H` at `p₀` are integers and at most `B`. If the
labels are consistent with `H` in the weak sense at the steps before `n`, and `n ≤ 2B`, then
every surplus at step `n` is at most `B - n/2`. -/
theorem walkFrom_surplus_le {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B : ℕ) (hB : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B)
    (n : ℕ) (hn : n ≤ 2 * B)
    (hcons : ∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ s ∈ H.S, H.surplus val (halfRun z p₀ n) s ≤ (B : ℝ) - (n : ℝ) / 2 := by
  intro s hs
  have hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p₀ s ≤ ((2 * B : ℕ) : ℝ) := by
    intro s hs
    have := hB s hs
    push_cast
    linarith
  obtain ⟨hlat, hbd⟩ := lockstep_pos_inv z p₀ hint (2 * B) hB₀ n hcons
  obtain ⟨m, hm, ⟨c, hc⟩⟩ := hlat s hs
  have hb := hbd s hs
  rw [hm] at hb
  have hmb : m ≤ max (((2 * B : ℕ) : ℤ) - n) 1 := by exact_mod_cast hb
  have hm2 : m ≤ 2 * (B : ℤ) - n := by
    push_cast at hmb
    omega
  have hm3 : (m : ℝ) ≤ 2 * (B : ℝ) - (n : ℝ) := by exact_mod_cast hm2
  linarith

/-- **Start anywhere: `2B` queries.** Let all surpluses of `H` at the starting point `p₀` be
integers (integer demands and an integral `p₀`) and at most `B : ℕ`. Move every price by `1/2`
in the direction of its label. If the labels at the steps `0, …, 2B - 1` are consistent with
`H` in the weak sense (a slot of maximum surplus carries its own sign whenever that maximum is
positive), then the point reached after exactly `2B` steps meets every demand of `H`. This is
a statement in the abstract query model; it says nothing about the cost of a label. -/
theorem walkFrom_meets {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B : ℕ) (hB : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B)
    (hcons : ∀ m, m < 2 * B → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ s ∈ H.S, H.surplus val (halfRun z p₀ (2 * B)) s ≤ 0 := by
  intro s hs
  have h := walkFrom_surplus_le z p₀ hint B hB (2 * B) le_rfl hcons s hs
  push_cast at h
  linarith

/-- **Later steps.** Under the assumptions of `walkFrom_meets`, with labels consistent at the
steps before `n` and `n ≥ 2B`: if `n` is even the point at step `n` meets every demand, and in
any case every surplus at step `n` is at most `1/2`. -/
theorem walkFrom_later {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B : ℕ) (hB : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B)
    (n : ℕ) (hn : 2 * B ≤ n)
    (hcons : ∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    (Even n → ∀ s ∈ H.S, H.surplus val (halfRun z p₀ n) s ≤ 0) ∧
      ∀ s ∈ H.S, H.surplus val (halfRun z p₀ n) s ≤ 1 / 2 := by
  have hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p₀ s ≤ ((2 * B : ℕ) : ℝ) := by
    intro s hs
    have := hB s hs
    push_cast
    linarith
  exact ⟨fun heven => lockstep_meets_demands_pos z p₀ hint (2 * B) hB₀ n hn heven hcons,
    lockstep_surplus_le_half_pos z p₀ hint (2 * B) hB₀ n hn hcons⟩

/-- **The output is within `B` of the start.** The point reached after `2B` half-steps differs
from `p₀` by at most `B` in every coordinate, whatever the labels. -/
theorem walkFrom_dist_le (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (B : ℕ) (i : ι) :
    |halfRun z p₀ (2 * B) i - p₀ i| ≤ (B : ℝ) := by
  have h := halfRun_dist_le z p₀ (2 * B) i
  push_cast at h
  linarith

/-! ### Lower bounds for the walk -/

/-- **The walk cannot be faster than `2B`.** A slot whose surplus at `p₀` is at least `B` has
positive surplus at every step `n < 2B` of the half-step run, for any label sequence at all. -/
theorem walkFrom_not_met_before {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    {B : ℕ} {s : Slot ι} (hB : (B : ℝ) ≤ H.surplus val p₀ s) (n : ℕ) (hn : n < 2 * B) :
    0 < H.surplus val (halfRun z p₀ n) s := by
  have h := surplus_halfRun_ge val H z p₀ n s
  have h2 : (n : ℝ) < 2 * (B : ℝ) := by exact_mod_cast hn
  linarith

/-- **Exact progress.** Under the assumptions of `walkFrom_surplus_le`, a slot of `H` whose
surplus at `p₀` is exactly `B` has surplus exactly `B - n/2` at every step `n ≤ 2B`: the
maximum surplus of the walk is determined, and step `2B` is the first that meets the
demands. -/
theorem walkFrom_surplus_eq {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B : ℕ) (hB : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B)
    (n : ℕ) (hn : n ≤ 2 * B)
    (hcons : ∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m))
    {s : Slot ι} (hs : s ∈ H.S) (hsB : H.surplus val p₀ s = B) :
    H.surplus val (halfRun z p₀ n) s = (B : ℝ) - (n : ℝ) / 2 := by
  refine le_antisymm (walkFrom_surplus_le z p₀ hint B hB n hn hcons s hs) ?_
  have h := surplus_halfRun_ge val H z p₀ n s
  rw [hsB] at h
  exact h

namespace WalkFrom

/-- One coordinate and the single integer demand `x ≥ a`. -/
def geZ (a : ℤ) : Hyp Unit ℤ where
  S := {((), true)}
  ne := ⟨((), true), by simp⟩
  a := fun _ => a

theorem geZ_mem {a : ℤ} {s : Slot Unit} (hs : s ∈ (geZ a).S) : s = ((), true) := by
  simpa [geZ] using hs

theorem geZ_mem_true (a : ℤ) : ((), true) ∈ (geZ a).S := by simp [geZ]

theorem geZ_surplus (a : ℤ) (x : Unit → ℝ) :
    (geZ a).surplus ival x ((), true) = (a : ℝ) - x () := by
  simp [Hyp.surplus, sp, sgn, geZ, ival]

/-- The labels `+` are consistent with `x ≥ a` at every point, in the preprint's convention
and so also in the weak one. -/
theorem geZ_consistent_true (a : ℤ) (x : Unit → ℝ) :
    (geZ a).ConsistentAt ival x (fun _ => true) := by
  intro s hs _ _
  rw [geZ_mem hs]

/-- The run with all labels `+`. -/
theorem halfRun_true (p₀ : ι → ℝ) (n : ℕ) (i : ι) :
    halfRun (fun _ _ => true) p₀ n i = p₀ i + (n : ℝ) / 2 := by
  induction n with
  | zero => simp [halfRun]
  | succ n ih =>
    have hs : sgn true = 1 := by simp [sgn]
    rw [halfRun_succ_apply, ih, hs]
    push_cast
    ring

end WalkFrom

open WalkFrom in
/-- **`2B` is sharp for the walk.** For every `B` there are a hypothesis (one coordinate, the
demand `x ≥ 0`), an integral starting point (`-B`) at which every surplus is at most `B`, and
labels (`+` throughout) consistent with the hypothesis at every step, in the preprint's
convention and so also in the weak one, such that no step `n < 2B` of the walk meets the
demand. -/
theorem walkFrom_2B_sharp (B : ℕ) :
    ∃ (H : Hyp Unit ℤ) (p₀ : Unit → ℝ) (z : ℕ → Unit → Bool),
      H.IntAt ival p₀ ∧ (∀ s ∈ H.S, H.surplus ival p₀ s ≤ B) ∧
      (∀ n, H.ConsistentAt ival (halfRun z p₀ n) (z n)) ∧
      ∀ n, n < 2 * B → ∃ s ∈ H.S, 0 < H.surplus ival (halfRun z p₀ n) s := by
  have h0 : (geZ 0).surplus ival (fun _ => -(B : ℝ)) ((), true) = B := by
    rw [geZ_surplus]; push_cast; ring
  refine ⟨geZ 0, fun _ => -(B : ℝ), fun _ _ => true, ?_, ?_, fun n => geZ_consistent_true 0 _,
    fun n hn => ⟨((), true), geZ_mem_true 0, ?_⟩⟩
  · intro s hs
    rw [geZ_mem hs, h0]
    exact ⟨B, by simp⟩
  · intro s hs
    rw [geZ_mem hs, h0]
  · exact walkFrom_not_met_before _ _ h0.ge n hn

open WalkFrom in
/-- **The answers do not show whether the demands are met.** The labels `+, +, +, …` are
consistent with the demand `x ≥ a`, for every integer `a` and at every point (in the preprint's
convention, so also in the weak one), and the walk from the origin with these labels meets
`x ≥ a` at step `n` exactly when `n ≥ 2a`. A rule that decides when to stop from the answers
alone therefore stops at one step `n` for all `a`, and fails for `2a > n`: stopping "as soon as
the demands are met" needs information the labels do not carry. -/
theorem walk_no_early_stop (a : ℤ) :
    (∀ x : Unit → ℝ, (geZ a).ConsistentAt ival x (fun _ => true)) ∧
    ∀ n : ℕ, (∀ s ∈ (geZ a).S,
        (geZ a).surplus ival (halfRun (fun _ _ => true) (fun _ => 0) n) s ≤ 0) ↔
      2 * a ≤ n := by
  refine ⟨geZ_consistent_true a, fun n => ?_⟩
  have hsur : (geZ a).surplus ival (halfRun (fun _ _ => true) (fun _ => 0) n) ((), true)
      = (a : ℝ) - (n : ℝ) / 2 := by
    rw [geZ_surplus, halfRun_true]; ring
  constructor
  · intro h
    have h1 := h _ (geZ_mem_true a)
    rw [hsur] at h1
    have h2 : (2 * a : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  · intro h s hs
    rw [geZ_mem hs, hsur]
    have h2 : (2 * a : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

namespace WalkFrom

/-- Labels `+` during the first `2B` steps, then `-` at even and `+` at odd steps. -/
def lateLabels (B : ℕ) : ℕ → Unit → Bool := fun n _ => decide (n < 2 * B ∨ Odd n)

theorem lateLabels_shift (B : ℕ) :
    (fun k => lateLabels B (2 * B + k)) = Scope.altLabels := by
  funext k u
  have h1 : ¬ (2 * B + k < 2 * B) := by omega
  have h2 : Odd (2 * B + k) ↔ Odd k := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  simp [lateLabels, Scope.altLabels, h1, h2]

theorem halfRun_lateLabels_early (B : ℕ) :
    ∀ n, n ≤ 2 * B →
      halfRun (lateLabels B) (fun _ => -(B : ℝ)) n () = -(B : ℝ) + (n : ℝ) / 2 := by
  intro n
  induction n with
  | zero => intro _; simp [halfRun]
  | succ n ih =>
    intro hn
    have hlt : n < 2 * B := hn
    rw [halfRun_succ_apply, ih hlt.le]
    have hz : lateLabels B n () = true := by simp [lateLabels, hlt]
    have hs : sgn true = 1 := by simp [sgn]
    rw [hz, hs]
    push_cast
    ring

theorem halfRun_lateLabels_late (B k : ℕ) :
    halfRun (lateLabels B) (fun _ => -(B : ℝ)) (2 * B + k) ()
      = if Even k then 0 else -(1 / 2) := by
  have h0 : halfRun (lateLabels B) (fun _ => -(B : ℝ)) (2 * B) = fun _ => (0 : ℝ) := by
    funext u
    cases u
    rw [halfRun_lateLabels_early B (2 * B) le_rfl]
    push_cast
    ring
  rw [halfRun_add, h0, lateLabels_shift, Scope.halfRun_altLabels]

end WalkFrom

open WalkFrom in
/-- **Odd later steps can fail, from any distance.** For every `B`: the hypothesis `x ≥ 0` on
one coordinate, the integral start `-B` (maximum surplus exactly `B`), and labels that are
consistent with the hypothesis in the weak sense at **every** step, such that at every odd step
`n > 2B` the demand is not met. So in `walkFrom_later` the restriction to even `n` cannot be
dropped, and `2B + 1` steps are not a valid replacement for `2B`. -/
theorem walkFrom_later_fails (B : ℕ) :
    (geZ 0).IntAt ival (fun _ => -(B : ℝ)) ∧
    (∀ s ∈ (geZ 0).S, (geZ 0).surplus ival (fun _ => -(B : ℝ)) s ≤ B) ∧
    (∀ n, (geZ 0).ConsistentAtPos ival (halfRun (lateLabels B) (fun _ => -(B : ℝ)) n)
      (lateLabels B n)) ∧
    ∀ n, 2 * B < n → Odd n →
      0 < (geZ 0).surplus ival (halfRun (lateLabels B) (fun _ => -(B : ℝ)) n) ((), true) := by
  have h0 : (geZ 0).surplus ival (fun _ => -(B : ℝ)) ((), true) = B := by
    rw [geZ_surplus]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [geZ_mem hs, h0]
    exact ⟨B, by simp⟩
  · intro s hs
    rw [geZ_mem hs, h0]
  · intro n s hs _ hpos
    rw [geZ_mem hs] at hpos ⊢
    by_cases hn : n < 2 * B
    · simp [lateLabels, hn]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      rw [geZ_surplus, halfRun_lateLabels_late] at hpos
      by_cases hk : Even k
      · rw [ite_eq_left hk] at hpos
        exact absurd hpos (by norm_num)
      · have hodd : Odd (2 * B + k) := by
          have := Nat.not_even_iff.1 hk
          rw [Nat.odd_iff]
          omega
        simp [lateLabels, hodd]
  · intro n hn hodd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    have hk : ¬ Even k := by
      intro hk
      have : Even (2 * B + k) := (even_two_mul B).add hk
      exact (Nat.not_even_iff_odd.2 hodd) this
    rw [geZ_surplus, halfRun_lateLabels_late, ite_eq_right hk]
    norm_num

/-! ### A lower bound for arbitrary rules -/

open RoundingStrict RoundingLower in
/-- **Logarithmic lower bound for any deterministic rule.** Let `2 ^ (q + 1) ≤ B`. For every
deterministic rule that makes `q` label queries at real points of its choice (`ask`, a
function of the answers so far) and then returns a point (`out`), there are a hypothesis `H`
on two coordinates with integer demands, whose surpluses at the origin are integers and at most
`B`, and a label rule `O` consistent with `H` at every real point (in the preprint's
convention, so also in the weak one), such that the returned point leaves a demand of `H`
unmet. A corollary of `RoundingLower.phase_lower_bound`; the starting point is the origin. -/
theorem any_rule_lower_bound (B q : ℕ) (hq : 2 ^ (q + 1) ≤ B)
    (ask : List Ans → Pt) (out : List Ans → Pt) :
    ∃ (H : Hyp (Fin 2) ℤ) (O : Pt → Ans),
      H.IntAt ival (fun _ => 0) ∧
      (∀ s ∈ H.S, H.surplus ival (fun _ => 0) s ≤ B) ∧
      (∀ p, H.ConsistentAt ival p (O p)) ∧
      ∃ s ∈ H.S, 0 < H.surplus ival (out (transcript ask O q)) s := by
  have hg : 2 ^ q ≤ B / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rw [pow_succ] at hq
    exact hq
  have hgz : (2 : ℤ) ^ q ≤ ((B / 2 : ℕ) : ℤ) := by exact_mod_cast hg
  obtain ⟨H, O, hdem, hcons, s, hs, hsur⟩ :=
    phase_lower_bound ((B / 2 : ℕ) : ℤ) q hgz ask out
  refine ⟨H, O, H.intAt_of_int ival _ (fun v => ⟨v, rfl⟩) (fun _ => ⟨0, by simp⟩), ?_, hcons,
    s, hs, ?_⟩
  · intro u hu
    have h1 : H.a u < 2 * ((B / 2 : ℕ) : ℤ) := (hdem u hu).2
    have h2 : H.a u ≤ (B : ℤ) := by omega
    have h3 : ((H.a u : ℤ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
    simpa [Hyp.surplus, sp, ival] using h3
  · have hpos : (0 : ℤ) < ((B / 2 : ℕ) : ℤ) := lt_of_lt_of_le (by positivity) hgz
    have hpos' : (0 : ℝ) < (((B / 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hpos
    exact lt_of_lt_of_le hpos' hsur

end SPLP
