import SPLP.SidesFrom
import SPLP.SidesExample
import SPLP.WalkTrack

/-!
# Tracking a family of subspaces with the half-step walk

A parametric family is modelled as a sequence `C 0, C 1, …, C T` of subspaces of the same
`ι → ℝ`, with a sequence of nonnegative vectors `c t ∈ C t` (`+` witnesses) or
`u t ∈ orth (C t)` (`-` witnesses). One half-step walk from an integral point `p₀` is cut into
stages as in `SPLP/WalkTrack.lean`: stage `0` has `2 * B₀` steps with labels ideal for `C 0`,
stage `t + 1` has `2 * Δ t` steps (the steps `trackEnd B₀ Δ t ≤ m < trackEnd B₀ Δ (t + 1)`)
with labels ideal for `C (t + 1)`. Everything is in terms of ideal labels; nothing is said
about producing a label. The demand of coordinate `j` at time `t` is `⌊log₂ (c t j)⌋ + b`,
with one shift `b` for all `t`.

## Results

* `floor_logb_le_add`: if `y ≤ 2 ^ D * x` with `D` a natural number, then
  `⌊log₂ y⌋ ≤ ⌊log₂ x⌋ + D`. Flooring costs nothing here, so the constant below is `0`.
  `le_two_pow_mul_of_abs_logb_sub_le`: `|log₂ y - log₂ x| ≤ D` implies `y ≤ 2 ^ D * x`.
* `track_witness` (either side `h`, labels only assumed consistent with the witness
  hypotheses): derived from `track_demand_increase`.
* `sides_track_plus`: assume `⌊log₂ (c 0 j)⌋ + b - p₀ j ≤ B₀` on the support of `c 0`; for
  `t < T`, `c (t + 1) j ≤ 2 ^ Δ t * c t j` on the common support (only increases are
  restricted, so this follows from `|log₂ c (t + 1) j - log₂ c t j| ≤ Δ t`); and a coordinate
  that enters the support at `t + 1` has demand at most `Δ t` above the lowest price reachable
  so far, `⌊log₂ (c (t + 1) j)⌋ + b ≤ p₀ j - (B₀ + Δ 0 + … + Δ (t-1)) + Δ t`. Then for every
  `t ≤ T` the point `x` at step `trackEnd B₀ Δ t = 2 * (B₀ + Δ 0 + … + Δ (t-1))` satisfies
  `⌊log₂ (c t j)⌋ + b ≤ x j` on the support of `c t`. Stage `t + 1` costs exactly `2 * Δ t`
  queries. `sides_track_minus` is the same for `u t ∈ orth (C t)`, with demands on `-x`.
* `sides_track_plus_sign`, `sides_track_minus_sign`: from the origin, if all demands are at
  least `1`, then `x j ≥ 1` (respectively `x j ≤ -1`) on the support at the end of each stage.
* `sides_track_example`: the hypotheses can be met. For `C t = span {(2 ^ t, 1)}`, `b = 1`,
  `B₀ = 1`, `Δ t = 1`, from the origin: after `2 (1 + t)` steps, `x 0 ≥ t + 1` and `x 1 ≥ 1`,
  and the labels `+` satisfy the assumption on the labels.

## What a reader should not conclude

The conclusion at the end of stage `t` is about the witness `c t` only. A stage cannot be cut
short on the evidence of the labels (`walk_no_early_stop`), `Δ t` must be known in advance,
and a coordinate entering the support is covered only under the stated hypothesis, which does
not follow from a bound on the change of the other coordinates.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-- Flooring the logarithm costs nothing for an integer number of doublings: if
`y ≤ 2 ^ D * x` then `⌊log₂ y⌋ ≤ ⌊log₂ x⌋ + D`. -/
theorem floor_logb_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (D : ℕ) (h : y ≤ 2 ^ D * x) :
    ⌊Real.logb 2 y⌋ ≤ ⌊Real.logb 2 x⌋ + D := by
  have h1 : Real.logb 2 y ≤ ((D : ℤ) : ℝ) + Real.logb 2 x := by
    have h2 := (Real.logb_le_logb (b := 2) one_lt_two hy (by positivity)).2 h
    rw [Real.logb_mul (by positivity) hx.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at h2
    exact_mod_cast h2
  have h3 := Int.floor_le_floor h1
  rw [Int.floor_intCast_add] at h3
  omega

/-- A bound on the change of the logarithm gives the multiplicative hypothesis used below:
if `|log₂ y - log₂ x| ≤ D` then `y ≤ 2 ^ D * x`. -/
theorem le_two_pow_mul_of_abs_logb_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (D : ℕ)
    (h : |Real.logb 2 y - Real.logb 2 x| ≤ D) : y ≤ 2 ^ D * x := by
  have h1 : Real.logb 2 y ≤ (D : ℝ) + Real.logb 2 x := by linarith [(abs_le.1 h).2]
  have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two h1
  rwa [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hy,
    Real.rpow_logb two_pos (by norm_num) hx, Real.rpow_natCast] at h2

/-- A point within `D` of `p` has signed price at least that of `p` minus `D`. -/
theorem sgn_mul_ge_of_abs_le (h : Bool) {x p D : ℝ} (hd : |x - p| ≤ D) :
    sgn h * p - D ≤ sgn h * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  cases h <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> linarith

variable [Fintype ι]

/-- Tracking a sequence of witnesses, with a nonempty support at every time. -/
theorem track_witness_aux (h : Bool) (c : ℕ → ι → ℝ) (b : ℤ) (B₀ : ℕ) (Δ : ℕ → ℕ)
    (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (hne : ∀ t, ∃ i, 0 < c t i)
    (h0 : ∀ j, 0 < c 0 j → ((⌊Real.logb 2 (c 0 j)⌋ + b : ℤ) : ℝ) - sgn h * p₀ j ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < c t j → 0 < c (t + 1) j → c (t + 1) j ≤ 2 ^ Δ t * c t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < c t j → 0 < c (t + 1) j →
      ((⌊Real.logb 2 (c (t + 1) j)⌋ + b : ℤ) : ℝ) - sgn h * p₀ j
        + ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) ≤ Δ t)
    (hcons0 : ∀ H : Hyp ι ℤ, H.IsWitness ival h (c 0) b → ∀ m, m < 2 * B₀ →
      H.ConsistentAtPos ival (halfRun z p₀ m) (z m))
    (hcons : ∀ t, t < T → ∀ H : Hyp ι ℤ, H.IsWitness ival h (c (t + 1)) b →
      ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
        H.ConsistentAtPos ival (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < c t j →
      ((⌊Real.logb 2 (c t j)⌋ + b : ℤ) : ℝ) ≤ sgn h * halfRun z p₀ (trackEnd B₀ Δ t) j := by
  have hw : ∀ t, (witnessHypInt h (c t) b (hne t)).IsWitness ival h (c t) b :=
    fun t => witnessHypInt_isWitness h (c t) b (hne t)
  have key := track_demand_increase (val := ival) (fun v => ⟨v, rfl⟩)
    (fun t => witnessHypInt h (c t) b (hne t)) B₀ Δ z p₀ hp T ?_ ?_ ?_
    (hcons0 _ (hw 0)) (fun t ht => hcons t ht _ (hw (t + 1)))
  · intro t ht j hj
    have hmem : (j, h) ∈ (witnessHypInt h (c t) b (hne t)).S := ((hw t).1 _).2 ⟨rfl, hj⟩
    have hm := key t ht (j, h) hmem
    simp only [Hyp.surplus, sp] at hm
    rw [(hw t).2 _ hmem] at hm
    linarith
  · intro s hs
    obtain ⟨hs2, hs1⟩ := ((hw 0).1 s).1 hs
    simp only [Hyp.surplus, sp]
    rw [(hw 0).2 s hs, hs2]
    exact h0 s.1 hs1
  · intro t ht s hs1 hs0
    rw [(hw (t + 1)).2 s hs1, (hw t).2 s hs0]
    have hp1 := (((hw (t + 1)).1 s).1 hs1).2
    have hp0 := (((hw t).1 s).1 hs0).2
    have hf := floor_logb_le_add hp0 hp1 (Δ t) (hshare t ht s.1 hp0 hp1)
    have hf' : ((⌊Real.logb 2 (c (t + 1) s.1)⌋ + b : ℤ) : ℝ)
        ≤ ((⌊Real.logb 2 (c t s.1)⌋ + b + (Δ t : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌊Real.logb 2 (c (t + 1) s.1)⌋ + b
        ≤ ⌊Real.logb 2 (c t s.1)⌋ + b + (Δ t : ℤ))
    push_cast at hf' ⊢
    linarith
  · intro t ht s hs1 hs0 x _ hdist _
    obtain ⟨hs2, hpos⟩ := ((hw (t + 1)).1 s).1 hs1
    have hn0 : ¬ 0 < c t s.1 := fun h' => hs0 (((hw t).1 s).2 ⟨hs2, h'⟩)
    have h1 := hnew t ht s.1 hn0 hpos
    have h2 := sgn_mul_ge_of_abs_le h (hdist s.1)
    simp only [Hyp.surplus, sp]
    rw [(hw (t + 1)).2 s hs1, hs2]
    linarith

/-- **Tracking a sequence of witnesses, either side.** `c 0, …, c T` are vectors with
nonempty support, `b` a shift, `p₀` an integral point, `h` a side. Assume: every demand of
`c 0` exceeds the signed price `sgn h * p₀ j` by at most `B₀`; for `t < T`,
`c (t + 1) j ≤ 2 ^ Δ t * c t j` on the common support, and a coordinate entering the support
has demand at most `Δ t` above `sgn h * p₀ j - (B₀ + Δ 0 + … + Δ (t-1))`; and the labels are
consistent in the weak sense with the witness hypotheses of `c 0` during stage `0` and of
`c (t + 1)` during stage `t + 1`. Then at step `trackEnd B₀ Δ t` every demand of `c t` is met,
for every `t ≤ T`. -/
theorem track_witness (h : Bool) (c : ℕ → ι → ℝ) (b : ℤ) (B₀ : ℕ) (Δ : ℕ → ℕ)
    (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (hne : ∀ t, t ≤ T → ∃ i, 0 < c t i)
    (h0 : ∀ j, 0 < c 0 j → ((⌊Real.logb 2 (c 0 j)⌋ + b : ℤ) : ℝ) - sgn h * p₀ j ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < c t j → 0 < c (t + 1) j → c (t + 1) j ≤ 2 ^ Δ t * c t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < c t j → 0 < c (t + 1) j →
      ((⌊Real.logb 2 (c (t + 1) j)⌋ + b : ℤ) : ℝ) - sgn h * p₀ j
        + ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) ≤ Δ t)
    (hcons0 : ∀ H : Hyp ι ℤ, H.IsWitness ival h (c 0) b → ∀ m, m < 2 * B₀ →
      H.ConsistentAtPos ival (halfRun z p₀ m) (z m))
    (hcons : ∀ t, t < T → ∀ H : Hyp ι ℤ, H.IsWitness ival h (c (t + 1)) b →
      ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
        H.ConsistentAtPos ival (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < c t j →
      ((⌊Real.logb 2 (c t j)⌋ + b : ℤ) : ℝ) ≤ sgn h * halfRun z p₀ (trackEnd B₀ Δ t) j := by
  have e0 : min 0 T = 0 := Nat.zero_min T
  have e1 : ∀ t, t < T → min t T = t := fun t ht => Nat.min_eq_left ht.le
  have e2 : ∀ t, t < T → min (t + 1) T = t + 1 := fun t ht => Nat.min_eq_left ht
  have key := track_witness_aux h (fun t => c (min t T)) b B₀ Δ z p₀ hp T
    (fun t => hne _ (Nat.min_le_right t T))
    (by simpa only [e0] using h0)
    (fun t ht => by simpa only [e1 t ht, e2 t ht] using hshare t ht)
    (fun t ht => by simpa only [e1 t ht, e2 t ht] using hnew t ht)
    (by simpa only [e0] using hcons0)
    (fun t ht => by simpa only [e2 t ht] using hcons t ht)
  intro t ht
  have := key t ht
  simpa only [Nat.min_eq_left ht] using this

/-- **Tracking a family of subspaces, `+` side.** `C 0, …, C T` are subspaces and
`c t ∈ C t` nonnegative vectors with nonempty support; `b` is a shift and `p₀` an integral
point. Assume

* `⌊log₂ (c 0 j)⌋ + b - p₀ j ≤ B₀` on the support of `c 0`;
* for `t < T`: `c (t + 1) j ≤ 2 ^ Δ t * c t j` on the common support of `c t` and `c (t + 1)`;
* for `t < T`: a coordinate `j` in the support of `c (t + 1)` but not of `c t` has
  `⌊log₂ (c (t + 1) j)⌋ + b ≤ p₀ j - (B₀ + Δ 0 + … + Δ (t-1)) + Δ t`;
* the labels are ideal for `C 0` at the steps before `2 * B₀`, and ideal for `C (t + 1)` at the
  steps `trackEnd B₀ Δ t ≤ m < trackEnd B₀ Δ (t + 1)` (these are `2 * Δ t` steps).

Then for every `t ≤ T` the point `x` of the half-step walk from `p₀` at step
`trackEnd B₀ Δ t = 2 * (B₀ + Δ 0 + … + Δ (t-1))` satisfies `⌊log₂ (c t j)⌋ + b ≤ x j` on the
support of `c t`. -/
theorem sides_track_plus (C : ℕ → Submodule ℝ (ι → ℝ)) (c : ℕ → ι → ℝ) (b : ℤ) (B₀ : ℕ)
    (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (hC : ∀ t, t ≤ T → c t ∈ C t) (hc : ∀ t, t ≤ T → ∀ j, 0 ≤ c t j)
    (hne : ∀ t, t ≤ T → ∃ i, 0 < c t i)
    (h0 : ∀ j, 0 < c 0 j → ((⌊Real.logb 2 (c 0 j)⌋ + b : ℤ) : ℝ) - p₀ j ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < c t j → 0 < c (t + 1) j → c (t + 1) j ≤ 2 ^ Δ t * c t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < c t j → 0 < c (t + 1) j →
      ((⌊Real.logb 2 (c (t + 1) j)⌋ + b : ℤ) : ℝ)
        ≤ p₀ j - ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) + Δ t)
    (hz0 : ∀ m, m < 2 * B₀ → IdealLabel (C 0) (halfRun z p₀ m) (z m))
    (hz : ∀ t, t < T → ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
      IdealLabel (C (t + 1)) (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < c t j →
      ((⌊Real.logb 2 (c t j)⌋ + b : ℤ) : ℝ) ≤ halfRun z p₀ (trackEnd B₀ Δ t) j := by
  intro t ht j hj
  have h := track_witness true c b B₀ Δ z p₀ hp T hne
    (fun k hk => by simpa [sgn] using h0 k hk) hshare
    (fun s hs k hk0 hk1 => by
      have := hnew s hs k hk0 hk1
      simp only [sgn, ite_true, one_mul]
      linarith)
    (fun H hw m hm => ((hz0 m hm).consistentAt_plus hw (hC 0 (Nat.zero_le T))
      (hc 0 (Nat.zero_le T))).pos)
    (fun s hs H hw m h1 h2 => ((hz s hs m h1 h2).consistentAt_plus hw (hC (s + 1) hs)
      (hc (s + 1) hs)).pos) t ht j hj
  simpa [sgn] using h

/-- **Tracking a family of subspaces, `-` side.** The same for nonnegative
`u t ∈ orth (C t)`, with demands on `-x`: assume `⌊log₂ (u 0 j)⌋ + b + p₀ j ≤ B₀` on the
support of `u 0`, `u (t + 1) j ≤ 2 ^ Δ t * u t j` on common supports, and for an entering
coordinate `⌊log₂ (u (t + 1) j)⌋ + b ≤ -p₀ j - (B₀ + Δ 0 + … + Δ (t-1)) + Δ t`. Then at step
`trackEnd B₀ Δ t` the point `x` satisfies `x j ≤ -(⌊log₂ (u t j)⌋ + b)` on the support of
`u t`. -/
theorem sides_track_minus (C : ℕ → Submodule ℝ (ι → ℝ)) (u : ℕ → ι → ℝ) (b : ℤ) (B₀ : ℕ)
    (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (hp : ∀ i, ∃ n : ℤ, p₀ i = n) (T : ℕ)
    (hU : ∀ t, t ≤ T → u t ∈ orth (C t)) (hu : ∀ t, t ≤ T → ∀ j, 0 ≤ u t j)
    (hne : ∀ t, t ≤ T → ∃ i, 0 < u t i)
    (h0 : ∀ j, 0 < u 0 j → ((⌊Real.logb 2 (u 0 j)⌋ + b : ℤ) : ℝ) + p₀ j ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < u t j → 0 < u (t + 1) j → u (t + 1) j ≤ 2 ^ Δ t * u t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < u t j → 0 < u (t + 1) j →
      ((⌊Real.logb 2 (u (t + 1) j)⌋ + b : ℤ) : ℝ)
        ≤ -p₀ j - ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) + Δ t)
    (hz0 : ∀ m, m < 2 * B₀ → IdealLabel (C 0) (halfRun z p₀ m) (z m))
    (hz : ∀ t, t < T → ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
      IdealLabel (C (t + 1)) (halfRun z p₀ m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < u t j →
      halfRun z p₀ (trackEnd B₀ Δ t) j ≤ -((⌊Real.logb 2 (u t j)⌋ + b : ℤ) : ℝ) := by
  intro t ht j hj
  have h := track_witness false u b B₀ Δ z p₀ hp T hne
    (fun k hk => by simpa [sgn] using h0 k hk) hshare
    (fun s hs k hk0 hk1 => by
      have := hnew s hs k hk0 hk1
      simp only [sgn, Bool.false_eq_true, ite_false, neg_mul, one_mul]
      linarith)
    (fun H hw m hm => ((hz0 m hm).consistentAt_minus hw (hU 0 (Nat.zero_le T))
      (hu 0 (Nat.zero_le T))).pos)
    (fun s hs H hw m h1 h2 => ((hz s hs m h1 h2).consistentAt_minus hw (hU (s + 1) hs)
      (hu (s + 1) hs)).pos) t ht j hj
  simp only [sgn, Bool.false_eq_true, ite_false, neg_mul, one_mul] at h
  linarith

/-- **Signs along the family, `+` side.** Under the assumptions of `sides_track_plus` with
`p₀` the origin: if every demand of every `c t` is at least `1`, then at the end of stage `t`
the point has `x j ≥ 1` on the support of `c t`. -/
theorem sides_track_plus_sign (C : ℕ → Submodule ℝ (ι → ℝ)) (c : ℕ → ι → ℝ) (b : ℤ)
    (B₀ : ℕ) (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (T : ℕ)
    (hC : ∀ t, t ≤ T → c t ∈ C t) (hc : ∀ t, t ≤ T → ∀ j, 0 ≤ c t j)
    (hne : ∀ t, t ≤ T → ∃ i, 0 < c t i)
    (hlow : ∀ t, t ≤ T → ∀ j, 0 < c t j → 1 ≤ ⌊Real.logb 2 (c t j)⌋ + b)
    (h0 : ∀ j, 0 < c 0 j → ⌊Real.logb 2 (c 0 j)⌋ + b ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < c t j → 0 < c (t + 1) j → c (t + 1) j ≤ 2 ^ Δ t * c t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < c t j → 0 < c (t + 1) j →
      ((⌊Real.logb 2 (c (t + 1) j)⌋ + b : ℤ) : ℝ)
        ≤ (0 : ℝ) - ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) + Δ t)
    (hz0 : ∀ m, m < 2 * B₀ → IdealLabel (C 0) (halfRun z (fun _ => 0) m) (z m))
    (hz : ∀ t, t < T → ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
      IdealLabel (C (t + 1)) (halfRun z (fun _ => 0) m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < c t j → 1 ≤ halfRun z (fun _ => 0) (trackEnd B₀ Δ t) j := by
  intro t ht j hj
  have h := sides_track_plus C c b B₀ Δ z (fun _ => 0) (fun _ => ⟨0, by simp⟩) T hC hc hne
    (fun k hk => by
      have h1 : ((⌊Real.logb 2 (c 0 k)⌋ + b : ℤ) : ℝ) ≤ ((B₀ : ℤ) : ℝ) := by
        exact_mod_cast h0 k hk
      simpa using h1)
    hshare hnew hz0 hz t ht j hj
  have h1 : ((1 : ℤ) : ℝ) ≤ ((⌊Real.logb 2 (c t j)⌋ + b : ℤ) : ℝ) := by
    exact_mod_cast hlow t ht j hj
  push_cast at h h1
  linarith

/-- **Signs along the family, `-` side.** Under the assumptions of `sides_track_minus` with
`p₀` the origin: if every demand of every `u t` is at least `1`, then at the end of stage `t`
the point has `x j ≤ -1` on the support of `u t`. -/
theorem sides_track_minus_sign (C : ℕ → Submodule ℝ (ι → ℝ)) (u : ℕ → ι → ℝ) (b : ℤ)
    (B₀ : ℕ) (Δ : ℕ → ℕ) (z : ℕ → ι → Bool) (T : ℕ)
    (hU : ∀ t, t ≤ T → u t ∈ orth (C t)) (hu : ∀ t, t ≤ T → ∀ j, 0 ≤ u t j)
    (hne : ∀ t, t ≤ T → ∃ i, 0 < u t i)
    (hlow : ∀ t, t ≤ T → ∀ j, 0 < u t j → 1 ≤ ⌊Real.logb 2 (u t j)⌋ + b)
    (h0 : ∀ j, 0 < u 0 j → ⌊Real.logb 2 (u 0 j)⌋ + b ≤ B₀)
    (hshare : ∀ t, t < T → ∀ j, 0 < u t j → 0 < u (t + 1) j → u (t + 1) j ≤ 2 ^ Δ t * u t j)
    (hnew : ∀ t, t < T → ∀ j, ¬ 0 < u t j → 0 < u (t + 1) j →
      ((⌊Real.logb 2 (u (t + 1) j)⌋ + b : ℤ) : ℝ)
        ≤ -(0 : ℝ) - ((B₀ + ∑ s ∈ Finset.range t, Δ s : ℕ) : ℝ) + Δ t)
    (hz0 : ∀ m, m < 2 * B₀ → IdealLabel (C 0) (halfRun z (fun _ => 0) m) (z m))
    (hz : ∀ t, t < T → ∀ m, trackEnd B₀ Δ t ≤ m → m < trackEnd B₀ Δ (t + 1) →
      IdealLabel (C (t + 1)) (halfRun z (fun _ => 0) m) (z m)) :
    ∀ t, t ≤ T → ∀ j, 0 < u t j → halfRun z (fun _ => 0) (trackEnd B₀ Δ t) j ≤ -1 := by
  intro t ht j hj
  have h := sides_track_minus C u b B₀ Δ z (fun _ => 0) (fun _ => ⟨0, by simp⟩) T hU hu hne
    (fun k hk => by
      have h1 : ((⌊Real.logb 2 (u 0 k)⌋ + b : ℤ) : ℝ) ≤ ((B₀ : ℤ) : ℝ) := by
        exact_mod_cast h0 k hk
      simpa using h1)
    hshare hnew hz0 hz t ht j hj
  have h1 : ((1 : ℤ) : ℝ) ≤ ((⌊Real.logb 2 (u t j)⌋ + b : ℤ) : ℝ) := by
    exact_mod_cast hlow t ht j hj
  push_cast at h h1
  linarith

/-! ### The hypotheses can be met -/

open SidesExample

/-- The labels `+` are ideal for the line spanned by `(t, 1)`, `t > 0`, at every point. -/
theorem idealLabel_true_line {t : ℝ} (ht : 0 < t) (p : Fin 2 → ℝ) :
    IdealLabel (line t) p (fun _ => true) :=
  fun i => ⟨fun _ => rfl, fun hv => absurd hv (not_visMinus_line ht p i)⟩

/-- **An instance of `sides_track_plus`.** `C t = span {(2 ^ t, 1)}` with the witness
`(2 ^ t, 1)`, shift `b = 1`, start at the origin, `B₀ = 1` and `Δ t = 1`: the first entry
doubles at every step of the family. If the labels are ideal for `C 0` at the steps `0, 1` and
for `C (t + 1)` during stage `t + 1` (two steps), then at step `trackEnd 1 (fun _ => 1) t`,
which is `2 * (1 + t)`, the point has `x 0 ≥ t + 1` and `x 1 ≥ 1`. The labels `+` satisfy the
assumption (`idealLabel_true_line`). -/
theorem sides_track_example (z : ℕ → Fin 2 → Bool) (T : ℕ)
    (hz0 : ∀ m, m < 2 * 1 → IdealLabel (line (2 ^ 0)) (halfRun z (fun _ => 0) m) (z m))
    (hz : ∀ t, t < T → ∀ m, trackEnd 1 (fun _ => 1) t ≤ m →
      m < trackEnd 1 (fun _ => 1) (t + 1) →
      IdealLabel (line (2 ^ (t + 1))) (halfRun z (fun _ => 0) m) (z m)) :
    ∀ t, t ≤ T →
      (t : ℝ) + 1 ≤ halfRun z (fun _ => 0) (trackEnd 1 (fun _ => 1) t) 0 ∧
      1 ≤ halfRun z (fun _ => 0) (trackEnd 1 (fun _ => 1) t) 1 := by
  have hpow : ∀ t : ℕ, (0 : ℝ) < 2 ^ t := fun t => by positivity
  have key := sides_track_plus (fun t => line (2 ^ t)) (fun t => vec (2 ^ t)) 1 1 (fun _ => 1)
    z (fun _ => 0) (fun _ => ⟨0, by simp⟩) T (fun t _ => vec_mem_line _)
    (fun t _ => vec_nonneg (hpow t)) (fun t _ => ⟨0, vec_pos (hpow t) 0⟩)
    (fun j _ => by fin_cases j <;> simp [vec])
    (fun t _ j _ _ => by fin_cases j <;> simp [vec, pow_succ, mul_comm])
    (fun t _ j hj0 _ => absurd (vec_pos (hpow t) j) hj0) hz0 hz
  intro t ht
  have h0 := key t ht 0 (vec_pos (hpow t) 0)
  have h1 := key t ht 1 (vec_pos (hpow t) 1)
  have e0 : vec (2 ^ t) 0 = 2 ^ t := by simp [vec]
  have e1 : vec (2 ^ t) 1 = 1 := by simp [vec]
  have el : Real.logb 2 ((2 : ℝ) ^ t) = ((t : ℤ) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; simp
  rw [e0, el, Int.floor_intCast] at h0
  rw [e1, Real.logb_one, Int.floor_zero] at h1
  push_cast at h0 h1
  exact ⟨h0, by linarith⟩

end SPLP
