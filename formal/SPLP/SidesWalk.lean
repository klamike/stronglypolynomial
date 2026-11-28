import SPLP.Sides
import SPLP.DescentScope

/-!
# The half-step walk with ideal labels decides the sides of a subspace

`SPLP/Sides.lean` defines the sides of the coordinates of a subspace `C` of `ι → ℝ`,
visibility at a price vector and ideal label vectors, and shows that ideal labels are
consistent with every witness hypothesis. This file feeds such labels to the half-step walk
of `SPLP/Descent.lean` (`halfRun`: start at the origin, move every price by `1/2` in the
direction of its label) and reads the sides off the point reached after `2R` steps.

## Definitions

* `PlusWitness C R i`: some `c ∈ C` with all entries `≥ 0` has `c i > 0` and any two positive
  entries in ratio at most `2 ^ (R - 1)`. `MinusWitness C R i`: the same in `orth C`.

## Results

* `exists_shift`: for such a vector there is a shift `b` with all demands
  `⌊log₂ (c j)⌋ + b` in `[1, R]` (the smallest demand is `1`).
* `sides_of_ideal_walk`: let `R ≥ 1` and let the label vector at each of the steps
  `0, …, 2R - 1` of the walk be ideal at the point where it is used. Then the point `x`
  reached after `2R` steps has `x i ≥ 1` for every `i` with `PlusWitness C R i`, and
  `x i ≤ -1` for every `i` with `MinusWitness C R i`.
* `sign_eq_side_of_ideal_walk`: if every coordinate has such a witness on one side, then
  `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-` side.
* `exists_ideal_walk_labels`: label sequences satisfying the assumption exist.
* `figure1_walk`, `figure1_walk_minus`: the instance `C = span {(1/16, 1)}` of the preprint's
  Figure 1 with `R = 5`, and the same vector as a `-` witness for `C = span {(1, -1/16)}`.

## What is assumed, and what this does not say

The labels are **assumed** ideal: correct on every coordinate that is visible at the queried
prices, arbitrary elsewhere. Nothing is said about how such labels are computed or at what
cost; in the preprint this is the feasibility test of its Section 3, and it is the expensive
part. The number of label queries is `2R`, linear in `R`, where `2 ^ (R - 1)` bounds the entry
ratio of the witnesses; the preprint's price theorem needs a number of queries polynomial in
`log R`. That every coordinate has a witness on some side (Farkas' lemma), and that it has one
of bounded ratio, are hypotheses of the corollary, not conclusions. They are proved in
`SPLP/SidesExist.lean` and `SPLP/SidesKappa.lean`, with the ratio bounded by the circuit
imbalance of the subspace.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- Coordinate `i` has a `+` witness of ratio at most `2 ^ (R - 1)`: a vector of `C` with all
entries nonnegative, positive `i`th entry, and any two positive entries in ratio at most
`2 ^ (R - 1)`. -/
def PlusWitness (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i ∧ ∀ j k, 0 < c j → 0 < c k → c j ≤ 2 ^ (R - 1) * c k

/-- Coordinate `i` has a `-` witness of ratio at most `2 ^ (R - 1)`: the same in the
orthogonal complement. -/
def MinusWitness (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i ∧ ∀ j k, 0 < u j → 0 < u k → u j ≤ 2 ^ (R - 1) * u k

omit [Fintype ι] in
theorem PlusWitness.plusSide {C : Submodule ℝ (ι → ℝ)} {R : ℕ} {i : ι}
    (h : PlusWitness C R i) : PlusSide C i := by
  obtain ⟨c, hC, hc, hi, -⟩ := h
  exact ⟨c, hC, hc, hi⟩

theorem MinusWitness.minusSide {C : Submodule ℝ (ι → ℝ)} {R : ℕ} {i : ι}
    (h : MinusWitness C R i) : MinusSide C i := by
  obtain ⟨u, hU, hu, hi, -⟩ := h
  exact ⟨u, hU, hu, hi⟩

/-- **The demands fit.** If any two positive entries of `c` are in ratio at most
`2 ^ (R - 1)`, with `R ≥ 1`, there is a shift `b` for which every demand `⌊log₂ (c j)⌋ + b`
on the support of `c` lies in `[1, R]`. -/
theorem exists_shift {R : ℕ} (hR : 1 ≤ R) {c : ι → ℝ} (hne : ∃ i, 0 < c i)
    (hratio : ∀ j k, 0 < c j → 0 < c k → c j ≤ 2 ^ (R - 1) * c k) :
    ∃ b : ℤ, ∀ j, 0 < c j →
      1 ≤ ⌊Real.logb 2 (c j)⌋ + b ∧ ⌊Real.logb 2 (c j)⌋ + b ≤ R := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (univ.filter (fun j => 0 < c j))
    (fun j => ⌊Real.logb 2 (c j)⌋) ⟨i, by simp [hi]⟩
  have hk0 : 0 < c k := by simpa using hk
  refine ⟨1 - ⌊Real.logb 2 (c k)⌋, fun j hj => ⟨?_, ?_⟩⟩
  · have := hmin j (by simp [hj])
    omega
  · have h1 : Real.logb 2 (c j) ≤ ((R - 1 : ℕ) : ℤ) + Real.logb 2 (c k) := by
      have h := (Real.logb_le_logb (b := 2) one_lt_two hj (by positivity)).2 (hratio j k hj hk0)
      rw [Real.logb_mul (by positivity) hk0.ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one] at h
      exact_mod_cast h
    have h2 := Int.floor_le_floor h1
    rw [Int.floor_intCast_add] at h2
    have h3 : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
    omega

/-- The walk meets the demands of a witness hypothesis whose demands lie in `[1, R]`: if the
labels at the steps `0, …, 2R - 1` are consistent, in the strict sense, with every witness
hypothesis of `c` on the side `h` with shift `b`, then after `2R` steps every coordinate of
the support of `c` is at least `1` on that side. -/
theorem walk_meets_witness (R : ℕ) (h : Bool) {c : ι → ℝ} {b : ℤ}
    (hrange : ∀ j, 0 < c j →
      1 ≤ ⌊Real.logb 2 (c j)⌋ + b ∧ ⌊Real.logb 2 (c j)⌋ + b ≤ R)
    (z : ℕ → ι → Bool)
    (hcons : ∀ H : Hyp ι (Fin (2 * R + 1)), H.IsWitness (intVal R) h c b → ∀ n, n < 2 * R →
      H.ConsistentAtPos (intVal R) (halfRun z (fun _ => 0) n) (z n)) :
    ∀ j, 0 < c j → 1 ≤ sgn h * halfRun z (fun _ => 0) (2 * R) j := by
  intro j hj
  have hw := witnessHyp_isWitness R h c b ⟨j, hj⟩
    (fun k hk => ⟨by have := (hrange k hk).1; omega, (hrange k hk).2⟩)
  have hmem : (j, h) ∈ (witnessHyp R h c b ⟨j, hj⟩).S := (hw.1 _).2 ⟨rfl, hj⟩
  have hm := lockstep_2R_pos R _ z (hcons _ hw) (j, h) hmem
  simp only [Hyp.surplus, sp] at hm
  rw [hw.2 _ hmem] at hm
  have h1 : (1 : ℝ) ≤ ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) := by exact_mod_cast (hrange j hj).1
  linarith

/-- **The half-step walk with ideal labels decides sides.** Let `R ≥ 1`. Start at the origin
and move every price by `1/2` in the direction of its label, for `2R` steps, where the label
vector `z n` used at step `n < 2R` is ideal at the current point. Let `x` be the point reached.
If coordinate `i` has a `+` witness with entry ratio at most `2 ^ (R - 1)` then `x i ≥ 1`, and
if it has such a `-` witness then `x i ≤ -1`. The labels are assumed ideal; nothing is said
about producing them. -/
theorem sides_of_ideal_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) := by
  constructor
  · rintro ⟨c, hC, hc, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := walk_meets_witness R true hb z
      (fun H hw n hn => ((hz n hn).consistentAt_plus hw hC hc).pos) i hi
    simpa [sgn] using h
  · rintro ⟨u, hU, hu, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := walk_meets_witness R false hb z
      (fun H hw n hn => ((hz n hn).consistentAt_minus hw hU hu).pos) i hi
    simp only [sgn, Bool.false_eq_true, ite_false] at h
    linarith

/-- **`2R` label queries decide all sides at once.** Under the assumptions of
`sides_of_ideal_walk`, if every coordinate has a witness of ratio at most `2 ^ (R - 1)` on one
of the two sides, then the sign vector of the point reached is the side vector: `x i > 0`
exactly when `i` is on the `+` side, and `x i < 0` exactly when `i` is on the `-` side. -/
theorem sign_eq_side_of_ideal_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n))
    (hall : ∀ i, PlusWitness C R i ∨ MinusWitness C R i) (i : ι) :
    (0 < halfRun z (fun _ => 0) (2 * R) i ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * R) i < 0 ↔ MinusSide C i) := by
  obtain ⟨hp, hm⟩ := sides_of_ideal_walk C R hR z hz i
  have hnot := not_plusSide_and_minusSide C i
  refine ⟨⟨fun hx => ?_, fun hs => ?_⟩, ⟨fun hx => ?_, fun hs => ?_⟩⟩
  · rcases hall i with h | h
    · exact h.plusSide
    · linarith [hm h]
  · rcases hall i with h | h
    · linarith [hp h]
    · exact absurd ⟨hs, h.minusSide⟩ hnot
  · rcases hall i with h | h
    · linarith [hp h]
    · exact h.minusSide
  · rcases hall i with h | h
    · exact absurd ⟨h.plusSide, hs⟩ hnot
    · linarith [hm h]

/-- **The assumption can be met.** For every subspace there is a label sequence that is ideal
at every point of its own half-step walk from the origin. -/
theorem exists_ideal_walk_labels (C : Submodule ℝ (ι → ℝ)) :
    ∃ z : ℕ → ι → Bool, ∀ n, IdealLabel C (halfRun z (fun _ => 0) n) (z n) := by
  obtain ⟨z, hz⟩ := exists_halfRun_labels
    (fun p => Classical.choose (exists_idealLabel C p)) (fun _ => (0 : ℝ))
  exact ⟨z, fun n => by rw [hz n]; exact Classical.choose_spec (exists_idealLabel C _)⟩

/-! ### The instance of the preprint's Figure 1 -/

/-- The vector `(1/16, 1)`. -/
noncomputable def fig1 : Fin 2 → ℝ := ![1 / 16, 1]

/-- Both coordinates of `span {(1/16, 1)}` have a `+` witness of ratio `16 = 2 ^ (5 - 1)`. -/
theorem fig1_plusWitness (i : Fin 2) : PlusWitness (Submodule.span ℝ {fig1}) 5 i := by
  refine ⟨fig1, Submodule.subset_span rfl, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [fig1]
  · fin_cases i <;> simp [fig1]
  · intro j k _ _
    fin_cases j <;> fin_cases k <;> norm_num [fig1]

/-- **Figure 1.** For `C = span {(1/16, 1)}` and `R = 5`: after ten steps of the half-step
walk with ideal labels, both prices are at least `1`. -/
theorem figure1_walk (z : ℕ → Fin 2 → Bool)
    (hz : ∀ n, n < 10 →
      IdealLabel (Submodule.span ℝ {fig1}) (halfRun z (fun _ => 0) n) (z n)) (i : Fin 2) :
    1 ≤ halfRun z (fun _ => 0) 10 i :=
  (sides_of_ideal_walk (Submodule.span ℝ {fig1}) 5 (by norm_num) z hz i).1 (fig1_plusWitness i)

/-- The vector `(1, -1/16)`, orthogonal to `(1/16, 1)`. -/
noncomputable def fig1perp : Fin 2 → ℝ := ![1, -(1 / 16)]

theorem fig1_mem_orth : fig1 ∈ orth (Submodule.span ℝ {fig1perp}) := by
  intro c hc
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
  simp [Fin.sum_univ_two, fig1, fig1perp]

/-- **The `-` side of the same picture.** For `C = span {(1, -1/16)}`, whose orthogonal
complement contains `(1/16, 1)`, and `R = 5`: after ten steps of the half-step walk with ideal
labels, both prices are at most `-1`. -/
theorem figure1_walk_minus (z : ℕ → Fin 2 → Bool)
    (hz : ∀ n, n < 10 →
      IdealLabel (Submodule.span ℝ {fig1perp}) (halfRun z (fun _ => 0) n) (z n)) (i : Fin 2) :
    halfRun z (fun _ => 0) 10 i ≤ -1 := by
  refine (sides_of_ideal_walk (Submodule.span ℝ {fig1perp}) 5 (by norm_num) z hz i).2
    ⟨fig1, fig1_mem_orth, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [fig1]
  · fin_cases i <;> simp [fig1]
  · intro j k _ _
    fin_cases j <;> fin_cases k <;> norm_num [fig1]

end SPLP
