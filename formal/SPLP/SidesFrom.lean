import SPLP.SidesWalk
import SPLP.WalkFrom
import SPLP.RoundingGrid

/-!
# The walk with ideal labels from predicted prices

`sides_of_ideal_walk` (`SPLP/SidesWalk.lean`) starts the half-step walk at the origin. Here it
starts at an arbitrary **integral** price vector `p₀`, a prediction. Everything is in terms of
ideal labels (`IdealLabel`); nothing is said about producing a label. The abstract theorem
used is `walkFrom_meets` (`SPLP/WalkFrom.lean`).

Notation: `c ∈ C` is a nonnegative vector (a `+` witness), `b : ℤ` a shift, and the demand of
coordinate `j` of the support of `c` is `⌊log₂ (c j)⌋ + b`. For a `-` witness `u ∈ orth C` the
demand is on `-x j`.

## Two different conclusions

**(a) The final prices meet the demands.** `ideal_walk_from_meets_plus` (and `_minus`): for
**any** shift `b`, if every demand exceeds the predicted price by at most `B`
(`⌊log₂ (c j)⌋ + b - p₀ j ≤ B` on the support; demands already met cost nothing), then after
`2B` queries the point `x` satisfies, on the support of `c`,
`⌊log₂ (c j)⌋ + b ≤ x j ≤ p₀ j + B` and `c j * 2 ^ (-x j) < 2 ^ (1 - b)`: every scaled entry
of the witness is below `2 · 2 ^ (-b)`, and no price moved by more than `B`.
`ideal_walk_near_demands_plus` (and `_minus`) expresses `B` through the prediction: if
`pstar j = ⌊log₂ (c j)⌋ + b` on the support and `|p₀ j - pstar j| ≤ E` there, then `B = E`
(constant `0`): after `2E` queries `pstar j ≤ x j ≤ pstar j + 2E` and
`2 ^ (-b - 2E) ≤ c j * 2 ^ (-x j) < 2 ^ (1 - b)`.

This conclusion does **not** decide a side. It is a statement about `x` and the unknown
`c, b`; in terms of `p₀` and `E` alone it says `x j ≥ p₀ j - E`, which holds for every label
sequence (`walkFrom_dist_le`). It also does not make the witness visible or better balanced:
what is proved is that the final scaled entries lie in `[2 ^ (-b - 2E), 2 ^ (1 - b))`, a factor
`2 ^ (2E + 1)`. (Not formalized: the same factor already holds at `p₀`, and a coordinate whose
demand was met at `p₀` with room to spare may stay invisible.)

**(b) A side decision, anchored at the prediction.** The sign of `x i` decides a side in
`sides_of_ideal_walk` because all demands were shifted to be at least `1` above the starting
point. From `p₀` the same must hold relative to `p₀`, and the decision is the sign of
`x i - p₀ i`:

* `PlusWitnessAt C p B i`: some nonnegative `c ∈ C` with `c i > 0` whose scaled entries
  `c j * 2 ^ (-p j)` on its support are in ratio at most `2 ^ (B - 1)`. `MinusWitnessAt`: the
  same in `orth C` with `u j * 2 ^ (p j)`. For `p = 0` these are `PlusWitness C B i` and
  `MinusWitness C B i`.
* `sides_of_ideal_walk_from`: for `B ≥ 1`, with ideal labels at the first `2B` points of the
  walk from `p₀`, the point `x` after `2B` steps has `x i ≥ p₀ i + 1` if `PlusWitnessAt C p₀ B i`
  and `x i ≤ p₀ i - 1` if `MinusWitnessAt C p₀ B i`. `sign_eq_side_from` is the corollary when
  every coordinate has such a witness.

How large `B` must be for a prediction within `E` of balanced prices (`B = 2E + k + 1`, and
`B ≤ E + O(1)` is false) is in `SPLP/SidesPredict.lean`.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-! ### Scaled entries at a point that meets a demand -/

theorem scaled_eq_rpow {x q : ℝ} (hx : 0 < x) :
    x * (2 : ℝ) ^ (-q) = (2 : ℝ) ^ (Real.logb 2 x - q) := by
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hx]

/-- If `q` meets the demand `⌊log₂ x⌋ + b`, the scaled entry `x * 2 ^ (-q)` is below
`2 ^ (1 - b)`. -/
theorem scaled_lt_of_demand_le {x q : ℝ} (hx : 0 < x) {b : ℤ}
    (h : ((⌊Real.logb 2 x⌋ + b : ℤ) : ℝ) ≤ q) : x * (2 : ℝ) ^ (-q) < (2 : ℝ) ^ (1 - (b : ℝ)) := by
  rw [scaled_eq_rpow hx]
  refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
  push_cast at h
  linarith [Int.lt_floor_add_one (Real.logb 2 x)]

/-- If `q` exceeds the demand `⌊log₂ x⌋ + b` by at most `D`, the scaled entry `x * 2 ^ (-q)`
is at least `2 ^ (-b - D)`. -/
theorem scaled_ge_of_le_demand_add {x q D : ℝ} (hx : 0 < x) {b : ℤ}
    (h : q ≤ ((⌊Real.logb 2 x⌋ + b : ℤ) : ℝ) + D) :
    (2 : ℝ) ^ (-(b : ℝ) - D) ≤ x * (2 : ℝ) ^ (-q) := by
  rw [scaled_eq_rpow hx]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast at h
  linarith [Int.floor_le (Real.logb 2 x)]

variable [Fintype ι]

/-! ### (a) The final prices meet the demands -/

/-- The walk from `p₀` meets the demands of a witness hypothesis, on either side `h`: if every
demand `⌊log₂ (c j)⌋ + b` exceeds the signed price `sgn h * p₀ j` by at most `B`, and the
labels at the steps `0, …, 2B - 1` are consistent in the weak sense with every witness
hypothesis of `c` on the side `h` with shift `b`, then after `2B` steps every demand is met. -/
theorem walkFrom_meets_witness (h : Bool) {c : ι → ℝ} (b : ℤ) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (B : ℕ)
    (hB : ∀ j, 0 < c j → ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) - sgn h * p₀ j ≤ B)
    (z : ℕ → ι → Bool)
    (hcons : ∀ H : Hyp ι ℤ, H.IsWitness ival h c b → ∀ n, n < 2 * B →
      H.ConsistentAtPos ival (halfRun z p₀ n) (z n)) :
    ∀ j, 0 < c j →
      ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) ≤ sgn h * halfRun z p₀ (2 * B) j := by
  intro j hj
  have hw : (witnessHypInt h c b ⟨j, hj⟩).IsWitness ival h c b :=
    witnessHypInt_isWitness h c b ⟨j, hj⟩
  have hmem : (j, h) ∈ (witnessHypInt h c b ⟨j, hj⟩).S := (hw.1 _).2 ⟨rfl, hj⟩
  have hint : (witnessHypInt h c b ⟨j, hj⟩).IntAt ival p₀ :=
    Hyp.intAt_of_int ival _ _ (fun v => ⟨v, rfl⟩) hp
  have hBs : ∀ s ∈ (witnessHypInt h c b ⟨j, hj⟩).S,
      (witnessHypInt h c b ⟨j, hj⟩).surplus ival p₀ s ≤ B := by
    intro s hs
    obtain ⟨hs2, hs1⟩ := (hw.1 s).1 hs
    have h1 := hB s.1 hs1
    simp only [Hyp.surplus, sp]
    rw [hw.2 s hs, hs2]
    exact h1
  have hm := walkFrom_meets z p₀ hint B hBs (hcons _ hw) (j, h) hmem
  simp only [Hyp.surplus, sp] at hm
  rw [hw.2 _ hmem] at hm
  linarith

/-- **Predicted prices, `+` side: the final prices meet the demands.** Let `c ∈ C` have all
entries `≥ 0`, let `b` be any integer shift and `p₀` an integral price vector such that
`⌊log₂ (c j)⌋ + b - p₀ j ≤ B` on the support of `c`. Walk from `p₀` for `2B` half-steps with
labels ideal at the current point. Then for every `j` in the support of `c` the point `x`
reached satisfies `⌊log₂ (c j)⌋ + b ≤ x j ≤ p₀ j + B` and `c j * 2 ^ (-x j) < 2 ^ (1 - b)`.
This does not decide a side: see the module docstring. -/
theorem ideal_walk_from_meets_plus (C : Submodule ℝ (ι → ℝ)) {c : ι → ℝ} (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) (b : ℤ) (p₀ : ι → ℝ) (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (B : ℕ)
    (hB : ∀ j, 0 < c j → ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) - p₀ j ≤ B)
    (z : ℕ → ι → Bool) (hz : ∀ n, n < 2 * B → IdealLabel C (halfRun z p₀ n) (z n)) :
    ∀ j, 0 < c j →
      ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) ≤ halfRun z p₀ (2 * B) j ∧
      halfRun z p₀ (2 * B) j ≤ p₀ j + B ∧
      c j * (2 : ℝ) ^ (-halfRun z p₀ (2 * B) j) < (2 : ℝ) ^ (1 - (b : ℝ)) := by
  intro j hj
  have h1 := walkFrom_meets_witness true b p₀ hp B
    (fun k hk => by simpa [sgn] using hB k hk) z
    (fun H hw n hn => ((hz n hn).consistentAt_plus hw hC hc).pos) j hj
  simp only [sgn, ite_true, one_mul] at h1
  have h2 := (abs_le.1 (walkFrom_dist_le z p₀ B j)).2
  exact ⟨h1, by linarith, scaled_lt_of_demand_le hj h1⟩

/-- **Predicted prices, `-` side: the final prices meet the demands.** Let `u ∈ orth C` have
all entries `≥ 0`, with `⌊log₂ (u j)⌋ + b + p₀ j ≤ B` on its support. After `2B` half-steps
from the integral point `p₀` with ideal labels, for every `j` in the support of `u` the point
`x` reached satisfies `p₀ j - B ≤ x j ≤ -(⌊log₂ (u j)⌋ + b)` and
`u j * 2 ^ (x j) < 2 ^ (1 - b)`. -/
theorem ideal_walk_from_meets_minus (C : Submodule ℝ (ι → ℝ)) {u : ι → ℝ} (hU : u ∈ orth C)
    (hu : ∀ j, 0 ≤ u j) (b : ℤ) (p₀ : ι → ℝ) (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (B : ℕ)
    (hB : ∀ j, 0 < u j → ((⌊Real.logb 2 (u j)⌋ + b : ℤ) : ℝ) + p₀ j ≤ B)
    (z : ℕ → ι → Bool) (hz : ∀ n, n < 2 * B → IdealLabel C (halfRun z p₀ n) (z n)) :
    ∀ j, 0 < u j →
      halfRun z p₀ (2 * B) j ≤ -((⌊Real.logb 2 (u j)⌋ + b : ℤ) : ℝ) ∧
      p₀ j - B ≤ halfRun z p₀ (2 * B) j ∧
      u j * (2 : ℝ) ^ (halfRun z p₀ (2 * B) j) < (2 : ℝ) ^ (1 - (b : ℝ)) := by
  intro j hj
  have h1 := walkFrom_meets_witness false b p₀ hp B
    (fun k hk => by simpa [sgn] using hB k hk) z
    (fun H hw n hn => ((hz n hn).consistentAt_minus hw hU hu).pos) j hj
  simp only [sgn, Bool.false_eq_true, ite_false, neg_mul, one_mul] at h1
  have h2 := (abs_le.1 (walkFrom_dist_le z p₀ B j)).1
  have h3 := scaled_lt_of_demand_le hj h1
  rw [neg_neg] at h3
  exact ⟨by linarith, by linarith, h3⟩

/-- **Prediction within `E` of the demands, `+` side: `2E` queries.** If `pstar` equals the
demand `⌊log₂ (c j)⌋ + b` on the support of `c` and the integral prediction `p₀` is within
`E` of `pstar` there, then after `2E` half-steps from `p₀` with ideal labels the point `x`
satisfies, on the support, `pstar j ≤ x j ≤ pstar j + 2E` and
`2 ^ (-b - 2E) ≤ c j * 2 ^ (-x j) < 2 ^ (1 - b)`. So `B = E`. -/
theorem ideal_walk_near_demands_plus (C : Submodule ℝ (ι → ℝ)) {c : ι → ℝ} (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) (b : ℤ) (pstar p₀ : ι → ℝ) (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (E : ℕ)
    (hstar : ∀ j, 0 < c j → pstar j = ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ))
    (hE : ∀ j, 0 < c j → |p₀ j - pstar j| ≤ E)
    (z : ℕ → ι → Bool) (hz : ∀ n, n < 2 * E → IdealLabel C (halfRun z p₀ n) (z n)) :
    ∀ j, 0 < c j →
      pstar j ≤ halfRun z p₀ (2 * E) j ∧ halfRun z p₀ (2 * E) j ≤ pstar j + 2 * E ∧
      (2 : ℝ) ^ (-(b : ℝ) - 2 * E) ≤ c j * (2 : ℝ) ^ (-halfRun z p₀ (2 * E) j) ∧
      c j * (2 : ℝ) ^ (-halfRun z p₀ (2 * E) j) < (2 : ℝ) ^ (1 - (b : ℝ)) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := ideal_walk_from_meets_plus C hC hc b p₀ hp E
    (fun k hk => by have := (abs_le.1 (hE k hk)).1; rw [hstar k hk] at this; linarith)
    z hz j hj
  have h4 := (abs_le.1 (hE j hj)).2
  have h5 : halfRun z p₀ (2 * E) j ≤ pstar j + 2 * E := by linarith
  refine ⟨by rw [hstar j hj]; exact h1, h5, ?_, h3⟩
  rw [hstar j hj] at h5
  exact scaled_ge_of_le_demand_add hj h5

/-- **Prediction within `E` of the demands, `-` side: `2E` queries.** For `u ∈ orth C` the
demands are on `-x`: if `pstar j = -(⌊log₂ (u j)⌋ + b)` on the support of `u` and `p₀` is
within `E` of `pstar` there, then after `2E` half-steps `pstar j - 2E ≤ x j ≤ pstar j` and
`2 ^ (-b - 2E) ≤ u j * 2 ^ (x j) < 2 ^ (1 - b)` on the support. -/
theorem ideal_walk_near_demands_minus (C : Submodule ℝ (ι → ℝ)) {u : ι → ℝ} (hU : u ∈ orth C)
    (hu : ∀ j, 0 ≤ u j) (b : ℤ) (pstar p₀ : ι → ℝ) (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (E : ℕ)
    (hstar : ∀ j, 0 < u j → pstar j = -((⌊Real.logb 2 (u j)⌋ + b : ℤ) : ℝ))
    (hE : ∀ j, 0 < u j → |p₀ j - pstar j| ≤ E)
    (z : ℕ → ι → Bool) (hz : ∀ n, n < 2 * E → IdealLabel C (halfRun z p₀ n) (z n)) :
    ∀ j, 0 < u j →
      pstar j - 2 * E ≤ halfRun z p₀ (2 * E) j ∧ halfRun z p₀ (2 * E) j ≤ pstar j ∧
      (2 : ℝ) ^ (-(b : ℝ) - 2 * E) ≤ u j * (2 : ℝ) ^ (halfRun z p₀ (2 * E) j) ∧
      u j * (2 : ℝ) ^ (halfRun z p₀ (2 * E) j) < (2 : ℝ) ^ (1 - (b : ℝ)) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := ideal_walk_from_meets_minus C hU hu b p₀ hp E
    (fun k hk => by have := (abs_le.1 (hE k hk)).2; rw [hstar k hk] at this; linarith)
    z hz j hj
  have h4 := (abs_le.1 (hE j hj)).1
  have h5 : pstar j - 2 * E ≤ halfRun z p₀ (2 * E) j := by linarith
  refine ⟨h5, by rw [hstar j hj]; exact h1, ?_, h3⟩
  rw [hstar j hj] at h5
  have h6 := scaled_ge_of_le_demand_add (q := -halfRun z p₀ (2 * E) j) (D := 2 * E) hj
    (by linarith)
  rwa [neg_neg] at h6

/-! ### (b) A side decision anchored at the prediction -/

/-- Coordinate `i` has a `+` witness that the prices `p` balance within `2 ^ (B - 1)`: a
vector of `C` with all entries nonnegative, positive `i`th entry, and any two scaled entries
`c j * 2 ^ (-p j)` on its support in ratio at most `2 ^ (B - 1)`. -/
def PlusWitnessAt (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (B : ℕ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i ∧
    ∀ j k, 0 < c j → 0 < c k → c j * (2 : ℝ) ^ (-p j) ≤ 2 ^ (B - 1) * (c k * (2 : ℝ) ^ (-p k))

/-- Coordinate `i` has a `-` witness that the prices `p` balance within `2 ^ (B - 1)`: the
same in the orthogonal complement, with the scaled entries `u j * 2 ^ (p j)`. -/
def MinusWitnessAt (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (B : ℕ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i ∧
    ∀ j k, 0 < u j → 0 < u k → u j * (2 : ℝ) ^ (p j) ≤ 2 ^ (B - 1) * (u k * (2 : ℝ) ^ (p k))

omit [Fintype ι] in
theorem PlusWitnessAt.plusSide {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {B : ℕ} {i : ι}
    (h : PlusWitnessAt C p B i) : PlusSide C i := by
  obtain ⟨c, hC, hc, hi, -⟩ := h
  exact ⟨c, hC, hc, hi⟩

theorem MinusWitnessAt.minusSide {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {B : ℕ} {i : ι}
    (h : MinusWitnessAt C p B i) : MinusSide C i := by
  obtain ⟨u, hU, hu, hi, -⟩ := h
  exact ⟨u, hU, hu, hi⟩

omit [Fintype ι] in
/-- At the origin, `PlusWitnessAt` is `PlusWitness`. -/
theorem plusWitnessAt_zero {C : Submodule ℝ (ι → ℝ)} {B : ℕ} {i : ι} :
    PlusWitnessAt C (fun _ => 0) B i ↔ PlusWitness C B i := by
  simp [PlusWitnessAt, PlusWitness]

/-- At the origin, `MinusWitnessAt` is `MinusWitness`. -/
theorem minusWitnessAt_zero {C : Submodule ℝ (ι → ℝ)} {B : ℕ} {i : ι} :
    MinusWitnessAt C (fun _ => 0) B i ↔ MinusWitness C B i := by
  simp [MinusWitnessAt, MinusWitness]

/-- **The demands fit above the weights.** If the entries `c j * 2 ^ (q j)` on the support of
`c` are in ratio at most `2 ^ (B - 1)`, with `B ≥ 1` and `q` integral, there is a shift `b`
with `1 ≤ ⌊log₂ (c j)⌋ + b + q j ≤ B` on the support. -/
theorem exists_shift_at {B : ℕ} (hB : 1 ≤ B) {c : ι → ℝ} (q : ι → ℝ)
    (hq : ∀ i, ∃ k : ℤ, q i = k) (hne : ∃ i, 0 < c i)
    (hratio : ∀ j k, 0 < c j → 0 < c k →
      c j * (2 : ℝ) ^ (q j) ≤ 2 ^ (B - 1) * (c k * (2 : ℝ) ^ (q k))) :
    ∃ b : ℤ, ∀ j, 0 < c j →
      1 ≤ ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) + q j ∧
      ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) + q j ≤ B := by
  have hpos : ∀ j, 0 < c j * (2 : ℝ) ^ (q j) ↔ 0 < c j := fun j =>
    mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos two_pos _)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨b, hb⟩ := exists_shift hB (c := fun j => c j * (2 : ℝ) ^ (q j)) ⟨i, (hpos i).2 hi⟩
    (fun j k hj hk => hratio j k ((hpos j).1 hj) ((hpos k).1 hk))
  refine ⟨b, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := hq j
  have h := hb j ((hpos j).2 hj)
  have e : Real.logb 2 (c j * (2 : ℝ) ^ (q j)) = Real.logb 2 (c j) + (k : ℝ) := by
    rw [Real.logb_mul hj.ne' (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num), hk]
  simp only [e, Int.floor_add_intCast] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((1 : ℤ) : ℝ) ≤ ((⌊Real.logb 2 (c j)⌋ + k + b : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((⌊Real.logb 2 (c j)⌋ + k + b : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast h2
  rw [hk]
  push_cast at h1' h2' ⊢
  constructor <;> linarith

/-- **Predicted prices decide sides relative to the prediction.** Let `p₀` be an integral
price vector and `B ≥ 1`. Walk from `p₀` for `2B` half-steps, the label vector at each step
being ideal at the current point, and let `x` be the point reached. If coordinate `i` has a
`+` witness whose scaled entries at `p₀` are in ratio at most `2 ^ (B - 1)` then
`x i ≥ p₀ i + 1`, and if it has such a `-` witness then `x i ≤ p₀ i - 1`. For `p₀ = 0` this is
`sides_of_ideal_walk`. The decision is the sign of `x i - p₀ i`, not of `x i`. -/
theorem sides_of_ideal_walk_from (C : Submodule ℝ (ι → ℝ)) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (B : ℕ) (hB : 1 ≤ B) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * B → IdealLabel C (halfRun z p₀ n) (z n)) (i : ι) :
    (PlusWitnessAt C p₀ B i → p₀ i + 1 ≤ halfRun z p₀ (2 * B) i) ∧
    (MinusWitnessAt C p₀ B i → halfRun z p₀ (2 * B) i ≤ p₀ i - 1) := by
  constructor
  · rintro ⟨c, hC, hc, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift_at hB (fun j => -p₀ j)
      (fun j => by obtain ⟨k, hk⟩ := hp j; exact ⟨-k, by rw [hk]; push_cast; ring⟩)
      ⟨i, hi⟩ hr
    have h := (ideal_walk_from_meets_plus C hC hc b p₀ hp B
      (fun j hj => by linarith [(hb j hj).2]) z hz i hi).1
    linarith [(hb i hi).1]
  · rintro ⟨u, hU, hu, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift_at hB p₀ hp ⟨i, hi⟩ hr
    have h := (ideal_walk_from_meets_minus C hU hu b p₀ hp B
      (fun j hj => (hb j hj).2) z hz i hi).1
    linarith [(hb i hi).1]

/-- **`2B` queries from the prediction decide all sides at once**, when every coordinate has a
witness, on one of the two sides, that `p₀` balances within `2 ^ (B - 1)`: `x i > p₀ i`
exactly on the `+` side and `x i < p₀ i` exactly on the `-` side. -/
theorem sign_eq_side_from (C : Submodule ℝ (ι → ℝ)) (p₀ : ι → ℝ)
    (hp : ∀ i, ∃ k : ℤ, p₀ i = k) (B : ℕ) (hB : 1 ≤ B) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * B → IdealLabel C (halfRun z p₀ n) (z n))
    (hall : ∀ i, PlusWitnessAt C p₀ B i ∨ MinusWitnessAt C p₀ B i) (i : ι) :
    (p₀ i < halfRun z p₀ (2 * B) i ↔ PlusSide C i) ∧
    (halfRun z p₀ (2 * B) i < p₀ i ↔ MinusSide C i) := by
  obtain ⟨hpl, hm⟩ := sides_of_ideal_walk_from C p₀ hp B hB z hz i
  have hnot := not_plusSide_and_minusSide C i
  refine ⟨⟨fun hx => ?_, fun hs => ?_⟩, ⟨fun hx => ?_, fun hs => ?_⟩⟩
  · rcases hall i with h | h
    · exact h.plusSide
    · linarith [hm h]
  · rcases hall i with h | h
    · linarith [hpl h]
    · exact absurd ⟨hs, h.minusSide⟩ hnot
  · rcases hall i with h | h
    · linarith [hpl h]
    · exact h.minusSide
  · rcases hall i with h | h
    · exact absurd ⟨h.plusSide, hs⟩ hnot
    · linarith [hm h]

end SPLP
