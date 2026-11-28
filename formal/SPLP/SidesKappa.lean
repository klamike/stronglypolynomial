import SPLP.SidesExist

/-!
# The circuit imbalance of a subspace bounds the length of the walk

`SPLP/SidesWalk.lean` proves that `2R` steps of the half-step walk with ideal labels put
every coordinate that has a witness of entry ratio at most `2 ^ (R - 1)` on the correct side
of zero, and its corollary `sign_eq_side_of_ideal_walk` assumes that every coordinate has such
a witness. `SPLP/SidesExist.lean` proves that every coordinate has a side and a nonnegative
circuit as witness. This file bounds the ratio of that witness by a number that depends only
on the subspace, and removes the assumption.

## Definitions

* `imbalanceSet C`: the numbers `|g j| / |g k|` for `g` a circuit of `C` and `g k ≠ 0`.
* `circuitImbalance C : ℝ`: the supremum of `imbalanceSet C` (the circuit imbalance measure
  `κ` of `C`). The set is finite (`imbalanceSet_finite`), so the supremum is a maximum when
  `C ≠ 0`; it is `0` when `C` has no circuit.
* `kappaRank C : ℕ := ⌈log₂ (max (κ C) (κ (orth C)))⌉₊ + 1`.
* `sideRank C : ℕ`: the least `R ≥ 1` such that every coordinate has a `PlusWitness C R` or a
  `MinusWitness C R` (it exists: `exists_uniform_witness`).

## Results

* `IsCircuit.abs_le`: `|g j| ≤ κ C * |g k|` for a circuit `g` and `g k ≠ 0`.
* `PlusSide.plusWitness`, `MinusSide.minusWitness`: a coordinate on a side has a witness of
  ratio at most `2 ^ (R - 1)` as soon as `κ C ≤ 2 ^ (R - 1)`, respectively
  `κ (orth C) ≤ 2 ^ (R - 1)`.
* `sideRank_le_kappaRank`: `sideRank C ≤ kappaRank C = ⌈log₂ max(κ C, κ (orth C))⌉₊ + 1`.
* `sign_eq_side_of_ideal_walk_sideRank`: for every `R ≥ sideRank C`, with ideal labels at the
  first `2R` points of the half-step walk from the origin, the point `x` reached after `2R`
  steps has `x i ≥ 1` on the `+` side and `x i ≤ -1` on the `-` side, and every coordinate is
  on exactly one side. No hypothesis on witnesses.
* `sign_eq_side_of_ideal_walk_kappa`: the same sign statement with `R = kappaRank C`.
* `kappaRank_fig1`: for the line of the preprint's Figure 1, `kappaRank = 5`, the value of `R`
  used in `figure1_walk`.

## What is assumed, and what this does not say

The labels are still **assumed** ideal at each queried point; nothing is said about computing
them or about the cost of doing so. The number of label queries is `2 * kappaRank C`, linear
in `log₂ κ`: this is a statement about a condition number of the subspace, not about its
dimension or the bit size of a description, and `κ` can be arbitrarily large for a fixed
number of coordinates. The preprint's price theorem needs a number of queries polynomial in
the logarithm of its range; nothing of that kind is proved here.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The circuit imbalance -/

/-- The ratios `|g j| / |g k|` of the entries of the circuits `g` of `C`, for `g k ≠ 0`. -/
def imbalanceSet (C : Submodule ℝ (ι → ℝ)) : Set ℝ :=
  {r | ∃ g, IsCircuit C g ∧ ∃ j k, g k ≠ 0 ∧ r = |g j| / |g k|}

/-- The circuit imbalance `κ` of `C`: the supremum of `|g j| / |g k|` over the circuits `g` of
`C` and the coordinates `j`, `k` with `g k ≠ 0`. It is `0` if `C` has no circuit. -/
noncomputable def circuitImbalance (C : Submodule ℝ (ι → ℝ)) : ℝ := sSup (imbalanceSet C)

/-- The set of circuit ratios is finite: circuits with the same support are proportional, and
there are finitely many supports. -/
theorem imbalanceSet_finite (C : Submodule ℝ (ι → ℝ)) : (imbalanceSet C).Finite := by
  classical
  -- one circuit per support
  let rep : Finset ι → ι → ℝ := fun S =>
    if h : ∃ g, IsCircuit C g ∧ ∀ j, j ∈ S ↔ g j ≠ 0 then Classical.choose h else 0
  refine (Set.finite_range
    (fun x : Finset ι × ι × ι => |rep x.1 x.2.1| / |rep x.1 x.2.2|)).subset ?_
  rintro r ⟨g, hg, j, k, hk, rfl⟩
  have h : ∃ g', IsCircuit C g' ∧ ∀ j, j ∈ univ.filter (fun j => g j ≠ 0) ↔ g' j ≠ 0 :=
    ⟨g, hg, fun j => by simp⟩
  obtain ⟨hg', hs⟩ := Classical.choose_spec h
  have hrep : rep (univ.filter (fun j => g j ≠ 0)) = Classical.choose h := dite_eq_left h
  generalize Classical.choose h = g' at hg' hs hrep
  have hsub : ∀ j, g j = 0 → g' j = 0 := fun j hj => by
    by_contra hne
    have := (hs j).2 hne
    simp [hj] at this
  have hk' : g' k ≠ 0 := (hs k).1 (by simp [hk])
  obtain ⟨a, ha, e⟩ : ∃ a : ℝ, a ≠ 0 ∧ g = a • g' :=
    ⟨_, div_ne_zero hk hk', hg.eq_smul hg'.1 hsub hk'⟩
  refine ⟨(univ.filter (fun j => g j ≠ 0), j, k), ?_⟩
  have ej : g j = a * g' j := congrFun e j
  have ek : g k = a * g' k := congrFun e k
  show |rep (univ.filter (fun j => g j ≠ 0)) j| / |rep (univ.filter (fun j => g j ≠ 0)) k|
    = |g j| / |g k|
  rw [hrep, ej, ek, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 ha)]

theorem imbalanceSet_bddAbove (C : Submodule ℝ (ι → ℝ)) : BddAbove (imbalanceSet C) :=
  (imbalanceSet_finite C).bddAbove

omit [Fintype ι] in
theorem circuitImbalance_nonneg (C : Submodule ℝ (ι → ℝ)) : 0 ≤ circuitImbalance C :=
  Real.sSup_nonneg (by rintro r ⟨g, -, j, k, -, rfl⟩; positivity)

/-- **The entries of a circuit are within a factor `κ` of each other.** -/
theorem IsCircuit.abs_le {C : Submodule ℝ (ι → ℝ)} {g : ι → ℝ} (hg : IsCircuit C g) (j : ι)
    {k : ι} (hk : g k ≠ 0) : |g j| ≤ circuitImbalance C * |g k| := by
  have h : |g j| / |g k| ≤ circuitImbalance C :=
    le_csSup (imbalanceSet_bddAbove C) ⟨g, hg, j, k, hk, rfl⟩
  rwa [div_le_iff₀ (abs_pos.2 hk)] at h

omit [Fintype ι] in
/-- `κ C ≤ B` as soon as the entries of every circuit are within a factor `B ≥ 0`. -/
theorem circuitImbalance_le {C : Submodule ℝ (ι → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ g, IsCircuit C g → ∀ j k, g k ≠ 0 → |g j| ≤ B * |g k|) :
    circuitImbalance C ≤ B := by
  refine Real.sSup_le ?_ hB
  rintro r ⟨g, hg, j, k, hk, rfl⟩
  rw [div_le_iff₀ (abs_pos.2 hk)]
  exact h g hg j k hk

/-! ### Witnesses of bounded ratio -/

/-- A coordinate on the `+` side has a witness of ratio at most `2 ^ (R - 1)` when
`κ C ≤ 2 ^ (R - 1)`. -/
theorem PlusSide.plusWitness {C : Submodule ℝ (ι → ℝ)} {i : ι} {R : ℕ} (h : PlusSide C i)
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) : PlusWitness C R i := by
  obtain ⟨c, hc, hnn, hi⟩ := h.exists_circuit
  refine ⟨c, hc.1, hnn, hi, fun j k hj hk => ?_⟩
  have h1 := hc.abs_le j hk.ne'
  rw [abs_of_pos hj, abs_of_pos hk] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hκ hk.le)

/-- A coordinate on the `-` side has a witness of ratio at most `2 ^ (R - 1)` when
`κ (orth C) ≤ 2 ^ (R - 1)`. -/
theorem MinusSide.minusWitness {C : Submodule ℝ (ι → ℝ)} {i : ι} {R : ℕ} (h : MinusSide C i)
    (hκ : circuitImbalance (orth C) ≤ 2 ^ (R - 1)) : MinusWitness C R i :=
  PlusSide.plusWitness (C := orth C) h hκ

omit [Fintype ι] in
theorem PlusWitness.mono {C : Submodule ℝ (ι → ℝ)} {i : ι} {R R' : ℕ} (hRR : R ≤ R')
    (h : PlusWitness C R i) : PlusWitness C R' i := by
  obtain ⟨c, hC, hc, hi, hr⟩ := h
  refine ⟨c, hC, hc, hi, fun j k hj hk => (hr j k hj hk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_right hRR 1)) hk.le

theorem MinusWitness.mono {C : Submodule ℝ (ι → ℝ)} {i : ι} {R R' : ℕ} (hRR : R ≤ R')
    (h : MinusWitness C R i) : MinusWitness C R' i :=
  PlusWitness.mono (C := orth C) hRR h

/-- **Every coordinate has a witness of ratio at most `2 ^ (R - 1)`** when the circuit
imbalances of `C` and of `orth C` are at most `2 ^ (R - 1)`. -/
theorem plusWitness_or_minusWitness (C : Submodule ℝ (ι → ℝ)) {R : ℕ}
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (hκ' : circuitImbalance (orth C) ≤ 2 ^ (R - 1))
    (i : ι) : PlusWitness C R i ∨ MinusWitness C R i :=
  (plusSide_or_minusSide C i).imp (fun h => h.plusWitness hκ) (fun h => h.minusWitness hκ')

/-! ### The rank -/

/-- `⌈log₂ max(κ C, κ (orth C))⌉₊ + 1`. -/
noncomputable def kappaRank (C : Submodule ℝ (ι → ℝ)) : ℕ :=
  ⌈Real.logb 2 (max (circuitImbalance C) (circuitImbalance (orth C)))⌉₊ + 1

theorem le_two_pow_ceil_logb {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 ^ ⌈Real.logb 2 x⌉₊ := by
  rcases hx.eq_or_lt with rfl | h
  · positivity
  · calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) h).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 x⌉₊ := Real.rpow_natCast _ _

theorem one_le_kappaRank (C : Submodule ℝ (ι → ℝ)) : 1 ≤ kappaRank C := Nat.le_add_left _ _

/-- Both circuit imbalances are at most `2 ^ (kappaRank C - 1)`. -/
theorem circuitImbalance_le_kappaRank (C : Submodule ℝ (ι → ℝ)) :
    circuitImbalance C ≤ 2 ^ (kappaRank C - 1) ∧
      circuitImbalance (orth C) ≤ 2 ^ (kappaRank C - 1) := by
  have h := le_two_pow_ceil_logb
    ((circuitImbalance_nonneg C).trans (le_max_left _ (circuitImbalance (orth C))))
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- `kappaRank C ≤ R` when `R ≥ 1` and both circuit imbalances are at most `2 ^ (R - 1)`. -/
theorem kappaRank_le (C : Submodule ℝ (ι → ℝ)) {R : ℕ} (hR : 1 ≤ R)
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (hκ' : circuitImbalance (orth C) ≤ 2 ^ (R - 1)) :
    kappaRank C ≤ R := by
  have hm : max (circuitImbalance C) (circuitImbalance (orth C)) ≤ 2 ^ (R - 1) :=
    max_le hκ hκ'
  have hlog : Real.logb 2 (max (circuitImbalance C) (circuitImbalance (orth C)))
      ≤ ((R - 1 : ℕ) : ℝ) := by
    rcases ((circuitImbalance_nonneg C).trans
      (le_max_left _ (circuitImbalance (orth C)))).eq_or_lt with h0 | h0
    · rw [← h0, Real.logb_zero]; positivity
    · have := (Real.logb_le_logb (b := 2) one_lt_two h0 (by positivity)).2 hm
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have : ⌈Real.logb 2 (max (circuitImbalance C) (circuitImbalance (orth C)))⌉₊ ≤ R - 1 :=
    Nat.ceil_le.2 hlog
  unfold kappaRank
  omega

/-- **A uniform witness ratio exists.** For every subspace there is an `R ≥ 1` such that every
coordinate has a `+` witness or a `-` witness of ratio at most `2 ^ (R - 1)`. -/
theorem exists_uniform_witness (C : Submodule ℝ (ι → ℝ)) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ i, PlusWitness C R i ∨ MinusWitness C R i :=
  ⟨kappaRank C, one_le_kappaRank C, plusWitness_or_minusWitness C
    (circuitImbalance_le_kappaRank C).1 (circuitImbalance_le_kappaRank C).2⟩

open Classical in
/-- The least `R ≥ 1` such that every coordinate has a `+` witness or a `-` witness of ratio
at most `2 ^ (R - 1)`. -/
noncomputable def sideRank (C : Submodule ℝ (ι → ℝ)) : ℕ := Nat.find (exists_uniform_witness C)

theorem sideRank_spec (C : Submodule ℝ (ι → ℝ)) :
    1 ≤ sideRank C ∧ ∀ i, PlusWitness C (sideRank C) i ∨ MinusWitness C (sideRank C) i := by
  classical
  exact Nat.find_spec (exists_uniform_witness C)

/-- `sideRank C ≤ R` when `R ≥ 1` and both circuit imbalances are at most `2 ^ (R - 1)`. -/
theorem sideRank_le (C : Submodule ℝ (ι → ℝ)) {R : ℕ} (hR : 1 ≤ R)
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (hκ' : circuitImbalance (orth C) ≤ 2 ^ (R - 1)) :
    sideRank C ≤ R := by
  classical
  exact Nat.find_min' (exists_uniform_witness C) ⟨hR, plusWitness_or_minusWitness C hκ hκ'⟩

/-- **`sideRank C ≤ ⌈log₂ max(κ C, κ (orth C))⌉₊ + 1`.** -/
theorem sideRank_le_kappaRank (C : Submodule ℝ (ι → ℝ)) : sideRank C ≤ kappaRank C :=
  sideRank_le C (one_le_kappaRank C) (circuitImbalance_le_kappaRank C).1
    (circuitImbalance_le_kappaRank C).2

/-! ### The walk, without hypotheses on witnesses -/

/-- **The half-step walk with ideal labels decides every side.** Let `R ≥ sideRank C`; by
`sideRank_le_kappaRank` it suffices that `R ≥ ⌈log₂ max(κ C, κ (orth C))⌉₊ + 1`. Start at the
origin and move every price by `1/2` in the direction of its label, for `2R` steps, where the
label vector `z n` used at step `n < 2R` is ideal at the current point. Let `x` be the point
reached. Then for every coordinate `i`: `i` is on the `+` side or on the `-` side; if it is on
the `+` side then `x i ≥ 1`, and if it is on the `-` side then `x i ≤ -1`; hence `x i > 0`
exactly on the `+` side and `x i < 0` exactly on the `-` side. The labels are assumed ideal;
nothing is said about producing them. -/
theorem sign_eq_side_of_ideal_walk_sideRank (C : Submodule ℝ (ι → ℝ)) (R : ℕ)
    (hR : sideRank C ≤ R) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (PlusSide C i ∨ MinusSide C i) ∧
    (PlusSide C i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusSide C i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) ∧
    (0 < halfRun z (fun _ => 0) (2 * R) i ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * R) i < 0 ↔ MinusSide C i) := by
  obtain ⟨h1, hall⟩ := sideRank_spec C
  have hR1 : 1 ≤ R := h1.trans hR
  have hall' : ∀ i, PlusWitness C R i ∨ MinusWitness C R i :=
    fun i => (hall i).imp (PlusWitness.mono hR) (MinusWitness.mono hR)
  obtain ⟨hp, hm⟩ := sides_of_ideal_walk C R hR1 z hz i
  have hnot := not_plusSide_and_minusSide C i
  refine ⟨plusSide_or_minusSide C i, fun hs => ?_, fun hs => ?_,
    sign_eq_side_of_ideal_walk C R hR1 z hz hall' i⟩
  · rcases hall' i with h | h
    · exact hp h
    · exact absurd ⟨hs, h.minusSide⟩ hnot
  · rcases hall' i with h | h
    · exact absurd ⟨h.plusSide, hs⟩ hnot
    · exact hm h

/-- **`2 (⌈log₂ κ⌉₊ + 1)` label queries decide all sides**, `κ` the larger of the circuit
imbalances of `C` and of `orth C`. With ideal labels at the first `2 * kappaRank C` points of
the half-step walk from the origin, the point `x` reached after `2 * kappaRank C` steps has
`x i > 0` exactly when `i` is on the `+` side and `x i < 0` exactly when `i` is on the `-`
side, for every coordinate `i`. -/
theorem sign_eq_side_of_ideal_walk_kappa (C : Submodule ℝ (ι → ℝ)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * kappaRank C → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (0 < halfRun z (fun _ => 0) (2 * kappaRank C) i ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * kappaRank C) i < 0 ↔ MinusSide C i) :=
  (sign_eq_side_of_ideal_walk_sideRank C (kappaRank C) (sideRank_le_kappaRank C) z hz i).2.2.2

/-- The same for any `R ≥ 1` with `κ C ≤ 2 ^ (R - 1)` and `κ (orth C) ≤ 2 ^ (R - 1)`. -/
theorem sign_eq_side_of_ideal_walk_of_imbalance (C : Submodule ℝ (ι → ℝ)) (R : ℕ)
    (hR : 1 ≤ R) (hκ : circuitImbalance C ≤ 2 ^ (R - 1))
    (hκ' : circuitImbalance (orth C) ≤ 2 ^ (R - 1)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (0 < halfRun z (fun _ => 0) (2 * R) i ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * R) i < 0 ↔ MinusSide C i) :=
  (sign_eq_side_of_ideal_walk_sideRank C R (sideRank_le C hR hκ hκ') z hz i).2.2.2

/-! ### Figure 1 -/

/-- The circuit imbalance of the line spanned by `(1/16, 1)` is at most `16`. -/
theorem circuitImbalance_fig1_le : circuitImbalance (Submodule.span ℝ {fig1}) ≤ 16 := by
  refine circuitImbalance_le (by norm_num) ?_
  rintro g ⟨hg, -, -⟩ j k hk
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hg
  have ha : a ≠ 0 := fun h0 => hk (by simp [h0])
  have h0 : 0 < |a| := abs_pos.2 ha
  fin_cases j <;> fin_cases k <;> simp [fig1, abs_mul] <;> nlinarith

/-- The circuit imbalance of its orthogonal complement is at most `16`. -/
theorem circuitImbalance_orth_fig1_le :
    circuitImbalance (orth (Submodule.span ℝ {fig1})) ≤ 16 := by
  refine circuitImbalance_le (by norm_num) ?_
  rintro g ⟨hg, -, -⟩ j k hk
  have h := hg fig1 (Submodule.subset_span rfl)
  simp only [Fin.sum_univ_two, fig1, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : g 1 = -(g 0 / 16) := by linarith
  have h0 : 0 ≤ |g 0| := abs_nonneg _
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, e, abs_neg, abs_div] <;>
    norm_num <;> linarith

/-- **Figure 1.** For the line spanned by `(1/16, 1)`, `kappaRank = 5`: the value `R = 5` of
`figure1_walk` is the one given by the circuit imbalance `16`. -/
theorem kappaRank_fig1 : kappaRank (Submodule.span ℝ {fig1}) = 5 := by
  apply le_antisymm
  · exact kappaRank_le _ (by norm_num) (by norm_num; exact circuitImbalance_fig1_le)
      (by norm_num; exact circuitImbalance_orth_fig1_le)
  · have h16 : (16 : ℝ) ≤ circuitImbalance (Submodule.span ℝ {fig1}) := by
      refine le_csSup (imbalanceSet_bddAbove _) ⟨fig1, fig1_isCircuit, 1, 0, ?_, ?_⟩ <;>
        norm_num [fig1]
    have h4 : (4 : ℝ) ≤ Real.logb 2 (max (circuitImbalance (Submodule.span ℝ {fig1}))
        (circuitImbalance (orth (Submodule.span ℝ {fig1})))) := by
      have h16' : (2 : ℝ) ^ (4 : ℕ) ≤ max (circuitImbalance (Submodule.span ℝ {fig1}))
          (circuitImbalance (orth (Submodule.span ℝ {fig1}))) :=
        le_max_of_le_left (by norm_num; exact h16)
      have := (Real.logb_le_logb (b := 2) one_lt_two (by positivity)
        (lt_of_lt_of_le (by positivity) h16')).2 h16'
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    have h4' : 4 ≤ ⌈Real.logb 2 (max (circuitImbalance (Submodule.span ℝ {fig1}))
        (circuitImbalance (orth (Submodule.span ℝ {fig1}))))⌉₊ := by
      have := h4.trans (Nat.le_ceil _)
      exact_mod_cast this
    unfold kappaRank
    omega

end SPLP
