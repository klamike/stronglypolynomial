import SPLP.SidesKappa

/-!
# The circuit imbalance of the orthogonal complement

`SPLP/SidesKappa.lean` bounds the length of the half-step walk by the larger of the circuit
imbalances `κ C` and `κ (orth C)`. This file shows that one of them suffices: the entry ratios
of the circuits of `C` between two different coordinates are entry ratios of circuits of
`orth C`.

## Results

* `IsCircuit.exists_dual_pair`: for a circuit `y` of `C` and two different coordinates `j`,
  `k` of its support there is a circuit `g` of `orth C` with `g j ≠ 0` and
  `y j * g j + y k * g k = 0` (its support meets that of `y` in `{j, k}`).
* `IsCircuit.abs_le_orth`: hence `|y j| ≤ κ (orth C) * |y k|` for `j ≠ k`, `y k ≠ 0`.
* `circuitImbalance_le_max_orth`, `circuitImbalance_orth_le_max`:
  `κ C ≤ max 1 (κ (orth C))` and `κ (orth C) ≤ max 1 (κ C)`. (The `1` is needed: for `C = ⊤`
  the complement has no circuit and `κ (orth C) = 0`, while `κ C = 1`.)
* `kappaRank_le_of_imbalance`: `kappaRank C ≤ R` when `R ≥ 1` and `κ C ≤ 2 ^ (R - 1)`.
* `sign_eq_side_of_ideal_walk_of_imbalance_one`: the walk theorem of `SPLP/SidesKappa.lean`
  with the single hypothesis `κ C ≤ 2 ^ (R - 1)`.
* `kappaRank_le_ceil_logb`, `sign_eq_side_of_ideal_walk_logb`: `kappaRank C ≤ ⌈log₂ (κ C)⌉₊ + 1`,
  and the walk theorem with `R = ⌈log₂ (κ C)⌉₊ + 1`.

The labels of the walk are still assumed ideal, and nothing is said about their cost.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- **A circuit of the complement through two coordinates of a circuit.** Let `y` be a circuit
of `C` and `j ≠ k` two coordinates of its support. Then some circuit `g` of `orth C` has
`g j ≠ 0` and `y j * g j + y k * g k = 0`. -/
theorem IsCircuit.exists_dual_pair {C : Submodule ℝ (ι → ℝ)} {y : ι → ℝ} (hy : IsCircuit C y)
    {j k : ι} (hj : y j ≠ 0) (hk : y k ≠ 0) (hjk : j ≠ k) :
    ∃ g, IsCircuit (orth C) g ∧ g j ≠ 0 ∧ y j * g j + y k * g k = 0 := by
  classical
  -- `D`: the support of `y` without `j` and `k`. `K`: the zeros of `y`, and `k`.
  set D : Finset ι := univ.filter (fun b => y b ≠ 0 ∧ b ≠ j ∧ b ≠ k) with hD
  set K : Finset ι := univ.filter (fun b => y b = 0 ∨ b = k) with hK
  have hDK : Disjoint D K := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    simp only [hD, hK, mem_filter, mem_univ, true_and] at hb hb'
    rcases hb' with h | h
    · exact hb.1 h
    · exact hb.2.2 h
  have hjD : j ∉ D := by simp [hD]
  have hjK : j ∉ K := by simp [hK, hj, hjk]
  -- a vector of `orth C` that vanishes on `D` and not at `j`
  have hex : ∃ u ∈ orth C, (∀ b ∈ D, u b = 0) ∧ u j ≠ 0 := by
    rcases side_base C j D K hDK hjD hjK with ⟨c, hcC, hcK, hcj⟩ | ⟨u, huC, huD, huj⟩
    · exfalso
      have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hcj
      have hsub : ∀ b, y b = 0 → c b = 0 := fun b hb => hcK b (by simp [hK, hb])
      exact hk (hy.eq_zero_of hcC hc0 hsub (hcK k (by simp [hK])))
    · exact ⟨u, huC, huD, huj.ne'⟩
  -- such a vector is orthogonal to `y` on `{j, k}`
  have pair : ∀ h ∈ orth C, (∀ b ∈ D, h b = 0) → y j * h j + y k * h k = 0 := by
    intro h hh hhD
    rw [← hh y hy.1]
    symm
    apply Finset.sum_eq_add_of_mem j k (mem_univ _) (mem_univ _) hjk
    intro b _ hb
    by_cases hyb : y b = 0
    · rw [hyb, zero_mul]
    · rw [hhD b (by simp [hD, hyb, hb.1, hb.2]), mul_zero]
  -- one with the least number of nonzero entries
  obtain ⟨g, ⟨hgC, hgD, hgj⟩, hmin⟩ := (measure (nnz (ι := ι))).wf.has_min
    {g | g ∈ orth C ∧ (∀ b ∈ D, g b = 0) ∧ g j ≠ 0} hex
  refine ⟨g, ⟨hgC, fun h0 => hgj (by simp [h0]), ?_⟩, hgj, pair g hgC hgD⟩
  intro h hhC hh0 hsupp b hb
  have hsub : ∀ a, g a = 0 → h a = 0 := fun a ha => by
    by_contra hne
    exact hsupp hne ha
  rw [Function.mem_support] at hb ⊢
  intro hhb
  by_cases hhj : h j = 0
  · obtain ⟨m, hm⟩ : ∃ m, h m ≠ 0 := by
      by_contra hall
      exact hh0 (funext fun m => by_contra fun hm => hall ⟨m, hm⟩)
    have hgm : g m ≠ 0 := fun h0 => hm (hsub m h0)
    refine hmin (g - (g m / h m) • h)
      ⟨(orth C).sub_mem hgC ((orth C).smul_mem _ hhC), fun a ha => ?_, ?_⟩
      (nnz_lt (fun a ha => ?_) (m := m) ?_ hgm)
    · simp [hgD a ha, hsub a (hgD a ha)]
    · simpa [hhj] using hgj
    · simp [ha, hsub a ha]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  · exact hmin h ⟨hhC, fun a ha => hsub a (hgD a ha), hhj⟩ (nnz_lt hsub hhb hb)

/-- **Entry ratios of circuits of `C` are entry ratios of circuits of `orth C`.** For a
circuit `y` of `C` and `j ≠ k` with `y k ≠ 0`: `|y j| ≤ κ (orth C) * |y k|`. -/
theorem IsCircuit.abs_le_orth {C : Submodule ℝ (ι → ℝ)} {y : ι → ℝ} (hy : IsCircuit C y)
    {j k : ι} (hjk : j ≠ k) (hk : y k ≠ 0) :
    |y j| ≤ circuitImbalance (orth C) * |y k| := by
  by_cases hj : y j = 0
  · rw [hj, abs_zero]
    exact mul_nonneg (circuitImbalance_nonneg _) (abs_nonneg _)
  obtain ⟨g, hg, hgj, hpair⟩ := hy.exists_dual_pair hj hk hjk
  have h1 : |y j| * |g j| = |y k| * |g k| := by
    rw [← abs_mul, ← abs_mul, (by linarith : y j * g j = -(y k * g k)), abs_neg]
  have h2 : |g k| ≤ circuitImbalance (orth C) * |g j| := hg.abs_le k hgj
  have h3 : |y j| * |g j| ≤ circuitImbalance (orth C) * |y k| * |g j| := by
    rw [h1]
    calc |y k| * |g k| ≤ |y k| * (circuitImbalance (orth C) * |g j|) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = circuitImbalance (orth C) * |y k| * |g j| := by ring
  exact le_of_mul_le_mul_right h3 (abs_pos.2 hgj)

/-- **`κ C ≤ max 1 (κ (orth C))`.** -/
theorem circuitImbalance_le_max_orth (C : Submodule ℝ (ι → ℝ)) :
    circuitImbalance C ≤ max 1 (circuitImbalance (orth C)) := by
  refine circuitImbalance_le (le_max_of_le_left zero_le_one) ?_
  intro g hg j k hk
  by_cases hjk : j = k
  · rw [hjk]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
  · exact (hg.abs_le_orth hjk hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- **`κ (orth C) ≤ max 1 (κ C)`.** -/
theorem circuitImbalance_orth_le_max (C : Submodule ℝ (ι → ℝ)) :
    circuitImbalance (orth C) ≤ max 1 (circuitImbalance C) := by
  have h := circuitImbalance_le_max_orth (orth C)
  rwa [orth_orth] at h

/-- `kappaRank C ≤ R` when `R ≥ 1` and `κ C ≤ 2 ^ (R - 1)`: the imbalance of `orth C` need not
be bounded separately. -/
theorem kappaRank_le_of_imbalance (C : Submodule ℝ (ι → ℝ)) {R : ℕ} (hR : 1 ≤ R)
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) : kappaRank C ≤ R :=
  kappaRank_le C hR hκ ((circuitImbalance_orth_le_max C).trans
    (max_le (one_le_pow₀ one_le_two) hκ))

/-- **The walk theorem with one condition number.** Let `R ≥ 1` with `κ C ≤ 2 ^ (R - 1)`,
`κ C` the circuit imbalance of `C`. With ideal labels at the first `2R` points of the
half-step walk from the origin, the point `x` reached after `2R` steps has `x i > 0` exactly
when `i` is on the `+` side and `x i < 0` exactly when `i` is on the `-` side, for every
coordinate `i`. The labels are assumed ideal; nothing is said about producing them. -/
theorem sign_eq_side_of_ideal_walk_of_imbalance_one (C : Submodule ℝ (ι → ℝ)) (R : ℕ)
    (hR : 1 ≤ R) (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (0 < halfRun z (fun _ => 0) (2 * R) i ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * R) i < 0 ↔ MinusSide C i) :=
  sign_eq_side_of_ideal_walk_of_imbalance C R hR hκ
    ((circuitImbalance_orth_le_max C).trans (max_le (one_le_pow₀ one_le_two) hκ)) z hz i

/-- `kappaRank C ≤ ⌈log₂ (κ C)⌉₊ + 1`, with the circuit imbalance of `C` alone. -/
theorem kappaRank_le_ceil_logb (C : Submodule ℝ (ι → ℝ)) :
    kappaRank C ≤ ⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1 :=
  kappaRank_le_of_imbalance C (Nat.le_add_left _ _)
    (by rw [Nat.add_sub_cancel]; exact le_two_pow_ceil_logb (circuitImbalance_nonneg C))

/-- **`2 (⌈log₂ κ⌉₊ + 1)` label queries decide all sides**, `κ` the circuit imbalance of `C`.
Let `R = ⌈log₂ (κ C)⌉₊ + 1`. With ideal labels at the first `2R` points of the half-step walk
from the origin, the point `x` reached after `2R` steps has `x i > 0` exactly when `i` is on
the `+` side and `x i < 0` exactly when `i` is on the `-` side, for every coordinate `i`. The
labels are assumed ideal; nothing is said about producing them. -/
theorem sign_eq_side_of_ideal_walk_logb (C : Submodule ℝ (ι → ℝ)) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) →
      IdealLabel C (halfRun z (fun _ => 0) n) (z n)) (i : ι) :
    (0 < halfRun z (fun _ => 0) (2 * (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)) i
      ↔ PlusSide C i) ∧
    (halfRun z (fun _ => 0) (2 * (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)) i < 0
      ↔ MinusSide C i) :=
  sign_eq_side_of_ideal_walk_of_imbalance_one C _ (Nat.le_add_left _ _)
    (by rw [Nat.add_sub_cancel]; exact le_two_pow_ceil_logb (circuitImbalance_nonneg C)) z hz i

end SPLP
