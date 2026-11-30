import Mathlib
import SPLP.LabelPrecision
import SPLP.CommonLift

/-!
# The exact rows of calibration are echelon rows

The preprint's calibration (Section 4.4) builds, for a price query, a sequence of pivot slots
`t 0, t 1, …`; row `k` of the exact basis `B*` is "the corresponding `c D` with sign adjusted
and scaled to absolute entry one at the pivot", where `c` is the cofactor vector (4.1) of the
first `k + 1` rows with `T` the list of earlier pivots and `D` is the reciprocal scaling of
the common lift. This file transcribes that definition from the text of the preprint
(`calibRow`, `calibRows`, `scaleOf`) and proves that such rows are echelon rows in the sense of
`EchelonRows` (the hypothesis of `coeff_bound` and of `label_test_composed`).

* `cofactorVec_earlier_zero`: a cofactor vector vanishes at the columns of its list, in
  particular at earlier pivots.
* `calibRows_echelon`: pivot entries of magnitude one and zeros at earlier pivots hold by
  construction; the bound two on the entries holds if (and, by `calibRows_bound_iff`, only
  if) each pivot is a largest entry of the scaled cofactor vector up to a factor two.
* `near_max_of_commonLift`: that factor-two property follows from the system of Section 4.3:
  if `p̂` solves the system at parameters `y`, the pivots maximize `ρ(f, p)`, and `y` is
  within `2^-E` of the true logarithms `ℓ` of the minors, then
  `|(c D(p̂))_s| ≤ 2^(2 · 2^-E) |(c D(p̂))_t|`.
* `calibRows_echelon_of_commonLift`: so the exact rows at `D = D(p̂)` are echelon rows.
* `exists_lift_echelon`: with `commonLift_transfer`, for a block-diagonal basis: from sign
  agreement of `f` and `g` at norm `2^K ≥ N (E + 2) 2^E` and `‖g - ℓ‖ ≤ 2^-E`, there are
  lifted prices `p̂` at which the exact rows are echelon rows.
* `exists_trueLog_along`: a vector `ℓ` with the property assumed of the true logarithms
  exists for every basis and pivot sequence.

Upstream's Lean development has its own variant of calibration (`pivotPrefix`,
`Geometry/Pivot.lean:108`, with the rounding `pivotRound`, `Geometry/PivotRounding.lean:11`);
the corresponding statement there is `PivotSystemSpec.rounded_triangular`
(`Geometry/Pivot.lean:204`), with entries bounded by one. Nothing here is about that variant.

In this file the pivots are assumed to lie on the supports (`hpiv`); that is proved from the
independence of the rows in `SPLP/CalibratedLabelTest.lean` (`pivots_ne_zero`). Not proved:
that calibration's answer `B` is within `9e` of these rows.
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ}

/-- The pivots of the rows before row `k`. -/
def earlierPiv (t : Fin r → ι ⊕ ι) (k : Fin r) : Fin k → ι ⊕ ι :=
  fun i => t ⟨i, i.isLt.trans k.isLt⟩

/-- A cofactor vector vanishes at every column of its list (repeated column). -/
theorem cofactorVec_of_mem (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι)
    (u : Fin k) : cofactorVec B0 k T (T u) = 0 := by
  unfold cofactorVec
  apply Matrix.det_zero_of_column_eq (Fin.ne_of_lt (Fin.castSucc_lt_last u))
  intro a
  simp

/-- A cofactor vector with the earlier pivots as its list vanishes at earlier pivots. -/
theorem cofactorVec_earlier_zero (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (i k : Fin r) (hik : i < k) : cofactorVec B0 k (earlierPiv t k) (t i) = 0 :=
  cofactorVec_of_mem B0 k (earlierPiv t k) ⟨i, hik⟩

/-- Row `k` of the exact basis `B*`, at the slot `s`: the scaled cofactor vector `c D` of the
first `k + 1` rows and the earlier pivots, with the sign `σ k` and scaled to absolute entry
one at the pivot `t k`. -/
noncomputable def calibRow (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (k : Fin r) (s : ι ⊕ ι) : ℝ :=
  σ k * (cofactorVec B0 k (earlierPiv t k) s * D s)
    / |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)|

/-- The exact rows as vectors on paired slots. -/
noncomputable def calibRows (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (k : Fin r) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => calibRow B0 t D σ k (Sum.inl i), fun i => calibRow B0 t D σ k (Sum.inr i))

theorem slotVal_calibRows (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (k : Fin r) (s : ι ⊕ ι) :
    slotVal (calibRows B0 t D σ k) s = calibRow B0 t D σ k s := by
  cases s <;> rfl

theorem abs_calibRow (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) (k : Fin r) (s : ι ⊕ ι) :
    |calibRow B0 t D σ k s| = |cofactorVec B0 k (earlierPiv t k) s * D s|
      / |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)| := by
  unfold calibRow
  rw [abs_div, abs_mul, hσ k, one_mul, abs_abs]

/-- **The bound two is exactly near-maximality of the pivots.** -/
theorem calibRows_bound_iff (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) (hD : ∀ s, D s ≠ 0)
    (hpiv : ∀ k, cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0) :
    (∀ k s, |slotVal (calibRows B0 t D σ k) s| ≤ 2) ↔
      ∀ k s, |cofactorVec B0 k (earlierPiv t k) s * D s|
        ≤ 2 * |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)| := by
  have hpos : ∀ k, 0 < |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)| :=
    fun k => abs_pos.2 (mul_ne_zero (hpiv k) (hD _))
  constructor
  · intro h k s
    have := h k s
    rwa [slotVal_calibRows, abs_calibRow B0 t D σ hσ, div_le_iff₀ (hpos k)] at this
  · intro h k s
    rw [slotVal_calibRows, abs_calibRow B0 t D σ hσ, div_le_iff₀ (hpos k)]
    exact h k s

/-- **The exact rows of calibration are echelon rows**, given that each pivot lies on its
support and is a largest entry of the scaled cofactor vector up to a factor two. -/
theorem calibRows_echelon (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι)
    (D : ι ⊕ ι → ℝ) (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) (hD : ∀ s, D s ≠ 0)
    (hpiv : ∀ k, cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0)
    (hnear : ∀ k s, |cofactorVec B0 k (earlierPiv t k) s * D s|
      ≤ 2 * |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)|) :
    EchelonRows (calibRows B0 t D σ) t := by
  refine ⟨fun k => ?_, fun i k hik => ?_,
    (calibRows_bound_iff B0 t D σ hσ hD hpiv).2 hnear⟩
  · rw [slotVal_calibRows, abs_calibRow B0 t D σ hσ]
    exact div_self (abs_pos.2 (mul_ne_zero (hpiv k) (hD _))).ne'
  · rw [slotVal_calibRows]
    unfold calibRow
    rw [cofactorVec_earlier_zero B0 t i k hik]
    simp

/-! ### The scaling of the common lift -/

/-- The reciprocal scaling `D(p)_{(i, h)} = 2^(-h p_i)`. -/
noncomputable def scaleOf (p : ι → ℝ) (s : ι ⊕ ι) : ℝ :=
  (2 : ℝ) ^ (-(slotSign s * p (slotCoord s)))

theorem scaleOf_pos (p : ι → ℝ) (s : ι ⊕ ι) : 0 < scaleOf p s :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- `D(p)` is a reciprocal scaling: `D_{i+} D_{i-} = 1`. -/
theorem scaleOf_reciprocal (p : ι → ℝ) (i : ι) :
    scaleOf p (Sum.inl i) * scaleOf p (Sum.inr i) = 1 := by
  unfold scaleOf
  rw [← Real.rpow_add (by norm_num)]
  simp [slotSign, slotCoord]

variable [DecidableEq ι]

/-- With `ℓ` the logarithm of the absolute minor, `|(c D(p))_s| = 2^(ρ_s(ℓ, p))`: the second
formula of (4.2). -/
theorem abs_cof_scale (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (ℓ : MinorIdx r ι → ℝ) (ph : ι → ℝ)
    (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) (hc : cofactorVec B0 k T s ≠ 0)
    (hℓ : ℓ (minorIdx k T s) = Real.logb 2 |cofactorVec B0 k T s|) :
    |cofactorVec B0 k T s * scaleOf ph s| = (2 : ℝ) ^ rho ℓ ph k T s := by
  rw [abs_mul, abs_of_pos (scaleOf_pos ph s)]
  unfold rho scaleOf
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hℓ,
    Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 hc)]

/-- **Near-maximality of the pivot from the system of Section 4.3.** -/
theorem near_max_of_commonLift (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (y ℓ : MinorIdx r ι → ℝ) (ph : ι → ℝ) (hlift : CommonLift B0 piv f p E y ph)
    (k : Fin r) (T : Fin k → ι ⊕ ι)
    (hpiv : cofactorVec B0 k T (piv k T) ≠ 0)
    (hyℓ : ∀ s, cofactorVec B0 k T s ≠ 0 →
      |ℓ (minorIdx k T s) - y (minorIdx k T s)| ≤ (1 / 2 : ℝ) ^ E)
    (hℓ : ∀ s, cofactorVec B0 k T s ≠ 0 →
      ℓ (minorIdx k T s) = Real.logb 2 |cofactorVec B0 k T s|) (s : ι ⊕ ι) :
    |cofactorVec B0 k T s * scaleOf ph s| ≤
      (2 : ℝ) ^ (2 * (1 / 2 : ℝ) ^ E) * |cofactorVec B0 k T (piv k T) * scaleOf ph (piv k T)| := by
  by_cases hc : cofactorVec B0 k T s = 0
  · rw [hc, zero_mul, abs_zero]; positivity
  have h1 := commonLift_gap_le B0 piv f p E hmax y ph hlift k T s hc
  have h2 := abs_le.1 (hyℓ s hc)
  have h3 := abs_le.1 (hyℓ (piv k T) hpiv)
  have hg : rho ℓ ph k T s ≤ 2 * (1 / 2 : ℝ) ^ E + rho ℓ ph k T (piv k T) := by
    unfold gap rho at h1
    unfold rho
    linarith [h2.1, h2.2, h3.1, h3.2]
  rw [abs_cof_scale B0 ℓ ph k T s hc (hℓ s hc),
    abs_cof_scale B0 ℓ ph k T (piv k T) hpiv (hℓ _ hpiv), ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hg

/-- **The exact rows at the lifted prices are echelon rows.** Let `p̂` solve the system of
Section 4.3 at parameters `y`, for pivots that maximize `ρ(f, p)`; let `y` be within `2^-E`
of the logarithms `ℓ` of the absolute minors, `E ≥ 1`; let the pivot sequence `t` follow the
pivot rule and lie on the supports. Then the rows `calibRows B0 t (scaleOf p̂) σ` are echelon
rows with pivots `t`. -/
theorem calibRows_echelon_of_commonLift (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (hE : 1 ≤ E)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (y ℓ : MinorIdx r ι → ℝ) (ph : ι → ℝ) (hlift : CommonLift B0 piv f p E y ph)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k))
    (hpiv : ∀ k, cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0)
    (hyℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - y (minorIdx k (earlierPiv t k) s)| ≤ (1 / 2 : ℝ) ^ E)
    (hℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|)
    (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) :
    EchelonRows (calibRows B0 t (scaleOf ph) σ) t := by
  refine calibRows_echelon B0 t (scaleOf ph) σ hσ (fun s => (scaleOf_pos ph s).ne') hpiv
    fun k s => ?_
  have hpiv' : cofactorVec B0 k (earlierPiv t k) (piv k (earlierPiv t k)) ≠ 0 := by
    rw [← ht k]; exact hpiv k
  have h := near_max_of_commonLift B0 piv f p E hmax y ℓ ph hlift k (earlierPiv t k) hpiv'
    (hyℓ k) (hℓ k) s
  rw [← ht k] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have he : 2 * (1 / 2 : ℝ) ^ E ≤ 1 := by
    have : (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
    linarith
  calc (2 : ℝ) ^ (2 * (1 / 2 : ℝ) ^ E) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = 2 := Real.rpow_one 2

/-- **From sign agreement to echelon rows.** For a block-diagonal basis `B0`, pivots on the
supports that maximize `ρ(f, p)`, and a pivot sequence `t` that follows the rule: if every
integer affine form of 1-norm at most `2^K` that is nonnegative at `f` is nonnegative at `g`,
with `N (E + 2) 2^E ≤ 2^K`, and `g` is within `2^-E` of the logarithms `ℓ` of the absolute
minors, `E ≥ 1`, then there are prices `p̂` that solve the system of Section 4.3 at `g` and
at which the exact rows are echelon rows. -/
theorem exists_lift_echelon [Fintype ι] (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (R : Fin r → Prop)
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (hE : 1 ≤ E)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (g ℓ : MinorIdx r ι → ℝ) (K : ℕ)
    (hK : Fintype.card ι * ((E + 2) * 2 ^ E) ≤ 2 ^ K)
    (htype : ∀ G : Option (MinorIdx r ι) → ℤ, normForm G ≤ 2 ^ K →
      0 ≤ evalForm f G → 0 ≤ evalForm g G)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k))
    (hpiv : ∀ k, cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0)
    (hgℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - g (minorIdx k (earlierPiv t k) s)| ≤ (1 / 2 : ℝ) ^ E)
    (hℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|)
    (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) :
    ∃ ph : ι → ℝ, CommonLift B0 piv f p E g ph ∧
      EchelonRows (calibRows B0 t (scaleOf ph) σ) t := by
  obtain ⟨ph, hph⟩ := commonLift_transfer B0 piv f p E R h0 hsupp hmax g K hK htype
  exact ⟨ph, hph, calibRows_echelon_of_commonLift B0 piv f p E hE hmax g ℓ ph hph t ht hpiv
    hgℓ hℓ σ hσ⟩

/-- **A vector of true logarithms exists** for every basis and pivot sequence: the property
assumed of `ℓ` above can always be met. -/
theorem exists_trueLog_along (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (t : Fin r → ι ⊕ ι) :
    ∃ ℓ : MinorIdx r ι → ℝ, ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s| := by
  classical
  have huniq : ∀ (k k' : Fin r) (s s' : ι ⊕ ι),
      cofactorVec B0 k (earlierPiv t k) s ≠ 0 → cofactorVec B0 k' (earlierPiv t k') s' ≠ 0 →
      minorIdx k (earlierPiv t k) s = minorIdx k' (earlierPiv t k') s' → k = k' ∧ s = s' := by
    intro k k' s s' hs hs' h
    have hk : k = k' := Fin.succ_injective _ (congrArg Prod.fst h)
    subst hk
    refine ⟨rfl, ?_⟩
    have h2 : insert s (univ.image (earlierPiv t k)) = insert s' (univ.image (earlierPiv t k)) :=
      congrArg Prod.snd h
    have hmem : s ∈ insert s' (univ.image (earlierPiv t k)) := h2 ▸ mem_insert_self _ _
    rcases mem_insert.1 hmem with h3 | h3
    · exact h3
    · obtain ⟨u, -, hu⟩ := mem_image.1 h3
      exact absurd (hu ▸ cofactorVec_of_mem B0 k (earlierPiv t k) u) hs
  have hval : ∀ u : MinorIdx r ι, ∃ v : ℝ, ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      minorIdx k (earlierPiv t k) s = u →
      v = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s| := by
    intro u
    by_cases h : ∃ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 ∧
        minorIdx k (earlierPiv t k) s = u
    · obtain ⟨k₀, s₀, h₀, hidx₀⟩ := h
      refine ⟨Real.logb 2 |cofactorVec B0 k₀ (earlierPiv t k₀) s₀|, fun k s hs hidx => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq k k₀ s s₀ hs h₀ (hidx.trans hidx₀.symm)
      rfl
    · exact ⟨0, fun k s hs hidx => absurd ⟨k, s, hs, hidx⟩ h⟩
  choose ℓ hℓ using hval
  exact ⟨ℓ, fun k s hs => hℓ _ k s hs rfl⟩

end SPLP
