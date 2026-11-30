import Mathlib
import SPLP.CalibrationRows

/-!
# The label test on the exact rows of calibration

`label_test_composed` assumes that the form `Q` vanishes on the span of the exact rows. For
the rows `calibRows` of `SPLP/CalibrationRows.lean` this follows from the basis: if the
positive part of every row of `B0` is orthogonal to the negative part of every row (as for a
basis of `C × C⊥`), the same holds for all cofactor vectors, which are combinations of rows
(`cofactorVec_expand`, `cofactorVec_orth`), and `Q` vanishes on every combination of the
exact rows for every reciprocal scaling (`calibRows_Q`).

The same expansion gives the preprint's "Thus `c ≠ 0`": for independent rows a cofactor
vector whose list has a nonzero minor on the earlier rows is not zero
(`cofactorVec_ne_zero_of_indep`), so along a pivot sequence that follows a pivot rule every
pivot lies on its support (`pivots_ne_zero`).

* `label_test_calibRows`: the two facts of the label test for any `B` within `labelEta N r`
  of exact rows that are echelon rows.
* `exists_lift_label_test`: the chain in one statement. For a block-diagonal basis with
  independent rows and orthogonal sides, a pivot rule that picks a maximizer of `ρ(f, p)` on
  each nonempty support, a pivot sequence that follows the rule, sign agreement of `f` and `g` at norm `2^K ≥ N (E + 2) 2^E` and
  `‖g - ℓ‖ ≤ 2^-E` with `E ≥ 1`: there are prices `p̂` solving the system of Section 4.3 at
  `g`, and for every `B` within `labelEta N r` of the exact rows at `D(p̂)` the two facts of
  the label test hold.

Not proved here: that calibration's answer `B` is that close to the exact rows (the
preprint's `9e ≤ 2^-P`).
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ}

/-- **Cofactor expansion along the last column**, with its coefficients. -/
theorem cofactorVec_expand_explicit (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (k : Fin r)
    (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) :
    cofactorVec B0 k T s = ∑ i : Fin (k + 1), ((-1) ^ (i + k : ℕ) *
      (B0.submatrix (fun a => Fin.castLE (Nat.succ_le_of_lt k.isLt) (i.succAbove a)) T).det)
        * B0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) i) s := by
  unfold cofactorVec
  rw [Matrix.det_succ_column _ (Fin.last k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : ((B0.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
      (Fin.lastCases (motive := fun _ => ι ⊕ ι) s T)).submatrix i.succAbove
        (Fin.last k).succAbove)
      = B0.submatrix (fun a => Fin.castLE (Nat.succ_le_of_lt k.isLt) (i.succAbove a)) T := by
    ext a b
    simp [Fin.succAbove_last]
  rw [hsub]
  simp only [Matrix.submatrix_apply, Fin.lastCases_last, Fin.val_last]
  ring

/-- A cofactor vector is a combination of the first `k + 1` rows, with coefficients that do
not depend on the slot. -/
theorem cofactorVec_expand (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι) :
    ∃ coef : Fin (k + 1) → ℝ, ∀ s, cofactorVec B0 k T s
      = ∑ i, coef i * B0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) i) s :=
  ⟨_, cofactorVec_expand_explicit B0 k T⟩

/-- **A cofactor vector of independent rows is not zero** if the minor of its list on the
earlier rows (the coefficient `d` of the last row) is not zero. This is the preprint's
"Thus `c ≠ 0`" in Section 4.4. -/
theorem cofactorVec_ne_zero_of_indep (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (hind : LinearIndependent ℝ (fun a => B0 a)) (k : Fin r) (T : Fin k → ι ⊕ ι)
    (hd : (B0.submatrix (fun a : Fin k => Fin.castLE (Nat.succ_le_of_lt k.isLt)
      ((Fin.last k).succAbove a)) T).det ≠ 0) :
    ∃ s, cofactorVec B0 k T s ≠ 0 := by
  by_contra hex
  have h : ∀ s, cofactorVec B0 k T s = 0 := fun s => by_contra fun hs => hex ⟨s, hs⟩
  have hpre : LinearIndependent ℝ
      ((fun a => B0 a) ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt)) :=
    hind.comp _ (Fin.castLE_injective _)
  have hsum : ∑ i : Fin (k + 1), ((-1) ^ (i + k : ℕ) *
      (B0.submatrix (fun a => Fin.castLE (Nat.succ_le_of_lt k.isLt) (i.succAbove a)) T).det)
        • ((fun a => B0 a) ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt)) i = 0 := by
    funext s
    rw [Finset.sum_apply]
    simpa [h s] using (cofactorVec_expand_explicit B0 k T s).symm
  have h0 := Fintype.linearIndependent_iff.1 hpre _ hsum (Fin.last k)
  have hsign : ((-1 : ℝ)) ^ ((Fin.last (k : ℕ) : ℕ) + k) = 1 := by
    rw [Fin.val_last]; exact Even.neg_one_pow ⟨k, rfl⟩
  rw [hsign, one_mul] at h0
  exact hd h0

/-- **The pivots lie on the supports.** For independent rows, a pivot rule that picks a slot
of the support whenever the support is not empty, and a pivot sequence that follows the rule,
no pivot entry of a cofactor vector vanishes. -/
theorem pivots_ne_zero (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (hind : LinearIndependent ℝ (fun a => B0 a))
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k)) (k : Fin r) :
    cofactorVec B0 k (earlierPiv t k) (t k) ≠ 0 := by
  suffices h : ∀ (n : ℕ) (hn : n < r),
      cofactorVec B0 ⟨n, hn⟩ (earlierPiv t ⟨n, hn⟩) (t ⟨n, hn⟩) ≠ 0 from h k k.isLt
  intro n
  induction n with
  | zero =>
    intro hn
    obtain ⟨s, hs⟩ := cofactorVec_ne_zero_of_indep B0 hind ⟨0, hn⟩ (earlierPiv t ⟨0, hn⟩)
      (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    rw [ht ⟨0, hn⟩]
    exact hsupp _ _ s hs
  | succ n ih =>
    intro hn
    have hprev := ih (by omega : n < r)
    have hM : (B0.submatrix (fun a : Fin (n + 1) =>
          Fin.castLE (Nat.succ_le_of_lt hn) ((Fin.last (n + 1)).succAbove a))
          (earlierPiv t ⟨n + 1, hn⟩))
        = (B0.submatrix (Fin.castLE (Nat.succ_le_of_lt (by omega : n < r)))
          (Fin.lastCases (motive := fun _ => ι ⊕ ι) (t ⟨n, by omega⟩)
            (earlierPiv t ⟨n, by omega⟩))) := by
      ext a b
      simp only [Matrix.submatrix_apply]
      congr 1
      · exact Fin.ext (by simp [Fin.succAbove_last])
      · refine Fin.lastCases ?_ (fun j => ?_) b
        · simp [earlierPiv]
        · simp [earlierPiv]
    obtain ⟨s, hs⟩ := cofactorVec_ne_zero_of_indep B0 hind ⟨n + 1, hn⟩
      (earlierPiv t ⟨n + 1, hn⟩) (by
        show (B0.submatrix (fun a : Fin (n + 1) =>
          Fin.castLE (Nat.succ_le_of_lt hn) ((Fin.last (n + 1)).succAbove a))
          (earlierPiv t ⟨n + 1, hn⟩)).det ≠ 0
        rw [hM]
        exact hprev)
    rw [ht ⟨n + 1, hn⟩]
    exact hsupp _ _ s hs

variable [Fintype ι]

/-- If the positive part of every row of `B0` is orthogonal to the negative part of every
row, the same holds for every two cofactor vectors. -/
theorem cofactorVec_orth (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (k : Fin r) (T : Fin k → ι ⊕ ι) (k' : Fin r) (T' : Fin k' → ι ⊕ ι) :
    ∑ i, cofactorVec B0 k T (Sum.inl i) * cofactorVec B0 k' T' (Sum.inr i) = 0 := by
  obtain ⟨c, hc⟩ := cofactorVec_expand B0 k T
  obtain ⟨c', hc'⟩ := cofactorVec_expand B0 k' T'
  have hterm : ∀ i, cofactorVec B0 k T (Sum.inl i) * cofactorVec B0 k' T' (Sum.inr i)
      = ∑ a, ∑ b, c a * c' b *
        (B0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) a) (Sum.inl i)
          * B0 (Fin.castLE (Nat.succ_le_of_lt k'.isLt) b) (Sum.inr i)) := by
    intro i
    rw [hc, hc', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, horth, mul_zero]

/-- **`Q` vanishes on the span of the exact rows**, for a basis with orthogonal sides and a
reciprocal scaling. -/
theorem calibRows_Q (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (t : Fin r → ι ⊕ ι) (D : ι ⊕ ι → ℝ) (hD : ∀ i, D (Sum.inl i) * D (Sum.inr i) = 1)
    (σ : Fin r → ℝ) (ξ : Fin r → ℝ) : Qf (comb ξ (calibRows B0 t D σ)) = 0 := by
  have hd : ∀ i, D (Sum.inl i) ≠ 0 := fun i h => by
    have := hD i; rw [h, zero_mul] at this; exact zero_ne_one this
  have hr : ∀ i, D (Sum.inr i) = 1 / D (Sum.inl i) := fun i => by
    rw [eq_div_iff (hd i), mul_comm]; exact hD i
  have key := Qf_comb_eq_zero_of_orth
    (fun j i => σ j * cofactorVec B0 j (earlierPiv t j) (Sum.inl i)
      / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)|)
    (fun j i => σ j * cofactorVec B0 j (earlierPiv t j) (Sum.inr i)
      / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)|)
    (fun i => D (Sum.inl i)) hd
    (fun j k => by
      have h := cofactorVec_orth B0 horth j (earlierPiv t j) k (earlierPiv t k)
      have e : ∀ i, σ j * cofactorVec B0 j (earlierPiv t j) (Sum.inl i)
            / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)|
          * (σ k * cofactorVec B0 k (earlierPiv t k) (Sum.inr i)
            / |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)|)
          = (σ j / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)|
            * (σ k / |cofactorVec B0 k (earlierPiv t k) (t k) * D (t k)|))
            * (cofactorVec B0 j (earlierPiv t j) (Sum.inl i)
              * cofactorVec B0 k (earlierPiv t k) (Sum.inr i)) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, h, mul_zero]) ξ
  have hrows : calibRows B0 t D σ = fun j =>
      ((fun i => σ j * cofactorVec B0 j (earlierPiv t j) (Sum.inl i)
          / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)| * D (Sum.inl i)),
        (fun i => σ j * cofactorVec B0 j (earlierPiv t j) (Sum.inr i)
          / |cofactorVec B0 j (earlierPiv t j) (t j) * D (t j)| / D (Sum.inl i))) := by
    funext j
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show calibRow B0 t D σ j (Sum.inl i) = _
      unfold calibRow; ring
    · show calibRow B0 t D σ j (Sum.inr i) = _
      unfold calibRow; rw [hr i]; ring
  rw [hrows]
  exact key

variable [DecidableEq ι]

/-- **The label test on the exact rows of calibration.** If the exact rows are echelon rows,
the basis has orthogonal sides and the scaling is reciprocal, then for every `B` within
`labelEta N r` of the exact rows the two facts of `label_test_composed` hold. -/
theorem label_test_calibRows (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (t : Fin r → ι ⊕ ι) (D : ι ⊕ ι → ℝ) (hD : ∀ i, D (Sum.inl i) * D (Sum.inr i) = 1)
    (σ : Fin r → ℝ) (hech : EchelonRows (calibRows B0 t D σ) t)
    (B : Fin r → (ι → ℝ) × (ι → ℝ))
    (hclose : ∀ j i,
      |(B j).1 i - (calibRows B0 t D σ j).1 i| ≤ labelEta (Fintype.card ι) r ∧
      |(B j).2 i - (calibRows B0 t D σ j).2 i| ≤ labelEta (Fintype.card ι) r) :
    (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.1 i) ∧
        (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
          (1 / 4 : ℝ) ≤ y.2 i))) ∧
    (∀ ξ : Fin r → ℝ,
      (∀ i, (0 ≤ (comb ξ (calibRows B0 t D σ)).1 i ∧ (comb ξ (calibRows B0 t D σ)).1 i ≤ 1) ∧
        (0 ≤ (comb ξ (calibRows B0 t D σ)).2 i ∧ (comb ξ (calibRows B0 t D σ)).2 i ≤ 1)) →
      ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t D σ)).1 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.1 i) ∧
        ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t D σ)).2 i →
          ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
            (1 / 4 : ℝ) ≤ y.2 i)) :=
  label_test_composed B (calibRows B0 t D σ) t hech (calibRows_Q B0 horth t D hD σ) hclose

/-- **From sign agreement to the label test.** -/
theorem exists_lift_label_test (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (R : Fin r → Prop)
    (hind : LinearIndependent ℝ (fun a => B0 a))
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (hE : 1 ≤ E)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (g ℓ : MinorIdx r ι → ℝ) (K : ℕ)
    (hK : Fintype.card ι * ((E + 2) * 2 ^ E) ≤ 2 ^ K)
    (htype : ∀ G : Option (MinorIdx r ι) → ℤ, normForm G ≤ 2 ^ K →
      0 ≤ evalForm f G → 0 ≤ evalForm g G)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k))
    (hgℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - g (minorIdx k (earlierPiv t k) s)| ≤ (1 / 2 : ℝ) ^ E)
    (hℓ : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      ℓ (minorIdx k (earlierPiv t k) s) = Real.logb 2 |cofactorVec B0 k (earlierPiv t k) s|)
    (σ : Fin r → ℝ) (hσ : ∀ k, |σ k| = 1) :
    ∃ ph : ι → ℝ, CommonLift B0 piv f p E g ph ∧
      ∀ B : Fin r → (ι → ℝ) × (ι → ℝ),
        (∀ j i,
          |(B j).1 i - (calibRows B0 t (scaleOf ph) σ j).1 i| ≤ labelEta (Fintype.card ι) r ∧
          |(B j).2 i - (calibRows B0 t (scaleOf ph) σ j).2 i| ≤ labelEta (Fintype.card ι) r) →
        (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.1 i) ∧
            (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.2 i))) ∧
        (∀ ξ : Fin r → ℝ,
          (∀ i, (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) σ)).1 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) σ)).1 i ≤ 1) ∧
            (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) σ)).2 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) σ)).2 i ≤ 1)) →
          ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) σ)).1 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.1 i) ∧
            ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) σ)).2 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨ph, hph, hech⟩ := exists_lift_echelon B0 R h0 piv f p E hE hsupp hmax g ℓ K hK htype
    t ht (pivots_ne_zero B0 hind piv hsupp t ht) hgℓ hℓ σ hσ
  exact ⟨ph, hph, fun B hclose =>
    label_test_calibRows B0 horth t (scaleOf ph) (scaleOf_reciprocal ph) σ hech B hclose⟩

end SPLP
