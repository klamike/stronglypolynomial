import Mathlib
import SPLP.CalibrationAnswerTest

/-!
# The promise of the preprint's Theorem 4 as a predicate, and the label test from it

`calib_answer_label_test` (`SPLP/CalibrationAnswerTest.lean`) has two analytic hypotheses: the sign
agreement between the proxies `f` and a vector `g`, and `g` within `2^-E` of the true
logarithms. In the preprint both are the output of its Theorem 4 (online compression, stated
in Section 4.2 and proved in Section 5). This file transcribes the promise of that theorem as
one predicate and derives the label test from it. Theorem 4 itself is not proved here.

Transcribed definitions (Theorem 4 and the first paragraph of Section 4.2):

* `FullMinorIdx r γ`: "index its nonzero minors by `u` (specifying row and column sets)".
* `IsMinorLog M u v`: `u` is the index of a nonzero minor of `M` and `v` is the base-two
  logarithm of its absolute value (the number `ℓ_u`). The minor is the determinant of the
  square submatrix on the rows and columns of `u` in some order; `isMinorLog_unique` shows
  that `v` does not depend on the order. The empty minor is left out of the index set, which
  can only weaken the promise below.
* `SameLinType V M y y'`: the relation `y ∼_M y'` of Section 4.2 for vectors on the index set
  `V`: "every integer affine form of coefficient 1-norm at most `M`, including its constant,
  has the same sign in `{-1, 0, 1}` on `y` and `y'`". Forms are restricted to those whose
  coefficients vanish off `V`, because the vectors of the preprint have no entries there.
* `CompressionPromise M K F f`: what Theorem 4 promises of the common assignment `f`:
  rationals "with a common positive denominator and absolute numerators each bounded by
  `F`", such that `f ∼_{2^K} g` for some `g` with `‖g - ℓ‖∞ ≤ 2^-K` (its (4.3)).

Theorems:

* `isMinorLog_cofactor`: the entries of the cofactor vectors (4.1) are minors in this sense,
  at the index `fullIdx (minorIdx k T s)`.
* `promise_label_test`: **the promise of Theorem 4 implies the label test on the computed
  rows.** For a block-diagonal basis with independent rows and orthogonal sides, a pivot rule
  and pivot sequence as in Sections 4.3 and 4.4 for the proxies `f`, and
  `CompressionPromise B0 K F f` with `K ≥ calibK N r`: there are prices `p̂` such that for
  every answer `B` computed as in Section 4.4 with rounding error `2^-(calibE N r)`, the two
  facts of the label test hold for `B` and the exact rows at `D(p̂)`. The bound `F` and the
  rationality of `f` are not used.

The witness is in `SPLP/CompressionPromiseWitness.lean`.
-/

namespace SPLP

open Finset

variable {r : ℕ}

section General

variable {γ : Type*} [DecidableEq γ]

/-- Indices of minors: the set of rows and the set of columns (Theorem 4). -/
abbrev FullMinorIdx (r : ℕ) (γ : Type*) := Finset (Fin r) × Finset γ

/-- `u` is the index of a nonzero minor of `M`, and `v` is the base-two logarithm of its
absolute value (Theorem 4: "index its nonzero minors by `u` (specifying row and column sets)
and let `ℓ_u` be the base-two logarithm of their absolute values"). The minor has `n ≥ 1` rows
`a` and columns `b`, listed without repetition in any order; the empty minor is not an
index. -/
def IsMinorLog (M : Matrix (Fin r) γ ℝ) (u : FullMinorIdx r γ) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Fin r) (b : Fin n → γ), 0 < n ∧
    Function.Injective a ∧ Function.Injective b ∧
    univ.image a = u.1 ∧ univ.image b = u.2 ∧ (M.submatrix a b).det ≠ 0 ∧
    v = Real.logb 2 |(M.submatrix a b).det|

/-- `u` is the index of a nonzero minor of `M`. -/
def IsMinor (M : Matrix (Fin r) γ ℝ) (u : FullMinorIdx r γ) : Prop := ∃ v, IsMinorLog M u v

private lemma exists_reindex {α : Type*} [DecidableEq α] {n : ℕ} (a a' : Fin n → α)
    (ha' : Function.Injective a') (h : univ.image a = univ.image a') :
    ∃ e : Fin n ≃ Fin n, ∀ x, a (e x) = a' x := by
  have hex : ∀ x, ∃ y, a y = a' x := by
    intro x
    have hx : a' x ∈ univ.image a := by rw [h]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨y, -, hy⟩ := mem_image.1 hx
    exact ⟨y, hy⟩
  choose φ hφ using hex
  have hinj : Function.Injective φ := fun x y hxy => ha' (by rw [← hφ x, ← hφ y, hxy])
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hinj), hφ⟩

/-- **The logarithm of a minor does not depend on the order of its rows and columns.** -/
theorem isMinorLog_unique (M : Matrix (Fin r) γ ℝ) (u : FullMinorIdx r γ) (v v' : ℝ)
    (h : IsMinorLog M u v) (h' : IsMinorLog M u v') : v = v' := by
  obtain ⟨n, a, b, -, ha, hb, hau, hbu, -, rfl⟩ := h
  obtain ⟨n', a', b', -, ha', hb', hau', hbu', -, rfl⟩ := h'
  have hn : n = n' := by
    have h1 := Finset.card_image_of_injective univ ha
    have h2 := Finset.card_image_of_injective univ ha'
    rw [hau] at h1
    rw [hau'] at h2
    simpa using h1.symm.trans h2
  subst hn
  obtain ⟨e₁, he₁⟩ := exists_reindex a a' ha' (hau.trans hau'.symm)
  obtain ⟨e₂, he₂⟩ := exists_reindex b b' hb' (hbu.trans hbu'.symm)
  have hsub : M.submatrix a' b' = (M.submatrix a b).submatrix e₁ e₂ := by
    ext i j
    simp [he₁, he₂]
  rw [hsub, Matrix.abs_det_submatrix_equiv_equiv]

/-- The relation `y ∼_M y'` of Section 4.2, for vectors on the index set `V`: every integer
affine form of coefficient 1-norm at most `M`, constant included, whose coefficients vanish
off `V`, has the same sign in `{-1, 0, 1}` on `y` and `y'`. -/
def SameLinType {U : Type*} [Fintype U] (V : U → Prop) (M : ℕ) (y y' : U → ℝ) : Prop :=
  ∀ G : Option U → ℤ, normForm G ≤ M → (∀ u, G (some u) ≠ 0 → V u) →
    SignType.sign (evalForm y G) = SignType.sign (evalForm y' G)

/-- **The promise of Theorem 4 (online compression)** for the common assignment `f`: the
values at the indices of nonzero minors are rationals with a common positive denominator and
absolute numerators at most `F`, and `f ∼_{2^K} g` for some `g` with `‖g - ℓ‖∞ ≤ 2^-K`
(the preprint's (4.3)). Values of `f` and `g` off the indices of nonzero minors play no
role. -/
def CompressionPromise [Fintype γ] (M : Matrix (Fin r) γ ℝ) (K F : ℕ)
    (f : FullMinorIdx r γ → ℝ) : Prop :=
  (∃ q : ℕ, 0 < q ∧ ∀ u, IsMinor M u → ∃ n : ℤ, n.natAbs ≤ F ∧ f u = (n : ℝ) / q) ∧
  ∃ g : FullMinorIdx r γ → ℝ, SameLinType (IsMinor M) (2 ^ K) f g ∧
    ∀ u v, IsMinorLog M u v → |g u - v| ≤ (1 / 2 : ℝ) ^ K

end General

/-! ### The minors that calibration uses -/

variable {ι : Type*} [DecidableEq ι]

/-- The index `(j, J)` of a minor on the first `j` rows, as a pair of a row set and a column
set. -/
def fullIdx (u : MinorIdx r ι) : FullMinorIdx r (ι ⊕ ι) :=
  (univ.filter fun a : Fin r => a.val < u.1.val, u.2)

/-- **The entries of the cofactor vectors (4.1) are minors** in the sense of Theorem 4. -/
theorem isMinorLog_cofactor (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι)
    (s : ι ⊕ ι) (hc : cofactorVec B0 k T s ≠ 0) :
    IsMinorLog B0 (fullIdx (minorIdx k T s)) (Real.logb 2 |cofactorVec B0 k T s|) := by
  refine ⟨k + 1, Fin.castLE (Nat.succ_le_of_lt k.isLt),
    Fin.lastCases (motive := fun _ => ι ⊕ ι) s T, Nat.succ_pos _, Fin.castLE_injective _,
    ?_, ?_, ?_, hc, rfl⟩
  · intro i j hij
    by_contra hne
    apply hc
    unfold cofactorVec
    apply Matrix.det_zero_of_column_eq hne
    intro a
    simp [hij]
  · ext x
    rw [Finset.mem_image]
    show _ ↔ x ∈ univ.filter (fun a : Fin r => a.val < (k.succ).val)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨y, -, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      have := y.isLt
      simp only [Fin.val_castLE, Fin.val_succ]
      omega
    · rintro ⟨-, hx⟩
      exact ⟨⟨x.val, by simpa using hx⟩, mem_univ _, Fin.ext rfl⟩
  · ext x
    simp only [fullIdx, minorIdx, mem_image, mem_univ, true_and, mem_insert]
    rw [Fin.exists_fin_succ']
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

open Classical in
/-- The proxies on the prefix-row indices, with zero at the indices of vanishing minors. -/
noncomputable def restrictValid (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (f : FullMinorIdx r (ι ⊕ ι) → ℝ) : MinorIdx r ι → ℝ :=
  fun u => if IsMinor B0 (fullIdx u) then f (fullIdx u) else 0

/-- On the support of a cofactor vector, `restrictValid` returns the proxy itself. -/
theorem restrictValid_cofactor (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (f : FullMinorIdx r (ι ⊕ ι) → ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι)
    (hc : cofactorVec B0 k T s ≠ 0) :
    restrictValid B0 f (minorIdx k T s) = f (fullIdx (minorIdx k T s)) := by
  have hV : IsMinor B0 (fullIdx (minorIdx k T s)) := ⟨_, isMinorLog_cofactor B0 k T s hc⟩
  simp [restrictValid, hV]

theorem gap_restrictValid (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (f : FullMinorIdx r (ι ⊕ ι) → ℝ) (p : ι → ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι) (s s' : ι ⊕ ι)
    (hc : cofactorVec B0 k T s ≠ 0) (hc' : cofactorVec B0 k T s' ≠ 0) :
    gap (restrictValid B0 f) p k T s s' = gap (fun u => f (fullIdx u)) p k T s s' := by
  unfold gap rho
  rw [restrictValid_cofactor B0 f k T s hc, restrictValid_cofactor B0 f k T s' hc']

variable [Fintype ι]

open Classical in
/-- A form on the prefix-row indices, moved to the indices of Theorem 4, dropping the
coefficients at indices of vanishing minors. -/
noncomputable def pushForm (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (G : Option (MinorIdx r ι) → ℤ) :
    Option (FullMinorIdx r (ι ⊕ ι)) → ℤ
  | none => G none
  | some w => ∑ u : MinorIdx r ι,
      if fullIdx u = w then (if IsMinor B0 w then G (some u) else 0) else 0

theorem evalForm_pushForm (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (f : FullMinorIdx r (ι ⊕ ι) → ℝ)
    (G : Option (MinorIdx r ι) → ℤ) :
    evalForm f (pushForm B0 G) = evalForm (restrictValid B0 f) G := by
  classical
  unfold evalForm
  simp only [pushForm, restrictValid]
  congr 1
  have h1 : ∀ w : FullMinorIdx r (ι ⊕ ι),
      ((∑ u : MinorIdx r ι,
        if fullIdx u = w then (if IsMinor B0 w then G (some u) else 0) else 0 : ℤ) : ℝ) * f w
      = ∑ u : MinorIdx r ι,
        if fullIdx u = w then (if IsMinor B0 w then (G (some u) : ℝ) * f w else 0) else 0 := by
    intro w
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, ite_true]
  split_ifs <;> simp

theorem normForm_pushForm_le (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (G : Option (MinorIdx r ι) → ℤ) :
    normForm (pushForm B0 G) ≤ normForm G := by
  classical
  unfold normForm
  rw [Fintype.sum_option, Fintype.sum_option]
  refine Nat.add_le_add_left ?_ _
  calc ∑ w : FullMinorIdx r (ι ⊕ ι), (pushForm B0 G (some w)).natAbs
      ≤ ∑ w : FullMinorIdx r (ι ⊕ ι), ∑ u : MinorIdx r ι,
          if fullIdx u = w then (G (some u)).natAbs else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        split_ifs <;> simp
    _ = ∑ u : MinorIdx r ι, (G (some u)).natAbs := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite_eq]
        simp

theorem pushForm_support (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (G : Option (MinorIdx r ι) → ℤ)
    (w : FullMinorIdx r (ι ⊕ ι)) (h : pushForm B0 G (some w) ≠ 0) : IsMinor B0 w := by
  classical
  by_contra hw
  apply h
  simp only [pushForm]
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [hw]

/-- **The promise of Theorem 4 implies the label test on the computed rows.** Let `N` be the
number of coordinates. Let `B0` be a block-diagonal basis with independent rows and
orthogonal sides, and let `f` satisfy the promise of Theorem 4 for `B0` at a parameter
`K ≥ calibK N r`. Let `piv` be a pivot rule that picks a maximizer of `ρ(f, p)` on each
nonempty support, and `t` a pivot sequence that follows it. Then there are prices `p̂` such
that for every answer `B` computed from `f` and `p` as in Section 4.4 with rounding error
`2^-(calibE N r)` (`CalibAnswer`), the two facts of the label test hold for `B` and the exact
rows at `D(p̂)`. -/
theorem promise_label_test (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (R : Fin r → Prop)
    (hind : LinearIndependent ℝ (fun a => B0 a))
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (horth : ∀ a b, ∑ i, B0 a (Sum.inl i) * B0 b (Sum.inr i) = 0)
    (K F : ℕ) (hK : calibK (Fintype.card ι) r ≤ K)
    (f : FullMinorIdx r (ι ⊕ ι) → ℝ) (hprom : CompressionPromise B0 K F f)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (p : ι → ℝ)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 →
      gap (fun u => f (fullIdx u)) p k T s (piv k T) ≤ 0)
    (t : Fin r → ι ⊕ ι) (ht : ∀ k, t k = piv k (earlierPiv t k)) :
    ∃ ph : ι → ℝ,
      ∀ B : Fin r → (ι → ℝ) × (ι → ℝ),
        CalibAnswer B0 t (fun u => f (fullIdx u)) p
          ((1 / 2 : ℝ) ^ calibE (Fintype.card ι) r) B →
        (∀ i, ¬ ((∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.1 i) ∧
            (∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
              (1 / 4 : ℝ) ≤ y.2 i))) ∧
        (∀ ξ : Fin r → ℝ,
          (∀ i, (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i ≤ 1) ∧
            (0 ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ∧
              (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i ≤ 1)) →
          ∀ i, ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).1 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.1 i) ∧
            ((1 / 3 : ℝ) ≤ (comb ξ (calibRows B0 t (scaleOf ph) (calibSign B0 t))).2 i →
              ∃ y ∈ testBox B (3 ^ (r - 1)) (1 / (400 * (Fintype.card ι : ℝ))),
                (1 / 4 : ℝ) ≤ y.2 i)) := by
  obtain ⟨-, g, htype, hgℓ⟩ := hprom
  obtain ⟨ℓ, hℓ⟩ := exists_trueLog_along B0 t
  have hpiv := pivots_ne_zero B0 hind piv hsupp t ht
  have hEK : calibE (Fintype.card ι) r ≤ K := le_trans (by unfold calibK; omega) hK
  -- the hypotheses of `calib_answer_label_test` for the restricted proxies
  have hmax' : ∀ k T s, cofactorVec B0 k T s ≠ 0 →
      gap (restrictValid B0 f) p k T s (piv k T) ≤ 0 := by
    intro k T s hc
    rw [gap_restrictValid B0 f p k T s _ hc (hsupp k T s hc)]
    exact hmax k T s hc
  have htype' : ∀ G : Option (MinorIdx r ι) → ℤ,
      normForm G ≤ 2 ^ calibK (Fintype.card ι) r →
      0 ≤ evalForm (restrictValid B0 f) G → 0 ≤ evalForm (restrictValid B0 g) G := by
    intro G hG hf
    have hs := htype (pushForm B0 G)
      ((normForm_pushForm_le B0 G).trans (hG.trans (Nat.pow_le_pow_right (by norm_num) hK)))
      (pushForm_support B0 G)
    rw [evalForm_pushForm, evalForm_pushForm] at hs
    rw [← sign_nonneg_iff] at hf ⊢
    rw [← hs]; exact hf
  have hgℓ' : ∀ k s, cofactorVec B0 k (earlierPiv t k) s ≠ 0 →
      |ℓ (minorIdx k (earlierPiv t k) s) - restrictValid B0 g (minorIdx k (earlierPiv t k) s)|
        ≤ (1 / 2 : ℝ) ^ calibE (Fintype.card ι) r := by
    intro k s hc
    rw [restrictValid_cofactor B0 g k _ s hc, hℓ k s hc, abs_sub_comm]
    exact (hgℓ _ _ (isMinorLog_cofactor B0 k _ s hc)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hEK)
  obtain ⟨ph, -, hlab⟩ := calib_answer_label_test B0 R hind h0 horth piv (restrictValid B0 f) p
    hsupp hmax' (restrictValid B0 g) ℓ htype' t ht hgℓ' hℓ
  refine ⟨ph, fun B hB => hlab B fun k s => ?_⟩
  obtain ⟨hB1, hB2⟩ := hB k s
  refine ⟨hB1, fun hc => ?_⟩
  have h := hB2 hc
  unfold calibTarget at h ⊢
  rw [gap_restrictValid B0 f p k _ s _ hc (hpiv k)]
  exact h

end SPLP
