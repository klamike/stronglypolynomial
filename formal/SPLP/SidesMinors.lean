import SPLP.SidesDual

/-!
# The circuit imbalance of an integer matrix is at most its largest subdeterminant

For an integer matrix `A` with rows `m` and columns `n`, let `intKer A` be its real kernel and
`intRows A` its real row space, subspaces of `n → ℝ`. This file bounds the entry ratios of the
circuits of `intKer A` by the absolute values of the minors of `A` (Cramer's rule) and feeds
the bound to the walk theorem of `SPLP/SidesDual.lean`.

## Definitions

* `intKer A`: the `g : n → ℝ` with `∑ b, A a b * g b = 0` for every row `a`.
* `intRows A`: the span of the rows of `A`, read as real vectors.
* `SubdetBound A Δ`: every square submatrix of `A` (rows and columns chosen by arbitrary
  functions from `Fin r`, every `r`) has determinant of absolute value at most `Δ`. For
  `r = 0` the determinant is `1`, so `Δ ≥ 1`.

## Results

* `exists_rows_det_ne_zero`: a real matrix with independent columns has a nonsingular square
  submatrix on all of its columns.
* `intKer_circuit_abs_le`: if `SubdetBound A Δ`, then `|g j| ≤ Δ * |g k|` for every circuit `g`
  of `intKer A` and every `k` with `g k ≠ 0`. Hence `circuitImbalance (intKer A) ≤ Δ`
  (`circuitImbalance_intKer_le`) and `circuitImbalance (intRows A) ≤ Δ`
  (`circuitImbalance_intRows_le`, through `orth_intRows` and `SPLP/SidesDual.lean`).
* `sign_eq_side_of_ideal_walk_intKer`, `sign_eq_side_of_ideal_walk_intRows`: for
  `C = intKer A` or `C = intRows A` and `R = Nat.clog 2 Δ + 1` (`⌈log₂ Δ⌉ + 1`), with ideal
  labels at the first `2R` points of the half-step walk from the origin, the sign of the point
  reached after `2R` steps is the side of every coordinate.
* `subdetBound_figA`, `fig1_mem_intKer`: the matrix `(16, -1)` has `SubdetBound 16`, its
  kernel contains `(1/16, 1)`, and `Nat.clog 2 16 + 1 = 5`.

## What is assumed, and what this does not say

The labels are still **assumed** ideal, and nothing is said about their cost. The number of
label queries, `2 (⌈log₂ Δ⌉ + 1)`, is linear in the logarithm of the largest subdeterminant,
that is, polynomial in the bit size of `A` (not formalized: no bound of `Δ` by the entries of
`A` is proved here). This is a pseudo-polynomial statement, not a strongly polynomial one.
-/

namespace SPLP

open Finset

/-! ### A nonsingular square submatrix -/

/-- A real matrix whose columns are linearly independent (`B.mulVec` injective) has a
nonsingular square submatrix on all of its columns: rows `f t`, `t` a column index. -/
theorem exists_rows_det_ne_zero {m T : Type*} [Fintype m] [Fintype T] [DecidableEq T]
    (B : Matrix m T ℝ) (hB : Function.Injective B.mulVec) :
    ∃ f : T → m, (B.submatrix f id).det ≠ 0 := by
  classical
  have hcol : LinearIndependent ℝ B.col := Matrix.mulVec_injective_iff.1 hB
  have hrank : B.rank = Fintype.card T := by
    rw [← Matrix.rank_transpose]
    exact LinearIndependent.rank_matrix (M := B.transpose) hcol
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ B.row
  have hfin : Finite κ := Finite.of_injective a ha
  have hft : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card T := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
      ← Matrix.rank_eq_finrank_span_row, hrank]
  let e : T ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent ℝ (B.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli')).ne_zero

/-- A sum over a finite type is the sum over a subtype outside of which the summand
vanishes. -/
theorem sum_eq_sum_subtype {n : Type*} [Fintype n] (P : n → Prop) [DecidablePred P]
    (G : n → ℝ) (hG : ∀ b, ¬ P b → G b = 0) : ∑ b, G b = ∑ t : {b // P b}, G t.1 := by
  rw [← Finset.sum_filter_of_ne (p := P) (fun b _ hb => by_contra fun h => hb (hG b h))]
  exact Finset.sum_subtype _ (by simp) _

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Kernel and row space of an integer matrix -/

/-- The real kernel of an integer matrix. -/
def intKer (A : Matrix m n ℤ) : Submodule ℝ (n → ℝ) where
  carrier := {g | ∀ a, ∑ b, (A a b : ℝ) * g b = 0}
  add_mem' := by
    intro g h hg hh a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hg a, hh a, add_zero]
  zero_mem' := by
    intro a
    simp
  smul_mem' := by
    intro c g hg a
    have h : ∀ b, (A a b : ℝ) * (c • g) b = c * ((A a b : ℝ) * g b) := fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [h, ← Finset.mul_sum, hg a, mul_zero]

/-- The real row space of an integer matrix. -/
def intRows (A : Matrix m n ℤ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ (Set.range fun a : m => fun b : n => (A a b : ℝ))

omit [Fintype m] in
/-- The kernel is the orthogonal complement of the row space. -/
theorem orth_intRows (A : Matrix m n ℤ) : orth (intRows A) = intKer A := by
  ext g
  constructor
  · intro hg a
    exact hg _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hg c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hg a
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      have h : ∀ b, (r • x) b * g b = r * (x b * g b) := fun b => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [h, ← Finset.mul_sum, hx, mul_zero]

omit [Fintype m] in
/-- The row space is the orthogonal complement of the kernel. -/
theorem orth_intKer (A : Matrix m n ℤ) : orth (intKer A) = intRows A := by
  rw [← orth_intRows, orth_orth]

/-! ### Cramer's rule for circuits of the kernel -/

/-- Every square submatrix of `A` has determinant of absolute value at most `Δ`. -/
def SubdetBound (A : Matrix m n ℤ) (Δ : ℕ) : Prop :=
  ∀ (r : ℕ) (f : Fin r → m) (e : Fin r → n), |(A.submatrix f e).det| ≤ (Δ : ℤ)

omit [Fintype m] [Fintype n] in
theorem SubdetBound.one_le {A : Matrix m n ℤ} {Δ : ℕ} (h : SubdetBound A Δ) : 1 ≤ Δ := by
  have := h 0 Fin.elim0 Fin.elim0
  rw [Matrix.det_isEmpty, abs_one] at this
  exact_mod_cast this

omit [Fintype m] [Fintype n] in
/-- The bound for a square submatrix indexed by any finite type. -/
theorem SubdetBound.det_le {A : Matrix m n ℤ} {Δ : ℕ} (h : SubdetBound A Δ) {T : Type*}
    [Fintype T] [DecidableEq T] (f : T → m) (e : T → n) :
    |(A.submatrix f e).det| ≤ (Δ : ℤ) := by
  have h1 := h (Fintype.card T) (f ∘ (Fintype.equivFin T).symm) (e ∘ (Fintype.equivFin T).symm)
  rwa [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self] at h1

/-- **Entries of a circuit of the kernel are ratios of minors.** If every square submatrix of
the integer matrix `A` has determinant of absolute value at most `Δ`, then the entries of a
circuit `g` of the real kernel of `A` satisfy `|g j| ≤ Δ * |g k|` whenever `g k ≠ 0`. -/
theorem intKer_circuit_abs_le (A : Matrix m n ℤ) {Δ : ℕ} (hΔ : SubdetBound A Δ) {g : n → ℝ}
    (hg : IsCircuit (intKer A) g) (j : n) {k : n} (hk : g k ≠ 0) :
    |g j| ≤ Δ * |g k| := by
  classical
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ.one_le
  by_cases hgj : g j = 0
  · rw [hgj, abs_zero]; positivity
  by_cases hjk : j = k
  · rw [hjk]; exact le_mul_of_one_le_left (abs_nonneg _) hΔ1
  have hker : ∀ a, ∑ b, (A a b : ℝ) * g b = 0 := hg.1
  -- the columns of the support of `g` other than `k` are independent
  let P : n → Prop := fun b => g b ≠ 0 ∧ b ≠ k
  let B : Matrix m {b // P b} ℝ := fun a t => (A a t.1 : ℝ)
  have hzero : ∀ w : {b // P b} → ℝ, B.mulVec w = 0 → w = 0 := by
    intro w hw
    let h : n → ℝ := fun b => if hb : P b then w ⟨b, hb⟩ else 0
    have hval : ∀ t : {b // P b}, h t.1 = w t := fun t => by simp [h, t.2]
    have hh : h ∈ intKer A := by
      intro a
      rw [sum_eq_sum_subtype P (fun b => (A a b : ℝ) * h b)
        (fun b hb => by simp [h, hb])]
      have := congrFun hw a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      exact (Finset.sum_congr rfl (fun t _ => by rw [hval])).trans this
    have hsub : ∀ b, g b = 0 → h b = 0 := fun b hb => by
      have : ¬ P b := fun hP => hP.1 hb
      simp [h, this]
    have hhk : h k = 0 := by
      have : ¬ P k := fun hP => hP.2 rfl
      simp [h, this]
    have h0 : h = 0 := by
      by_contra hne
      exact hk (hg.eq_zero_of hh hne hsub hhk)
    funext t
    rw [← hval t, h0]
    rfl
  have hinj : Function.Injective B.mulVec := by
    intro v v' hvv
    have := hzero (v - v') (by rw [Matrix.mulVec_sub, hvv, sub_self])
    exact sub_eq_zero.1 this
  obtain ⟨f, hdet⟩ := exists_rows_det_ne_zero B hinj
  -- the square system satisfied by the entries of `g` other than `g k`
  set M : Matrix {b // P b} {b // P b} ℝ := B.submatrix f id with hMdef
  let gT : {b // P b} → ℝ := fun t => g t.1
  let aK : {b // P b} → ℝ := fun t => (A (f t) k : ℝ)
  have hM : M.mulVec gT = (-(g k)) • aK := by
    funext t
    have h1 := hker (f t)
    have e1 : ∀ b, (A (f t) b : ℝ) * g b
        = (if b = k then 0 else (A (f t) b : ℝ) * g b)
          + (if b = k then (A (f t) k : ℝ) * g k else 0) := by
      intro b
      by_cases hb : b = k
      · simp [hb]
      · simp [hb]
    rw [Finset.sum_congr rfl (fun b _ => e1 b), Finset.sum_add_distrib,
      Finset.sum_ite_eq' univ k] at h1
    simp only [mem_univ, ite_true] at h1
    rw [sum_eq_sum_subtype P _ (fun b hb => by
        by_cases hbk : b = k
        · simp [hbk]
        · have : g b = 0 := by
            by_contra hgb
            exact hb ⟨hgb, hbk⟩
          simp [this])] at h1
    have h2 : ∑ t' : {b // P b}, (if t'.1 = k then 0 else (A (f t) t'.1 : ℝ) * g t'.1)
        = M.mulVec gT t := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl (fun t' _ => by simp only [t'.2.2, ite_false]; rfl)
    rw [h2] at h1
    simp only [Pi.smul_apply, smul_eq_mul, aK]
    linarith
  have hcr : M.det • gT = M.cramer ((-(g k)) • aK) := by
    rw [← hM, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  -- both determinants are minors of `A`
  let j' : {b // P b} := ⟨j, hgj, hjk⟩
  let e' : {b // P b} → n := Function.update Subtype.val j' k
  have hd0 : M.det = ((A.submatrix f Subtype.val).det : ℝ) := by
    rw [Int.cast_det]
    rfl
  have hd1 : (M.updateCol j' aK).det = ((A.submatrix f e').det : ℝ) := by
    rw [Int.cast_det]
    congr 1
    ext t t'
    by_cases ht : t' = j'
    · simp [ht, e', aK]
    · simp [ht, e', hMdef, B]
      rfl
  have hj := congrFun hcr j'
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, Matrix.cramer_apply, hd0, hd1] at hj
  simp only [smul_eq_mul, gT] at hj
  have hne0 : (A.submatrix f Subtype.val).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hd0, h0, Int.cast_zero]
  have hb0 : (1 : ℝ) ≤ |((A.submatrix f Subtype.val).det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne0
  have hb1 : |((A.submatrix f e').det : ℝ)| ≤ Δ := by
    exact_mod_cast hΔ.det_le f e'
  calc |g j| ≤ |((A.submatrix f Subtype.val).det : ℝ)| * |g j| :=
        le_mul_of_one_le_left (abs_nonneg _) hb0
    _ = |g k| * |((A.submatrix f e').det : ℝ)| := by
        rw [← abs_mul, ← abs_mul, hj, neg_mul, abs_neg]
    _ ≤ |g k| * Δ := mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
    _ = Δ * |g k| := mul_comm _ _

/-- **`κ (ker A) ≤ Δ`** for an integer matrix `A` all of whose subdeterminants are at most `Δ`
in absolute value. -/
theorem circuitImbalance_intKer_le (A : Matrix m n ℤ) {Δ : ℕ} (hΔ : SubdetBound A Δ) :
    circuitImbalance (intKer A) ≤ Δ :=
  circuitImbalance_le (Nat.cast_nonneg _)
    (fun _ hg j _ hk => intKer_circuit_abs_le A hΔ hg j hk)

/-- **`κ (row space of A) ≤ Δ`.** -/
theorem circuitImbalance_intRows_le (A : Matrix m n ℤ) {Δ : ℕ} (hΔ : SubdetBound A Δ) :
    circuitImbalance (intRows A) ≤ Δ := by
  have h := circuitImbalance_le_max_orth (intRows A)
  rw [orth_intRows] at h
  exact h.trans (max_le (by exact_mod_cast hΔ.one_le) (circuitImbalance_intKer_le A hΔ))

/-! ### The walk for an integer matrix -/

theorem natCast_le_two_pow_clog (Δ : ℕ) : (Δ : ℝ) ≤ 2 ^ (Nat.clog 2 Δ + 1 - 1) := by
  rw [Nat.add_sub_cancel]
  exact_mod_cast Nat.le_pow_clog one_lt_two Δ

/-- **The walk for the kernel of an integer matrix.** Let every square submatrix of the
integer matrix `A` have determinant of absolute value at most `Δ`, let `C` be the real kernel
of `A` and `R = ⌈log₂ Δ⌉ + 1` (`Nat.clog 2 Δ + 1`). With ideal labels at the first `2R` points
of the half-step walk from the origin, the point `x` reached after `2R` steps has `x i > 0`
exactly when `i` is on the `+` side of `C` and `x i < 0` exactly when it is on the `-` side.
The labels are assumed ideal; nothing is said about producing them. -/
theorem sign_eq_side_of_ideal_walk_intKer (A : Matrix m n ℤ) {Δ : ℕ} (hΔ : SubdetBound A Δ)
    (z : ℕ → n → Bool)
    (hz : ∀ k, k < 2 * (Nat.clog 2 Δ + 1) →
      IdealLabel (intKer A) (halfRun z (fun _ => 0) k) (z k)) (i : n) :
    (0 < halfRun z (fun _ => 0) (2 * (Nat.clog 2 Δ + 1)) i ↔ PlusSide (intKer A) i) ∧
    (halfRun z (fun _ => 0) (2 * (Nat.clog 2 Δ + 1)) i < 0 ↔ MinusSide (intKer A) i) :=
  sign_eq_side_of_ideal_walk_of_imbalance_one (intKer A) _ (Nat.le_add_left _ _)
    ((circuitImbalance_intKer_le A hΔ).trans (natCast_le_two_pow_clog Δ)) z hz i

/-- **The walk for the row space of an integer matrix.** The same with `C` the real row space
of `A`. -/
theorem sign_eq_side_of_ideal_walk_intRows (A : Matrix m n ℤ) {Δ : ℕ} (hΔ : SubdetBound A Δ)
    (z : ℕ → n → Bool)
    (hz : ∀ k, k < 2 * (Nat.clog 2 Δ + 1) →
      IdealLabel (intRows A) (halfRun z (fun _ => 0) k) (z k)) (i : n) :
    (0 < halfRun z (fun _ => 0) (2 * (Nat.clog 2 Δ + 1)) i ↔ PlusSide (intRows A) i) ∧
    (halfRun z (fun _ => 0) (2 * (Nat.clog 2 Δ + 1)) i < 0 ↔ MinusSide (intRows A) i) :=
  sign_eq_side_of_ideal_walk_of_imbalance_one (intRows A) _ (Nat.le_add_left _ _)
    ((circuitImbalance_intRows_le A hΔ).trans (natCast_le_two_pow_clog Δ)) z hz i

/-! ### A witness: the matrix of Figure 1 -/

/-- The matrix `(16, -1)`, whose kernel is spanned by `(1/16, 1)`. -/
def figA : Matrix (Fin 1) (Fin 2) ℤ := !![16, -1]

/-- Every subdeterminant of `(16, -1)` is at most `16` in absolute value. -/
theorem subdetBound_figA : SubdetBound figA 16 := by
  intro r f e
  match r, f, e with
  | 0, f, e => simp
  | 1, f, e =>
    rw [Matrix.det_fin_one]
    have hf : f 0 = 0 := Subsingleton.elim _ _
    simp only [Matrix.submatrix_apply, hf]
    generalize e 0 = c
    fin_cases c <;> simp [figA]
  | r + 2, f, e =>
    rw [Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp)]
    · simp
    · funext c
      simp only [Matrix.submatrix_apply]
      rw [Subsingleton.elim (f 0) (f 1)]

/-- `(1/16, 1)` is in the kernel of `(16, -1)`. -/
theorem fig1_mem_intKer : fig1 ∈ intKer figA := by
  intro a
  fin_cases a
  simp [Fin.sum_univ_two, figA, fig1]

/-- For `Δ = 16` the number of steps is `2 * 5`, as in `figure1_walk`. -/
theorem clog_figA : Nat.clog 2 16 + 1 = 5 := by
  have h : Nat.clog 2 16 = 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact Nat.clog_pow 2 4 one_lt_two
  omega

end SPLP
