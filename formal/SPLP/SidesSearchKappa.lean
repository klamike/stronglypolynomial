import SPLP.SidesSearch
import SPLP.SidesMinors

/-!
# Deciding all sides with a number of label queries logarithmic in `log₂ κ`

`SPLP/SidesSearch.lean` runs a price search with ideal labels of a subspace `C` and separates
every coordinate that has a witness of entry ratio at most `2 ^ (R - 1)`. By
`SPLP/SidesKappa.lean` and `SPLP/SidesDual.lean` every coordinate has such a witness as soon as
the circuit imbalance `κ C` is at most `2 ^ (R - 1)`, in particular for
`R = ⌈log₂ (κ C)⌉₊ + 1`; by `SPLP/SidesMinors.lean`, for the kernel and the row space of an
integer matrix with subdeterminants bounded by `Δ`, for `R = ⌈log₂ Δ⌉ + 1` (`Nat.clog 2 Δ + 1`).
This file combines them. In every statement `x` is the result of **one** branch of the
strategy, all of whose answers are ideal label vectors of `C` at the queried points, and the
conclusion is for every coordinate `i`: `x i > 0` exactly when `i` is on the `+` side and
`x i < 0` exactly when `i` is on the `-` side (and, in the versions with a general `R`,
`x i ≥ 1` on the `+` side and `x i ≤ -1` on the `-` side). No hypothesis on witnesses.

## Results

* `witness_of_imbalance`: `κ C ≤ 2 ^ (R - 1)` gives every coordinate a witness of ratio at
  most `2 ^ (R - 1)` on one side.
* Recursive search (`sideSearch ι R`, at most
  `2 (125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)) (2N)^46` label queries, queries and
  results rational): `sign_eq_side_of_ideal_search` (any `R ≥ 1` with `κ C ≤ 2 ^ (R - 1)`),
  `sign_eq_side_of_ideal_search_logb` (`R = ⌈log₂ (κ C)⌉₊ + 1`),
  `sign_eq_side_of_ideal_search_intKer`, `sign_eq_side_of_ideal_search_intRows`
  (`R = ⌈log₂ Δ⌉ + 1`).
* Halving (at most `2N(k + 3) + 1` label queries when `R ≤ 2 ^ k`, non-constructive):
  `sign_eq_side_of_ideal_halving` (one strategy for all `C` with `κ C ≤ 2 ^ (R - 1)`),
  `sign_eq_side_of_ideal_halving_logb` (`k = ⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉`),
  `sign_eq_side_of_ideal_halving_loglog` (for `κ C ≥ 4`: at most
  `2N (log₂ log₂ (κ C) + 5) + 1` label queries), `sign_eq_side_of_ideal_halving_minors`.
* Two coordinates (at most `4k + 7` label queries): `sign_eq_side_of_ideal_two_dim`,
  `sign_eq_side_of_ideal_two_dim_logb`.
* `exists_sides_strategy`: the summary. For every subspace `C` there are a strategy with the
  bound of the recursive search for `R = ⌈log₂ (κ C)⌉₊ + 1` and a strategy with at most
  `2N (⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉ + 3) + 1` queries, each with a branch on which all answers
  are ideal, and on every such branch the sign of the result at `i` is the side of `i`.
* `figure1_imbalance`: for the line of Figure 1, `4 ≤ κ ≤ 2 ^ (5 - 1)`.
  `figure1_search_intKer`: the kernel of the matrix `(16, -1)`, `Δ = 16`.

## What is assumed, and what this does not say

The labels are **assumed** ideal at every queried point. Every bound counts label vectors
asked on a branch and nothing else: not the cost of a label (in the preprint, feasibility
tests), and not the cost of computing the next query, which for the recursive search is its
market step and for the halving strategy is not a procedure at all (its queries are chosen by
`Classical.epsilon` among minimizers over all hypotheses still in play). "Doubly logarithmic
in `κ`" is a statement about the number of label queries only; it is not a running time, and
it is not a statement about the dimension or the bit size of a description of `C`. The
strategies depend on `C` only through `R` (and the answers), but `R` must be known: nothing
here finds it.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Witnesses from the circuit imbalance -/

/-- If `κ C ≤ 2 ^ (R - 1)`, every coordinate has a `+` or a `-` witness of entry ratio at most
`2 ^ (R - 1)`. The imbalance of `orth C` need not be bounded separately. -/
theorem witness_of_imbalance (C : Submodule ℝ (ι → ℝ)) {R : ℕ}
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (i : ι) :
    PlusWitness C R i ∨ MinusWitness C R i :=
  plusWitness_or_minusWitness C hκ
    ((circuitImbalance_orth_le_max C).trans (max_le (one_le_pow₀ one_le_two) hκ)) i

theorem imbalance_le_ceil_logb (C : Submodule ℝ (ι → ℝ)) :
    circuitImbalance C ≤ 2 ^ (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1 - 1) := by
  rw [Nat.add_sub_cancel]
  exact le_two_pow_ceil_logb (circuitImbalance_nonneg C)

/-- **Any correct search with ideal labels decides every side** when `κ C ≤ 2 ^ (R - 1)`:
`sign_eq_side_of_ideal_strategy` without hypothesis on witnesses. -/
theorem sign_eq_side_of_ideal_strategy_of_imbalance (C : Submodule ℝ (ι → ℝ)) (R : ℕ)
    (hR : 1 ≤ R) (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) (S : Strat ι (ι → ℝ))
    (hS : ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
      ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s)
    {x : ι → ℝ} (hx : S.Reaches (fun p z => IdealLabel C p z) x) (i : ι) :
    (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
      (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  sign_eq_side_of_ideal_strategy C R hR S hS (witness_of_imbalance C hκ) hx i

/-! ### The recursive search -/

section Search

variable [DecidableEq ι] [Nonempty ι]

/-- **The recursive search decides every side.** Let `R ≥ 1` with `κ C ≤ 2 ^ (R - 1)`, and let
`x` be the result of `sideSearch ι R` on a branch all of whose answers are ideal label
vectors of `C` at the queried points. Then for every coordinate `i`: `x i ≥ 1` if `i` is on
the `+` side, `x i ≤ -1` if it is on the `-` side, `x i > 0` exactly on the `+` side and
`x i < 0` exactly on the `-` side. The branch has at most
`2 (125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)) (2N)^46` queries
(`sideSearch_height_le`). -/
theorem sign_eq_side_of_ideal_search (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (hκ : circuitImbalance C ≤ 2 ^ (R - 1)) {x : ι → ℝ}
    (hx : (sideSearch ι R).Reaches (fun p z => IdealLabel C p z) x) (i : ι) :
    (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
      (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  sign_eq_side_of_ideal_strategy_of_imbalance C R hR hκ _ (sideSearch_correct R) hx i

/-- **The recursive search with `R = ⌈log₂ (κ C)⌉₊ + 1` decides every side.** Let `x` be the
result of `sideSearch ι (⌈log₂ (κ C)⌉₊ + 1)` on a branch all of whose answers are ideal label
vectors of `C`. Then `x i > 0` exactly when `i` is on the `+` side and `x i < 0` exactly when
`i` is on the `-` side, for every `i`. The labels are assumed ideal. -/
theorem sign_eq_side_of_ideal_search_logb (C : Submodule ℝ (ι → ℝ)) {x : ι → ℝ}
    (hx : (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => IdealLabel C p z) x) (i : ι) :
    (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  (sign_eq_side_of_ideal_search C _ (Nat.le_add_left _ _) (imbalance_le_ceil_logb C)
    hx i).2.2

end Search

section Minors

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The recursive search for the kernel of an integer matrix.** Let every square submatrix
of the integer matrix `A` have determinant of absolute value at most `Δ`, and let `x` be the
result of `sideSearch n (⌈log₂ Δ⌉ + 1)` on a branch all of whose answers are ideal label
vectors of the real kernel of `A`. Then `x i > 0` exactly when `i` is on the `+` side of the
kernel and `x i < 0` exactly when it is on the `-` side. -/
theorem sign_eq_side_of_ideal_search_intKer [DecidableEq n] [Nonempty n] (A : Matrix m n ℤ)
    {Δ : ℕ} (hΔ : SubdetBound A Δ) {x : n → ℝ}
    (hx : (sideSearch n (Nat.clog 2 Δ + 1)).Reaches
      (fun p z => IdealLabel (intKer A) p z) x) (i : n) :
    (0 < x i ↔ PlusSide (intKer A) i) ∧ (x i < 0 ↔ MinusSide (intKer A) i) :=
  (sign_eq_side_of_ideal_search (intKer A) _ (Nat.le_add_left _ _)
    ((circuitImbalance_intKer_le A hΔ).trans (natCast_le_two_pow_clog Δ)) hx i).2.2

/-- **The recursive search for the row space of an integer matrix.** The same with the real
row space of `A`. -/
theorem sign_eq_side_of_ideal_search_intRows [DecidableEq n] [Nonempty n] (A : Matrix m n ℤ)
    {Δ : ℕ} (hΔ : SubdetBound A Δ) {x : n → ℝ}
    (hx : (sideSearch n (Nat.clog 2 Δ + 1)).Reaches
      (fun p z => IdealLabel (intRows A) p z) x) (i : n) :
    (0 < x i ↔ PlusSide (intRows A) i) ∧ (x i < 0 ↔ MinusSide (intRows A) i) :=
  (sign_eq_side_of_ideal_search (intRows A) _ (Nat.le_add_left _ _)
    ((circuitImbalance_intRows_le A hΔ).trans (natCast_le_two_pow_clog Δ)) hx i).2.2

end Minors

/-! ### The halving strategy -/

/-- **Halving decides every side: `2N(k + 3) + 1` label queries** for `1 ≤ R ≤ 2 ^ k`. There is
one strategy with at most `2N(k + 3) + 1` queries on every branch such that for **every**
subspace `C` with `κ C ≤ 2 ^ (R - 1)`: it has a branch all of whose answers are ideal label
vectors of `C`, and on every such branch the result `x` has `x i ≥ 1` on the `+` side,
`x i ≤ -1` on the `-` side, `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-`
side. Non-constructive: the query points are not computed. -/
theorem sign_eq_side_of_ideal_halving [DecidableEq ι] (R k : ℕ) (hR : 1 ≤ R)
    (hRk : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (k + 3) + 1 ∧
      ∀ C : Submodule ℝ (ι → ℝ), circuitImbalance C ≤ 2 ^ (R - 1) →
        (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
        ∀ x, S.Reaches (fun p z => IdealLabel C p z) x → ∀ i,
          (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
          (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sides_of_ideal_halving (ι := ι) R k hR hRk
  exact ⟨S, hS, fun C hκ => ⟨exists_ideal_branch C S, fun x hx i =>
    sign_eq_side_of_witnesses C (h C x hx) (witness_of_imbalance C hκ) i⟩⟩

/-- **Halving with `R = ⌈log₂ (κ C)⌉₊ + 1`:** for every subspace `C` there is a strategy with
at most `2N (⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉ + 3) + 1` label queries on every branch which has a
branch all of whose answers are ideal label vectors of `C`, and on every such branch the
result `x` has `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-` side.
Non-constructive. -/
theorem sign_eq_side_of_ideal_halving_logb [DecidableEq ι] (C : Submodule ℝ (ι → ℝ)) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * Fintype.card ι
        * (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) + 3) + 1 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sign_eq_side_of_ideal_halving (ι := ι)
    (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)
    (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)) (Nat.le_add_left _ _)
    (Nat.le_pow_clog one_lt_two _)
  obtain ⟨h1, h2⟩ := h C (imbalance_le_ceil_logb C)
  exact ⟨S, hS, h1, fun x hx i => (h2 x hx i).2.2⟩

/-- `⌈log₂ (⌈log₂ κ⌉₊ + 1)⌉ ≤ log₂ log₂ κ + 2` for `κ ≥ 4`. -/
theorem clog_ceil_logb_le {κ : ℝ} (hκ : 4 ≤ κ) :
    (Nat.clog 2 (⌈Real.logb 2 κ⌉₊ + 1) : ℝ) ≤ Real.logb 2 (Real.logb 2 κ) + 2 := by
  have hL : (2 : ℝ) ≤ Real.logb 2 κ := by
    have h4 : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.logb 2 κ :=
      (Real.logb_le_logb one_lt_two (by norm_num) (by linarith)).2 (by norm_num; exact hκ)
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at h4
  set L := Real.logb 2 κ with hLdef
  have hn1 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn2 : 2 ≤ ⌈L⌉₊ := by
    have : ((2 : ℕ) : ℝ) ≤ ⌈L⌉₊ := by
      have := Nat.le_ceil L
      push_cast
      linarith
    exact_mod_cast this
  have hpos : 0 < Nat.clog 2 (⌈L⌉₊ + 1) := Nat.clog_pos one_lt_two (by omega)
  have hlt : 2 ^ (Nat.clog 2 (⌈L⌉₊ + 1)).pred < ⌈L⌉₊ + 1 :=
    Nat.pow_pred_clog_lt_self one_lt_two (by omega)
  have hlt' : (2 : ℝ) ^ (Nat.clog 2 (⌈L⌉₊ + 1)).pred < 2 * L := by
    have : ((2 ^ (Nat.clog 2 (⌈L⌉₊ + 1)).pred : ℕ) : ℝ) < ((⌈L⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this
    linarith
  have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt'
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one one_lt_two] at hlog
  have hpred : (((Nat.clog 2 (⌈L⌉₊ + 1)).pred : ℕ) : ℝ)
      = (Nat.clog 2 (⌈L⌉₊ + 1) : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
  rw [hpred] at hlog
  linarith

/-- **Doubly logarithmic in `κ`: at most `2N (log₂ log₂ (κ C) + 5) + 1` label queries**, for
`κ C ≥ 4`. For every such subspace there is a strategy with at most that many label queries
on every branch which has a branch all of whose answers are ideal label vectors of `C`, and
on every such branch the result `x` has `x i > 0` exactly on the `+` side and `x i < 0`
exactly on the `-` side. Non-constructive; a count of label queries only. -/
theorem sign_eq_side_of_ideal_halving_loglog [DecidableEq ι] (C : Submodule ℝ (ι → ℝ))
    (hκ : 4 ≤ circuitImbalance C) :
    ∃ S : Strat ι (ι → ℝ),
      (S.height : ℝ) ≤ 2 * Fintype.card ι
        * (Real.logb 2 (Real.logb 2 (circuitImbalance C)) + 5) + 1 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sign_eq_side_of_ideal_halving_logb C
  refine ⟨S, ?_, h⟩
  have h1 : (S.height : ℝ) ≤ ((2 * Fintype.card ι
      * (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) + 3) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hS
  have h2 := clog_ceil_logb_le hκ
  push_cast at h1
  refine h1.trans ?_
  have hN : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hN]

/-- **Halving for integer matrices.** One strategy on the column set `n` with at most
`2N (⌈log₂ (⌈log₂ Δ⌉ + 1)⌉ + 3) + 1` label queries on every branch, `N` the number of columns,
such that for every integer matrix `A` with these columns and all subdeterminants at most `Δ`
in absolute value, and for `C` the real kernel or the real row space of `A`: on every branch
all of whose answers are ideal label vectors of `C`, the result `x` has `x i > 0` exactly on
the `+` side of `C` and `x i < 0` exactly on the `-` side. Non-constructive. -/
theorem sign_eq_side_of_ideal_halving_minors {n : Type*} [Fintype n] [DecidableEq n] (Δ : ℕ) :
    ∃ S : Strat n (n → ℝ),
      S.height ≤ 2 * Fintype.card n * (Nat.clog 2 (Nat.clog 2 Δ + 1) + 3) + 1 ∧
      ∀ (m : Type) [Fintype m] (A : Matrix m n ℤ), SubdetBound A Δ →
        ∀ C : Submodule ℝ (n → ℝ), C = intKer A ∨ C = intRows A →
          ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
            ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sign_eq_side_of_ideal_halving (ι := n) (Nat.clog 2 Δ + 1)
    (Nat.clog 2 (Nat.clog 2 Δ + 1)) (Nat.le_add_left _ _) (Nat.le_pow_clog one_lt_two _)
  refine ⟨S, hS, fun m _ A hΔ C hC x hx i => ?_⟩
  have hκ : circuitImbalance C ≤ 2 ^ (Nat.clog 2 Δ + 1 - 1) := by
    rcases hC with rfl | rfl
    · exact (circuitImbalance_intKer_le A hΔ).trans (natCast_le_two_pow_clog Δ)
    · exact (circuitImbalance_intRows_le A hΔ).trans (natCast_le_two_pow_clog Δ)
  exact ((h C hκ).2 x hx i).2.2

/-! ### Two coordinates -/

/-- **Two coordinates: `4k + 7` label queries** for `1 ≤ R ≤ 2 ^ k`. One strategy on two
coordinates with at most `4k + 7` queries on every branch such that for every subspace `C` of
`ℝ²` with `κ C ≤ 2 ^ (R - 1)`: it has a branch all of whose answers are ideal label vectors
of `C`, and on every such branch the result `x` has `x i ≥ 1` on the `+` side, `x i ≤ -1` on
the `-` side, `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-` side. -/
theorem sign_eq_side_of_ideal_two_dim (R k : ℕ) (hR : 1 ≤ R) (hRk : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 7 ∧
      ∀ C : Submodule ℝ (Fin 2 → ℝ), circuitImbalance C ≤ 2 ^ (R - 1) →
        (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
        ∀ x, S.Reaches (fun p z => IdealLabel C p z) x → ∀ i,
          (PlusSide C i → 1 ≤ x i) ∧ (MinusSide C i → x i ≤ -1) ∧
          (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sides_of_ideal_two_dim R k hR hRk
  exact ⟨S, hS, fun C hκ => ⟨exists_ideal_branch C S, fun x hx i =>
    sign_eq_side_of_witnesses C (h C x hx) (witness_of_imbalance C hκ) i⟩⟩

/-- **Two coordinates with `R = ⌈log₂ (κ C)⌉₊ + 1`:** at most
`4 ⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉ + 7` label queries. -/
theorem sign_eq_side_of_ideal_two_dim_logb (C : Submodule ℝ (Fin 2 → ℝ)) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ),
      S.height ≤ 4 * Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) + 7 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, h⟩ := sign_eq_side_of_ideal_two_dim
    (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)
    (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)) (Nat.le_add_left _ _)
    (Nat.le_pow_clog one_lt_two _)
  obtain ⟨h1, h2⟩ := h C (imbalance_le_ceil_logb C)
  exact ⟨S, hS, h1, fun x hx i => (h2 x hx i).2.2⟩

/-! ### Summary -/

/-- **Summary: label queries logarithmic in `R = ⌈log₂ (κ C)⌉₊ + 1`.** For every subspace `C`
of `ℝ^ι`, `N` coordinates, `κ C` its circuit imbalance:

1. there is a strategy with at most
   `2 (125801 + 91008 · ln (2N) + 50560 · ln (2R + 1)) (2N)^46` label queries on every branch,
   asking and returning only rational points (the arity-4 recursive search), and
2. there is a strategy with at most `2N (⌈log₂ R⌉ + 3) + 1` label queries on every branch
   (halving; non-constructive),

each of which has a branch all of whose answers are ideal label vectors of `C` at the queried
points, and on every such branch the result `x` satisfies, for every coordinate `i`:
`x i > 0` exactly when `i` is on the `+` side of `C`, and `x i < 0` exactly when `i` is on the
`-` side. The labels are assumed ideal; the counts are label queries only. -/
theorem exists_sides_strategy [DecidableEq ι] [Nonempty ι] (C : Submodule ℝ (ι → ℝ)) :
    (∃ S : Strat ι (ι → ℝ),
      (S.height : ℝ) ≤ 2 * (125801 + 91008 * Real.log (2 * Fintype.card ι)
        + 50560 * Real.log (2 * (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1 : ℕ) + 1))
          * (2 * (Fintype.card ι : ℝ)) ^ 46 ∧
      S.AllRational ∧
      (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i)) ∧
    (∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * Fintype.card ι
        * (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) + 3) + 1 ∧
      (∃ x, S.Reaches (fun p z => IdealLabel C p z) x) ∧
      ∀ x, S.Reaches (fun p z => IdealLabel C p z) x →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i)) :=
  ⟨⟨sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1), sideSearch_height_le _,
      sideSearch_allRational _, exists_ideal_branch C _,
      fun _ hx i => sign_eq_side_of_ideal_search_logb C hx i⟩,
    sign_eq_side_of_ideal_halving_logb C⟩

/-! ### Figure 1 -/

/-- **The hypotheses on `κ` can hold.** For the line of Figure 1, `4 ≤ κ ≤ 2 ^ (5 - 1)`: the
hypothesis `κ C ≤ 2 ^ (R - 1)` holds with `R = 5 ≤ 2 ^ 3`, and so does the hypothesis `κ C ≥ 4`
of `sign_eq_side_of_ideal_halving_loglog`. -/
theorem figure1_imbalance :
    4 ≤ circuitImbalance (Submodule.span ℝ {fig1}) ∧
      circuitImbalance (Submodule.span ℝ {fig1}) ≤ 2 ^ (5 - 1) := by
  constructor
  · have h16 : (16 : ℝ) ≤ circuitImbalance (Submodule.span ℝ {fig1}) := by
      refine le_csSup (imbalanceSet_bddAbove _) ⟨fig1, fig1_isCircuit, 1, 0, ?_, ?_⟩ <;>
        norm_num [fig1]
    linarith
  · norm_num
    exact circuitImbalance_fig1_le


/-- **Figure 1.** The matrix `(16, -1)` has all subdeterminants at most `16` in absolute
value, and its kernel is spanned by `(1/16, 1)`. The recursive search with
`R = ⌈log₂ 16⌉ + 1 = 5` has a branch with ideal answers for this kernel, and on every such
branch both prices end positive. -/
theorem figure1_search_intKer :
    (∃ x, (sideSearch (Fin 2) (Nat.clog 2 16 + 1)).Reaches
      (fun p z => IdealLabel (intKer figA) p z) x) ∧
    ∀ x, (sideSearch (Fin 2) (Nat.clog 2 16 + 1)).Reaches
      (fun p z => IdealLabel (intKer figA) p z) x → ∀ i, 0 < x i := by
  refine ⟨exists_ideal_branch _ _, fun x hx i => ?_⟩
  refine (sign_eq_side_of_ideal_search_intKer figA subdetBound_figA hx i).1.2
    ⟨fig1, fig1_mem_intKer, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [fig1]
  · fin_cases i <;> simp [fig1]

end SPLP
