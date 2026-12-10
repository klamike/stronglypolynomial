import Mathlib
import SPLP.NearestPoint
import SPLP.Halving

/-!
# Answers whose labels have a common target: at most `N (k + 3) + 1` queries

`SPLP/NearestPoint.lean` shows that on a branch whose labels all point towards one point `x`,
a full hypothesis agrees with no more answers than the pinned hypothesis at the point of its
box nearest to `x`. For a half-integral `x` in `[-R, R]^N` and demands at most `R` that point
is half-integral and lies in `[-R, R]^N`, so halving over the `(4R + 1)^N` pinned hypotheses
at such points refutes every infeasible full hypothesis on every such branch.

* `gridPin R n`: the pinned hypothesis at the point `n_j / 2 - R`, with demands in a finite
  type; `gridPin_consistent_iff` compares it with `pinAt`.
* `target_halving_refuter`: for `R ≤ 2 ^ k` there is a tree of height at most
  `N (k + 3) + 1` such that no infeasible full hypothesis with integer demands at most `R`
  agrees with every answer of a branch all of whose labels point (weakly) towards one
  half-integral point of `[-R, R]^N`.

The tree is not claimed to refute a hypothesis on a branch whose labels have no common target
(`Full.target_needed` shows that the argument fails there), and the bound for all branches
stays `(2N - 1)(k + 2) + ⌊log₂ N⌋ + 2` (`normalized_halving_strategy_intVal`).
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The value of a grid index: `v ↦ (v - 2R + 1) / 2`, the half-integers from `-R + 1/2` to
`R + 1/2`. -/
noncomputable def gridVal (R : ℕ) : Fin (4 * R + 1) → ℝ := fun v => ((v : ℝ) - 2 * R + 1) / 2

theorem gridVal_le (R : ℕ) (v : Fin (4 * R + 1)) : gridVal R v ≤ (R : ℝ) + 1 / 2 := by
  have h1 : (v : ℕ) ≤ 4 * R := Nat.lt_succ_iff.1 v.2
  have h2 : ((v : ℕ) : ℝ) ≤ 4 * R := by exact_mod_cast h1
  unfold gridVal
  linarith

/-- The pinned hypothesis at the point with coordinates `n_j / 2 - R`. -/
def gridPin (R : ℕ) (n : ι → Fin (4 * R + 1)) : Hyp ι (Fin (4 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => if s.2 then n s.1 else ⟨4 * R - (n s.1 : ℕ), by omega⟩

/-- The point at which `gridPin R n` is pinned. -/
noncomputable def gridPoint (R : ℕ) (n : ι → Fin (4 * R + 1)) : ι → ℝ :=
  fun j => ((n j : ℕ) : ℝ) / 2 - R

theorem surplus_gridPin (R : ℕ) (n : ι → Fin (4 * R + 1)) (p : ι → ℝ) (s : Slot ι) :
    (gridPin R n).surplus (gridVal R) p s = (pinAt (gridPoint R n)).surplus id p s := by
  obtain ⟨j, b⟩ := s
  have hn : (n j : ℕ) ≤ 4 * R := Nat.lt_succ_iff.1 (n j).2
  cases b
  · simp only [Hyp.surplus, gridPin, gridVal, pinAt, gridPoint, sp, sgn, id,
      Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  · simp only [Hyp.surplus, gridPin, gridVal, pinAt, gridPoint, sp, sgn, id, ↓reduceIte]
    ring

theorem gridPin_consistent_iff (R : ℕ) (n : ι → Fin (4 * R + 1)) (p : ι → ℝ) (z : ι → Bool) :
    (gridPin R n).ConsistentAtPos (gridVal R) p z ↔
      (pinAt (gridPoint R n)).ConsistentAtPos id p z := by
  unfold Hyp.ConsistentAtPos
  simp only [surplus_gridPin]
  rfl

theorem gridPin_infeasible (R : ℕ) (n : ι → Fin (4 * R + 1)) :
    ¬ (gridPin R n).Feasible (gridVal R) := by
  intro h
  have := h (Classical.arbitrary ι) (Finset.mem_univ _) (Finset.mem_univ _)
  have hn : (n (Classical.arbitrary ι) : ℕ) ≤ 4 * R :=
    Nat.lt_succ_iff.1 (n (Classical.arbitrary ι)).2
  simp only [gridPin, gridVal, ↓reduceIte, Bool.false_eq_true] at this
  rw [Nat.cast_sub hn] at this
  push_cast at this
  linarith

/-- A half-integral point of `[-R, R]^N` is a grid point. -/
theorem exists_gridPoint (R : ℕ) (y : ι → ℝ) (hy : ∀ j, |y j| ≤ R)
    (hint : ∀ j, ∃ m : ℤ, 2 * y j = m) : ∃ n : ι → Fin (4 * R + 1), gridPoint R n = y := by
  choose m hm using hint
  have hb : ∀ j, 0 ≤ m j + 2 * R ∧ m j + 2 * R < 4 * R + 1 := by
    intro j
    obtain ⟨h1, h2⟩ := abs_le.1 (hy j)
    have h3 : (-(2 * R : ℤ) : ℝ) ≤ m j := by rw [← hm j]; push_cast; linarith
    have h4 : (m j : ℝ) ≤ (2 * R : ℤ) := by rw [← hm j]; push_cast; linarith
    have h3' : -(2 * R : ℤ) ≤ m j := by exact_mod_cast h3
    have h4' : m j ≤ (2 * R : ℤ) := by exact_mod_cast h4
    constructor <;> omega
  refine ⟨fun j => ⟨(m j + 2 * R).toNat, by have := hb j; omega⟩, ?_⟩
  funext j
  have h1 : (((m j + 2 * R).toNat : ℕ) : ℤ) = m j + 2 * R := Int.toNat_of_nonneg (hb j).1
  have h2 : (((m j + 2 * R).toNat : ℕ) : ℝ) = (m j : ℝ) + 2 * R := by exact_mod_cast h1
  simp only [gridPoint]
  rw [h2, ← hm j]
  ring

/-- **Halving over the pinned grid points, for answers with a common target.** Integer
demands at most `R ≤ 2 ^ k` on `N` coordinates. There is a tree of height at most
`N (k + 3) + 1` such that no infeasible full hypothesis `d` with demands at most `R` agrees
with every answer of a branch all of whose labels point (weakly) towards one half-integral
point `x` of `[-R, R]^N`. -/
theorem target_halving_refuter (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ K : Strat ι Unit, K.height ≤ Fintype.card ι * (k + 3) + 1 ∧
      ∀ d : Slot ι → ℤ, (∀ s, d s ≤ R) → (∃ i, 0 < d (i, true) + d (i, false)) →
        ∀ x : ι → ℝ, (∀ j, |x j| ≤ R) → (∀ j, ∃ m : ℤ, 2 * x j = m) → ∀ a : Unit,
          ¬ K.Reaches (fun p z => Full.Cons d p z ∧ ∀ j, 0 ≤ sgn (z j) * (x j - p j)) a := by
  classical
  have hB0 : (0 : ℝ) ≤ (R : ℝ) + 1 / 2 := by positivity
  let c : Finset (Hyp ι (Fin (4 * R + 1))) → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ =>
      ∀ q, ∑ H ∈ A, H.top (gridVal R) p ≤ ∑ H ∈ A, H.top (gridVal R) q
  have hc : ∀ A : Finset (Hyp ι (Fin (4 * R + 1))), (∀ H ∈ A, ¬ H.Feasible (gridVal R)) →
      ∀ q, ∑ H ∈ A, H.top (gridVal R) (c A) ≤ ∑ H ∈ A, H.top (gridVal R) q :=
    fun A hA => Classical.epsilon_spec
      (exists_min_top (gridVal R) ((R : ℝ) + 1 / 2) hB0 (gridVal_le R) A hA)
  let A₀ : Finset (Hyp ι (Fin (4 * R + 1))) := Finset.univ.image (gridPin (ι := ι) R)
  have hinf : ∀ H ∈ A₀, ¬ H.Feasible (gridVal R) := by
    intro H hH
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hH
    exact gridPin_infeasible R n
  have hcard : A₀.card < 2 ^ (Fintype.card ι * (k + 3) + 1) := by
    have h1 : A₀.card ≤ (4 * R + 1) ^ Fintype.card ι := by
      refine Finset.card_image_le.trans ?_
      simp
    have h2 : 4 * R + 1 ≤ 2 ^ (k + 3) := by
      have : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      have h0 : 0 < 2 ^ k := by positivity
      omega
    have h3 : (4 * R + 1) ^ Fintype.card ι ≤ (2 ^ (k + 3)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left h2 _
    have h4 : (2 ^ (k + 3)) ^ Fintype.card ι = 2 ^ (Fintype.card ι * (k + 3)) := by
      rw [← pow_mul, mul_comm]
    have h5 : 2 ^ (Fintype.card ι * (k + 3)) < 2 ^ (Fintype.card ι * (k + 3) + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    omega
  refine ⟨halve (gridVal R) c _ A₀, halve_height (gridVal R) c _ A₀,
    fun d hd hinfd x hx hxint a hreach => ?_⟩
  have h1 := Full.reaches_pinAt_of_target d hinfd x _ a hreach
  obtain ⟨n, hn⟩ := exists_gridPoint R (Full.near d x)
    (Full.near_abs_le d hinfd R hd x hx) (Full.near_halfInt d x hxint)
  have conv : ∀ (T : Strat ι Unit) (b : Unit),
      T.Reaches (fun p z => (pinAt (gridPoint R n)).ConsistentAtPos id p z) b →
      T.Reaches (fun p z => (gridPin R n).ConsistentAtPos (gridVal R) p z) b := by
    intro T b hT
    induction hT with
    | done a => exact .done a
    | ask hok _ ih => exact .ask ((gridPin_consistent_iff R n _ _).2 hok) ih
  have h2 : (halve (gridVal R) c (Fintype.card ι * (k + 3) + 1) A₀).Reaches
      (fun p z => (gridPin R n).ConsistentAtPos (gridVal R) p z) a := by
    rw [← hn] at h1
    exact conv _ a h1
  exact halve_no_reach (gridVal R) c hc _ A₀ hinf hcard _
    (Finset.mem_image_of_mem _ (Finset.mem_univ n)) a h2

end SPLP
