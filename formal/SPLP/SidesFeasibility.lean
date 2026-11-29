import SPLP.SidesRecover

/-!
# Feasibility of a linear system from side decisions

Sections 2.1 and 3.3 of the preprint reduce the feasibility of `A x ≤ b` to the side of one
coordinate of one subspace. This file formalizes that reduction and combines it with the
witness recovery of `SPLP/SidesRecover.lean`.

Rows are indexed by a finite type `m`, columns by a finite type `n`. The slack space lives in
`Option m → ℝ`: the coordinate `some r` is the slack of row `r`, and `none` is the
homogenizing coordinate.

## Definitions

* `slackSpace A b`: the vectors `v` with `v (some r) = v none * b r - (A x) r` for some `x`,
  that is, the preprint's `C = {(α b - A x, α)}`.

## Results

* `feasible_iff_plusSide`: `A x ≤ b` has a solution iff `none` is on the `+` side.
* `mem_orth_slackSpace`: `u ∈ orth (slackSpace A b)` iff `Aᵀ y = 0` and `u none = - b ⬝ᵥ y`,
  where `y` is `u` on the rows.
* `minusSide_iff_farkas`, `infeasible_iff_minusSide`, `farkas`: `none` is on the `-` side iff
  there is `y ≥ 0` with `Aᵀ y = 0` and `b ⬝ᵥ y < 0`, iff the system is infeasible.
* `farkas_support_le`: a circuit of `orth (slackSpace A b)` that is nonzero at `none` has at
  most `A.rank + 1` nonzero row entries. `exists_farkas_small_support`: an infeasible system
  has a Farkas certificate with at most `A.rank + 1` nonzero entries.
* `feasible_recover`: if the system is feasible, a greedy run with a truthful side oracle for
  `slackSpace A b` at `none` returns a set `Z` of rows such that the equations
  `(A x) r = b r`, `r ∈ Z`, have a solution, and **every** solution of them satisfies
  `(A x) r < b r` for the rows outside `Z`. So a feasible point is found by solving linear
  equations, and its set of tight rows is exactly `Z`.
* `farkas_recover`: if the system is infeasible, a greedy run with a truthful side oracle for
  `orth (slackSpace A b)` at `none` returns the zero set of a Farkas certificate `y` with
  `b ⬝ᵥ y = -1` and at most `A.rank + 1` nonzero entries, and every `y'` with `Aᵀ y' = 0`
  that vanishes on that set is the multiple `(-(b ⬝ᵥ y')) • y`.
* `exInfeasible_*`: the system `x ≤ -1`, `-x ≤ 0`. Every Farkas certificate has two nonzero
  entries and the matrix has rank at most one, so `A.rank + 1` cannot be replaced by `A.rank`.

The oracles are assumed truthful (`IsSideOracle`), each run makes one call per element of the
list `l` (`length_greedyQueries`; for `l = otherCoords none` that is
`Fintype.card (Option m) - 1` calls by `length_otherCoords`, one per row), and nothing is said
about the cost of a call or of the linear algebra. Which of the two runs
applies is one more side decision, at `Z = ∅`.
-/

namespace SPLP

open Finset Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The homogenized slack space of `A x ≤ b`: the vectors `(α b - A x, α)`, with the
homogenizing coordinate `α` at `none`. -/
def slackSpace (A : Matrix m n ℝ) (b : m → ℝ) : Submodule ℝ (Option m → ℝ) where
  carrier := {v | ∃ x : n → ℝ, ∀ r, v (some r) = v none * b r - (A *ᵥ x) r}
  add_mem' := by
    rintro v w ⟨x, hx⟩ ⟨x', hx'⟩
    refine ⟨x + x', fun r => ?_⟩
    simp only [Pi.add_apply, hx r, hx' r, Matrix.mulVec_add]
    ring
  zero_mem' := ⟨0, fun r => by simp⟩
  smul_mem' := by
    rintro a v ⟨x, hx⟩
    refine ⟨a • x, fun r => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hx r, Matrix.mulVec_smul]
    ring

variable {A : Matrix m n ℝ} {b : m → ℝ}

omit [Fintype m] in
theorem mem_slackSpace {v : Option m → ℝ} :
    v ∈ slackSpace A b ↔ ∃ x : n → ℝ, ∀ r, v (some r) = v none * b r - (A *ᵥ x) r := Iff.rfl

/-- The slack vector of the point `x`, with homogenizing coordinate `1`. -/
def slackVec (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Option m → ℝ
  | none => 1
  | some r => b r - (A *ᵥ x) r

omit [Fintype m] in
theorem slackVec_mem (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    slackVec A b x ∈ slackSpace A b :=
  ⟨x, fun r => by simp [slackVec]⟩

omit [Fintype m] in
/-- **Feasibility is the `+` side of the homogenizing coordinate.** -/
theorem feasible_iff_plusSide (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) ↔ PlusSide (slackSpace A b) none := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨slackVec A b x, slackVec_mem A b x, ?_, by simp [slackVec]⟩
    rintro (_ | r)
    · simp [slackVec]
    · simpa [slackVec] using hx r
  · rintro ⟨v, ⟨x, hx⟩, hnn, hpos⟩
    refine ⟨(v none)⁻¹ • x, fun r => ?_⟩
    have h1 : (A *ᵥ x) r ≤ v none * b r := by linarith [hnn (some r), hx r]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos]
    exact h1

/-- `(A x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ y)`. -/
theorem mulVec_dotProduct_eq (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **The orthogonal complement of the slack space**: the vectors `(y, - b ⬝ᵥ y)` with
`Aᵀ y = 0`. -/
theorem mem_orth_slackSpace {u : Option m → ℝ} :
    u ∈ orth (slackSpace A b) ↔
      Aᵀ *ᵥ (fun r => u (some r)) = 0 ∧ u none = - (b ⬝ᵥ fun r => u (some r)) := by
  constructor
  · intro hu
    constructor
    · apply dotProduct_eq_zero
      intro x
      have h := hu (fun o => o.elim 0 (fun r => - (A *ᵥ x) r)) ⟨x, fun r => by simp⟩
      rw [Fintype.sum_option] at h
      simp only [Option.elim_none, zero_mul, zero_add, Option.elim_some, neg_mul,
        Finset.sum_neg_distrib, neg_eq_zero] at h
      rw [dotProduct_comm, ← mulVec_dotProduct_eq]
      exact h
    · have h := hu (slackVec A b 0) (slackVec_mem A b 0)
      rw [Fintype.sum_option] at h
      simp only [slackVec, Matrix.mulVec_zero, Pi.zero_apply, sub_zero, one_mul] at h
      simp only [dotProduct]
      linarith
  · rintro ⟨hA, hn⟩ v ⟨x, hx⟩
    have h1 : (A *ᵥ x) ⬝ᵥ (fun r => u (some r)) = 0 := by
      rw [mulVec_dotProduct_eq, hA, dotProduct_zero]
    simp only [dotProduct] at h1 hn
    rw [Fintype.sum_option, hn]
    have h2 : ∀ r, v (some r) * u (some r)
        = v none * (b r * u (some r)) - (A *ᵥ x) r * u (some r) := fun r => by
      rw [hx r]; ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    ring

/-- **The `-` side of the homogenizing coordinate is a Farkas certificate.** -/
theorem minusSide_iff_farkas (A : Matrix m n ℝ) (b : m → ℝ) :
    MinusSide (slackSpace A b) none ↔
      ∃ y : m → ℝ, (∀ r, 0 ≤ y r) ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 := by
  constructor
  · rintro ⟨u, hu, hnn, hpos⟩
    obtain ⟨hA, hn⟩ := mem_orth_slackSpace.1 hu
    exact ⟨fun r => u (some r), fun r => hnn (some r), hA, by linarith⟩
  · rintro ⟨y, hnn, hA, hb⟩
    refine ⟨fun o => o.elim (- (b ⬝ᵥ y)) y, mem_orth_slackSpace.2 ⟨hA, rfl⟩, ?_, ?_⟩
    · rintro (_ | r)
      · simpa using hb.le
      · exact hnn r
    · simpa using hb

/-- **Infeasibility is the `-` side of the homogenizing coordinate.** -/
theorem infeasible_iff_minusSide (A : Matrix m n ℝ) (b : m → ℝ) :
    (¬ ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) ↔ MinusSide (slackSpace A b) none := by
  rw [feasible_iff_plusSide, plusSide_iff_not_minusSide, not_not]

/-- **Farkas' lemma for `A x ≤ b`**: the system has no solution iff some `y ≥ 0` has
`Aᵀ y = 0` and `b ⬝ᵥ y < 0`. -/
theorem farkas (A : Matrix m n ℝ) (b : m → ℝ) :
    (¬ ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) ↔
      ∃ y : m → ℝ, (∀ r, 0 ≤ y r) ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 :=
  (infeasible_iff_minusSide A b).trans (minusSide_iff_farkas A b)

/-! ### The support of a certificate -/

/-- A vector of `C` that vanishes where a circuit vanishes is a multiple of the circuit. -/
theorem IsCircuit.exists_eq_smul {ι : Type*} {C : Submodule ℝ (ι → ℝ)} {g h : ι → ℝ}
    (hg : IsCircuit C g) (hh : h ∈ C) (hsub : ∀ j, g j = 0 → h j = 0) : ∃ a : ℝ, h = a • g := by
  by_cases h0 : h = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  obtain ⟨k, hk⟩ : ∃ k, h k ≠ 0 := by
    by_contra hall
    exact h0 (funext fun k => by_contra fun hk => hall ⟨k, hk⟩)
  have hgk : g k ≠ 0 := fun h => hk (hsub k h)
  have h1 := hg.eq_smul hh hsub hk
  refine ⟨h k / g k, ?_⟩
  have h2 : (h k / g k) • g = (h k / g k) • ((g k / h k) • h) := congrArg _ h1
  have h3 : h k / g k * (g k / h k) = 1 := by field_simp
  rw [h2, smul_smul, h3, one_smul]

/-- **A circuit of the orthogonal complement of the slack space has small support.** If the
circuit is nonzero at the homogenizing coordinate, at most `A.rank + 1` of its row entries
are nonzero. -/
theorem farkas_support_le {u : Option m → ℝ}
    (hu : IsCircuit (orth (slackSpace A b)) u) (h0 : u none ≠ 0) :
    (univ.filter (fun r => u (some r) ≠ 0)).card ≤ A.rank + 1 := by
  classical
  set T := {r : m // u (some r) ≠ 0}
  set E : (T → ℝ) →ₗ[ℝ] (m → ℝ) := Function.ExtendByZero.linearMap ℝ (Subtype.val : T → m)
  have hE1 : ∀ (w : T → ℝ) (t : T), E w t = w t := fun w t => by
    simp only [E, Function.ExtendByZero.linearMap_apply]
    exact Subtype.val_injective.extend_apply w 0 t
  have hE0 : ∀ (w : T → ℝ) (r : m), u (some r) = 0 → E w r = 0 := fun w r hr => by
    simp only [E, Function.ExtendByZero.linearMap_apply]
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨t, rfl⟩
      exact t.2 hr
  set f : (T → ℝ) →ₗ[ℝ] (n → ℝ) := Aᵀ.mulVecLin ∘ₗ E
  -- the kernel is spanned by the row entries of `u`
  have hker : LinearMap.ker f ≤ Submodule.span ℝ {fun t : T => u (some t)} := by
    intro w hw
    have hw' : Aᵀ *ᵥ (E w) = 0 := hw
    have hmem : (fun o : Option m => o.elim (- (b ⬝ᵥ E w)) (E w)) ∈ orth (slackSpace A b) :=
      mem_orth_slackSpace.2 ⟨hw', rfl⟩
    obtain ⟨a, ha⟩ := hu.exists_eq_smul hmem (by
      rintro (_ | r) hr
      · exact absurd hr h0
      · exact hE0 w r hr)
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    ext t
    have := congrFun ha (some t.1)
    simp only [Option.elim_some, Pi.smul_apply, smul_eq_mul] at this
    rw [hE1] at this
    simp [this]
  have h1 : Module.finrank ℝ (LinearMap.ker f) ≤ 1 := by
    refine (Submodule.finrank_mono hker).trans ?_
    refine (finrank_span_le_card _).trans ?_
    simp
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ A.rank := by
    rw [← Matrix.rank_transpose]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h3
  omega

/-- **An infeasible system has a Farkas certificate with at most `A.rank + 1` nonzero
entries.** -/
theorem exists_farkas_small_support (A : Matrix m n ℝ) (b : m → ℝ)
    (h : ¬ ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) :
    ∃ y : m → ℝ, (∀ r, 0 ≤ y r) ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
      (univ.filter (fun r => y r ≠ 0)).card ≤ A.rank + 1 := by
  obtain ⟨u, hu, hnn, hpos⟩ := ((infeasible_iff_minusSide A b).1 h).exists_circuit
  obtain ⟨hA, hn⟩ := mem_orth_slackSpace.1 hu.1
  exact ⟨fun r => u (some r), fun r => hnn (some r), hA, by linarith,
    farkas_support_le hu hpos.ne'⟩

/-! ### Recovery with a side oracle -/

/-- **A feasible point from side decisions.** Let `A x ≤ b` be feasible, let `q` be a truthful
side oracle for the slack space at the homogenizing coordinate, and let the list `l` contain
every row. With `Z = greedy q l ∅` (`l.length` calls): the equations `(A x) r = b r` for the
rows `r` in `Z` have a solution, and every solution `x` of them has `(A x) r < b r` for every
row outside `Z`. In particular every solution is feasible, and its tight rows are exactly
those in `Z`. -/
theorem feasible_recover [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : Finset (Option m) → Bool) (hq : IsSideOracle (slackSpace A b) none q)
    (l : List (Option m)) (hl : ∀ r : m, some r ∈ l)
    (h : ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) :
    (∃ x : n → ℝ, ∀ r, some r ∈ greedy q l ∅ → (A *ᵥ x) r = b r) ∧
    ∀ x : n → ℝ, (∀ r, some r ∈ greedy q l ∅ → (A *ᵥ x) r = b r) →
      ∀ r, some r ∉ greedy q l ∅ → (A *ᵥ x) r < b r := by
  obtain ⟨c, hc, hc1, hnn, hzero, -, hline⟩ := recover_circuit (slackSpace A b) none q hq l
    (fun j hj => by
      cases j with
      | none => exact absurd rfl hj
      | some r => exact hl r)
    ((feasible_iff_plusSide A b).1 h)
  have hnone : none ∉ greedy q l ∅ := fun hn => by
    rw [← hzero, hc1] at hn
    exact one_ne_zero hn
  constructor
  · obtain ⟨x, hx⟩ := hc.1
    refine ⟨x, fun r hr => ?_⟩
    have := hx r
    rw [(hzero _).2 hr, hc1] at this
    linarith
  · intro x hx r hr
    have hv : slackVec A b x ∈ restrictZero (slackSpace A b) (greedy q l ∅) := by
      refine ⟨slackVec_mem A b x, ?_⟩
      rintro (_ | r') hj
      · exact absurd hj hnone
      · simp [slackVec, hx r' hj]
    have hvc : slackVec A b x = c := by
      have := hline _ hv
      simpa [slackVec] using this
    have h1 : c (some r) ≠ 0 := fun h0 => hr ((hzero _).1 h0)
    have h2 : 0 < c (some r) := lt_of_le_of_ne (hnn _) (Ne.symm h1)
    rw [← hvc] at h2
    simpa [slackVec] using h2

/-- **A Farkas certificate of small support from side decisions.** Let `A x ≤ b` be
infeasible, let `q` be a truthful side oracle for the orthogonal complement of the slack space
at the homogenizing coordinate, and let the list `l` contain every row. With
`Z = greedy q l ∅` (`l.length` calls) there is `y` with

* `y ≥ 0`, `Aᵀ y = 0` and `b ⬝ᵥ y = -1`;
* `y r = 0` exactly for the rows `r` in `Z`;
* at most `A.rank + 1` entries of `y` are nonzero;
* every `y'` with `Aᵀ y' = 0` that vanishes on the rows in `Z` equals `(-(b ⬝ᵥ y')) • y`.

By the last item `y` is the only solution of the linear equations `Aᵀ y' = 0`,
`b ⬝ᵥ y' = -1`, `y' r = 0` for `r` in `Z`. -/
theorem farkas_recover [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : Finset (Option m) → Bool) (hq : IsSideOracle (orth (slackSpace A b)) none q)
    (l : List (Option m)) (hl : ∀ r : m, some r ∈ l)
    (h : ¬ ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) :
    ∃ y : m → ℝ, (∀ r, 0 ≤ y r) ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
      (∀ r, y r = 0 ↔ some r ∈ greedy q l ∅) ∧
      (univ.filter (fun r => y r ≠ 0)).card ≤ A.rank + 1 ∧
      ∀ y' : m → ℝ, Aᵀ *ᵥ y' = 0 → (∀ r, some r ∈ greedy q l ∅ → y' r = 0) →
        y' = (- (b ⬝ᵥ y')) • y := by
  obtain ⟨u, hu, hu1, hnn, hzero, hcirc, hline⟩ :=
    recover_circuit_minus (slackSpace A b) none q hq l
      (fun j hj => by
        cases j with
        | none => exact absurd rfl hj
        | some r => exact hl r)
      ((infeasible_iff_minusSide A b).1 h)
  obtain ⟨hA, hn⟩ := mem_orth_slackSpace.1 hu.1
  have hnone : none ∉ greedy q l ∅ := fun hn => by
    rw [← hzero, hu1] at hn
    exact one_ne_zero hn
  refine ⟨fun r => u (some r), fun r => hnn (some r), hA, by linarith, fun r => hzero (some r),
    farkas_support_le hcirc (by rw [hu1]; exact one_ne_zero), ?_⟩
  intro y' hA' hy'
  have hv : (fun o : Option m => o.elim (- (b ⬝ᵥ y')) y') ∈
      restrictZero (orth (slackSpace A b)) (greedy q l ∅) := by
    refine ⟨mem_orth_slackSpace.2 ⟨hA', rfl⟩, ?_⟩
    rintro (_ | r) hj
    · exact absurd hj hnone
    · exact hy' r hj
  have := hline _ hv
  ext r
  simpa using congrFun this (some r)

/-! ### An example: the bound `A.rank + 1` is attained -/

/-- The matrix of the system `x ≤ -1`, `-x ≤ 0`. -/
def exInfeasibleA : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

/-- Its right-hand side. -/
def exInfeasibleB : Fin 2 → ℝ := ![-1, 0]

/-- The system is infeasible, with the Farkas certificate `(1, 1)`. -/
theorem exInfeasible_minusSide : MinusSide (slackSpace exInfeasibleA exInfeasibleB) none := by
  rw [minusSide_iff_farkas]
  refine ⟨![1, 1], fun r => by fin_cases r <;> simp, ?_, ?_⟩
  · ext j
    fin_cases j
    simp [exInfeasibleA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [exInfeasibleB, dotProduct, Fin.sum_univ_two]

/-- Every Farkas certificate of the example has both entries positive, while the matrix has
rank at most `1`: the bound `A.rank + 1` on the support is attained. -/
theorem exInfeasible_support (y : Fin 2 → ℝ) (hA : exInfeasibleAᵀ *ᵥ y = 0)
    (hb : exInfeasibleB ⬝ᵥ y < 0) : 0 < y 0 ∧ 0 < y 1 ∧ exInfeasibleA.rank ≤ 1 := by
  have h1 := congrFun hA 0
  simp [exInfeasibleA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  simp [exInfeasibleB, dotProduct, Fin.sum_univ_two] at hb
  exact ⟨hb, by linarith, Matrix.rank_le_width _⟩

end SPLP
