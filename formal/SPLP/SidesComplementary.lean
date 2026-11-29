import SPLP.SidesFeasibility

/-!
# A strictly complementary pair from the sides of one subspace

Section 3.3 of the preprint obtains, for a feasible bounded program `max {c ⬝ᵥ x : A x ≤ b}`,
an optimal primal-dual pair `(x, y)` with `b - A x + y > 0` (Goldman and Tucker). This file
proves that statement from the fact that every coordinate of a subspace has a side
(`plusSide_or_minusSide`), and says which subspace is meant.

## Definitions

* `pdSpace A b c`, a subspace of `Option m ⊕ Option m → ℝ`: the vectors `(s, τ, y, κ)` with
  `s = τ b - A x` for some `x`, `Aᵀ y = τ c` and `κ = c ⬝ᵥ x - b ⬝ᵥ y`. The slack `s r` is at
  `inl (some r)`, `τ` at `inl none`, the multiplier `y r` at `inr (some r)`, and `κ` at
  `inr none`.
* `IsStrictCompPair A b c x y`: `A x ≤ b`, `y ≥ 0`, `Aᵀ y = c`, `(b - A x) r * y r = 0` and
  `(b - A x) r + y r > 0` for every row `r`.

## Results

* `sum_side_witnesses`, `exists_strictly_complementary`: for any subspace `C`, summing one
  witness per coordinate on its side gives nonnegative `c ∈ C` and `u ∈ orth C` with
  `c + u > 0` in every coordinate (Tucker).
* `swap_mem_pdSpace_of_mem_orth`: exchanging the two halves maps `orth (pdSpace A b c)` into
  `pdSpace A b c`. So a coordinate on the `-` side has its partner on the `+` side
  (`MinusSide.plusSide_swap_pdSpace`).
* `pdSpace_pair`: a nonnegative vector of `pdSpace A b c` with `s r + y r > 0` for all rows
  and `τ + κ > 0`, for a feasible program with no improving ray, has `τ > 0`, and dividing by
  `τ` gives a strictly complementary pair.
* `pair_of_side_witnesses`: **if for every coordinate of `pdSpace A b c` a witness on its side
  is given** (in the subspace or in its orthogonal complement), the sum of the witnesses in
  the subspace and of the exchanged witnesses in the complement is such a vector.
* `goldman_tucker`: a feasible program with no improving ray has a strictly complementary
  pair. `lp_trichotomy`: for every program, a strictly complementary pair, or a feasible
  point and an improving ray, or a Farkas certificate of infeasibility.
* `IsStrictCompPair.gap`, `IsStrictCompPair.optimal`: the pair has `c ⬝ᵥ x = b ⬝ᵥ y`, and `x`
  is optimal.
* `exPair`: a witness for `IsStrictCompPair`, the program `max {x : x ≤ 1}`.

Not proved here: the preprint's route through one feasibility problem with strict and weak
inequalities, any bound on supports in the first outcome, and anything about cost. The side
witnesses in `pair_of_side_witnesses` are hypotheses.
-/

namespace SPLP

open Finset Matrix

/-! ### Tucker's theorem: summing the witnesses -/

section Tucker

variable {ι : Type*} [Fintype ι]

/-- **Summing one witness per coordinate.** Let `side j` say on which side the witness `w j`
lies (`true`: in `C`; `false`: in `orth C`), every `w j` being nonnegative and positive at
`j`. Then the sum `c` of the witnesses in `C` and the sum `u` of those in `orth C` are
nonnegative vectors of `C` and of `orth C` with `c k + u k > 0` and `c k * u k = 0` for every
coordinate `k`. -/
theorem sum_side_witnesses (C : Submodule ℝ (ι → ℝ)) (side : ι → Bool) (w : ι → ι → ℝ)
    (hplus : ∀ j, side j = true → w j ∈ C) (hminus : ∀ j, side j = false → w j ∈ orth C)
    (hnn : ∀ j k, 0 ≤ w j k) (hpos : ∀ j, 0 < w j j) :
    (∑ j ∈ univ.filter (fun j => side j = true), w j) ∈ C ∧
    (∑ j ∈ univ.filter (fun j => side j = false), w j) ∈ orth C ∧
    (∀ k, 0 ≤ (∑ j ∈ univ.filter (fun j => side j = true), w j) k) ∧
    (∀ k, 0 ≤ (∑ j ∈ univ.filter (fun j => side j = false), w j) k) ∧
    (∀ k, 0 < (∑ j ∈ univ.filter (fun j => side j = true), w j) k +
      (∑ j ∈ univ.filter (fun j => side j = false), w j) k) ∧
    ∀ k, (∑ j ∈ univ.filter (fun j => side j = true), w j) k *
      (∑ j ∈ univ.filter (fun j => side j = false), w j) k = 0 := by
  set c := ∑ j ∈ univ.filter (fun j => side j = true), w j with hc
  set u := ∑ j ∈ univ.filter (fun j => side j = false), w j with hu
  have hcC : c ∈ C := C.sum_mem (fun j hj => hplus j (by simpa using hj))
  have huC : u ∈ orth C := (orth C).sum_mem (fun j hj => hminus j (by simpa using hj))
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    rw [hc, Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ => hnn j k)
  have hu0 : ∀ k, 0 ≤ u k := fun k => by
    rw [hu, Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ => hnn j k)
  refine ⟨hcC, huC, hc0, hu0, fun k => ?_, fun k => ?_⟩
  · cases hk : side k
    · have : w k k ≤ u k := by
        rw [hu, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun j => w j k) (fun j _ => hnn j k) (by simp [hk])
      linarith [hc0 k, hpos k]
    · have : w k k ≤ c k := by
        rw [hc, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun j => w j k) (fun j _ => hnn j k) (by simp [hk])
      linarith [hu0 k, hpos k]
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc0 j) (hu0 j))).1
      (huC c hcC) k (mem_univ k)

/-- **Tucker's theorem.** Every subspace `C` has nonnegative `c ∈ C` and `u ∈ orth C` with
`c + u` positive in every coordinate (and then `c k * u k = 0` for every `k`). -/
theorem exists_strictly_complementary (C : Submodule ℝ (ι → ℝ)) :
    ∃ c ∈ C, ∃ u ∈ orth C, (∀ k, 0 ≤ c k) ∧ (∀ k, 0 ≤ u k) ∧ (∀ k, 0 < c k + u k) ∧
      ∀ k, c k * u k = 0 := by
  have h : ∀ j, ∃ wj : ι → ℝ, ∃ sj : Bool, (sj = true → wj ∈ C) ∧ (sj = false → wj ∈ orth C) ∧
      (∀ k, 0 ≤ wj k) ∧ 0 < wj j := by
    intro j
    rcases plusSide_or_minusSide C j with ⟨c, hc, hnn, hpos⟩ | ⟨u, hu, hnn, hpos⟩
    · exact ⟨c, true, fun _ => hc, by simp, hnn, hpos⟩
    · exact ⟨u, false, by simp, fun _ => hu, hnn, hpos⟩
  choose w side h1 h2 h3 h4 using h
  obtain ⟨hc, hu, hc0, hu0, hpos, hzero⟩ := sum_side_witnesses C side w h1 h2 h3 h4
  exact ⟨_, hc, _, hu, hc0, hu0, hpos, hzero⟩

end Tucker

/-! ### The primal-dual subspace of a linear program -/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The homogeneous primal-dual subspace of `max {c ⬝ᵥ x : A x ≤ b}`: the vectors
`(s, τ, y, κ)` with `s = τ b - A x` for some `x`, `Aᵀ y = τ c` and `κ = c ⬝ᵥ x - b ⬝ᵥ y`. -/
def pdSpace (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    Submodule ℝ (Option m ⊕ Option m → ℝ) where
  carrier := {v | ∃ x : n → ℝ,
    (∀ r, v (Sum.inl (some r)) = v (Sum.inl none) * b r - (A *ᵥ x) r) ∧
    Aᵀ *ᵥ (fun r => v (Sum.inr (some r))) = v (Sum.inl none) • c ∧
    v (Sum.inr none) = c ⬝ᵥ x - b ⬝ᵥ (fun r => v (Sum.inr (some r)))}
  add_mem' := by
    rintro v w ⟨x, h1, h2, h3⟩ ⟨x', h1', h2', h3'⟩
    refine ⟨x + x', fun r => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, h1 r, h1' r, Matrix.mulVec_add]
      ring
    · show Aᵀ *ᵥ ((fun r => v (Sum.inr (some r))) + fun r => w (Sum.inr (some r))) = _
      rw [Matrix.mulVec_add, h2, h2', Pi.add_apply, add_smul]
    · show v (Sum.inr none) + w (Sum.inr none) = c ⬝ᵥ (x + x') -
        b ⬝ᵥ ((fun r => v (Sum.inr (some r))) + fun r => w (Sum.inr (some r)))
      rw [dotProduct_add, dotProduct_add, h3, h3']
      ring
  zero_mem' := ⟨0, fun r => by simp, by
    show Aᵀ *ᵥ (0 : m → ℝ) = (0 : ℝ) • c
    simp, by
    show (0 : ℝ) = c ⬝ᵥ 0 - b ⬝ᵥ (0 : m → ℝ)
    simp⟩
  smul_mem' := by
    rintro a v ⟨x, h1, h2, h3⟩
    refine ⟨a • x, fun r => ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1 r, Matrix.mulVec_smul]
      ring
    · show Aᵀ *ᵥ (a • fun r => v (Sum.inr (some r))) = (a * v (Sum.inl none)) • c
      rw [Matrix.mulVec_smul, h2, smul_smul]
    · show a * v (Sum.inr none) = c ⬝ᵥ (a • x) - b ⬝ᵥ (a • fun r => v (Sum.inr (some r)))
      rw [dotProduct_smul, dotProduct_smul, h3, smul_eq_mul, smul_eq_mul]
      ring

variable {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}

/-- If `(c ⬝ᵥ x) τ = (A x) ⬝ᵥ y` for every `x`, then `Aᵀ y = τ c`. -/
theorem transpose_mulVec_eq_smul (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (τ : ℝ)
    (h : ∀ x : n → ℝ, (c ⬝ᵥ x) * τ - (A *ᵥ x) ⬝ᵥ y = 0) : Aᵀ *ᵥ y = τ • c := by
  rw [← sub_eq_zero]
  apply dotProduct_eq_zero
  intro x
  rw [sub_dotProduct, smul_dotProduct, dotProduct_comm (Aᵀ *ᵥ y) x, ← mulVec_dotProduct_eq,
    smul_eq_mul]
  linarith [h x]

/-- The vectors `(- A x, c ⬝ᵥ x)`: the rays `x`, with their slack changes and their gain. -/
def rayGraph (A : Matrix m n ℝ) (c : n → ℝ) : Submodule ℝ (Option m → ℝ) where
  carrier := {g | ∃ x : n → ℝ, (∀ r, g (some r) = - (A *ᵥ x) r) ∧ g none = c ⬝ᵥ x}
  add_mem' := by
    rintro g g' ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
    refine ⟨x + x', fun r => ?_, ?_⟩
    · simp only [Pi.add_apply, h1 r, h1' r, Matrix.mulVec_add]
      ring
    · rw [Pi.add_apply, h2, h2', dotProduct_add]
  zero_mem' := ⟨0, fun r => by simp, by simp⟩
  smul_mem' := by
    rintro a g ⟨x, h1, h2⟩
    refine ⟨a • x, fun r => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1 r, Matrix.mulVec_smul]
      ring
    · rw [Pi.smul_apply, h2, dotProduct_smul]

/-- A vector `(y, τ)` orthogonal to all `(- A x, c ⬝ᵥ x)` has `Aᵀ y = τ c`. -/
theorem transpose_mulVec_of_mem_orth_rayGraph {h : Option m → ℝ}
    (hh : h ∈ orth (rayGraph A c)) : Aᵀ *ᵥ (fun r => h (some r)) = h none • c := by
  apply transpose_mulVec_eq_smul
  intro x
  have h1 := hh (fun o => o.elim (c ⬝ᵥ x) (fun r => - (A *ᵥ x) r)) ⟨x, fun r => rfl, rfl⟩
  rw [Fintype.sum_option] at h1
  simp only [Option.elim_none, Option.elim_some, neg_mul, Finset.sum_neg_distrib] at h1
  simp only [dotProduct] at h1 ⊢
  linarith

/-- **The primal-dual subspace is self-dual up to exchanging the two halves**: a vector of the
orthogonal complement, with slacks and multipliers exchanged and `τ` and `κ` exchanged, is a
vector of the subspace. -/
theorem swap_mem_pdSpace_of_mem_orth {u : Option m ⊕ Option m → ℝ}
    (hu : u ∈ orth (pdSpace A b c)) : u ∘ Sum.swap ∈ pdSpace A b c := by
  -- `Aᵀ s' = κ' c`, from the vectors `(- A x, 0, 0, c ⬝ᵥ x)` of the subspace
  have hA : Aᵀ *ᵥ (fun r => u (Sum.inl (some r))) = u (Sum.inr none) • c := by
    apply transpose_mulVec_eq_smul
    intro x
    have h1 := hu (Sum.elim (fun o => o.elim 0 (fun r => - (A *ᵥ x) r))
        (fun o => o.elim (c ⬝ᵥ x) (fun _ => 0)))
      ⟨x, fun r => by simp, by
        show Aᵀ *ᵥ (0 : m → ℝ) = _
        simp, by
        show c ⬝ᵥ x = c ⬝ᵥ x - b ⬝ᵥ (0 : m → ℝ)
        simp⟩
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, zero_mul,
      zero_add, neg_mul, Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero] at h1
    simp only [dotProduct] at h1 ⊢
    linarith
  -- the remaining entries are in `rayGraph`, by the double orthogonal complement
  have ht : (fun o : Option m => o.elim
      (u (Sum.inl none) + b ⬝ᵥ (fun r => u (Sum.inl (some r))))
      (fun r => u (Sum.inr (some r)) - u (Sum.inr none) * b r)) ∈ rayGraph A c := by
    rw [← orth_orth (rayGraph A c)]
    intro h hh
    have hAh := transpose_mulVec_of_mem_orth_rayGraph hh
    have h1 := hu (Sum.elim (fun o => o.elim (h none) (fun r => h none * b r))
        (fun o => o.elim (- (b ⬝ᵥ fun r => h (some r))) (fun r => h (some r))))
      ⟨0, fun r => by simp, hAh, by simp⟩
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] at h1
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, dotProduct] at h1 ⊢
    have e1 : ∑ r, h none * b r * u (Sum.inl (some r))
        = h none * ∑ r, b r * u (Sum.inl (some r)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    have e2 : ∑ r, h (some r) * (u (Sum.inr (some r)) - u (Sum.inr none) * b r)
        = ∑ r, h (some r) * u (Sum.inr (some r))
          - u (Sum.inr none) * ∑ r, b r * h (some r) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [e1] at h1
    rw [e2]
    linarith
  obtain ⟨x, hx1, hx2⟩ := ht
  simp only [Option.elim_none, Option.elim_some] at hx1 hx2
  refine ⟨x, fun r => ?_, hA, ?_⟩
  · simp only [Function.comp_apply, Sum.swap_inl]
    linarith [hx1 r]
  · simp only [Function.comp_apply, Sum.swap_inr]
    linarith

/-- A coordinate on the `-` side of the primal-dual subspace has its partner on the `+`
side. -/
theorem MinusSide.plusSide_swap_pdSpace {j : Option m ⊕ Option m}
    (h : MinusSide (pdSpace A b c) j) : PlusSide (pdSpace A b c) j.swap := by
  obtain ⟨u, hu, hnn, hpos⟩ := h
  exact ⟨u ∘ Sum.swap, swap_mem_pdSpace_of_mem_orth hu, fun k => hnn _, by simpa using hpos⟩

/-! ### Strictly complementary pairs -/

/-- `(x, y)` is a strictly complementary pair of `max {c ⬝ᵥ x : A x ≤ b}`: `x` is feasible,
`y` is dual feasible, and in every row exactly one of the slack `b r - (A x) r` and the
multiplier `y r` is positive. -/
structure IsStrictCompPair (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (x : n → ℝ)
    (y : m → ℝ) : Prop where
  feasible : ∀ r, (A *ᵥ x) r ≤ b r
  nonneg : ∀ r, 0 ≤ y r
  dual : Aᵀ *ᵥ y = c
  compl : ∀ r, (b r - (A *ᵥ x) r) * y r = 0
  strict : ∀ r, 0 < b r - (A *ᵥ x) r + y r

/-- A strictly complementary pair has no duality gap. -/
theorem IsStrictCompPair.gap {x : n → ℝ} {y : m → ℝ} (h : IsStrictCompPair A b c x y) :
    c ⬝ᵥ x = b ⬝ᵥ y := by
  rw [← h.dual, dotProduct_comm, ← mulVec_dotProduct_eq]
  have h1 : ∑ r, (b r - (A *ᵥ x) r) * y r = 0 := Finset.sum_eq_zero (fun r _ => h.compl r)
  simp only [sub_mul, Finset.sum_sub_distrib] at h1
  simp only [dotProduct]
  linarith

/-- The primal point of a strictly complementary pair is optimal. -/
theorem IsStrictCompPair.optimal {x : n → ℝ} {y : m → ℝ} (h : IsStrictCompPair A b c x y)
    (x' : n → ℝ) (hx' : ∀ r, (A *ᵥ x') r ≤ b r) : c ⬝ᵥ x' ≤ c ⬝ᵥ x := by
  rw [h.gap]
  rw [← h.dual, dotProduct_comm, ← mulVec_dotProduct_eq]
  exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hx' r) (h.nonneg r))

/-- **From a vector of the primal-dual subspace to a strictly complementary pair.** Let the
program be feasible with no improving ray, and let `v` be a nonnegative vector of
`pdSpace A b c` such that in each pair of partner coordinates one entry is positive. Then
`τ = v (inl none)` is positive and dividing by it gives a strictly complementary pair, whose
slacks are `τ⁻¹ * v (inl (some r))` and whose multipliers are `τ⁻¹ * v (inr (some r))`. -/
theorem pdSpace_pair {v : Option m ⊕ Option m → ℝ} (hv : v ∈ pdSpace A b c)
    (hnn : ∀ j, 0 ≤ v j) (hsum : ∀ o, 0 < v (Sum.inl o) + v (Sum.inr o))
    (hfeas : ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r)
    (hray : ¬ ∃ d : n → ℝ, (∀ r, (A *ᵥ d) r ≤ 0) ∧ 0 < c ⬝ᵥ d) :
    0 < v (Sum.inl none) ∧ ∃ x : n → ℝ,
      IsStrictCompPair A b c x (fun r => (v (Sum.inl none))⁻¹ * v (Sum.inr (some r))) ∧
      ∀ r, b r - (A *ᵥ x) r = (v (Sum.inl none))⁻¹ * v (Sum.inl (some r)) := by
  obtain ⟨x, h1, h2, h3⟩ := hv
  -- `τ > 0`: otherwise `x` is an improving ray or `y` is a Farkas certificate
  have hτ : 0 < v (Sum.inl none) := by
    by_contra hτ
    have hτ0 : v (Sum.inl none) = 0 := le_antisymm (not_lt.1 hτ) (hnn _)
    have hκ : 0 < v (Sum.inr none) := by linarith [hsum none]
    rw [hτ0, zero_smul] at h2
    by_cases hcx : 0 < c ⬝ᵥ x
    · refine hray ⟨x, fun r => ?_, hcx⟩
      have := h1 r
      rw [hτ0, zero_mul] at this
      linarith [hnn (Sum.inl (some r))]
    · exact (farkas A b).2 ⟨_, fun r => hnn _, h2, by linarith⟩ hfeas
  -- the gap identity `s ⬝ᵥ y + τ κ = 0`
  have hgap : ∑ r, v (Sum.inl (some r)) * v (Sum.inr (some r))
      + v (Sum.inl none) * v (Sum.inr none) = 0 := by
    have e1 : (A *ᵥ x) ⬝ᵥ (fun r => v (Sum.inr (some r))) = v (Sum.inl none) * (c ⬝ᵥ x) := by
      rw [mulVec_dotProduct_eq, h2, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have e2 : ∀ r, v (Sum.inl (some r)) * v (Sum.inr (some r))
        = v (Sum.inl none) * (b r * v (Sum.inr (some r)))
          - (A *ᵥ x) r * v (Sum.inr (some r)) := fun r => by
      rw [h1 r]; ring
    simp only [dotProduct] at e1 h3
    simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, h3]
    ring
  have hprod : ∀ r, v (Sum.inl (some r)) * v (Sum.inr (some r)) = 0 := by
    have h0 : ∀ r ∈ (univ : Finset m), 0 ≤ v (Sum.inl (some r)) * v (Sum.inr (some r)) :=
      fun r _ => mul_nonneg (hnn _) (hnn _)
    have hs : ∑ r, v (Sum.inl (some r)) * v (Sum.inr (some r)) = 0 := by
      have := Finset.sum_nonneg h0
      have := mul_nonneg (hnn (Sum.inl none)) (hnn (Sum.inr none))
      linarith
    exact fun r => (Finset.sum_eq_zero_iff_of_nonneg h0).1 hs r (mem_univ r)
  have hslack : ∀ r, b r - (A *ᵥ ((v (Sum.inl none))⁻¹ • x)) r
      = (v (Sum.inl none))⁻¹ * v (Sum.inl (some r)) := fun r => by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 r]
    field_simp
  have hinv : 0 < (v (Sum.inl none))⁻¹ := inv_pos.2 hτ
  refine ⟨hτ, (v (Sum.inl none))⁻¹ • x, ⟨fun r => ?_, fun r => ?_, ?_, fun r => ?_, fun r => ?_⟩,
    hslack⟩
  · have := mul_nonneg hinv.le (hnn (Sum.inl (some r)))
    linarith [hslack r]
  · exact mul_nonneg hinv.le (hnn _)
  · show Aᵀ *ᵥ ((v (Sum.inl none))⁻¹ • fun r => v (Sum.inr (some r))) = c
    rw [Matrix.mulVec_smul, h2, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  · rw [hslack r]
    have : (v (Sum.inl none))⁻¹ * v (Sum.inl (some r)) *
        ((v (Sum.inl none))⁻¹ * v (Sum.inr (some r)))
        = (v (Sum.inl none))⁻¹ * (v (Sum.inl none))⁻¹ *
          (v (Sum.inl (some r)) * v (Sum.inr (some r))) := by ring
    rw [this, hprod r, mul_zero]
  · rw [hslack r, ← mul_add]
    exact mul_pos hinv (hsum (some r))

/-- **The union of the side witnesses gives a strictly complementary pair.** Let the program
be feasible with no improving ray. Suppose that for every coordinate `j` of `pdSpace A b c` a
nonnegative witness `w j`, positive at `j`, is given on its side: in the subspace if
`side j = true`, in its orthogonal complement if `side j = false`. Let `v` be the sum of the
witnesses in the subspace plus the sum of the witnesses in the complement with the two halves
exchanged. Then `τ = v (inl none) > 0`, and the slacks `τ⁻¹ * v (inl (some r))` and the
multipliers `τ⁻¹ * v (inr (some r))` are those of a strictly complementary pair. -/
theorem pair_of_side_witnesses (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (side : Option m ⊕ Option m → Bool) (w : Option m ⊕ Option m → Option m ⊕ Option m → ℝ)
    (hplus : ∀ j, side j = true → w j ∈ pdSpace A b c)
    (hminus : ∀ j, side j = false → w j ∈ orth (pdSpace A b c))
    (hnn : ∀ j k, 0 ≤ w j k) (hpos : ∀ j, 0 < w j j)
    (hfeas : ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r)
    (hray : ¬ ∃ d : n → ℝ, (∀ r, (A *ᵥ d) r ≤ 0) ∧ 0 < c ⬝ᵥ d)
    (v : Option m ⊕ Option m → ℝ)
    (hv : v = (∑ j ∈ univ.filter (fun j => side j = true), w j) +
      (∑ j ∈ univ.filter (fun j => side j = false), w j) ∘ Sum.swap) :
    0 < v (Sum.inl none) ∧ ∃ x : n → ℝ,
      IsStrictCompPair A b c x (fun r => (v (Sum.inl none))⁻¹ * v (Sum.inr (some r))) ∧
      ∀ r, b r - (A *ᵥ x) r = (v (Sum.inl none))⁻¹ * v (Sum.inl (some r)) := by
  obtain ⟨hc, hu, hc0, hu0, hsum, -⟩ :=
    sum_side_witnesses (pdSpace A b c) side w hplus hminus hnn hpos
  subst hv
  refine pdSpace_pair ((pdSpace A b c).add_mem hc (swap_mem_pdSpace_of_mem_orth hu))
    (fun j => add_nonneg (hc0 j) (hu0 _)) (fun o => ?_) hfeas hray
  have h1 := hsum (Sum.inl o)
  have h2 := hsum (Sum.inr o)
  simp only [Pi.add_apply, Function.comp_apply, Sum.swap_inl, Sum.swap_inr]
  linarith

/-- **Goldman–Tucker.** A feasible program `max {c ⬝ᵥ x : A x ≤ b}` with no improving ray has
a strictly complementary pair. -/
theorem goldman_tucker (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hfeas : ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r)
    (hray : ¬ ∃ d : n → ℝ, (∀ r, (A *ᵥ d) r ≤ 0) ∧ 0 < c ⬝ᵥ d) :
    ∃ (x : n → ℝ) (y : m → ℝ), IsStrictCompPair A b c x y := by
  obtain ⟨c₀, hc, u₀, hu, hc0, hu0, hsum, -⟩ := exists_strictly_complementary (pdSpace A b c)
  obtain ⟨-, x, hx, -⟩ := pdSpace_pair (v := c₀ + u₀ ∘ Sum.swap)
    ((pdSpace A b c).add_mem hc (swap_mem_pdSpace_of_mem_orth hu))
    (fun j => add_nonneg (hc0 j) (hu0 _)) (fun o => by
      have h1 := hsum (Sum.inl o)
      have h2 := hsum (Sum.inr o)
      simp only [Pi.add_apply, Function.comp_apply, Sum.swap_inl, Sum.swap_inr]
      linarith) hfeas hray
  exact ⟨x, _, hx⟩

/-- **The three outcomes for a linear program** (as an existence statement): a strictly
complementary pair, or a feasible point together with an improving ray, or a Farkas
certificate of infeasibility. -/
theorem lp_trichotomy (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    (∃ (x : n → ℝ) (y : m → ℝ), IsStrictCompPair A b c x y) ∨
    ((∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r) ∧
      ∃ d : n → ℝ, (∀ r, (A *ᵥ d) r ≤ 0) ∧ 0 < c ⬝ᵥ d) ∨
    (∃ y : m → ℝ, (∀ r, 0 ≤ y r) ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0) := by
  by_cases hfeas : ∃ x : n → ℝ, ∀ r, (A *ᵥ x) r ≤ b r
  · by_cases hray : ∃ d : n → ℝ, (∀ r, (A *ᵥ d) r ≤ 0) ∧ 0 < c ⬝ᵥ d
    · exact Or.inr (Or.inl ⟨hfeas, hray⟩)
    · exact Or.inl (goldman_tucker A b c hfeas hray)
  · exact Or.inr (Or.inr ((farkas A b).1 hfeas))

/-! ### A witness for the definition -/

/-- The program `max {x : x ≤ 1}` has the strictly complementary pair `x = 1`, `y = 1`. -/
theorem exPair : IsStrictCompPair (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![1] ![1] ![1] ![1] := by
  refine ⟨fun r => ?_, fun r => ?_, ?_, fun r => ?_, fun r => ?_⟩
  · fin_cases r; simp [Matrix.mulVec, dotProduct]
  · fin_cases r; simp
  · ext j; fin_cases j; simp [Matrix.mulVec, dotProduct]
  · fin_cases r; simp [Matrix.mulVec, dotProduct]
  · fin_cases r; simp [Matrix.mulVec, dotProduct]

end SPLP
