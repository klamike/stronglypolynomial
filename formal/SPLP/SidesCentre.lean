import SPLP.SidesCut

/-!
# A centre exists at every price vector

`SPLP/SidesCut.lean` shows that the labels read off a centre (`IsCentre`) are ideal. This file
proves that a centre exists for every subspace `C`, every price vector `p` and every `ε > 0`
(`exists_isCentre`): maximize the product `∏ j, (s j + ε) * (1 - s j)` of the slacks of the
scaled entries `s j = y j * 2 ^ (-p j)` over the compact set of `y ∈ C` with all `s j` in
`[-ε, 1]`. The maximum is positive (the value at `0` is `ε ^ N`), so the maximizer is strictly
inside, and Fermat's theorem along every line of `C` gives the orthogonality condition.

Consequences:

* `exists_centreLabel_ideal`: for `0 < ε` with `8 N² ε ≤ 1` there is, at every price vector,
  a single vector of `C` whose threshold labels are ideal.
* `exists_centre_walk`: a sequence of centres and labels along the half-step walk exists, and
  for every such sequence the walk decides the sides as in `sides_of_ideal_walk`.

Nothing here computes a centre or bounds the cost of approximating one.
-/

namespace SPLP

open Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- The stationarity condition behind `IsCentre`, for an arbitrary positive scaling `d`: there
is `y ∈ C` with all `y j * d j` strictly between `-ε` and `1` such that
`∑ j, h j * ((1 / (y j * d j + ε) - 1 / (1 - y j * d j)) * d j) = 0` for every `h ∈ C`. -/
theorem exists_centre_aux (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε) (d : ι → ℝ)
    (hd : ∀ j, 0 < d j) :
    ∃ y ∈ C, (∀ j, -ε < y j * d j) ∧ (∀ j, y j * d j < 1) ∧
      ∀ h ∈ C, ∑ j, h j * ((1 / (y j * d j + ε) - 1 / (1 - y j * d j)) * d j) = 0 := by
  classical
  set F : (ι → ℝ) → ℝ := fun y => ∏ j, ((y j * d j + ε) * (1 - y j * d j)) with hF
  set S : Set (ι → ℝ) :=
    (C : Set (ι → ℝ)) ∩ Set.pi Set.univ (fun j => Set.Icc (-ε / d j) (1 / d j)) with hS
  have hScomp : IsCompact S :=
    (isCompact_univ_pi (fun j => isCompact_Icc)).inter_left
      (Submodule.closed_of_finiteDimensional C)
  have h0S : (0 : ι → ℝ) ∈ S := by
    refine ⟨C.zero_mem, fun j _ => ⟨?_, ?_⟩⟩
    · simp only [Pi.zero_apply]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hd j).le
    · simp only [Pi.zero_apply]
      exact div_nonneg zero_le_one (hd j).le
  have hFcont : Continuous F := by
    refine continuous_finsetProd _ (fun j _ => ?_)
    fun_prop
  obtain ⟨y, hyS, hmax⟩ := hScomp.exists_isMaxOn ⟨0, h0S⟩ hFcont.continuousOn
  have hbox : ∀ j, -ε ≤ y j * d j ∧ y j * d j ≤ 1 := by
    intro j
    have := hyS.2 j (Set.mem_univ j)
    exact ⟨(div_le_iff₀ (hd j)).1 this.1, (le_div_iff₀ (hd j)).1 this.2⟩
  have hF0 : 0 < F 0 := by
    simp only [hF, Pi.zero_apply, zero_mul, zero_add, sub_zero, mul_one]
    exact Finset.prod_pos (fun _ _ => hε)
  have hFy : 0 < F y := lt_of_lt_of_le hF0 (hmax h0S)
  have hnn : ∀ k, 0 ≤ (y k * d k + ε) * (1 - y k * d k) := fun k =>
    mul_nonneg (by linarith [(hbox k).1]) (by linarith [(hbox k).2])
  have hfac : ∀ j, 0 < (y j * d j + ε) * (1 - y j * d j) := by
    intro j
    rcases (hnn j).eq_or_lt with h | h
    · exfalso
      have : F y = 0 := Finset.prod_eq_zero (mem_univ j) h.symm
      linarith
    · exact h
  have hlo : ∀ j, -ε < y j * d j := by
    intro j
    rcases (hbox j).1.eq_or_lt with h | h
    · exfalso
      have := hfac j
      rw [← h] at this
      simp at this
    · exact h
  have hhi : ∀ j, y j * d j < 1 := by
    intro j
    rcases (hbox j).2.eq_or_lt with h | h
    · exfalso
      have := hfac j
      rw [h] at this
      simp at this
    · exact h
  refine ⟨y, hyS.1, hlo, hhi, fun h hh => ?_⟩
  -- `0` is a local maximum of `t ↦ F (y + t • h)`
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • h ∈ S := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, (y + t • h) j ∈ Set.Ioo (-ε / d j) (1 / d j) := by
      rw [Filter.eventually_all]
      intro j
      have hc : ContinuousAt (fun t : ℝ => (y + t • h) j) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      refine hc.eventually (Ioo_mem_nhds ?_ ?_)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
        exact (div_lt_iff₀ (hd j)).2 (hlo j)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
        exact (lt_div_iff₀ (hd j)).2 (hhi j)
    filter_upwards [hmem] with t ht
    exact ⟨C.add_mem hyS.1 (C.smul_mem t hh), fun j _ => Set.Ioo_subset_Icc_self (ht j)⟩
  have hloc : IsLocalMax (fun t : ℝ => F (y + t • h)) 0 := by
    filter_upwards [hev] with t ht
    have := hmax ht
    simpa using this
  -- its derivative at `0`
  have hfacder : ∀ j, HasDerivAt
      (fun t : ℝ => ((y j + t * h j) * d j + ε) * (1 - (y j + t * h j) * d j))
      (h j * d j * ((1 - y j * d j) - (y j * d j + ε))) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => (y j + t * h j) * d j + ε) (h j * d j) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (y j)).mul_const
        (d j)).add_const ε
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => 1 - (y j + t * h j) * d j) (-(h j * d j)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (y j)).mul_const
        (d j)).const_sub 1
      simpa using this
    have h3 := h1.mul h2
    convert h3 using 1
    simp only [zero_mul, add_zero]
    ring
  have hder := HasDerivAt.fun_finsetProd (u := (univ : Finset ι))
    (f := fun j (t : ℝ) => ((y j + t * h j) * d j + ε) * (1 - (y j + t * h j) * d j))
    (f' := fun j => h j * d j * ((1 - y j * d j) - (y j * d j + ε))) (x := (0 : ℝ))
    (fun j _ => hfacder j)
  have hfun : (fun t : ℝ => F (y + t • h)) =
      (fun t : ℝ => ∏ j, ((y j + t * h j) * d j + ε) * (1 - (y j + t * h j) * d j)) := by
    funext t
    simp [hF]
  rw [← hfun] at hder
  have hz := hloc.hasDerivAt_eq_zero hder
  -- divide by `F y`
  have hterm : ∀ i ∈ (univ : Finset ι),
      (∏ j ∈ univ.erase i, ((y j + 0 * h j) * d j + ε) * (1 - (y j + 0 * h j) * d j)) •
        (h i * d i * ((1 - y i * d i) - (y i * d i + ε)))
      = F y * (h i * ((1 / (y i * d i + ε) - 1 / (1 - y i * d i)) * d i)) := by
    intro i _
    have hprod : (y i * d i + ε) * (1 - y i * d i) *
        ∏ j ∈ univ.erase i, ((y j * d j + ε) * (1 - y j * d j)) = F y :=
      Finset.mul_prod_erase univ (fun j => (y j * d j + ε) * (1 - y j * d j)) (mem_univ i)
    have e1 : y i * d i + ε ≠ 0 := by have := hlo i; intro h0; linarith
    have e2 : 1 - y i * d i ≠ 0 := by have := hhi i; intro h0; linarith
    simp only [zero_mul, add_zero, smul_eq_mul]
    rw [← hprod]
    have key : (y i * d i + ε) * (1 - y i * d i) *
        (1 / (y i * d i + ε) - 1 / (1 - y i * d i)) = (1 - y i * d i) - (y i * d i + ε) := by
      field_simp
    linear_combination
      (-(∏ j ∈ univ.erase i, ((y j * d j + ε) * (1 - y j * d j))) * h i * d i) * key
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.1 hz).resolve_left hFy.ne'

/-- **A centre exists** for every subspace, every price vector and every `ε > 0`. -/
theorem exists_isCentre (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε) (p : ι → ℝ) :
    ∃ y, IsCentre C ε p y := by
  obtain ⟨y, hy, hlo, hhi, hst⟩ :=
    exists_centre_aux C hε (fun j => (2 : ℝ) ^ (-p j)) (fun j => two_rpow_pos _)
  exact ⟨y, hy, hlo, hhi, fun c hc => hst c hc⟩

/-- **One vector labels all coordinates.** For `0 < ε` with `8 N² ε ≤ 1`, at every price
vector `p` there is `y ∈ C` whose threshold labels `y i * 2 ^ (-p i) > 2 (N - 1) ε` are
ideal. -/
theorem exists_centreLabel_ideal (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) (p : ι → ℝ) :
    ∃ y ∈ C, IdealLabel C p (centreLabel ε p y) := by
  obtain ⟨y, hy⟩ := exists_isCentre C hε p
  exact ⟨y, hy.1, centreLabel_ideal C hε hN hy⟩

/-- **The walk with centre labels, with existence.** For `0 < ε` with `8 N² ε ≤ 1` there are
sequences `y n` (vectors of `C`) and `z n` (labels) such that at every step `n` the vector
`y n` is a centre of `C` at the current point of the half-step walk driven by `z`, and `z n`
is its label vector. For every such pair of sequences and every `R ≥ 1`, the point reached
after `2R` steps has `i`th entry `≥ 1` if `i` has a `+` witness of ratio at most
`2 ^ (R - 1)`, and `≤ -1` if it has such a `-` witness. -/
theorem exists_centre_walk (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) :
    ∃ (y : ℕ → ι → ℝ) (z : ℕ → ι → Bool),
      (∀ n, IsCentre C ε (halfRun z (fun _ => 0) n) (y n) ∧
        z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n)) ∧
      ∀ R : ℕ, 1 ≤ R → ∀ i,
        (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
        (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) := by
  obtain ⟨z, hz⟩ := exists_halfRun_labels
    (fun q => centreLabel ε q (Classical.choose (exists_isCentre C hε q))) (fun _ => (0 : ℝ))
  refine ⟨fun n => Classical.choose (exists_isCentre C hε (halfRun z (fun _ => 0) n)), z,
    fun n => ⟨Classical.choose_spec (exists_isCentre C hε _), hz n⟩, fun R hR i => ?_⟩
  exact sides_of_centre_walk C R hR hε hN _ z
    (fun n _ => Classical.choose_spec (exists_isCentre C hε _)) (fun n _ => hz n) i

end SPLP
