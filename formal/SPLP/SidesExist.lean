import SPLP.SidesWalk

/-!
# Every coordinate of a subspace has a side, and a circuit as witness

`SPLP/Sides.lean` defines, for a subspace `C` of `ι → ℝ` (`ι` finite), the two sides
`PlusSide C i` (some nonnegative vector of `C` is positive at `i`) and `MinusSide C i` (the
same in `orth C`), and proves that no coordinate is on both. This file proves that every
coordinate is on one of them, and that the witness can be taken to be a circuit.

## Definitions

* `IsCircuit C g`: `g ∈ C`, `g ≠ 0`, and the support of `g` is inclusion-minimal among the
  supports of the nonzero vectors of `C`.

## Results

* `orth_orth`: `orth (orth C) = C`.
* `plusSide_or_minusSide`: **every coordinate has a side** (Farkas' lemma in the subspace form
  of Tucker). With `not_plusSide_and_minusSide`: exactly one (`plusSide_iff_not_minusSide`).
* `PlusSide.exists_circuit`, `MinusSide.exists_circuit`: a coordinate on the `+` side has a
  witness that is a circuit of `C` with all entries nonnegative; on the `-` side, a circuit of
  `orth C`.
* `IsCircuit.eq_smul`: two circuits with the same support are proportional.

## Route

Mathlib has Farkas' lemma for proper (closed) cones
(`ProperCone.hyperplane_separation'`, `ProperCone.relative_hyperplane_separation`, where the
image of a cone is replaced by its closure), and it has no statement that a finitely generated
cone is closed, so that route would need the closedness of `C + ℝ^ι_{≥0}` first. The proof
here does not use topology. It is an induction over a pair of disjoint sets of coordinates `D`
(deleted: free in `C`, zero in `orth C`) and `K` (contracted: zero in `C`, free in `orth C`),
see `side_aux`: the step moves one more coordinate into `D` and into `K` and combines the two
answers with one orthogonality relation; the base case, where every coordinate other than `i`
is deleted or contracted, is linear algebra (`side_base`), using only that a vector outside a
subspace is separated from it by a linear functional (`Submodule.exists_le_ker_of_notMem`).

Nothing here concerns labels, prices or the walk.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The double orthogonal complement -/

/-- A linear functional on `ι → ℝ` is the dot product with the vector of its values on the
coordinate vectors. -/
theorem functional_eq_sum [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    f v = ∑ j, v j * f (fun k => if j = k then 1 else 0) := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  rfl

/-- **The double orthogonal complement of a subspace is the subspace.** -/
theorem orth_orth (C : Submodule ℝ (ι → ℝ)) : orth (orth C) = C := by
  classical
  apply le_antisymm
  · intro x hx
    by_contra hxC
    obtain ⟨f, hfx, hle⟩ := Submodule.exists_le_ker_of_notMem hxC
    have hw : (fun j => f (fun k => if j = k then 1 else 0)) ∈ orth C := by
      intro c hc
      rw [← functional_eq_sum f c]
      exact hle hc
    apply hfx
    rw [functional_eq_sum f x]
    exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans (hx _ hw)
  · intro c hc u hu
    rw [← hu c hc]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-! ### Farkas' lemma -/

/-- The vectors that vanish outside `K`. -/
def zeroOff (K : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {s | ∀ k, k ∉ K → s k = 0}
  add_mem' := by
    intro a b ha hb k hk
    simp [ha k hk, hb k hk]
  zero_mem' := by
    intro k _
    rfl
  smul_mem' := by
    intro a s hs k hk
    simp [hs k hk]

/-- The base case, without signs: for disjoint `D` and `K` not containing `i`, either some
vector of `C` vanishes on `K` and is positive at `i`, or some vector of `orth C` vanishes on
`D` and is positive at `i`. -/
theorem side_base [DecidableEq ι] (C : Submodule ℝ (ι → ℝ)) (i : ι) (D K : Finset ι)
    (hDK : Disjoint D K) (hiD : i ∉ D) (hiK : i ∉ K) :
    (∃ c ∈ C, (∀ k ∈ K, c k = 0) ∧ 0 < c i) ∨
    (∃ u ∈ orth C, (∀ k ∈ D, u k = 0) ∧ 0 < u i) := by
  by_cases he : (fun k => if i = k then (1 : ℝ) else 0) ∈ orth C ⊔ zeroOff K
  · right
    obtain ⟨u, hu, s, hs, hus⟩ := Submodule.mem_sup.1 he
    refine ⟨u, hu, fun k hk => ?_, ?_⟩
    · have h1 := congrFun hus k
      have h2 : s k = 0 := hs k (fun hkK => Finset.disjoint_left.1 hDK hk hkK)
      have h3 : i ≠ k := fun h => hiD (h ▸ hk)
      simp only [Pi.add_apply, h2, add_zero, h3, ite_false] at h1
      exact h1
    · have h1 := congrFun hus i
      have h2 : s i = 0 := hs i hiK
      simp only [Pi.add_apply, h2, add_zero, ite_true] at h1
      rw [h1]
      exact one_pos
  · left
    obtain ⟨f, hfe, hle⟩ := Submodule.exists_le_ker_of_notMem he
    set w : ι → ℝ := fun j => f (fun k => if j = k then 1 else 0) with hwdef
    have hwC : w ∈ C := by
      rw [← orth_orth C]
      intro u hu
      have h1 : f u = 0 := hle (Submodule.mem_sup_left hu)
      rw [functional_eq_sum f u] at h1
      exact h1
    have hwK : ∀ k ∈ K, w k = 0 := by
      intro k hk
      refine hle (Submodule.mem_sup_right ?_)
      intro j hj
      have : k ≠ j := fun h => hj (h ▸ hk)
      simp [this]
    have hwi : w i ≠ 0 := hfe
    rcases lt_or_gt_of_ne hwi with h | h
    · exact ⟨-w, C.neg_mem hwC, fun k hk => by simp [hwK k hk], by simpa using h⟩
    · exact ⟨w, hwC, hwK, h⟩

/-- **Farkas' lemma with deleted and contracted coordinates.** Let `D` and `K` be disjoint
sets of coordinates not containing `i`. Then either some `c ∈ C` vanishes on `K`, is
nonnegative outside `D` and positive at `i`, or some `u ∈ orth C` vanishes on `D`, is
nonnegative outside `K` and positive at `i`. The induction is on the number `n` of
coordinates outside `D ∪ K`. -/
theorem side_aux [DecidableEq ι] (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    ∀ (n : ℕ) (D K : Finset ι), (D ∪ K)ᶜ.card = n → Disjoint D K → i ∉ D → i ∉ K →
      (∃ c ∈ C, (∀ k ∈ K, c k = 0) ∧ (∀ k, k ∉ D → 0 ≤ c k) ∧ 0 < c i) ∨
      (∃ u ∈ orth C, (∀ k ∈ D, u k = 0) ∧ (∀ k, k ∉ K → 0 ≤ u k) ∧ 0 < u i) := by
  intro n
  induction n with
  | zero =>
    intro D K hn _ hiD hiK
    have : i ∈ (D ∪ K)ᶜ := by simp [hiD, hiK]
    rw [Finset.card_eq_zero.1 hn] at this
    simp at this
  | succ n ih =>
    intro D K hn hDK hiD hiK
    by_cases hj : ∃ j, j ∉ D ∧ j ∉ K ∧ j ≠ i
    · obtain ⟨j, hjD, hjK, hji⟩ := hj
      have hjmem : j ∈ (D ∪ K)ᶜ := by simp [hjD, hjK]
      have hcard : ((D ∪ K)ᶜ.erase j).card = n := by
        rw [Finset.card_erase_of_mem hjmem, hn]; rfl
      -- delete `j`
      have h1 := ih (insert j D) K
        (by rw [← hcard]; congr 1; ext k; simp only [mem_compl, mem_union, mem_insert,
              mem_erase]; tauto)
        (by rw [Finset.disjoint_insert_left]; exact ⟨hjK, hDK⟩)
        (by simp only [mem_insert, not_or]; exact ⟨fun h => hji h.symm, hiD⟩) hiK
      -- contract `j`
      have h2 := ih D (insert j K)
        (by rw [← hcard]; congr 1; ext k; simp only [mem_compl, mem_union, mem_insert,
              mem_erase]; tauto)
        (by rw [Finset.disjoint_insert_right]; exact ⟨hjD, hDK⟩)
        hiD (by simp only [mem_insert, not_or]; exact ⟨fun h => hji h.symm, hiK⟩)
      rcases h1 with ⟨c, hcC, hcK, hcD, hci⟩ | ⟨u, huC, huD, huK, hui⟩
      swap
      · exact Or.inr ⟨u, huC, fun k hk => huD k (mem_insert_of_mem hk), huK, hui⟩
      rcases h2 with ⟨c', hcC', hcK', hcD', hci'⟩ | ⟨u, huC, huD, huK, hui⟩
      · exact Or.inl ⟨c', hcC', fun k hk => hcK' k (mem_insert_of_mem hk), hcD', hci'⟩
      -- `c` is nonnegative outside `D ∪ {j}`, `u` is nonnegative outside `K ∪ {j}`
      by_cases hcj : 0 ≤ c j
      · refine Or.inl ⟨c, hcC, hcK, fun k hk => ?_, hci⟩
        by_cases hkj : k = j
        · rw [hkj]; exact hcj
        · exact hcD k (by simp only [mem_insert, not_or]; exact ⟨hkj, hk⟩)
      by_cases huj : 0 ≤ u j
      · refine Or.inr ⟨u, huC, huD, fun k hk => ?_, hui⟩
        by_cases hkj : k = j
        · rw [hkj]; exact huj
        · exact huK k (by simp only [mem_insert, not_or]; exact ⟨hkj, hk⟩)
      exfalso
      have horth : ∑ k, c k * u k = 0 := huC c hcC
      have hterm : ∀ k ∈ (univ : Finset ι), 0 ≤ c k * u k := by
        intro k _
        by_cases hkj : k = j
        · rw [hkj]; exact mul_nonneg_of_nonpos_of_nonpos (not_le.1 hcj).le (not_le.1 huj).le
        by_cases hkD : k ∈ D
        · rw [huD k hkD, mul_zero]
        by_cases hkK : k ∈ K
        · rw [hcK k hkK, zero_mul]
        · exact mul_nonneg (hcD k (by simp only [mem_insert, not_or]; exact ⟨hkj, hkD⟩))
            (huK k (by simp only [mem_insert, not_or]; exact ⟨hkj, hkK⟩))
      have hpos : 0 < ∑ k, c k * u k :=
        Finset.sum_pos' hterm ⟨i, mem_univ i, mul_pos hci hui⟩
      linarith
    · -- every coordinate other than `i` is deleted or contracted
      have hall : ∀ j, j ≠ i → j ∈ D ∨ j ∈ K := by
        intro j hji
        by_contra h
        exact hj ⟨j, fun hD => h (Or.inl hD), fun hK => h (Or.inr hK), hji⟩
      rcases side_base C i D K hDK hiD hiK with ⟨c, hcC, hcK, hci⟩ | ⟨u, huC, huD, hui⟩
      · refine Or.inl ⟨c, hcC, hcK, fun k hk => ?_, hci⟩
        by_cases hki : k = i
        · rw [hki]; exact hci.le
        · rcases hall k hki with h | h
          · exact absurd h hk
          · rw [hcK k h]
      · refine Or.inr ⟨u, huC, huD, fun k hk => ?_, hui⟩
        by_cases hki : k = i
        · rw [hki]; exact hui.le
        · rcases hall k hki with h | h
          · rw [huD k h]
          · exact absurd h hk

/-- **Every coordinate has a side** (Farkas' lemma, in Tucker's subspace form). For a
subspace `C` of `ι → ℝ`, `ι` finite, and a coordinate `i`: either some `c ∈ C` with all
entries nonnegative has `c i > 0`, or some `u ∈ orth C` with all entries nonnegative has
`u i > 0`. -/
theorem plusSide_or_minusSide (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    PlusSide C i ∨ MinusSide C i := by
  classical
  rcases side_aux C i _ ∅ ∅ rfl (Finset.disjoint_empty_left _) (Finset.notMem_empty i)
    (Finset.notMem_empty i) with ⟨c, hcC, -, hc, hci⟩ | ⟨u, huC, -, hu, hui⟩
  · exact Or.inl ⟨c, hcC, fun k => hc k (Finset.notMem_empty k), hci⟩
  · exact Or.inr ⟨u, huC, fun k => hu k (Finset.notMem_empty k), hui⟩

/-- Every coordinate is on exactly one side. -/
theorem plusSide_iff_not_minusSide (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    PlusSide C i ↔ ¬ MinusSide C i :=
  ⟨fun hp hm => not_plusSide_and_minusSide C i ⟨hp, hm⟩,
    fun hm => (plusSide_or_minusSide C i).resolve_right hm⟩

/-- The sides of `orth C` are those of `C`, exchanged. -/
theorem plusSide_orth_iff (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    PlusSide (orth C) i ↔ MinusSide C i := Iff.rfl

theorem minusSide_orth_iff (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    MinusSide (orth C) i ↔ PlusSide C i := by
  unfold MinusSide
  rw [orth_orth]
  rfl

/-! ### Circuits -/

/-- `g` is a circuit of `C`: a nonzero vector of `C` whose support is inclusion-minimal among
the supports of the nonzero vectors of `C`. -/
def IsCircuit (C : Submodule ℝ (ι → ℝ)) (g : ι → ℝ) : Prop :=
  g ∈ C ∧ g ≠ 0 ∧ ∀ h ∈ C, h ≠ 0 → Function.support h ⊆ Function.support g →
    Function.support g ⊆ Function.support h

omit [Fintype ι] in
/-- A nonzero vector of `C` whose support is inside that of a circuit has the same zeros. -/
theorem IsCircuit.eq_zero_of {C : Submodule ℝ (ι → ℝ)} {g h : ι → ℝ} (hg : IsCircuit C g)
    (hh : h ∈ C) (hne : h ≠ 0) (hsub : ∀ j, g j = 0 → h j = 0) {j : ι} (hj : h j = 0) :
    g j = 0 := by
  by_contra hgj
  have := hg.2.2 h hh hne (fun k hk => fun hgk => hk (hsub k hgk)) hgj
  exact this hj

omit [Fintype ι] in
/-- **Circuits with the same support are proportional.** If the support of the circuit `h` is
inside that of the circuit `g` and `h k ≠ 0`, then `g = (g k / h k) • h`. -/
theorem IsCircuit.eq_smul {C : Submodule ℝ (ι → ℝ)} {g h : ι → ℝ} (hg : IsCircuit C g)
    (hh : h ∈ C) (hsub : ∀ j, g j = 0 → h j = 0) {k : ι} (hk : h k ≠ 0) :
    g = (g k / h k) • h := by
  by_contra hne
  have hd : g - (g k / h k) • h ∈ C := C.sub_mem hg.1 (C.smul_mem _ hh)
  have hd0 : g - (g k / h k) • h ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  have hsubd : ∀ j, g j = 0 → (g - (g k / h k) • h) j = 0 := by
    intro j hj
    simp [hj, hsub j hj]
  have hdk : (g - (g k / h k) • h) k = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  exact hk (hsub k (hg.eq_zero_of hd hd0 hsubd hdk))

/-- The number of nonzero entries. -/
noncomputable def nnz (c : ι → ℝ) : ℕ := (univ.filter (fun j => c j ≠ 0)).card

theorem nnz_lt {c c' : ι → ℝ} (hsub : ∀ j, c j = 0 → c' j = 0) {m : ι} (hm : c' m = 0)
    (hcm : c m ≠ 0) : nnz c' < nnz c := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨m, by simp [hcm], by simp [hm]⟩
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact fun h => hj (hsub j h)

/-- **Shortening a nonnegative vector.** If `c ≥ 0`, the support of `g` is inside that of
`c`, and `g` has a positive entry, then for some `t > 0` the vector `c - t g` is nonnegative
and vanishes at a coordinate where `g` is positive. -/
theorem exists_shorten (c g : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (hsub : ∀ j, c j = 0 → g j = 0)
    {m₀ : ι} (hm₀ : 0 < g m₀) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 ≤ c j - t * g j) ∧ ∃ m, 0 < g m ∧ c m - t * g m = 0 := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (univ.filter (fun j => 0 < g j))
    (fun j => c j / g j) ⟨m₀, by simp [hm₀]⟩
  have hgm : 0 < g m := by simpa using hm
  have hcm : 0 < c m := lt_of_le_of_ne (hc m) (fun h => hgm.ne' (hsub m h.symm))
  refine ⟨c m / g m, div_pos hcm hgm, fun j => ?_, m, hgm, ?_⟩
  · rcases le_or_gt (g j) 0 with hj | hj
    · have : c m / g m * g j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_pos hcm hgm).le hj
      linarith [hc j]
    · have h := hmin j (by simp [hj])
      have : c m / g m * g j ≤ c j := (le_div_iff₀ hj).1 h
      linarith
  · field_simp
    ring

/-- **A coordinate on the `+` side has a nonnegative circuit as witness.** If some nonnegative
vector of `C` is positive at `i`, then some circuit of `C` is nonnegative and positive at
`i`. -/
theorem PlusSide.exists_circuit {C : Submodule ℝ (ι → ℝ)} {i : ι} (h : PlusSide C i) :
    ∃ c, IsCircuit C c ∧ (∀ j, 0 ≤ c j) ∧ 0 < c i := by
  -- a witness with the least number of nonzero entries
  obtain ⟨c, ⟨hcC, hc, hci⟩, hmin⟩ := (measure (nnz (ι := ι))).wf.has_min
    {c | c ∈ C ∧ (∀ j, 0 ≤ c j) ∧ 0 < c i} h
  have small : ∀ c' ∈ C, (∀ j, 0 ≤ c' j) → 0 < c' i → (∀ j, c j = 0 → c' j = 0) →
      ∀ m, c' m = 0 → c m ≠ 0 → False :=
    fun c' hC' hc' hi' hsub m hm hcm => hmin c' ⟨hC', hc', hi'⟩ (nnz_lt hsub hm hcm)
  -- a vector with support inside that of `c`, nonpositive at `i`, has no positive entry
  have key : ∀ g ∈ C, (∀ j, c j = 0 → g j = 0) → g i ≤ 0 → ∀ m₀, 0 < g m₀ → False := by
    intro g hgC hsub hgi m₀ hm₀
    obtain ⟨t, ht, hnn, m, hgm, hm⟩ := exists_shorten c g hc hsub hm₀
    refine small (c - t • g) (C.sub_mem hcC (C.smul_mem t hgC)) (fun j => by simpa using hnn j)
      ?_ (fun j hj => by simp [hj, hsub j hj]) m (by simpa using hm)
      (fun h => hgm.ne' (hsub m h))
    have : t * g i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hgi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨c, ⟨hcC, fun h0 => by simp [h0] at hci, ?_⟩, hc, hci⟩
  intro g hgC hg0 hsupp j hj
  have hsub : ∀ k, c k = 0 → g k = 0 := fun k hk => by
    by_contra hgk
    exact hsupp hgk hk
  rw [Function.mem_support] at hj ⊢
  intro hgj
  have hsubn : ∀ k, c k = 0 → (-g) k = 0 := fun k hk => by simp [hsub k hk]
  obtain ⟨m, hm⟩ : ∃ m, g m ≠ 0 := by
    by_contra hall
    exact hg0 (funext fun m => by_contra fun hm => hall ⟨m, hm⟩)
  rcases lt_trichotomy (g i) 0 with hgi | hgi | hgi
  · -- `g i < 0`: either `g` has a positive entry, or `-g` is a shorter witness
    by_cases hp : ∃ m₀, 0 < g m₀
    · obtain ⟨m₀, hm₀⟩ := hp
      exact key g hgC hsub hgi.le m₀ hm₀
    · exact small (-g) (C.neg_mem hgC)
        (fun k => by simpa using not_lt.1 (fun hk => hp ⟨k, hk⟩)) (by simpa using hgi) hsubn j
        (by simp [hgj]) hj
  · -- `g i = 0`: shorten by `g` or by `-g`
    rcases lt_or_gt_of_ne hm with hm | hm
    · exact key (-g) (C.neg_mem hgC) hsubn (by simp [hgi]) m (by simpa using hm)
    · exact key g hgC hsub hgi.le m hm
  · -- `g i > 0`: either `-g` has a positive entry, or `g` is a shorter witness
    by_cases hp : ∃ m₀, g m₀ < 0
    · obtain ⟨m₀, hm₀⟩ := hp
      exact key (-g) (C.neg_mem hgC) hsubn (by simpa using hgi.le) m₀ (by simpa using hm₀)
    · exact small g hgC (fun k => not_lt.1 (fun hk => hp ⟨k, hk⟩)) hgi hsub j hgj hj

/-- **A coordinate on the `-` side has a nonnegative circuit of `orth C` as witness.** -/
theorem MinusSide.exists_circuit {C : Submodule ℝ (ι → ℝ)} {i : ι} (h : MinusSide C i) :
    ∃ u, IsCircuit (orth C) u ∧ (∀ j, 0 ≤ u j) ∧ 0 < u i :=
  PlusSide.exists_circuit (C := orth C) h

/-- **Every coordinate has a nonnegative circuit**, of `C` or of `orth C`, positive at it. -/
theorem exists_circuit_side (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    (∃ c, IsCircuit C c ∧ (∀ j, 0 ≤ c j) ∧ 0 < c i) ∨
    (∃ u, IsCircuit (orth C) u ∧ (∀ j, 0 ≤ u j) ∧ 0 < u i) :=
  (plusSide_or_minusSide C i).imp PlusSide.exists_circuit MinusSide.exists_circuit

/-! ### A witness for the definition -/

/-- The vector `(1/16, 1)` of Figure 1 is a circuit of the line it spans. -/
theorem fig1_isCircuit : IsCircuit (Submodule.span ℝ {fig1}) fig1 := by
  refine ⟨Submodule.subset_span rfl, fun h => ?_, fun h hh hne _ j _ => ?_⟩
  · have := congrFun h 1
    simp [fig1] at this
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hh
    have ha : a ≠ 0 := fun h0 => hne (by simp [h0])
    rw [Function.mem_support]
    fin_cases j <;> simp [fig1, ha]

end SPLP
