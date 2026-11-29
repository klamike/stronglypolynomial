import SPLP.SidesExist

/-!
# From side decisions to an exact witness

Section 3.2 of the preprint ("Recovering one circuit") turns decisions about sides into an
exact certificate: fix a coordinate `i` on the `+` side of a subspace `C`; for each other
coordinate `j` in turn, tentatively require `v j = 0`, and keep the requirement exactly when
`i` is still on the `+` side of the smaller subspace. This file formalizes that step.

## Definitions

* `restrictZero C Z`: the vectors of `C` that vanish on the set `Z` of coordinates.
* `IsSideOracle C i q`: the function `q : Finset ι → Bool` answers truthfully, for every `Z`,
  whether `PlusSide (restrictZero C Z) i` holds. **The oracle is assumed, not constructed**
  (`exists_isSideOracle` only says that the predicate is not empty), and nothing is said
  about what an answer costs.
* `greedyStep q Z j`, `greedy q l Z`: go through the list `l`; at `j`, ask `q (insert j Z)`
  and replace `Z` by `insert j Z` exactly when the answer is `true`.
* `greedyQueries q l Z`: the list of sets the run asks about, one per element of `l`.

## Results

* `length_greedyQueries`: the run makes exactly `l.length` calls; with the list
  `otherCoords i` of the coordinates other than `i` that is `Fintype.card ι - 1`
  (`length_otherCoords`). `greedy_congr`: the outcome depends on the oracle only through its
  answers to those calls.
* `recover_circuit`: **the headline.** If `i` is on the `+` side of `C`, the oracle is
  truthful and `l` contains every coordinate other than `i`, then with `Z = greedy q l ∅`
  there is a vector `c ∈ restrictZero C Z` with `c i = 1`, all entries nonnegative, zero
  exactly on `Z`, which is a circuit of `C`, and **every** vector `v` of `restrictZero C Z`
  equals `v i • c`. So the whole final subspace is the line through `c`
  (`restrictZero_greedy_eq_span`), not only its nonnegative part.
* `recover_circuit_queries`: the same when `q` is only assumed truthful on the `l.length`
  sets it is actually asked about.
* `recover_unique`: `c` is the unique vector of the final subspace with `c i = 1`; this is
  the sense in which linear algebra recovers the witness from the set `Z`.
* `recover_circuit_minus`: the same in `orth C` for a coordinate on the `-` side.
  `restrictZero_orth`: the subspaces queried there are the orthogonal complements of
  `C ⊔ zeroOff Z`, that is, of `C` with the coordinates in `Z` made free.
* `exRecover_greedy`, `exRecover_witness`: a worked example, the plane `v 1 = v 0 + v 2` in
  `ℝ³` and `i = 0`: the run rejects coordinate `1`, keeps coordinate `2`, and the recovered
  witness is `(1, 1, 0)`.

The hypothesis `PlusSide C i` cannot be dropped: if `i` is not on the `+` side, every answer
is `false`, the final subspace is `C` itself, and `C` need not be a line.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-! ### Restriction to zero -/

/-- The vectors of `C` that vanish on `Z`. -/
def restrictZero (C : Submodule ℝ (ι → ℝ)) (Z : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | v ∈ C ∧ ∀ j ∈ Z, v j = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨C.add_mem ha hb, fun j hj => by simp [ha' j hj, hb' j hj]⟩
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a v ⟨hv, hv'⟩
    exact ⟨C.smul_mem a hv, fun j hj => by simp [hv' j hj]⟩

theorem mem_restrictZero {C : Submodule ℝ (ι → ℝ)} {Z : Finset ι} {v : ι → ℝ} :
    v ∈ restrictZero C Z ↔ v ∈ C ∧ ∀ j ∈ Z, v j = 0 := Iff.rfl

theorem restrictZero_empty (C : Submodule ℝ (ι → ℝ)) : restrictZero C ∅ = C := by
  ext v
  simp [mem_restrictZero]

theorem restrictZero_mono (C : Submodule ℝ (ι → ℝ)) {Z Z' : Finset ι} (h : Z ⊆ Z') :
    restrictZero C Z' ≤ restrictZero C Z :=
  fun _ hv => ⟨hv.1, fun j hj => hv.2 j (h hj)⟩

theorem PlusSide.mono {C D : Submodule ℝ (ι → ℝ)} (h : C ≤ D) {i : ι} (hi : PlusSide C i) :
    PlusSide D i := by
  obtain ⟨c, hc, hnn, hpos⟩ := hi
  exact ⟨c, h hc, hnn, hpos⟩

/-! ### The oracle and the greedy run -/

/-- `q` is a truthful side oracle for `C` at the coordinate `i`: for every set `Z` of
coordinates, `q Z = true` exactly when `i` is on the `+` side of the subspace of the vectors
of `C` that vanish on `Z`. -/
def IsSideOracle (C : Submodule ℝ (ι → ℝ)) (i : ι) (q : Finset ι → Bool) : Prop :=
  ∀ Z, q Z = true ↔ PlusSide (restrictZero C Z) i

/-- The predicate `IsSideOracle` is not empty. (By excluded middle; this says nothing about
computing the answers.) -/
theorem exists_isSideOracle (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    ∃ q, IsSideOracle C i q := by
  classical
  exact ⟨fun Z => decide (PlusSide (restrictZero C Z) i), fun Z => by simp⟩

variable [DecidableEq ι]

/-- One step: ask about `insert j Z`, and keep `j` exactly when the answer is `true`. -/
def greedyStep (q : Finset ι → Bool) (Z : Finset ι) (j : ι) : Finset ι :=
  if q (insert j Z) then insert j Z else Z

/-- The greedy run over the list `l`, starting from `Z`. -/
def greedy (q : Finset ι → Bool) (l : List ι) (Z : Finset ι) : Finset ι :=
  l.foldl (greedyStep q) Z

/-- The sets the run asks the oracle about, in order. -/
def greedyQueries (q : Finset ι → Bool) : List ι → Finset ι → List (Finset ι)
  | [], _ => []
  | j :: l, Z => insert j Z :: greedyQueries q l (greedyStep q Z j)

@[simp] theorem greedy_nil (q : Finset ι → Bool) (Z : Finset ι) : greedy q [] Z = Z := rfl

@[simp] theorem greedy_cons (q : Finset ι → Bool) (j : ι) (l : List ι) (Z : Finset ι) :
    greedy q (j :: l) Z = greedy q l (greedyStep q Z j) := rfl

/-- **The run makes one oracle call per element of the list.** -/
theorem length_greedyQueries (q : Finset ι → Bool) (l : List ι) (Z : Finset ι) :
    (greedyQueries q l Z).length = l.length := by
  induction l generalizing Z with
  | nil => rfl
  | cons j l ih => simp [greedyQueries, ih]

/-- **The outcome depends only on the answers to the calls made.** -/
theorem greedy_congr (q q' : Finset ι → Bool) (l : List ι) (Z : Finset ι)
    (h : ∀ Y ∈ greedyQueries q l Z, q' Y = q Y) : greedy q' l Z = greedy q l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons j l ih =>
    have h1 : greedyStep q' Z j = greedyStep q Z j := by
      unfold greedyStep
      rw [h (insert j Z) (by simp [greedyQueries])]
    rw [greedy_cons, greedy_cons, h1]
    exact ih _ (fun Y hY => h Y (by simp [greedyQueries, hY]))

/-- The coordinates other than `i`, as a list. -/
noncomputable def otherCoords [Fintype ι] (i : ι) : List ι := (univ.erase i).toList

theorem mem_otherCoords [Fintype ι] {i j : ι} (h : j ≠ i) : j ∈ otherCoords i := by
  simp [otherCoords, h]

/-- With `N` coordinates, the list of the others has `N - 1` elements. -/
theorem length_otherCoords [Fintype ι] (i : ι) :
    (otherCoords i).length = Fintype.card ι - 1 := by
  simp [otherCoords, Finset.card_erase_of_mem, Finset.card_univ]

theorem subset_greedyStep (q : Finset ι → Bool) (Z : Finset ι) (j : ι) :
    Z ⊆ greedyStep q Z j := by
  unfold greedyStep
  split
  · exact Finset.subset_insert j Z
  · exact subset_rfl

/-- The run only adds coordinates. -/
theorem subset_greedy (q : Finset ι → Bool) (l : List ι) (Z : Finset ι) :
    Z ⊆ greedy q l Z := by
  induction l generalizing Z with
  | nil => exact subset_rfl
  | cons j l ih => exact (subset_greedyStep q Z j).trans (ih _)

/-- The run keeps `i` on the `+` side. -/
theorem plusSide_greedy {C : Submodule ℝ (ι → ℝ)} {i : ι} {q : Finset ι → Bool}
    (hq : IsSideOracle C i q) (l : List ι) (Z : Finset ι)
    (h : PlusSide (restrictZero C Z) i) : PlusSide (restrictZero C (greedy q l Z)) i := by
  induction l generalizing Z with
  | nil => exact h
  | cons j l ih =>
    refine ih _ ?_
    unfold greedyStep
    split
    · next hj => exact (hq _).1 hj
    · exact h

/-- **A rejected restriction never becomes feasible later.** If `j` was processed and is not
in the final set `Z`, then `i` is not on the `+` side of the vectors of `C` vanishing on
`insert j Z`. -/
theorem not_plusSide_insert_greedy {C : Submodule ℝ (ι → ℝ)} {i : ι} {q : Finset ι → Bool}
    (hq : IsSideOracle C i q) (l : List ι) (Z : Finset ι) {j : ι} (hjl : j ∈ l)
    (hj : j ∉ greedy q l Z) : ¬ PlusSide (restrictZero C (insert j (greedy q l Z))) i := by
  induction l generalizing Z with
  | nil => simp at hjl
  | cons k l ih =>
    rw [greedy_cons] at hj ⊢
    by_cases hjl' : j ∈ l
    · exact ih _ hjl' hj
    · have hjk : j = k := by simpa [hjl'] using hjl
      subst hjk
      have hsub := subset_greedy q l (greedyStep q Z j)
      have hqj : q (insert j Z) ≠ true := by
        intro hqj
        apply hj
        apply hsub
        simp [greedyStep, hqj]
      intro hP
      apply hqj
      rw [hq]
      refine hP.mono (restrictZero_mono C (Finset.insert_subset_insert j ?_))
      exact (subset_greedyStep q Z j).trans hsub

/-! ### The final subspace is a line -/

section Line

variable [Fintype ι] {C : Submodule ℝ (ι → ℝ)} {i : ι} {Z : Finset ι}

omit [DecidableEq ι] in
/-- Suppose every nonnegative vector of `restrictZero C Z` that is positive at `i` is nonzero
everywhere outside `Z`. Then every vector of `restrictZero C Z` is a multiple of any such
vector. -/
theorem eq_smul_of_forall_pos
    (hpos : ∀ v ∈ restrictZero C Z, (∀ j, 0 ≤ v j) → 0 < v i → ∀ j, j ∉ Z → v j ≠ 0)
    {c : ι → ℝ} (hc : c ∈ restrictZero C Z) (hnn : ∀ j, 0 ≤ c j) (hci : 0 < c i)
    {g : ι → ℝ} (hg : g ∈ restrictZero C Z) : g = (g i / c i) • c := by
  set D := restrictZero C Z
  by_contra hne
  -- `d` is a nonzero vector of the subspace with `d i = 0`
  set d : ι → ℝ := g - (g i / c i) • c with hd
  have hdD : d ∈ D := D.sub_mem hg (D.smul_mem _ hc)
  have hd0 : d ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  have hdi : d i = 0 := by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  -- shortening `c` by a vector `e` with `e i = 0` and a positive entry is impossible
  have key : ∀ e ∈ D, e i = 0 → ∀ m₀, 0 < e m₀ → False := by
    intro e heD hei m₀ hm₀
    have hsub : ∀ j, c j = 0 → e j = 0 := by
      intro j hj
      by_contra hej
      exact hpos c hc hnn hci j (fun hjZ => hej (heD.2 j hjZ)) hj
    obtain ⟨t, -, hnn', m, hem, hm⟩ := exists_shorten c e hnn hsub hm₀
    refine hpos (c - t • e) (D.sub_mem hc (D.smul_mem t heD)) (fun j => by simpa using hnn' j)
      (by simp [hei, hci]) m (fun hmZ => hem.ne' (heD.2 m hmZ)) (by simpa using hm)
  obtain ⟨m, hm⟩ : ∃ m, d m ≠ 0 := by
    by_contra hall
    exact hd0 (funext fun m => by_contra fun hm => hall ⟨m, hm⟩)
  rcases lt_or_gt_of_ne hm with hm | hm
  · exact key (-d) (D.neg_mem hdD) (by simp [hdi]) m (by simpa using hm)
  · exact key d hdD hdi m hm

end Line

/-- **Recovering a witness circuit from side decisions.** Let `i` be on the `+` side of `C`,
let `q` answer truthfully whether `i` is on the `+` side of `restrictZero C Z`, and let the
list `l` contain every coordinate other than `i`. Let `Z = greedy q l ∅` be the outcome of
the greedy run (`l.length` calls). Then there is `c` such that

* `c` is in `restrictZero C Z`, `c i = 1`, and all entries of `c` are nonnegative;
* `c j = 0` exactly for `j ∈ Z`;
* `c` is a circuit of `C`;
* every vector `v` of `restrictZero C Z` equals `v i • c`. -/
theorem recover_circuit [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (i : ι) (q : Finset ι → Bool)
    (hq : IsSideOracle C i q) (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l) (h : PlusSide C i) :
    ∃ c, c ∈ restrictZero C (greedy q l ∅) ∧ c i = 1 ∧ (∀ j, 0 ≤ c j) ∧
      (∀ j, c j = 0 ↔ j ∈ greedy q l ∅) ∧ IsCircuit C c ∧
      ∀ v ∈ restrictZero C (greedy q l ∅), v = v i • c := by
  set Z := greedy q l ∅ with hZ
  -- every final witness is positive on every unrestricted coordinate
  have hpos : ∀ v ∈ restrictZero C Z, (∀ j, 0 ≤ v j) → 0 < v i → ∀ j, j ∉ Z → v j ≠ 0 := by
    intro v hv hnn hvi j hjZ hvj
    have hji : j ≠ i := fun hji => hvi.ne' (hji ▸ hvj)
    refine not_plusSide_insert_greedy hq l ∅ (hl j hji) hjZ ⟨v, ⟨hv.1, fun k hk => ?_⟩, hnn, hvi⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hvj
    · exact hv.2 k hk
  obtain ⟨c₀, hc₀, hnn₀, hci₀⟩ :=
    plusSide_greedy hq l ∅ (by rw [restrictZero_empty]; exact h)
  -- normalize
  set c : ι → ℝ := (c₀ i)⁻¹ • c₀ with hcdef
  have hc : c ∈ restrictZero C Z := (restrictZero C Z).smul_mem _ hc₀
  have hci : c i = 1 := by simp [hcdef, hci₀.ne']
  have hnn : ∀ j, 0 ≤ c j := fun j => by
    simp only [hcdef, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hci₀).le (hnn₀ j)
  have hline : ∀ v ∈ restrictZero C Z, v = v i • c := by
    intro v hv
    have := eq_smul_of_forall_pos hpos hc hnn (by rw [hci]; exact one_pos) hv
    rwa [hci, div_one] at this
  have hzero : ∀ j, c j = 0 ↔ j ∈ Z := fun j =>
    ⟨fun hj => by_contra fun hjZ => hpos c hc hnn (by rw [hci]; exact one_pos) j hjZ hj,
      fun hj => hc.2 j hj⟩
  refine ⟨c, hc, hci, hnn, hzero, ⟨hc.1, fun h0 => ?_, ?_⟩, hline⟩
  · rw [h0] at hci
    simp at hci
  · intro g hg hg0 hsupp j hj
    have hgD : g ∈ restrictZero C Z := ⟨hg, fun k hk => by
      by_contra hgk
      exact hsupp hgk ((hzero k).2 hk)⟩
    have hgc := hline g hgD
    have hgi : g i ≠ 0 := fun h0 => hg0 (by rw [hgc, h0, zero_smul])
    rw [Function.mem_support] at hj ⊢
    rw [hgc]
    simpa using ⟨hgi, hj⟩

/-- **Only the answers to the calls made need to be truthful.** The conclusion of
`recover_circuit` holds as soon as `q` answers truthfully on the `l.length` sets of
`greedyQueries q l ∅`. -/
theorem recover_circuit_queries [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (i : ι)
    (q : Finset ι → Bool) (l : List ι)
    (hq : ∀ Y ∈ greedyQueries q l ∅, (q Y = true ↔ PlusSide (restrictZero C Y) i))
    (hl : ∀ j, j ≠ i → j ∈ l) (h : PlusSide C i) :
    ∃ c, c ∈ restrictZero C (greedy q l ∅) ∧ c i = 1 ∧ (∀ j, 0 ≤ c j) ∧
      (∀ j, c j = 0 ↔ j ∈ greedy q l ∅) ∧ IsCircuit C c ∧
      ∀ v ∈ restrictZero C (greedy q l ∅), v = v i • c := by
  obtain ⟨q', hq'⟩ := exists_isSideOracle C i
  have e : greedy q' l ∅ = greedy q l ∅ := greedy_congr q q' l ∅ (fun Y hY => by
    rw [Bool.eq_iff_iff]
    exact (hq' Y).trans (hq Y hY).symm)
  rw [← e]
  exact recover_circuit C i q' hq' l hl h

/-- **The witness is the unique vector of the final subspace with `i`th entry `1`.** -/
theorem recover_unique [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (i : ι) (q : Finset ι → Bool)
    (hq : IsSideOracle C i q) (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l) (h : PlusSide C i) :
    ∃! c, c ∈ restrictZero C (greedy q l ∅) ∧ c i = 1 := by
  obtain ⟨c, hc, hci, -, -, -, hline⟩ := recover_circuit C i q hq l hl h
  refine ⟨c, ⟨hc, hci⟩, ?_⟩
  rintro v ⟨hv, hvi⟩
  rw [hline v hv, hvi, one_smul]

/-- **The final subspace is a line**: it is spanned by the witness. -/
theorem restrictZero_greedy_eq_span [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (i : ι)
    (q : Finset ι → Bool) (hq : IsSideOracle C i q) (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l)
    (h : PlusSide C i) :
    ∃ c, c i = 1 ∧ restrictZero C (greedy q l ∅) = Submodule.span ℝ {c} := by
  obtain ⟨c, hc, hci, -, -, -, hline⟩ := recover_circuit C i q hq l hl h
  refine ⟨c, hci, le_antisymm (fun v hv => ?_) ?_⟩
  · rw [hline v hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hc

/-! ### The `-` side -/

/-- **The same on the `-` side.** If `i` is on the `-` side of `C` and `q` is a truthful side
oracle for `orth C` at `i`, the greedy run returns the zero set of a nonnegative circuit of
`orth C` with `i`th entry `1`, and the final subspace of `orth C` is the line through it. -/
theorem recover_circuit_minus [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (i : ι)
    (q : Finset ι → Bool) (hq : IsSideOracle (orth C) i q) (l : List ι)
    (hl : ∀ j, j ≠ i → j ∈ l) (h : MinusSide C i) :
    ∃ u, u ∈ restrictZero (orth C) (greedy q l ∅) ∧ u i = 1 ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, u j = 0 ↔ j ∈ greedy q l ∅) ∧ IsCircuit (orth C) u ∧
      ∀ v ∈ restrictZero (orth C) (greedy q l ∅), v = v i • u :=
  recover_circuit (orth C) i q hq l hl h

/-- **What the oracle is asked on the `-` side.** The vectors of `orth C` that vanish on `Z`
are the orthogonal complement of `C ⊔ zeroOff Z`: of `C` with the coordinates in `Z` made
free. -/
theorem restrictZero_orth [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (Z : Finset ι) :
    restrictZero (orth C) Z = orth (C ⊔ zeroOff Z) := by
  ext u
  constructor
  · rintro ⟨huC, huZ⟩ w hw
    obtain ⟨c, hc, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, huC c hc, zero_add]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hk : k ∈ Z
    · rw [huZ k hk, mul_zero]
    · rw [hs k hk, zero_mul]
  · intro hu
    refine ⟨fun c hc => hu c (Submodule.mem_sup_left hc), fun j hj => ?_⟩
    have h1 := hu (fun k => if j = k then 1 else 0) (Submodule.mem_sup_right (fun k hk => by
      have : j ≠ k := fun h => hk (h ▸ hj)
      simp [this]))
    simpa using h1

/-- On the `-` side the oracle decides the `-` side of `C` with the coordinates in `Z` made
free. -/
theorem plusSide_restrictZero_orth_iff [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (Z : Finset ι)
    (i : ι) : PlusSide (restrictZero (orth C) Z) i ↔ MinusSide (C ⊔ zeroOff Z) i := by
  rw [restrictZero_orth]
  rfl

/-! ### A worked example -/

/-- The plane `v 1 = v 0 + v 2` in `ℝ³`, spanned by `(1, 1, 0)` and `(0, 1, 1)`. -/
def exRecover : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | v 1 = v 0 + v 2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    rw [ha, hb]; ring
  zero_mem' := by simp
  smul_mem' := by
    intro a v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rw [hv]; ring

/-- Coordinate `0` is on the `+` side of the plane. -/
theorem exRecover_plusSide : PlusSide exRecover 0 :=
  ⟨![1, 1, 0], by simp [exRecover], fun j => by fin_cases j <;> simp, by simp⟩

/-- **The run on the example**, with any truthful oracle and the order `1, 2`: the restriction
`v 1 = 0` is rejected (it would force `v 2 = - v 0`), the restriction `v 2 = 0` is kept. -/
theorem exRecover_greedy (q : Finset (Fin 3) → Bool) (hq : IsSideOracle exRecover 0 q) :
    greedy q [1, 2] ∅ = {2} := by
  have h1 : q {1} = false := by
    rw [← Bool.not_eq_true, hq]
    rintro ⟨c, ⟨hc, hz⟩, hnn, hpos⟩
    have h1 : c 1 = 0 := hz 1 (by simp)
    have h2 : c 1 = c 0 + c 2 := hc
    linarith [hnn 2]
  have h2 : q {2} = true := by
    rw [hq]
    exact ⟨![1, 1, 0], ⟨by simp [exRecover], by simp⟩, fun j => by fin_cases j <;> simp,
      by simp⟩
  simp [greedy, greedyStep, h1, h2]

/-- **The recovered witness of the example is `(1, 1, 0)`**: it is the only vector of the
final subspace with first entry `1`. -/
theorem exRecover_witness (q : Finset (Fin 3) → Bool) (hq : IsSideOracle exRecover 0 q)
    (c : Fin 3 → ℝ) (hc : c ∈ restrictZero exRecover (greedy q [1, 2] ∅)) (h0 : c 0 = 1) :
    c = ![1, 1, 0] := by
  rw [exRecover_greedy q hq] at hc
  have h2 : c 2 = 0 := hc.2 2 (by simp)
  have h1 : c 1 = c 0 + c 2 := hc.1
  ext j
  fin_cases j <;> simp [h0, h1, h2]

end SPLP
