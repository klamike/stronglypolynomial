import SPLP.SidesTest

/-!
# Ideal labels from cut certificates and from one analytic centre

`SPLP/SidesTest.lean` obtains ideal labels from two feasibility tests per coordinate. This file
gives two other sufficient conditions, both checkable by arithmetic on vectors of the scaled
space, and feeds them to the walk theorem `sides_of_ideal_walk`. Nothing here is an algorithm
and nothing bounds the cost of finding the vectors.

Throughout, `C` is a subspace of `ι → ℝ`, `p` a price vector, and the scaled entries of
`v ∈ C` are `v j * 2 ^ (-p j)`, those of `w ∈ orth C` are `w j * 2 ^ (p j)`. The negative part
of a real `a` is written `max (-a) 0`.

## Cut certificates (the analogue of Chubanov's cut)

* `CutPlus C p i`: some `v ∈ C` has scaled entry at `i` larger than twice the sum of the
  negative parts of its scaled entries. `CutMinus C p i`: the same in `orth C`.
* `CutMinus.not_visPlus`, `CutPlus.not_visMinus`: a cut on one side excludes visibility on the
  other side. (The converse, that a coordinate not visible on one side has a cut on the other,
  is linear programming duality and is **not** proved here.)
* `VisPlus.cutPlus`, `VisMinus.cutMinus`, `TolPlus.cutPlus`, `TolMinus.cutMinus`: a visible
  coordinate has a cut on its own side (the witness), and so does a coordinate passing the
  tolerant test with `(N - 1) ε < θ / 2`.
* `idealLabel_of_cuts`: a label vector in which every `true` is backed by a `CutPlus` and
  every `false` by a `CutMinus` is ideal.
* `pairLabel_ideal`: one pair `v ∈ C`, `w ∈ orth C` such that at every coordinate one of the
  two cut inequalities holds gives an ideal label vector, read off `v`.
* `sides_of_cut_walk`: the walk theorem for labels backed by cuts.

## One analytic centre for all coordinates

* `IsCentre C ε p y`: `y ∈ C` has all scaled entries strictly between `-ε` and `1`, and the
  vector with entries `(1 / (s j + ε) - 1 / (1 - s j)) * 2 ^ (-p j)`, `s j` the scaled entry of
  `y`, lies in `orth C`. This is the first-order condition for `y` to maximize
  `∏ j, (s j + ε) * (1 - s j)` over `C`, i.e. for the scaled `y` to be the analytic centre of
  the set of vectors of the scaled space with entries in `[-ε, 1]`.
* `IsCentre.slack_le`: every `x ∈ C` with scaled entries in `[-ε, 1]` has
  `x i * 2 ^ (-p i) + ε ≤ 2 N (y i * 2 ^ (-p i) + ε)` at every `i`, `N` the number of
  coordinates.
* `centreLabel_ideal`: if `0 < ε` and `8 N² ε ≤ 1`, the labels
  `y i * 2 ^ (-p i) > 2 (N - 1) ε` of a centre are ideal: **one** vector labels all
  coordinates. Hence `sides_of_centre_walk`.
* `isCentre_example`: the hypothesis can hold with a nonzero dual vector: for
  `C = span {(1, 1, 0)}` at prices `0`, `y = ((1 - ε) / 2) • (1, 1, 0)` is a centre.

Existence of a centre for every `C`, `p` and `ε > 0` is `exists_isCentre` in
`SPLP/SidesCentre.lean`.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The cut inequality -/

omit [Fintype ι] in
/-- If `a i` exceeds twice the sum of the negative parts of `a`, then `a i > 0`. -/
theorem cut_pos [Fintype ι] {a : ι → ℝ} {i : ι} (h : 2 * ∑ j, max (-(a j)) 0 < a i) :
    0 < a i :=
  lt_of_le_of_lt (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => le_max_right _ _)) h

/-- **Soundness of a cut.** Let `a` and `b` be orthogonal, `b ≥ 0`, with `b j ≤ 2 * b i` for
all `j`. If `a i` exceeds twice the sum of the negative parts of `a`, then `b i = 0`. -/
theorem cut_sound (a b : ι → ℝ) (i : ι) (hb : ∀ j, 0 ≤ b j) (horth : ∑ j, a j * b j = 0)
    (hcut : 2 * ∑ j, max (-(a j)) 0 < a i) (hvis : ∀ j, b j ≤ 2 * b i) : b i = 0 := by
  have hai : 0 < a i := cut_pos hcut
  have hterm : ∀ j, 0 ≤ a j * b j + 2 * b i * max (-(a j)) 0 := by
    intro j
    have h1 : -(a j) ≤ max (-(a j)) 0 := le_max_left _ _
    have h2 : (0 : ℝ) ≤ max (-(a j)) 0 := le_max_right _ _
    nlinarith [hb j, hvis j, mul_nonneg h2 (sub_nonneg.2 (hvis j)),
      mul_nonneg (hb j) (by linarith : (0 : ℝ) ≤ max (-(a j)) 0 + a j)]
  have hi : a i * b i ≤ ∑ j, (a j * b j + 2 * b i * max (-(a j)) 0) := by
    have h0 : max (-(a i)) 0 = 0 := max_eq_right (by linarith)
    have := Finset.single_le_sum (f := fun j => a j * b j + 2 * b i * max (-(a j)) 0)
      (fun j _ => hterm j) (mem_univ i)
    simpa [h0] using this
  rw [Finset.sum_add_distrib, horth, zero_add, ← Finset.mul_sum] at hi
  have hbi : 0 ≤ b i := hb i
  by_contra hne
  have hpos : 0 < b i := lt_of_le_of_ne hbi (Ne.symm hne)
  nlinarith [mul_pos hpos (sub_pos.2 hcut)]

/-! ### Cut certificates -/

/-- A cut certificate on the `+` side at `i`: some `v ∈ C` whose scaled entry at `i` exceeds
twice the sum of the negative parts of its scaled entries `v j * 2 ^ (-p j)`. It excludes
visibility on the `-` side (`CutPlus.not_visMinus`), so the label `true` is safe at `i`. -/
def CutPlus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ v ∈ C, 2 * ∑ j, max (-(v j * (2 : ℝ) ^ (-p j))) 0 < v i * (2 : ℝ) ^ (-p i)

/-- A cut certificate on the `-` side at `i`: the same for `w ∈ orth C` with the scaled entries
`w j * 2 ^ (p j)`. It excludes visibility on the `+` side, so the label `false` is safe. -/
def CutMinus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ w ∈ orth C, 2 * ∑ j, max (-(w j * (2 : ℝ) ^ (p j))) 0 < w i * (2 : ℝ) ^ (p i)

variable {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {i : ι}

theorem scaled_mul_scaled (a b q : ℝ) :
    a * (2 : ℝ) ^ (q) * (b * (2 : ℝ) ^ (-q)) = a * b := by
  have h : (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  calc a * (2 : ℝ) ^ q * (b * (2 : ℝ) ^ (-q)) = a * b * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-q)) := by ring
    _ = a * b := by rw [h, mul_one]

/-- **A cut on the `-` side excludes visibility on the `+` side.** -/
theorem CutMinus.not_visPlus (h : CutMinus C p i) : ¬ VisPlus C p i := by
  rintro ⟨c, hC, hc, hi, hv⟩
  obtain ⟨w, hW, hcut⟩ := h
  have horth : ∑ j, w j * (2 : ℝ) ^ (p j) * (c j * (2 : ℝ) ^ (-p j)) = 0 := by
    rw [← hW c hC]
    exact Finset.sum_congr rfl (fun j _ => by rw [scaled_mul_scaled, mul_comm])
  have := cut_sound (fun j => w j * (2 : ℝ) ^ (p j)) (fun j => c j * (2 : ℝ) ^ (-p j)) i
    (fun j => mul_nonneg (hc j) (two_rpow_pos _).le) horth hcut hv
  exact hi.ne' this

/-- **A cut on the `+` side excludes visibility on the `-` side.** -/
theorem CutPlus.not_visMinus (h : CutPlus C p i) : ¬ VisMinus C p i := by
  rintro ⟨u, hU, hu, hi, hv⟩
  obtain ⟨v, hV, hcut⟩ := h
  have horth : ∑ j, v j * (2 : ℝ) ^ (-p j) * (u j * (2 : ℝ) ^ (p j)) = 0 := by
    rw [← hU v hV]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := scaled_mul_scaled (v j) (u j) (-p j)
    rw [neg_neg] at this
    exact this
  have := cut_sound (fun j => v j * (2 : ℝ) ^ (-p j)) (fun j => u j * (2 : ℝ) ^ (p j)) i
    (fun j => mul_nonneg (hu j) (two_rpow_pos _).le) horth hcut hv
  exact hi.ne' this

/-- A visible coordinate has a cut on its own side: the witness. -/
theorem VisPlus.cutPlus (h : VisPlus C p i) : CutPlus C p i := by
  obtain ⟨c, hC, hc, hi, -⟩ := h
  refine ⟨c, hC, ?_⟩
  have h0 : ∀ j, max (-(c j * (2 : ℝ) ^ (-p j))) 0 = 0 := fun j =>
    max_eq_right (by linarith [mul_nonneg (hc j) (two_rpow_pos (-p j)).le])
  simpa [h0] using hi

/-- A visible coordinate has a cut on its own side, `-` version. -/
theorem VisMinus.cutMinus (h : VisMinus C p i) : CutMinus C p i := by
  obtain ⟨u, hU, hu, hi, -⟩ := h
  refine ⟨u, hU, ?_⟩
  have h0 : ∀ j, max (-(u j * (2 : ℝ) ^ (p j))) 0 = 0 := fun j =>
    max_eq_right (by linarith [mul_nonneg (hu j) (two_rpow_pos (p j)).le])
  simpa [h0] using hi

/-- If all entries of `a` are at least `-ε` and `a i ≥ θ > 2 (N - 1) ε` (with `ε ≥ 0`), the
cut inequality holds at `i`. -/
theorem cut_of_tol {a : ι → ℝ} {i : ι} {ε θ : ℝ} (hε : 0 ≤ ε) (hneg : ∀ j, -ε ≤ a j)
    (hi : θ ≤ a i) (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) :
    2 * ∑ j, max (-(a j)) 0 < a i := by
  classical
  have hθ : 0 < θ := by
    have : (0 : ℝ) ≤ (Fintype.card ι - 1 : ℕ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    linarith
  have h0 : max (-(a i)) 0 = 0 := max_eq_right (by linarith)
  have hsum : ∑ j, max (-(a j)) 0 = ∑ j ∈ univ.erase i, max (-(a j)) 0 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ i), h0, zero_add]
  have hle : ∑ j ∈ univ.erase i, max (-(a j)) 0 ≤ ∑ _j ∈ univ.erase i, ε :=
    Finset.sum_le_sum (fun j _ => max_le (by linarith [hneg j]) hε)
  rw [Finset.sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul] at hle
  rw [hsum]
  linarith

/-- A coordinate passing the tolerant `+` test with `(N - 1) ε < θ / 2` has a `+` cut. -/
theorem TolPlus.cutPlus {ε θ : ℝ} (hε : 0 ≤ ε)
    (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) (h : TolPlus C ε θ p i) :
    CutPlus C p i := by
  obtain ⟨c, hC, hneg, -, hi⟩ := h
  exact ⟨c, hC, cut_of_tol hε hneg hi hmargin⟩

/-- A coordinate passing the tolerant `-` test with `(N - 1) ε < θ / 2` has a `-` cut. -/
theorem TolMinus.cutMinus {ε θ : ℝ} (hε : 0 ≤ ε)
    (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) (h : TolMinus C ε θ p i) :
    CutMinus C p i := by
  obtain ⟨u, hU, hneg, -, hi⟩ := h
  exact ⟨u, hU, cut_of_tol hε hneg hi hmargin⟩

/-- **Labels backed by cuts are ideal.** If every label `true` comes with a cut on the `+`
side and every label `false` with a cut on the `-` side, the label vector is ideal. -/
theorem idealLabel_of_cuts (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (z : ι → Bool)
    (h : ∀ i, (z i = true → CutPlus C p i) ∧ (z i = false → CutMinus C p i)) :
    IdealLabel C p z := by
  intro i
  constructor
  · intro hv
    by_contra hz
    exact ((h i).2 (by simpa using hz)).not_visPlus hv
  · intro hv
    by_contra hz
    exact ((h i).1 (by simpa using hz)).not_visMinus hv

open Classical in
/-- The labels read off one vector `v`: `true` at `i` exactly when the cut inequality of `v`
holds at `i` in the scaling `2 ^ (-p j)`. -/
noncomputable def pairLabel (p : ι → ℝ) (v : ι → ℝ) : ι → Bool :=
  fun i => decide (2 * ∑ j, max (-(v j * (2 : ℝ) ^ (-p j))) 0 < v i * (2 : ℝ) ^ (-p i))

/-- **One pair of vectors labels all coordinates.** Let `v ∈ C` and `w ∈ orth C` be such that
at every coordinate the cut inequality holds for `v` or for `w` (in their scalings). Then the
labels read off `v` are ideal. -/
theorem pairLabel_ideal {v w : ι → ℝ} (hv : v ∈ C) (hw : w ∈ orth C)
    (hcov : ∀ i, 2 * ∑ j, max (-(v j * (2 : ℝ) ^ (-p j))) 0 < v i * (2 : ℝ) ^ (-p i) ∨
      2 * ∑ j, max (-(w j * (2 : ℝ) ^ (p j))) 0 < w i * (2 : ℝ) ^ (p i)) :
    IdealLabel C p (pairLabel p v) := by
  refine idealLabel_of_cuts C p _ (fun i => ⟨fun hz => ?_, fun hz => ?_⟩)
  · exact ⟨v, hv, by simpa [pairLabel] using hz⟩
  · have hn : ¬ (2 * ∑ j, max (-(v j * (2 : ℝ) ^ (-p j))) 0 < v i * (2 : ℝ) ^ (-p i)) := by
      simpa [pairLabel] using hz
    exact ⟨w, hw, (hcov i).resolve_left hn⟩

/-- **The walk with labels backed by cuts.** Let `R ≥ 1` and let every label used at the
steps `0, …, 2R - 1` of the half-step walk from the origin be backed by a cut certificate at
the current point. Then the point `x` reached after `2R` steps has `x i ≥ 1` if `i` has a `+`
witness of ratio at most `2 ^ (R - 1)` and `x i ≤ -1` if it has such a `-` witness. -/
theorem sides_of_cut_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → ∀ i,
      (z n i = true → CutPlus C (halfRun z (fun _ => 0) n) i) ∧
      (z n i = false → CutMinus C (halfRun z (fun _ => 0) n) i)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z (fun n hn => idealLabel_of_cuts C _ _ (hz n hn)) i

/-! ### One analytic centre labels all coordinates -/

/-- `y` is a centre of `C` at prices `p` with tolerance `ε`: `y ∈ C`, its scaled entries
`s j = y j * 2 ^ (-p j)` lie strictly between `-ε` and `1`, and the vector with entries
`(1 / (s j + ε) - 1 / (1 - s j)) * 2 ^ (-p j)` is in `orth C`. The last condition says that
the gradient of `∑ j, (log (s j + ε) + log (1 - s j))` vanishes along `C`: the scaled `y` is
the analytic centre of the vectors of the scaled space with entries in `[-ε, 1]`. -/
def IsCentre (C : Submodule ℝ (ι → ℝ)) (ε : ℝ) (p : ι → ℝ) (y : ι → ℝ) : Prop :=
  y ∈ C ∧ (∀ j, -ε < y j * (2 : ℝ) ^ (-p j)) ∧ (∀ j, y j * (2 : ℝ) ^ (-p j) < 1) ∧
    (fun j => (1 / (y j * (2 : ℝ) ^ (-p j) + ε) - 1 / (1 - y j * (2 : ℝ) ^ (-p j))) *
      (2 : ℝ) ^ (-p j)) ∈ orth C

/-- **Every slack is at most `2N` times the centre's.** If `y` is a centre and `x ∈ C` has
all scaled entries in `[-ε, 1]`, then `x i * 2 ^ (-p i) + ε ≤ 2 N (y i * 2 ^ (-p i) + ε)`
for every `i`, where `N` is the number of coordinates. -/
theorem IsCentre.slack_le {ε : ℝ} {y x : ι → ℝ} (hc : IsCentre C ε p y) (hx : x ∈ C)
    (h0 : ∀ j, -ε ≤ x j * (2 : ℝ) ^ (-p j)) (h1 : ∀ j, x j * (2 : ℝ) ^ (-p j) ≤ 1) (i : ι) :
    x i * (2 : ℝ) ^ (-p i) + ε ≤
      2 * (Fintype.card ι : ℝ) * (y i * (2 : ℝ) ^ (-p i) + ε) := by
  obtain ⟨hy, hlo, hhi, hg⟩ := hc
  have hsum := hg (x - y) (C.sub_mem hx hy)
  set s : ι → ℝ := fun j => y j * (2 : ℝ) ^ (-p j) with hs
  set t : ι → ℝ := fun j => x j * (2 : ℝ) ^ (-p j) with ht
  have hspos : ∀ j, 0 < s j + ε := fun j => by have := hlo j; simp only [hs]; linarith
  have hsone : ∀ j, 0 < 1 - s j := fun j => by have := hhi j; simp only [hs]; linarith
  -- the terms `r j = (t j + ε) / (s j + ε) + (1 - t j) / (1 - s j)` are nonnegative, sum `2N`
  have hterm : ∀ j, (x - y) j * ((1 / (s j + ε) - 1 / (1 - s j)) * (2 : ℝ) ^ (-p j))
      = (t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2 := by
    intro j
    have e1 := (hspos j).ne'
    have e2 := (hsone j).ne'
    simp only [Pi.sub_apply, hs, ht] at e1 e2 ⊢
    field_simp
    ring
  have htot : ∑ j, ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j)) = 2 * Fintype.card ι := by
    have h : ∑ j, ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) - 2) = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun j _ => (hterm j).symm)
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  have hnn : ∀ j, 0 ≤ (t j + ε) / (s j + ε) + (1 - t j) / (1 - s j) := fun j =>
    add_nonneg (div_nonneg (by have := h0 j; simp only [ht]; linarith) (hspos j).le)
      (div_nonneg (by have := h1 j; simp only [ht]; linarith) (hsone j).le)
  have hsingle : (t i + ε) / (s i + ε) + (1 - t i) / (1 - s i)
      ≤ ∑ j, ((t j + ε) / (s j + ε) + (1 - t j) / (1 - s j)) :=
    Finset.single_le_sum (f := fun j => (t j + ε) / (s j + ε)
      + (1 - t j) / (1 - s j)) (fun j _ => hnn j) (mem_univ i)
  rw [htot] at hsingle
  have h2 : (t i + ε) / (s i + ε) ≤ 2 * Fintype.card ι := by
    have : 0 ≤ (1 - t i) / (1 - s i) :=
      div_nonneg (by have := h1 i; simp only [ht]; linarith) (hsone i).le
    linarith
  rwa [div_le_iff₀ (hspos i)] at h2

open Classical in
/-- The labels of a centre: `true` at `i` exactly when the scaled entry of `y` at `i` exceeds
`2 (N - 1) ε`. -/
noncomputable def centreLabel (ε : ℝ) (p : ι → ℝ) (y : ι → ℝ) : ι → Bool :=
  fun i => decide (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε < y i * (2 : ℝ) ^ (-p i))

/-- **One analytic centre gives an ideal label vector.** Let `N` be the number of
coordinates, `0 < ε` and `8 N² ε ≤ 1`. If `y` is a centre of `C` at prices `p` with tolerance
`ε`, then the labels "scaled entry of `y` larger than `2 (N - 1) ε`" are ideal at `p`. -/
theorem centreLabel_ideal (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) {p y : ι → ℝ} (hc : IsCentre C ε p y) :
    IdealLabel C p (centreLabel ε p y) := by
  intro i
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  constructor
  · intro hv
    obtain ⟨c, hC, hcn, hi, hvis⟩ := hv
    obtain ⟨c', hC', h0, h1, h2⟩ := exists_normalized C (d := fun j => (2 : ℝ) ^ (-p j)) hC
      (fun j => mul_nonneg (hcn j) (two_rpow_pos _).le) hi (θ := 1 / 2)
      (fun j => by linarith [hvis j])
    have hs := hc.slack_le hC' (fun j => by linarith [h0 j]) h1 i
    have : 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε < y i * (2 : ℝ) ^ (-p i) := by
      rw [hcast]
      by_contra hcon
      have hcon := not_lt.1 hcon
      have hNpos : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by linarith
      have hA := mul_le_mul_of_nonneg_left (add_le_add_right hcon ε) hNpos
      have hB : 0 < (Fintype.card ι : ℝ) * ε := mul_pos (by linarith) hε
      nlinarith [hA, hs, h2, hN, hB]
    simp [centreLabel, this]
  · intro hv
    obtain ⟨u, hU, hu, hi, hvis⟩ := hv
    obtain ⟨hy, hlo, hhi, -⟩ := hc
    have hn : ¬ (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ε < y i * (2 : ℝ) ^ (-p i)) := by
      intro hlt
      have ht : TolPlus C ε (y i * (2 : ℝ) ^ (-p i)) p i :=
        ⟨y, hy, fun j => (hlo j).le, fun j => (hhi j).le, le_rfl⟩
      have := tolPlus_margin hε.le (by norm_num : (0 : ℝ) < 1 / 2) ht hU hu hi
        (fun j => by linarith [hvis j])
      linarith
    simp [centreLabel, hn]

/-- **The walk with centre labels.** Let `R ≥ 1`, `0 < ε` and `8 N² ε ≤ 1`. At each step
`n < 2R` of the half-step walk from the origin let `y n` be a centre of `C` at the current
point with tolerance `ε`, and let the label vector be the one read off `y n`. Then the point
`x` reached after `2R` steps has `x i ≥ 1` if `i` has a `+` witness of ratio at most
`2 ^ (R - 1)` and `x i ≤ -1` if it has such a `-` witness. One centre is used per step; the
cost of computing it is not modelled. -/
theorem sides_of_centre_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R) {ε : ℝ}
    (hε : 0 < ε) (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) (y : ℕ → ι → ℝ)
    (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → IsCentre C ε (halfRun z (fun _ => 0) n) (y n))
    (hz : ∀ n, n < 2 * R → z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z
    (fun n hn => by rw [hz n hn]; exact centreLabel_ideal C hε hN (hy n hn)) i

/-! ### A witness for `IsCentre` -/

/-- The vector `(1, 1, 0)`. -/
def e110 : Fin 3 → ℝ := ![1, 1, 0]

/-- **The hypothesis `IsCentre` can hold, with a nonzero dual vector.** For
`C = span {(1, 1, 0)}` at prices `0` and any `0 < ε < 1`, the vector
`((1 - ε) / 2) • (1, 1, 0)` is a centre; the vector in `orth C` is `(0, 0, 1 / ε - 1)`. -/
theorem isCentre_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsCentre (Submodule.span ℝ {e110}) ε (fun _ => 0) (((1 - ε) / 2) • e110) := by
  refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [e110] <;> linarith
  · intro j; fin_cases j <;> simp [e110] <;> linarith
  · intro c hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have h1 : (1 - ε) / 2 + ε = 1 - (1 - ε) / 2 := by ring
    simp [Fin.sum_univ_three, e110, h1]

/-- In that example the centre's labels are `(+, +, -)` as soon as `72 ε ≤ 1`: coordinates
`0` and `1` are on the `+` side of `span {(1, 1, 0)}` and coordinate `2` is on the `-` side. -/
theorem centreLabel_example {ε : ℝ} (hε : 0 < ε) (hε1 : 72 * ε ≤ 1) :
    centreLabel ε (fun _ => 0) (((1 - ε) / 2) • e110) = ![true, true, false] := by
  funext j
  fin_cases j <;> simp [centreLabel, e110] <;> linarith

end SPLP
