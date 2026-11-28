import SPLP.SidesWalk
import SPLP.LabelTest

/-!
# Ideal labels from a feasibility test

`SPLP/SidesWalk.lean` assumes ideal labels. This file shows that two feasibility tests per
coordinate produce them, as mathematical predicates: nothing here is an algorithm, and nothing
is said about the cost of deciding a test.

## Definitions

* `TestPlus C p i` (exact test): some `c ∈ C` has all scaled entries `c j * 2 ^ (-p j)` in
  `[0, 1]` and `i`th scaled entry at least `1/2`. `TestMinus C p i`: the same in `orth C` with
  the scaled entries `u j * 2 ^ (p j)`.
* `TolPlus C ε θ p i` (tolerant test): all scaled entries in `[-ε, 1]`, the `i`th at least
  `θ`. `TolMinus` likewise. `TolPlus C 0 (1/2)` is `TestPlus` (`testPlus_iff_tolPlus`).
* `testLabel C d p`, `tolLabel C ε θ d p`: label `true` if the `+` test passes, else `false`
  if the `-` test passes, else the arbitrary default `d i`.

## Results

* `testPlus_iff_visPlus`, `testMinus_iff_visMinus`: the exact test passes exactly on the
  visible coordinates, so `testLabel` is ideal (`testLabel_ideal`) and the walk theorem holds
  for it (`sides_of_exact_test_walk`).
* `tolPlus_margin`, `tolMinus_margin`: if the tolerant test with tolerance `ε` and threshold
  `θ` passes at `i` on one side, then every nonnegative vector of the other side whose scaled
  entry at `i` is positive and at least `θ'` times each of its scaled entries satisfies
  `θ * θ' ≤ (N - 1) * ε`, `N` the number of coordinates. So a wrong label needs the true
  witness to be invisible by a factor `(N - 1) ε / θ`: in logarithmic units the test has a
  margin of `log₂ (θ / ((N - 1) ε))`.
* `tolLabel_ideal`: for `0 ≤ ε`, `θ ≤ 1/2` and `(N - 1) * ε < θ / 2` (which forces `θ > 0`)
  the tolerant label is ideal; for `θ = 1/2` the condition is `(N - 1) ε < 1/4`. Hence
  `sides_of_tolerant_test_walk`.
* `tolLabel_consistentAtMargin_plus`, `tolLabel_consistentAtMargin_minus`: with a lower
  threshold `θ ≤ 2 ^ (-(G + 1))` and `(N - 1) * ε < θ * θ`, the tolerant label is consistent
  with every witness hypothesis with margin `G` (`Hyp.ConsistentAtMargin`). No walk theorem is
  derived from this here.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Two inequalities between vectors -/

omit [Fintype ι] in
/-- A vector with nonnegative scaled entries whose scaled entry at `i` is positive and at
least `θ` times each scaled entry can be rescaled, inside its subspace, to have all scaled
entries in `[0, 1]` and scaled entry at `i` at least `θ`. -/
theorem exists_normalized [Finite ι] (D : Submodule ℝ (ι → ℝ)) {c d : ι → ℝ} (hcD : c ∈ D)
    (hnn : ∀ j, 0 ≤ c j * d j) {i : ι} (hi : 0 < c i * d i) {θ : ℝ}
    (hvis : ∀ j, θ * (c j * d j) ≤ c i * d i) :
    ∃ c' ∈ D, (∀ j, 0 ≤ c' j * d j) ∧ (∀ j, c' j * d j ≤ 1) ∧ θ ≤ c' i * d i := by
  have := Fintype.ofFinite ι
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ (fun j => c j * d j) ⟨i, mem_univ i⟩
  have hM : 0 < c m * d m := lt_of_lt_of_le hi (hm i (mem_univ i))
  have e : ∀ j, ((c m * d m)⁻¹ • c) j * d j = c j * d j / (c m * d m) := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨(c m * d m)⁻¹ • c, D.smul_mem _ hcD, fun j => ?_, fun j => ?_, ?_⟩
  · rw [e]; exact div_nonneg (hnn j) hM.le
  · rw [e]; exact (div_le_one hM).2 (hm j (mem_univ j))
  · rw [e, le_div_iff₀ hM]; exact hvis m

/-- If `c` passes the tolerant test at `i` in the scaling `d`, and `u ≥ 0` is orthogonal to
`c` with scaled entry `u i / d i` positive and at least `θ'` times each of its scaled entries,
then `θ * θ' ≤ (N - 1) * ε`. -/
theorem tol_sound (c u d : ι → ℝ) (i : ι) {ε θ θ' : ℝ} (hε : 0 ≤ ε) (hθ' : 0 < θ')
    (hd : ∀ j, 0 < d j) (hu : ∀ j, 0 ≤ u j) (horth : ∑ j, c j * u j = 0)
    (hneg : ∀ j, -ε ≤ c j * d j) (hi : θ ≤ c i * d i) (hui : 0 < u i / d i)
    (hvis : ∀ j, θ' * (u j / d j) ≤ u i / d i) :
    θ * θ' ≤ (Fintype.card ι - 1 : ℕ) * ε := by
  classical
  have hM : ∀ j, u j / d j ≤ u i / d i / θ' := fun j => by
    rw [le_div_iff₀ hθ']; linarith [hvis j]
  have h := falsePositive_bound_max c u d i hε hd hu horth hneg hi hM
  have h2 : ε * (((Fintype.card ι - 1 : ℕ) : ℝ) * (u i / d i / θ'))
      = ((Fintype.card ι - 1 : ℕ) : ℝ) * ε * (u i / d i) / θ' := by ring
  rw [h2, le_div_iff₀ hθ'] at h
  exact le_of_mul_le_mul_right (by linarith) hui

/-! ### The tests -/

/-- The exact `+` test at prices `p` and coordinate `i`: the scaled space contains a vector
with all entries in `[0, 1]` and `i`th entry at least `1/2`. -/
def TestPlus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j * (2 : ℝ) ^ (-p j)) ∧ (∀ j, c j * (2 : ℝ) ^ (-p j) ≤ 1) ∧
    1 / 2 ≤ c i * (2 : ℝ) ^ (-p i)

/-- The exact `-` test: the same for the orthogonal complement, scaled by `2 ^ (p j)`. -/
def TestMinus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j * (2 : ℝ) ^ (p j)) ∧ (∀ j, u j * (2 : ℝ) ^ (p j) ≤ 1) ∧
    1 / 2 ≤ u i * (2 : ℝ) ^ (p i)

/-- The tolerant `+` test with tolerance `ε` and threshold `θ`: the scaled space contains a
vector with all entries in `[-ε, 1]` and `i`th entry at least `θ`. -/
def TolPlus (C : Submodule ℝ (ι → ℝ)) (ε θ : ℝ) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, -ε ≤ c j * (2 : ℝ) ^ (-p j)) ∧ (∀ j, c j * (2 : ℝ) ^ (-p j) ≤ 1) ∧
    θ ≤ c i * (2 : ℝ) ^ (-p i)

/-- The tolerant `-` test: the same for the orthogonal complement, scaled by `2 ^ (p j)`. -/
def TolMinus (C : Submodule ℝ (ι → ℝ)) (ε θ : ℝ) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, -ε ≤ u j * (2 : ℝ) ^ (p j)) ∧ (∀ j, u j * (2 : ℝ) ^ (p j) ≤ 1) ∧
    θ ≤ u i * (2 : ℝ) ^ (p i)

variable {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {i : ι}

omit [Fintype ι] in
theorem testPlus_iff_tolPlus : TestPlus C p i ↔ TolPlus C 0 (1 / 2) p i := by
  simp [TestPlus, TolPlus]

theorem testMinus_iff_tolMinus : TestMinus C p i ↔ TolMinus C 0 (1 / 2) p i := by
  simp [TestMinus, TolMinus]

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

omit [Fintype ι] in
/-- A visible coordinate passes the tolerant test on its side, for every tolerance `ε ≥ 0` and
threshold `θ ≤ 1/2`. -/
theorem VisPlus.tolPlus [Finite ι] {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ≤ 1 / 2)
    (h : VisPlus C p i) : TolPlus C ε θ p i := by
  obtain ⟨c, hC, hc, hi, hv⟩ := h
  obtain ⟨c', hC', h0, h1, h2⟩ := exists_normalized C (d := fun j => (2 : ℝ) ^ (-p j)) hC
    (fun j => mul_nonneg (hc j) (two_rpow_pos _).le) hi (θ := 1 / 2)
    (fun j => by linarith [hv j])
  exact ⟨c', hC', fun j => by linarith [h0 j], h1, hθ.trans h2⟩

theorem VisMinus.tolMinus {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ≤ 1 / 2)
    (h : VisMinus C p i) : TolMinus C ε θ p i := by
  obtain ⟨u, hU, hu, hi, hv⟩ := h
  obtain ⟨u', hU', h0, h1, h2⟩ := exists_normalized (orth C) (d := fun j => (2 : ℝ) ^ (p j)) hU
    (fun j => mul_nonneg (hu j) (two_rpow_pos _).le) hi (θ := 1 / 2)
    (fun j => by linarith [hv j])
  exact ⟨u', hU', fun j => by linarith [h0 j], h1, hθ.trans h2⟩

omit [Fintype ι] in
/-- **The exact test passes exactly on the visible coordinates, `+` side.** -/
theorem testPlus_iff_visPlus [Finite ι] : TestPlus C p i ↔ VisPlus C p i := by
  constructor
  · rintro ⟨c, hC, h0, h1, h2⟩
    refine ⟨c, hC, fun j => ?_, by linarith, fun j => by linarith [h1 j]⟩
    exact nonneg_of_mul_nonneg_left (h0 j) (two_rpow_pos _)
  · intro h
    exact testPlus_iff_tolPlus.2 (h.tolPlus le_rfl le_rfl)

/-- **The exact test passes exactly on the visible coordinates, `-` side.** -/
theorem testMinus_iff_visMinus : TestMinus C p i ↔ VisMinus C p i := by
  constructor
  · rintro ⟨u, hU, h0, h1, h2⟩
    refine ⟨u, hU, fun j => ?_, by linarith, fun j => by linarith [h1 j]⟩
    exact nonneg_of_mul_nonneg_left (h0 j) (two_rpow_pos _)
  · intro h
    exact testMinus_iff_tolMinus.2 (h.tolMinus le_rfl le_rfl)

/-- **Margin of the tolerant `+` test.** If the tolerant `+` test passes at `i`, then every
nonnegative `u ∈ orth C` whose scaled entry at `i` is positive and at least `θ'` times each of
its scaled entries has `θ * θ' ≤ (N - 1) * ε`. -/
theorem tolPlus_margin {ε θ θ' : ℝ} (hε : 0 ≤ ε) (hθ' : 0 < θ') (ht : TolPlus C ε θ p i)
    {u : ι → ℝ} (hU : u ∈ orth C) (hu : ∀ j, 0 ≤ u j) (hi : 0 < u i * (2 : ℝ) ^ (p i))
    (hvis : ∀ j, θ' * (u j * (2 : ℝ) ^ (p j)) ≤ u i * (2 : ℝ) ^ (p i)) :
    θ * θ' ≤ (Fintype.card ι - 1 : ℕ) * ε := by
  obtain ⟨c, hC, hneg, -, hci⟩ := ht
  have e : ∀ j, u j / (2 : ℝ) ^ (-p j) = u j * (2 : ℝ) ^ (p j) := fun j => by
    rw [Real.rpow_neg two_pos.le, div_inv_eq_mul]
  exact tol_sound c u (fun j => (2 : ℝ) ^ (-p j)) i hε hθ' (fun j => two_rpow_pos _) hu
    (hU c hC) hneg hci (by rw [e]; exact hi) (fun j => by rw [e, e]; exact hvis j)

/-- **Margin of the tolerant `-` test.** If the tolerant `-` test passes at `i`, then every
nonnegative `c ∈ C` whose scaled entry at `i` is positive and at least `θ'` times each of its
scaled entries has `θ * θ' ≤ (N - 1) * ε`. -/
theorem tolMinus_margin {ε θ θ' : ℝ} (hε : 0 ≤ ε) (hθ' : 0 < θ') (ht : TolMinus C ε θ p i)
    {c : ι → ℝ} (hC : c ∈ C) (hc : ∀ j, 0 ≤ c j) (hi : 0 < c i * (2 : ℝ) ^ (-p i))
    (hvis : ∀ j, θ' * (c j * (2 : ℝ) ^ (-p j)) ≤ c i * (2 : ℝ) ^ (-p i)) :
    θ * θ' ≤ (Fintype.card ι - 1 : ℕ) * ε := by
  obtain ⟨u, hU, hneg, -, hui⟩ := ht
  have e : ∀ j, c j / (2 : ℝ) ^ (p j) = c j * (2 : ℝ) ^ (-p j) := fun j => by
    rw [Real.rpow_neg two_pos.le, div_eq_mul_inv]
  have horth : ∑ j, u j * c j = 0 := by
    rw [← hU c hC]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  exact tol_sound u c (fun j => (2 : ℝ) ^ (p j)) i hε hθ' (fun j => two_rpow_pos _) hc
    horth hneg hui (by rw [e]; exact hi) (fun j => by rw [e, e]; exact hvis j)

/-! ### Labels from the tests -/

open Classical in
/-- The label of the tolerant tests: `true` if the `+` test passes, else `false` if the `-`
test passes, else the default `d i`. -/
noncomputable def tolLabel (C : Submodule ℝ (ι → ℝ)) (ε θ : ℝ) (d : ι → Bool) (p : ι → ℝ) :
    ι → Bool :=
  fun i => if TolPlus C ε θ p i then true else if TolMinus C ε θ p i then false else d i

open Classical in
/-- The label of the exact tests: `true` if the `+` test passes, else `false` if the `-` test
passes, else the default `d i`. -/
noncomputable def testLabel (C : Submodule ℝ (ι → ℝ)) (d : ι → Bool) (p : ι → ℝ) : ι → Bool :=
  fun i => if TestPlus C p i then true else if TestMinus C p i then false else d i

/-- **The tolerant label is ideal** when `0 ≤ ε`, `θ ≤ 1/2` and `(N - 1) * ε < θ / 2`. -/
theorem tolLabel_ideal (C : Submodule ℝ (ι → ℝ)) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ≤ 1 / 2)
    (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) (d : ι → Bool) (p : ι → ℝ) :
    IdealLabel C p (tolLabel C ε θ d p) := by
  intro i
  constructor
  · intro h
    simp [tolLabel, h.tolPlus hε hθ]
  · intro h
    have hn : ¬ TolPlus C ε θ p i := by
      intro ht
      obtain ⟨u, hU, hu, hi, hv⟩ := h
      have := tolPlus_margin hε (by norm_num : (0 : ℝ) < 1 / 2) ht hU hu hi
        (fun j => by linarith [hv j])
      linarith
    simp [tolLabel, hn, h.tolMinus hε hθ]

/-- **The exact label is ideal.** -/
theorem testLabel_ideal (C : Submodule ℝ (ι → ℝ)) (d : ι → Bool) (p : ι → ℝ) :
    IdealLabel C p (testLabel C d p) := by
  intro i
  constructor
  · intro h
    simp [testLabel, testPlus_iff_visPlus.2 h]
  · intro h
    have hn : ¬ TestPlus C p i := fun ht =>
      not_visPlus_and_visMinus C p i ⟨testPlus_iff_visPlus.1 ht, h⟩
    simp [testLabel, hn, testMinus_iff_visMinus.2 h]

/-! ### The tolerant label as a margin oracle -/

section Margin

variable {V : Type*} {val : V → ℝ} {H : Hyp ι V} {c : ι → ℝ} {b : ℤ} {G ε θ : ℝ}

/-- **Tolerant labels have a margin, `+` side.** With a threshold `θ ≤ 2 ^ (-(G + 1))` (stated
as `θ * 2 ^ (G + 1) ≤ 1`) the tolerant label is `true` on every slot of a `+` witness
hypothesis whose surplus is within `G` of the maximum: it is consistent with margin `G` in the
sense of `SPLP/Descent.lean`. -/
theorem tolLabel_consistentAtMargin_plus (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ)
    (hθG : θ * (2 : ℝ) ^ (G + 1) ≤ 1) (hw : H.IsWitness val true c b) (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) (d : ι → Bool) (p : ι → ℝ) :
    H.ConsistentAtMargin val G p (tolLabel C ε θ d p) := by
  intro s hs hnear _
  obtain ⟨hpos, hk⟩ := hw.scaled_le_plus hc p hs hnear
  have hv : ∀ j, θ * (c j * (2 : ℝ) ^ (-p j)) ≤ c s.1 * (2 : ℝ) ^ (-p s.1) := fun j =>
    calc θ * (c j * (2 : ℝ) ^ (-p j))
        ≤ θ * ((2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (-p s.1))) :=
          mul_le_mul_of_nonneg_left (hk j) hθ0
      _ = θ * (2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (-p s.1)) := by ring
      _ ≤ 1 * (c s.1 * (2 : ℝ) ^ (-p s.1)) := mul_le_mul_of_nonneg_right hθG hpos.le
      _ = c s.1 * (2 : ℝ) ^ (-p s.1) := one_mul _
  obtain ⟨c', hC', h0, h1, h2⟩ := exists_normalized C (d := fun j => (2 : ℝ) ^ (-p j)) hC
    (fun j => mul_nonneg (hc j) (two_rpow_pos _).le) hpos hv
  have ht : TolPlus C ε θ p s.1 := ⟨c', hC', fun j => by linarith [h0 j], h1, h2⟩
  simp [tolLabel, ht, ((hw.1 s).1 hs).1]

/-- **Tolerant labels have a margin, `-` side.** The same for a `-` witness hypothesis, when
in addition `(N - 1) * ε < θ * θ`: then the `+` test cannot pass at a slot within `G` of the
maximum. With `θ = 2 ^ (-(G + 1))` the condition is `(N - 1) ε < 4 ^ (-(G + 1))`: each unit of
margin costs two bits of tolerance. -/
theorem tolLabel_consistentAtMargin_minus (hε : 0 ≤ ε) (hθ0 : 0 < θ)
    (hθG : θ * (2 : ℝ) ^ (G + 1) ≤ 1) (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ * θ)
    (hw : H.IsWitness val false c b) (hC : c ∈ orth C) (hc : ∀ j, 0 ≤ c j) (d : ι → Bool)
    (p : ι → ℝ) : H.ConsistentAtMargin val G p (tolLabel C ε θ d p) := by
  intro s hs hnear _
  obtain ⟨hpos, hk⟩ := hw.scaled_le_minus hc p hs hnear
  have hv : ∀ j, θ * (c j * (2 : ℝ) ^ (p j)) ≤ c s.1 * (2 : ℝ) ^ (p s.1) := fun j =>
    calc θ * (c j * (2 : ℝ) ^ (p j))
        ≤ θ * ((2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (p s.1))) :=
          mul_le_mul_of_nonneg_left (hk j) hθ0.le
      _ = θ * (2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (p s.1)) := by ring
      _ ≤ 1 * (c s.1 * (2 : ℝ) ^ (p s.1)) := mul_le_mul_of_nonneg_right hθG hpos.le
      _ = c s.1 * (2 : ℝ) ^ (p s.1) := one_mul _
  obtain ⟨c', hC', h0, h1, h2⟩ := exists_normalized (orth C) (d := fun j => (2 : ℝ) ^ (p j)) hC
    (fun j => mul_nonneg (hc j) (two_rpow_pos _).le) hpos hv
  have ht : TolMinus C ε θ p s.1 := ⟨c', hC', fun j => by linarith [h0 j], h1, h2⟩
  have hn : ¬ TolPlus C ε θ p s.1 := fun htp => by
    have := tolPlus_margin hε hθ0 htp hC hc hpos hv
    linarith
  simp [tolLabel, hn, ht, ((hw.1 s).1 hs).1]

end Margin

/-- **The walk with the exact test.** Let `R ≥ 1` and let the labels at the steps
`0, …, 2R - 1` of the half-step walk from the origin be those of the exact tests at the
current point (with arbitrary defaults `d n`). Then the point `x` reached after `2R` steps has
`x i ≥ 1` if `i` has a `+` witness of ratio at most `2 ^ (R - 1)` and `x i ≤ -1` if it has
such a `-` witness. This uses `2R` rounds of `2N` tests; the cost of a test is not modelled. -/
theorem sides_of_exact_test_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (d : ℕ → ι → Bool) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → z n = testLabel C (d n) (halfRun z (fun _ => 0) n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z (fun n hn => by rw [hz n hn]; exact testLabel_ideal C _ _) i

/-- **The walk with the tolerant test.** The same with the tolerant tests, for `0 ≤ ε`,
`θ ≤ 1/2` and `(N - 1) * ε < θ / 2`, where `N` is the number of coordinates. -/
theorem sides_of_tolerant_test_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ≤ 1 / 2)
    (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2)
    (d : ℕ → ι → Bool) (z : ℕ → ι → Bool)
    (hz : ∀ n, n < 2 * R → z n = tolLabel C ε θ (d n) (halfRun z (fun _ => 0) n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z
    (fun n hn => by rw [hz n hn]; exact tolLabel_ideal C hε hθ hmargin _ _) i

/-- Label sequences that follow the exact tests along their own walk exist. -/
theorem exists_test_walk_labels (C : Submodule ℝ (ι → ℝ)) (d : ι → Bool) :
    ∃ z : ℕ → ι → Bool, ∀ n, z n = testLabel C d (halfRun z (fun _ => 0) n) :=
  exists_halfRun_labels (fun p => testLabel C d p) (fun _ => (0 : ℝ))

end SPLP
