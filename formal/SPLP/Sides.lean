import Mathlib
import SPLP.Strict
import SPLP.LabelTest
import SPLP.Summary

/-!
# Sides of a subspace, prices, visibility and ideal labels

This file connects the abstract query model of `SPLP/Defs.lean` (hypotheses, surpluses,
labels correct at slots of maximum surplus) to linear algebra, following Sections 1 and 2.1 of
the preprint. Throughout, `C` is a subspace of `ι → ℝ` for a finite `ι`, and `orth C` is the
set of vectors `u` with `∑ j, c j * u j = 0` for every `c ∈ C`.

## Definitions

* `PlusSide C i`: some `c ∈ C` with all entries `≥ 0` has `c i > 0`. `MinusSide C i`: the same
  in `orth C`.
* `VisPlus C p i`: some `c ∈ C` with all entries `≥ 0` has a positive scaled entry
  `c i * 2 ^ (-p i)` that is at least half of every scaled entry `c j * 2 ^ (-p j)`.
  `VisMinus C p i`: the same in `orth C` with the scaled entries `u j * 2 ^ (p j)`.
* `IdealLabel C p z`: `z i = true` whenever `VisPlus C p i`, and `z i = false` whenever
  `VisMinus C p i`. Nothing is required of the other labels.
* `Hyp.IsWitness val H h c b`: the slots of `H` are the `(j, h)` with `c j > 0`, and the demand
  of `(j, h)` is `⌊log₂ (c j)⌋ + b`. `witnessHypInt` (integer demands) and `witnessHyp R`
  (demands read through `intVal R`, when they lie in `[-R, R]`) are such hypotheses.

## Results

* `not_plusSide_and_minusSide`: no coordinate is on both sides. (That every coordinate is on
  at least one side is Farkas' lemma. It is **not** proved here and nothing below uses it; it
  is `plusSide_or_minusSide` in `SPLP/SidesExist.lean`.)
* `not_visPlus_and_visMinus`, `exists_idealLabel`: no coordinate is visible on both sides, so
  an ideal label vector exists at every price vector.
* `Hyp.IsWitness.visPlus`, `Hyp.IsWitness.visMinus`: at any prices, a slot of maximum surplus
  of a witness hypothesis is visible on its side (the preprint's "correct at every
  maximizer"). The reason is `scaled_le_of_floor_surplus_le`: flooring the logarithm loses
  less than a factor of two.
* `IdealLabel.consistentAt_plus`, `IdealLabel.consistentAt_minus`: an ideal label vector is
  consistent (`Hyp.ConsistentAt`, hence `Hyp.ConsistentAtPos`) with every witness hypothesis
  of every nonnegative vector of `C` and of `orth C`, at every point.

Nothing here says how an ideal label vector is computed or what that costs.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

section Orth

variable [Fintype ι]

/-- The orthogonal complement of `C` for the dot product `∑ j, c j * u j`. -/
def orth (C : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {u | ∀ c ∈ C, ∑ j, c j * u j = 0}
  add_mem' := by
    intro u v hu hv c hc
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu c hc, hv c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro a u hu c hc
    have h : ∀ j, c j * (a • u) j = a * (c j * u j) := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [h, ← Finset.mul_sum, hu c hc, mul_zero]

theorem mem_orth {C : Submodule ℝ (ι → ℝ)} {u : ι → ℝ} :
    u ∈ orth C ↔ ∀ c ∈ C, ∑ j, c j * u j = 0 := Iff.rfl

/-! ### Sides -/

/-- Coordinate `i` is on the `+` side of `C`: some vector of `C` with all entries nonnegative
has a positive `i`th entry. -/
def PlusSide (C : Submodule ℝ (ι → ℝ)) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i

/-- Coordinate `i` is on the `-` side of `C`: some vector of the orthogonal complement with
all entries nonnegative has a positive `i`th entry. -/
def MinusSide (C : Submodule ℝ (ι → ℝ)) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i

/-- **No coordinate is on both sides.** -/
theorem not_plusSide_and_minusSide (C : Submodule ℝ (ι → ℝ)) (i : ι) :
    ¬ (PlusSide C i ∧ MinusSide C i) := by
  classical
  rintro ⟨⟨c, hC, hc, hi⟩, ⟨u, hU, hu, hui⟩⟩
  have h := exact_test_sound c u i hc hu (hU c hC) hi
  exact absurd h hui.ne'

/-! ### Prices and visibility -/

/-- Coordinate `i` is visible on the `+` side at prices `p`: some nonnegative `c ∈ C` has a
positive scaled entry `c i * 2 ^ (-p i)` that is at least half of each of its scaled entries
`c j * 2 ^ (-p j)`. -/
def VisPlus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ c ∈ C, (∀ j, 0 ≤ c j) ∧ 0 < c i * (2 : ℝ) ^ (-p i) ∧
    ∀ j, c j * (2 : ℝ) ^ (-p j) ≤ 2 * (c i * (2 : ℝ) ^ (-p i))

/-- Coordinate `i` is visible on the `-` side at prices `p`: some nonnegative `u ∈ orth C` has
a positive scaled entry `u i * 2 ^ (p i)` that is at least half of each of its scaled entries
`u j * 2 ^ (p j)`. -/
def VisMinus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) : Prop :=
  ∃ u ∈ orth C, (∀ j, 0 ≤ u j) ∧ 0 < u i * (2 : ℝ) ^ (p i) ∧
    ∀ j, u j * (2 : ℝ) ^ (p j) ≤ 2 * (u i * (2 : ℝ) ^ (p i))

omit [Fintype ι] in
theorem VisPlus.plusSide {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {i : ι} (h : VisPlus C p i) :
    PlusSide C i := by
  obtain ⟨c, hC, hc, hi, -⟩ := h
  exact ⟨c, hC, hc, pos_of_mul_pos_left hi (Real.rpow_pos_of_pos two_pos _).le⟩

theorem VisMinus.minusSide {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {i : ι}
    (h : VisMinus C p i) : MinusSide C i := by
  obtain ⟨u, hU, hu, hi, -⟩ := h
  exact ⟨u, hU, hu, pos_of_mul_pos_left hi (Real.rpow_pos_of_pos two_pos _).le⟩

/-- **No coordinate is visible on both sides**, at any prices. -/
theorem not_visPlus_and_visMinus (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (i : ι) :
    ¬ (VisPlus C p i ∧ VisMinus C p i) :=
  fun h => not_plusSide_and_minusSide C i ⟨h.1.plusSide, h.2.minusSide⟩

/-! ### Ideal labels -/

/-- The label vector `z` is ideal at prices `p`: every coordinate visible on the `+` side has
label `true` and every coordinate visible on the `-` side has label `false`. The labels of
coordinates visible on neither side are arbitrary. -/
def IdealLabel (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, (VisPlus C p i → z i = true) ∧ (VisMinus C p i → z i = false)

/-- **An ideal label vector exists at every price vector.** -/
theorem exists_idealLabel (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) :
    ∃ z : ι → Bool, IdealLabel C p z := by
  classical
  refine ⟨fun i => decide (VisPlus C p i), fun i => ⟨fun h => by simpa using h, fun h => ?_⟩⟩
  have hn : ¬ VisPlus C p i := fun hp => not_visPlus_and_visMinus C p i ⟨hp, h⟩
  simpa using hn

end Orth

/-! ### Flooring the logarithm loses less than a factor of two -/

/-- If the floored logarithm of `c j`, minus `q j`, exceeds that of `c i`, minus `q i`, by at
most `G`, then the scaled entry `c j * 2 ^ (-q j)` is at most `2 ^ (G + 1)` times the scaled
entry `c i * 2 ^ (-q i)`. -/
theorem scaled_le_of_floor_surplus_le {c q : ι → ℝ} {i j : ι} (hi : 0 < c i) (hj : 0 < c j)
    {G : ℝ}
    (h : (⌊Real.logb 2 (c j)⌋ : ℝ) - q j ≤ (⌊Real.logb 2 (c i)⌋ : ℝ) - q i + G) :
    c j * (2 : ℝ) ^ (-q j) ≤ (2 : ℝ) ^ (G + 1) * (c i * (2 : ℝ) ^ (-q i)) := by
  have e : ∀ k, 0 < c k → c k * (2 : ℝ) ^ (-q k) = (2 : ℝ) ^ (Real.logb 2 (c k) - q k) := by
    intro k hk
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hk]
  rw [e j hj, e i hi, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith [Int.lt_floor_add_one (Real.logb 2 (c j)), Int.floor_le (Real.logb 2 (c i))]

/-! ### From a witness to a hypothesis -/

/-- `H`, with demands read through `val`, is the hypothesis of the vector `c` on the side `h`
with shift `b`: its slots are the `(j, h)` with `c j > 0`, and the demand of such a slot is
`⌊log₂ (c j)⌋ + b`. -/
def Hyp.IsWitness (val : V → ℝ) (H : Hyp ι V) (h : Bool) (c : ι → ℝ) (b : ℤ) : Prop :=
  (∀ s, s ∈ H.S ↔ s.2 = h ∧ 0 < c s.1) ∧
    ∀ s ∈ H.S, val (H.a s) = ((⌊Real.logb 2 (c s.1)⌋ + b : ℤ) : ℝ)

section Witness

variable [Fintype ι]

/-- The slots `(j, h)` with `c j > 0`. -/
noncomputable def supportSlots (h : Bool) (c : ι → ℝ) : Finset (Slot ι) :=
  (univ.filter (fun j => 0 < c j)).map ⟨fun j => (j, h), fun _ _ e => (Prod.mk.inj e).1⟩

theorem mem_supportSlots {h : Bool} {c : ι → ℝ} {s : Slot ι} :
    s ∈ supportSlots h c ↔ s.2 = h ∧ 0 < c s.1 := by
  obtain ⟨j, g⟩ := s
  simp only [supportSlots, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hkj⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkj
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨j, hj, rfl⟩

theorem supportSlots_nonempty (h : Bool) {c : ι → ℝ} (hne : ∃ i, 0 < c i) :
    (supportSlots h c).Nonempty := by
  obtain ⟨i, hi⟩ := hne
  exact ⟨(i, h), mem_supportSlots.2 ⟨rfl, hi⟩⟩

/-- The witness hypothesis of `c` on the side `h` with shift `b`, with integer demands. -/
noncomputable def witnessHypInt (h : Bool) (c : ι → ℝ) (b : ℤ) (hne : ∃ i, 0 < c i) :
    Hyp ι ℤ where
  S := supportSlots h c
  ne := supportSlots_nonempty h hne
  a := fun s => ⌊Real.logb 2 (c s.1)⌋ + b

theorem witnessHypInt_isWitness (h : Bool) (c : ι → ℝ) (b : ℤ) (hne : ∃ i, 0 < c i) :
    (witnessHypInt h c b hne).IsWitness (fun n : ℤ => (n : ℝ)) h c b :=
  ⟨fun _ => mem_supportSlots, fun _ _ => rfl⟩

/-- The witness hypothesis of `c` on the side `h` with shift `b`, with demands in the type
`Fin (2 * R + 1)` read through `intVal R`. A demand outside `[-R, R]` is clamped, so this is a
witness hypothesis only when the demands fit (`witnessHyp_isWitness`). -/
noncomputable def witnessHyp (R : ℕ) (h : Bool) (c : ι → ℝ) (b : ℤ) (hne : ∃ i, 0 < c i) :
    Hyp ι (Fin (2 * R + 1)) where
  S := supportSlots h c
  ne := supportSlots_nonempty h hne
  a := fun s => ⟨min (⌊Real.logb 2 (c s.1)⌋ + b + R).toNat (2 * R), by omega⟩

theorem witnessHyp_isWitness (R : ℕ) (h : Bool) (c : ι → ℝ) (b : ℤ) (hne : ∃ i, 0 < c i)
    (hrange : ∀ j, 0 < c j →
      -(R : ℤ) ≤ ⌊Real.logb 2 (c j)⌋ + b ∧ ⌊Real.logb 2 (c j)⌋ + b ≤ R) :
    (witnessHyp R h c b hne).IsWitness (intVal R) h c b := by
  refine ⟨fun _ => mem_supportSlots, fun s hs => ?_⟩
  obtain ⟨hlo, hhi⟩ := hrange s.1 (mem_supportSlots.1 hs).2
  show ((min (⌊Real.logb 2 (c s.1)⌋ + b + R).toNat (2 * R) : ℕ) : ℝ) - R = _
  generalize ⌊Real.logb 2 (c s.1)⌋ + b = d at hlo hhi ⊢
  have h1 : (((d + R).toNat : ℕ) : ℤ) = d + R := Int.toNat_of_nonneg (by omega)
  have h2 : min (d + R).toNat (2 * R) = (d + R).toNat := min_eq_left (by omega)
  have h3 : (((d + R).toNat : ℕ) : ℝ) = (d : ℝ) + R := by exact_mod_cast h1
  rw [h2, h3]
  ring

variable {C : Submodule ℝ (ι → ℝ)} {val : V → ℝ} {H : Hyp ι V} {c : ι → ℝ} {b : ℤ}

omit [Fintype ι] in
/-- A slot of a `+` witness hypothesis whose surplus is within `G` of every other has a
positive scaled entry, and every scaled entry of `c` is at most `2 ^ (G + 1)` times it. -/
theorem Hyp.IsWitness.scaled_le_plus (hw : H.IsWitness val true c b) (hc : ∀ j, 0 ≤ c j)
    (p : ι → ℝ) {G : ℝ} {s : Slot ι} (hs : s ∈ H.S)
    (hnear : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s + G) :
    0 < c s.1 * (2 : ℝ) ^ (-p s.1) ∧
      ∀ j, c j * (2 : ℝ) ^ (-p j) ≤ (2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (-p s.1)) := by
  obtain ⟨hS, ha⟩ := hw
  have hi : 0 < c s.1 := ((hS s).1 hs).2
  have hs2 : s.2 = true := ((hS s).1 hs).1
  have hpos : 0 < c s.1 * (2 : ℝ) ^ (-p s.1) := mul_pos hi (Real.rpow_pos_of_pos two_pos _)
  refine ⟨hpos, fun j => ?_⟩
  rcases (hc j).eq_or_lt with hj | hj
  · rw [← hj, zero_mul]
    exact (mul_pos (Real.rpow_pos_of_pos two_pos _) hpos).le
  · have hjS : (j, true) ∈ H.S := (hS _).2 ⟨rfl, hj⟩
    have hm := hnear _ hjS
    simp only [Hyp.surplus, sp, sgn, ha _ hjS, ha _ hs, hs2, ite_true, one_mul] at hm
    exact scaled_le_of_floor_surplus_le (q := p) hi hj (by push_cast at hm ⊢; linarith)

omit [Fintype ι] in
/-- The same on the `-` side, with the scaled entries `c j * 2 ^ (p j)`. -/
theorem Hyp.IsWitness.scaled_le_minus (hw : H.IsWitness val false c b) (hc : ∀ j, 0 ≤ c j)
    (p : ι → ℝ) {G : ℝ} {s : Slot ι} (hs : s ∈ H.S)
    (hnear : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s + G) :
    0 < c s.1 * (2 : ℝ) ^ (p s.1) ∧
      ∀ j, c j * (2 : ℝ) ^ (p j) ≤ (2 : ℝ) ^ (G + 1) * (c s.1 * (2 : ℝ) ^ (p s.1)) := by
  obtain ⟨hS, ha⟩ := hw
  have hi : 0 < c s.1 := ((hS s).1 hs).2
  have hs2 : s.2 = false := ((hS s).1 hs).1
  have hpos : 0 < c s.1 * (2 : ℝ) ^ (p s.1) := mul_pos hi (Real.rpow_pos_of_pos two_pos _)
  refine ⟨hpos, fun j => ?_⟩
  rcases (hc j).eq_or_lt with hj | hj
  · rw [← hj, zero_mul]
    exact (mul_pos (Real.rpow_pos_of_pos two_pos _) hpos).le
  · have hjS : (j, false) ∈ H.S := (hS _).2 ⟨rfl, hj⟩
    have hm := hnear _ hjS
    simp only [Hyp.surplus, sp, sgn, ha _ hjS, ha _ hs, hs2, Bool.false_eq_true, ite_false]
      at hm
    have hk := scaled_le_of_floor_surplus_le (q := fun k => -p k) (G := G) hi hj
      (by push_cast at hm ⊢; linarith)
    simpa using hk

omit [Fintype ι] in
/-- **A slot of maximum surplus is visible, `+` side.** For a nonnegative `c ∈ C`, at any
prices `p`, a slot of maximum surplus of a witness hypothesis of `c` is visible on the `+`
side at `p`. -/
theorem Hyp.IsWitness.visPlus (hw : H.IsWitness val true c b) (hC : c ∈ C)
    (hc : ∀ j, 0 ≤ c j) (p : ι → ℝ) {s : Slot ι} (hs : s ∈ H.S)
    (hmax : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s) : VisPlus C p s.1 := by
  obtain ⟨hpos, hk⟩ := hw.scaled_le_plus hc p (G := 0) hs (fun u hu => by linarith [hmax u hu])
  exact ⟨c, hC, hc, hpos, fun j => by simpa using hk j⟩

/-- **A slot of maximum surplus is visible, `-` side.** For a nonnegative `u ∈ orth C`
(called `c` here), at any prices `p`, a slot of maximum surplus of a witness hypothesis of it
is visible on the `-` side at `p`. -/
theorem Hyp.IsWitness.visMinus (hw : H.IsWitness val false c b) (hC : c ∈ orth C)
    (hc : ∀ j, 0 ≤ c j) (p : ι → ℝ) {s : Slot ι} (hs : s ∈ H.S)
    (hmax : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s) : VisMinus C p s.1 := by
  obtain ⟨hpos, hk⟩ := hw.scaled_le_minus hc p (G := 0) hs (fun u hu => by linarith [hmax u hu])
  exact ⟨c, hC, hc, hpos, fun j => by simpa using hk j⟩

/-- **Ideal labels are consistent with every `+` witness hypothesis**, at every point. -/
theorem IdealLabel.consistentAt_plus {p : ι → ℝ} {z : ι → Bool} (hz : IdealLabel C p z)
    (hw : H.IsWitness val true c b) (hC : c ∈ C) (hc : ∀ j, 0 ≤ c j) :
    H.ConsistentAt val p z := by
  intro s hs hmax _
  rw [(hz s.1).1 (hw.visPlus hC hc p hs hmax), ((hw.1 s).1 hs).1]

/-- **Ideal labels are consistent with every `-` witness hypothesis**, at every point. -/
theorem IdealLabel.consistentAt_minus {p : ι → ℝ} {z : ι → Bool} (hz : IdealLabel C p z)
    (hw : H.IsWitness val false c b) (hC : c ∈ orth C) (hc : ∀ j, 0 ≤ c j) :
    H.ConsistentAt val p z := by
  intro s hs hmax _
  rw [(hz s.1).2 (hw.visMinus hC hc p hs hmax), ((hw.1 s).1 hs).1]

end Witness

end SPLP
