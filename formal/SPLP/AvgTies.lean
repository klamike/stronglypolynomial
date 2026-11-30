import Mathlib
import SPLP.AvgTieFree

/-!
# Instances fixed in advance, all trees: the counting core

`SPLP/AvgTieFree.lean` bounds the number of instances a tree refutes when its queries do not
tie. Here the rule of the instance is changed so that the count goes through for **every**
tree, by the method of the adaptive bound (`DimLogLower.adversary`): centres in an affine
subspace `F`, generic centres, and restriction to tie hyperplanes.

* `tieAns m x w`: the answer at `x` for the centre `m` and the coin `w : ι → Bool`. In a
  coordinate farthest from `x` it is the true direction of `m`. In another coordinate `j` it
  is the true direction, flipped when the coin of the *distance class* of `j` is `true`
  (coordinates at the same distance from `x` share a coin, `repOf (SameDist m x) j`). So
  coordinates at equal distance keep their relative directions, also when they are not
  farthest. `tieAns_points`: away from the centre the answer points to the centre in every
  farthest coordinate.
* `TieGeneric F x m`: every tie hyperplane `tie x i j s` through `m` contains `F`. (The
  hyperplane `tie x i i false` is `c_i = x_i`.)
* `freeAns_generic`: for two generic centres of `F`, the answers without the exception for
  the farthest coordinates differ only by a bijection of the coins.
* `sum_hitCount_tieAns_le`: for distinct points `pts c`, a tree `S`, an affine subspace `F`
  of dimension at most `d` and a finite set `T` of indices with `pts c ∈ F`,
  `∑ c ∈ T, hitCount (tieAns (pts c)) (pts c) S h ≤ tieBound N h d`, where
  `tieBound N h d = (2 ^ h - 1) (1 + 2 N² h) ^ d (2 ^ N) ^ h`. The left side is the number of
  pairs (index in `T`, sequence of `h` coins) for which one of the first `h` queries of `S`
  is the point of the index.

`SPLP/AvgLower.lean` applies this to the pinned hypotheses.
-/

namespace SPLP

open Finset

variable {ι α κ : Type*}

namespace DimLogLower

/-- A representative of the class of `i` when `r` is an equivalence relation. -/
noncomputable def repOf (r : ι → ι → Prop) (i : ι) : ι :=
  open Classical in if h : Equivalence r then (Quotient.mk ⟨r, h⟩ i).out else i

theorem repOf_rel {r : ι → ι → Prop} (h : Equivalence r) (i : ι) : r i (repOf r i) := by
  unfold repOf
  split_ifs
  exact h.symm (Quotient.exact (Quotient.out_eq (Quotient.mk ⟨r, h⟩ i)))

theorem repOf_eq {r : ι → ι → Prop} (h : Equivalence r) {i j : ι} (hij : r i j) :
    repOf r i = repOf r j := by
  unfold repOf
  split_ifs
  have e : Quotient.mk ⟨r, h⟩ i = Quotient.mk ⟨r, h⟩ j := Quotient.sound hij
  rw [e]

/-- Coordinates `i` and `j` of `m` are at the same distance from `x`. -/
def SameDist (m x : ι → ℝ) (i j : ι) : Prop := |m i - x i| = |m j - x j|

theorem sameDist_equivalence (m x : ι → ℝ) : Equivalence (SameDist m x) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h h' => Eq.trans h h'⟩

open Classical in
/-- The answer at `x` for the centre `m` and the coin `w`: the true direction of `m` in the
farthest coordinates; in another coordinate the true direction, flipped when the coin of its
distance class is `true`. -/
noncomputable def tieAns (m x : ι → ℝ) (w : ι → Bool) : ι → Bool :=
  fun j => xor (decide (x j < m j))
    (if IsMax m x j then false else w (repOf (SameDist m x) j))

/-- The same without the exception for the farthest coordinates. -/
noncomputable def freeAns (m x : ι → ℝ) (w : ι → Bool) : ι → Bool :=
  fun j => xor (decide (x j < m j)) (w (repOf (SameDist m x) j))

/-- Away from the centre the answer points to the centre in every farthest coordinate. -/
theorem tieAns_points (m x : ι → ℝ) (w : ι → Bool) (h : m ≠ x) :
    Points m x (tieAns m x w) := by
  intro i hi
  have hne : m i ≠ x i := by
    intro he
    apply h
    funext j
    have := hi j
    rw [he, sub_self, abs_zero] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  have hz : tieAns m x w i = decide (x i < m i) := by simp [tieAns, hi]
  rw [hz]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ⟨by simp [not_lt.2 hlt.le], hlt⟩
  · exact Or.inl ⟨by simp [hgt], hgt⟩

/-- The answer is the free answer for the coin with one entry cleared: the entry of the
distance class of the farthest coordinates. -/
theorem tieAns_eq_freeAns [DecidableEq ι] (m x : ι → ℝ) (w : ι → Bool) (i₀ : ι)
    (hi₀ : IsMax m x i₀) :
    tieAns m x w = freeAns m x (Function.update w (repOf (SameDist m x) i₀) false) := by
  have hE := sameDist_equivalence m x
  funext j
  unfold tieAns freeAns
  by_cases hj : IsMax m x j
  · have hsame : SameDist m x j i₀ := le_antisymm (hi₀ j) (hj i₀)
    simp only [hj, ↓reduceIte]
    rw [repOf_eq hE hsame, Function.update_self]
  · have hne : repOf (SameDist m x) j ≠ repOf (SameDist m x) i₀ := by
      intro he
      apply hj
      intro k
      have h1 : SameDist m x j (repOf (SameDist m x) j) := repOf_rel hE j
      have h2 : SameDist m x i₀ (repOf (SameDist m x) i₀) := repOf_rel hE i₀
      have h3 : |m j - x j| = |m i₀ - x i₀| :=
        calc |m j - x j|
            = |m (repOf (SameDist m x) j) - x (repOf (SameDist m x) j)| := h1
          _ = |m (repOf (SameDist m x) i₀) - x (repOf (SameDist m x) i₀)| := by rw [he]
          _ = |m i₀ - x i₀| := h2.symm
      rw [h3]
      exact hi₀ k
    simp only [hj, ↓reduceIte]
    rw [Function.update_of_ne hne]

/-- Every tie hyperplane of `x` through `m` contains `F`. -/
def TieGeneric (F : AffineSubspace ℝ (ι → ℝ)) (x m : ι → ℝ) : Prop :=
  ∀ i j s, m ∈ tie x i j s → F ≤ tie x i j s

theorem sameDist_of_generic {F : AffineSubspace ℝ (ι → ℝ)} {x m m' : ι → ℝ}
    (hg : TieGeneric F x m) (hm' : m' ∈ F) {i j : ι} (h : SameDist m x i j) :
    SameDist m' x i j := by
  unfold SameDist at h ⊢
  rcases abs_eq_abs.1 h with h1 | h1
  · have hm : m ∈ tie x i j true := by rw [mem_tie]; simp only [ite_true]; linarith
    have := hg i j true hm hm'
    rw [mem_tie] at this
    simp only [ite_true, one_mul] at this
    rw [this]
  · have hm : m ∈ tie x i j false := by
      rw [mem_tie]; simp only [Bool.false_eq_true, ite_false]; linarith
    have := hg i j false hm hm'
    rw [mem_tie] at this
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this, neg_one_mul, abs_neg]

theorem sameDist_eq_of_generic {F : AffineSubspace ℝ (ι → ℝ)} {x m m' : ι → ℝ}
    (hg : TieGeneric F x m) (hg' : TieGeneric F x m') (hm : m ∈ F) (hm' : m' ∈ F) :
    SameDist m x = SameDist m' x := by
  funext i j
  exact propext ⟨sameDist_of_generic hg hm', sameDist_of_generic hg' hm⟩

/-- Two generic centres of `F` have the same relative directions in two coordinates at equal
distance. -/
theorem pattern_of_generic {F : AffineSubspace ℝ (ι → ℝ)} {x m m' : ι → ℝ}
    (hg : TieGeneric F x m) (hg' : TieGeneric F x m') (hm : m ∈ F) (hm' : m' ∈ F) {j k : ι}
    (h : SameDist m x j k) :
    xor (decide (x j < m j)) (decide (x k < m k)) =
      xor (decide (x j < m' j)) (decide (x k < m' k)) := by
  unfold SameDist at h
  rcases abs_eq_abs.1 h with h1 | h1
  · -- equal signed distances, for both centres
    have hmt : m ∈ tie x j k true := by rw [mem_tie]; simp only [ite_true]; linarith
    have h2 := hg j k true hmt hm'
    rw [mem_tie] at h2
    simp only [ite_true, one_mul] at h2
    have e1 : (x j < m j) ↔ (x k < m k) := by constructor <;> intro <;> linarith
    have e2 : (x j < m' j) ↔ (x k < m' k) := by constructor <;> intro <;> linarith
    simp [e1, e2]
  · -- opposite signed distances, for both centres
    have hmt : m ∈ tie x j k false := by
      rw [mem_tie]; simp only [Bool.false_eq_true, ite_false]; linarith
    have h2 := hg j k false hmt hm'
    rw [mem_tie] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    -- a zero distance of one centre is a zero distance of the other
    have hz : m j = x j ↔ m' j = x j := by
      constructor
      · intro h0
        have hmz : m ∈ tie x j j false := by
          rw [mem_tie]; simp only [Bool.false_eq_true, ite_false]; rw [h0]; ring
        have := hg j j false hmz hm'
        rw [mem_tie] at this
        simp only [Bool.false_eq_true, ite_false] at this
        linarith
      · intro h0
        have hmz : m' ∈ tie x j j false := by
          rw [mem_tie]; simp only [Bool.false_eq_true, ite_false]; rw [h0]; ring
        have := hg' j j false hmz hm
        rw [mem_tie] at this
        simp only [Bool.false_eq_true, ite_false] at this
        linarith
    rcases lt_trichotomy (x j) (m j) with hlt | heq | hgt
    · have hne' : m' j ≠ x j := fun h0 => (ne_of_gt hlt) (hz.2 h0)
      have a1 : ¬ x k < m k := by intro; linarith
      rcases lt_or_gt_of_ne hne' with hl' | hg''
      · have b1 : ¬ x j < m' j := by intro; linarith
        have b2 : x k < m' k := by linarith
        simp [hlt, a1, b1, b2]
      · have b2 : ¬ x k < m' k := by intro; linarith
        simp [hlt, a1, hg'', b2]
    · have h0' : m' j = x j := hz.1 heq.symm
      have a0 : ¬ x j < m j := by rw [heq]; exact lt_irrefl _
      have a1 : ¬ x k < m k := by intro; linarith
      have b0 : ¬ x j < m' j := by rw [h0']; exact lt_irrefl _
      have b1 : ¬ x k < m' k := by intro; linarith
      simp [a0, a1, b0, b1]
    · have hne' : m' j ≠ x j := fun h0 => (ne_of_lt hgt) (hz.2 h0)
      have a0 : ¬ x j < m j := by intro; linarith
      have a1 : x k < m k := by linarith
      rcases lt_or_gt_of_ne hne' with hl' | hg''
      · have b1 : ¬ x j < m' j := by intro; linarith
        have b2 : x k < m' k := by linarith
        simp [a0, a1, b1, b2]
      · have b2 : ¬ x k < m' k := by intro; linarith
        simp [a0, a1, hg'', b2]

/-- **Generic centres answer alike.** For two generic centres of `F` the free answers differ
by a change of the coin that does not depend on the coin's value elsewhere. -/
theorem freeAns_generic {F : AffineSubspace ℝ (ι → ℝ)} {x m m' : ι → ℝ}
    (hg : TieGeneric F x m) (hg' : TieGeneric F x m') (hm : m ∈ F) (hm' : m' ∈ F)
    (w : ι → Bool) :
    freeAns m x w =
      freeAns m' x (fun i => xor (xor (w i) (decide (x i < m i))) (decide (x i < m' i))) := by
  funext j
  unfold freeAns
  have e := sameDist_eq_of_generic hg hg' hm hm'
  rw [e]
  have hrel : SameDist m x j (repOf (SameDist m' x) j) := by
    rw [e]
    exact repOf_rel (sameDist_equivalence m' x) j
  have hp := pattern_of_generic hg hg' hm hm' hrel
  beta_reduce
  revert hp
  generalize decide (x j < m j) = a
  generalize decide (x (repOf (SameDist m' x) j) < m (repOf (SameDist m' x) j)) = b
  generalize decide (x j < m' j) = a'
  generalize decide (x (repOf (SameDist m' x) j) < m' (repOf (SameDist m' x) j)) = b'
  generalize w (repOf (SameDist m' x) j) = c
  revert a b a' b' c
  decide

/-- A subspace cut by a tie hyperplane that does not contain it has smaller dimension, if the
cut is not empty. -/
theorem finrank_inf_tie_lt (F : AffineSubspace ℝ (ι → ℝ)) (x : ι → ℝ) (i j : ι) (s : Bool)
    (hnot : ¬ F ≤ tie x i j s) (c : ι → ℝ) (hc : c ∈ F) (hct : c ∈ tie x i j s) [Finite ι] :
    Module.finrank ℝ (F ⊓ tie x i j s).direction < Module.finrank ℝ F.direction := by
  have hlt : F ⊓ tie x i j s < F :=
    lt_of_le_of_ne inf_le_left fun heq => hnot (heq ▸ inf_le_right)
  have hne : ((F ⊓ tie x i j s : AffineSubspace ℝ (ι → ℝ)) : Set (ι → ℝ)).Nonempty :=
    ⟨c, (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hc, hct⟩⟩
  exact Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt hne)

end DimLogLower

end SPLP
