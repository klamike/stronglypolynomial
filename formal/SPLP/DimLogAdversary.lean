import Mathlib
import SPLP.Halving

/-!
# A halving adversary that copes with ties

The adversary behind the joint lower bound of `SPLP/DimLogLower.lean` (about `N log₂ R`
queries on `N` coordinates with integer demands in `[-R, R]`), for an abstract family of pinned
hypotheses `x_i ≥ m_i + g`, `x_i ≤ m_i - g` with centres `m`.

The maximum surplus of such a hypothesis at `p` is `g + max_i |m_i - p_i|`, attained on the
coordinates farthest from `m`, and the hypothesis agrees with an answer as soon as every
farthest coordinate has the label pointing from `p_i` to `m_i` (`DimLogLower.cons_of_max`).

The algorithm can choose `p` so that many surviving centres have several farthest coordinates
(ties). The adversary keeps a set `T` of surviving centres inside an affine subspace `F`.
Two coordinates are *linked* at `p` if `m_i - p_i = m_j - p_j` on all of `F` or
`m_i - p_i = -(m_j - p_j)` on all of `F`; a centre is *generic* if its farthest coordinates are
pairwise linked.

* Case A (`DimLogLower.exists_base_answer`, `DimLogLower.caseA`): there is an answer `z₀` such
  that every generic centre other than `p` agrees with `z₀` or with its complement. So one of
  the two answers keeps at least half of them.
* Case B (`DimLogLower.caseB`): a centre that is not generic lies on a tie hyperplane
  `m_i - p_i = ± (m_j - p_j)` of a pair that is not linked. There are at most `2 N²` of them
  (ordered pairs and a sign), and each meets `F` in a subspace of smaller dimension. The
  adversary restricts `T` and `F` to the fullest one and looks at the same query again.
* `DimLogLower.adversary`: with the threshold "at least `q / (q + 1)` of `T` is generic" for
  Case A, a query costs a factor `2 (q + 1) / q` and each restriction a factor
  `2 (q + 1) N²`; there are at most `dim F` restrictions. So a tree of height at most `n` has
  a branch that agrees with a member of `T` as soon as
  `2 (2 (q + 1)) ^ n (2 (q + 1) N²) ^ (dim F) ≤ (|T| + 1) q ^ n`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

namespace DimLogLower

/-- Coordinate `i` is farthest: `|m_i - p_i|` is the largest distance. -/
def IsMax (m p : ι → ℝ) (i : ι) : Prop := ∀ j, |m j - p j| ≤ |m i - p i|

/-- **Label test.** Let `H` carry all slots, with the demands `x_i ≥ m_i + g` and
`x_i ≤ m_i - g`. If every farthest coordinate has the label pointing from `p_i` to `m_i`, `H`
agrees with the answer, also in the preprint's convention `Hyp.ConsistentAt`. -/
theorem cons_of_max (val : V → ℝ) (H : Hyp ι V) (m : ι → ℝ) (g : ℝ)
    (hl : ∀ i, val (H.a (i, true)) = g + m i) (hb : ∀ i, val (H.a (i, false)) = g - m i)
    (hS : ∀ s, s ∈ H.S) (p : ι → ℝ) (z : ι → Bool)
    (h : ∀ i, IsMax m p i → (z i = true ∧ p i < m i) ∨ (z i = false ∧ m i < p i)) :
    H.ConsistentAt val p z := by
  have st : ∀ j, H.surplus val p (j, true) = g + (m j - p j) := fun j => by
    rw [Hyp.surplus_true, hl]; ring
  have sf : ∀ j, H.surplus val p (j, false) = g - (m j - p j) := fun j => by
    rw [Hyp.surplus_false, hb]; ring
  rintro ⟨i, b⟩ - hmax -
  have hfar : ∀ j, g + |m j - p j| ≤ H.surplus val p (i, b) := by
    intro j
    have h1 := hmax (j, true) (hS _)
    have h2 := hmax (j, false) (hS _)
    rw [st] at h1
    rw [sf] at h2
    rcases abs_cases (m j - p j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  cases b
  · have hi : IsMax m p i := fun j => by
      have h1 := hfar j
      rw [sf] at h1
      have h2 := neg_le_abs (m i - p i)
      linarith
    have h0 := hfar i
    rw [sf] at h0
    rcases h i hi with ⟨_, hlt⟩ | ⟨hz, _⟩
    · have h2 := abs_nonneg (m i - p i)
      linarith
    · exact hz
  · have hi : IsMax m p i := fun j => by
      have h1 := hfar j
      rw [st] at h1
      have h2 := le_abs_self (m i - p i)
      linarith
    have h0 := hfar i
    rw [st] at h0
    rcases h i hi with ⟨hz, _⟩ | ⟨_, hlt⟩
    · exact hz
    · have h2 := abs_nonneg (m i - p i)
      linarith

/-- Coordinates `i` and `j` are linked at `p` on `F`: their signed distances to `p` are equal
at every point of `F`, or opposite at every point of `F`. -/
def Linked (F : AffineSubspace ℝ (ι → ℝ)) (p : ι → ℝ) (i j : ι) : Prop :=
  (∀ c ∈ F, c i - p i = c j - p j) ∨ (∀ c ∈ F, c i - p i = -(c j - p j))

theorem linked_equivalence (F : AffineSubspace ℝ (ι → ℝ)) (p : ι → ℝ) :
    Equivalence (Linked F p) := by
  refine ⟨fun i => Or.inl fun _ _ => rfl, ?_, ?_⟩
  · rintro i j (h | h)
    · exact Or.inl fun c hc => (h c hc).symm
    · exact Or.inr fun c hc => by have := h c hc; linarith
  · rintro i j k (h | h) (h' | h')
    · exact Or.inl fun c hc => (h c hc).trans (h' c hc)
    · exact Or.inr fun c hc => (h c hc).trans (h' c hc)
    · exact Or.inr fun c hc => by have := h c hc; have := h' c hc; linarith
    · exact Or.inl fun c hc => by have := h c hc; have := h' c hc; linarith

/-- A centre is generic at `p` on `F`: its farthest coordinates are pairwise linked. -/
def Generic (F : AffineSubspace ℝ (ι → ℝ)) (p m : ι → ℝ) : Prop :=
  ∀ i j, IsMax m p i → IsMax m p j → Linked F p i j

/-- An equivalence relation has a choice of representatives. -/
theorem exists_rep (r : ι → ι → Prop) (hr : Equivalence r) :
    ∃ rep : ι → ι, (∀ i, r i (rep i)) ∧ ∀ i j, r i j → rep i = rep j := by
  refine ⟨fun i => (Quotient.mk ⟨r, hr⟩ i).out, fun i => ?_, fun i j h => ?_⟩
  · exact hr.symm (Quotient.exact (Quotient.out_eq (Quotient.mk ⟨r, hr⟩ i)))
  · have e : Quotient.mk ⟨r, hr⟩ i = Quotient.mk ⟨r, hr⟩ j := Quotient.sound h
    simp only [e]

/-- The tie hyperplane `c_i - p_i = ± (c_j - p_j)` (`+` for `s = true`). -/
def tie (p : ι → ℝ) (i j : ι) (s : Bool) : AffineSubspace ℝ (ι → ℝ) where
  carrier := {c | c i - p i = (if s then 1 else -1) * (c j - p j)}
  smul_vsub_vadd_mem' := by
    intro a c₁ c₂ c₃ h₁ h₂ h₃
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] at *
    linear_combination a * h₁ - a * h₂ + h₃

theorem mem_tie (p : ι → ℝ) (i j : ι) (s : Bool) (c : ι → ℝ) :
    c ∈ tie p i j s ↔ c i - p i = (if s then 1 else -1) * (c j - p j) := Iff.rfl

/-- The farthest coordinates of the centre `m` have the labels `z`. -/
def Points (m p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, IsMax m p i → (z i = true ∧ p i < m i) ∨ (z i = false ∧ m i < p i)

/-- **Case A, pointwise.** There is an answer `z₀` at `p` such that every generic centre of
`F` other than `p` has its farthest coordinates labelled by `z₀` or by the complement of
`z₀`. -/
theorem exists_base_answer [Finite ι] [Nonempty ι] (F : AffineSubspace ℝ (ι → ℝ))
    (p : ι → ℝ) :
    ∃ z₀ : ι → Bool, ∀ m ∈ F, Generic F p m → m ≠ p →
      Points m p z₀ ∨ Points m p (fun i => !z₀ i) := by
  classical
  obtain ⟨rep, hrep1, hrep2⟩ := exists_rep (Linked F p) (linked_equivalence F p)
  refine ⟨fun i => decide (∀ c ∈ F, c i - p i = c (rep i) - p (rep i)), ?_⟩
  intro m hm hgen hne
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => |m i - p i|)
  have hpos : 0 < |m i₀ - p i₀| := by
    rcases (abs_nonneg (m i₀ - p i₀)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      funext j
      have h1 := hi₀ j
      have h2 := abs_nonneg (m j - p j)
      have h3 : |m j - p j| = 0 := by linarith
      have h4 := abs_eq_zero.1 h3
      linarith
  -- every farthest coordinate is `± δ` away, the sign being read off `z₀`
  have hrel : ∀ i, IsMax m p i →
      (decide (∀ c ∈ F, c i - p i = c (rep i) - p (rep i)) = true ∧
        m i - p i = m (rep i₀) - p (rep i₀)) ∨
      (decide (∀ c ∈ F, c i - p i = c (rep i) - p (rep i)) = false ∧
        m i - p i = -(m (rep i₀) - p (rep i₀))) := by
    intro i hi
    have hr : rep i = rep i₀ := hrep2 i i₀ (hgen i i₀ hi hi₀)
    by_cases hd : ∀ c ∈ F, c i - p i = c (rep i) - p (rep i)
    · left
      refine ⟨decide_eq_true hd, ?_⟩
      rw [← hr]
      exact hd m hm
    · right
      refine ⟨decide_eq_false hd, ?_⟩
      rcases hrep1 i with h | h
      · exact absurd h hd
      · rw [← hr]
        exact h m hm
  have habs : ∀ i, IsMax m p i → |m i - p i| = |m i₀ - p i₀| := fun i hi =>
    le_antisymm (hi₀ i) (hi i₀)
  have hδ : m (rep i₀) - p (rep i₀) ≠ 0 := by
    intro h0
    rcases hrel i₀ hi₀ with ⟨_, h⟩ | ⟨_, h⟩ <;>
    · rw [h, h0] at hpos
      simp at hpos
  rcases lt_or_gt_of_ne hδ with hneg | hpos'
  · right
    intro i hi
    rcases hrel i hi with ⟨hz, h⟩ | ⟨hz, h⟩
    · right
      refine ⟨by simp only [hz, Bool.not_true], ?_⟩
      linarith
    · left
      refine ⟨by simp only [hz, Bool.not_false], ?_⟩
      linarith
  · left
    intro i hi
    rcases hrel i hi with ⟨hz, h⟩ | ⟨hz, h⟩
    · left
      exact ⟨hz, by linarith⟩
    · right
      exact ⟨hz, by linarith⟩

open Classical in
/-- **Case A.** Let the centres of `T` lie in `F`. Some answer at `p` is agreed with, on all
farthest coordinates, by a subset `T'` of `T` that contains at least half of the generic
centres of `T` other than `p`. -/
theorem caseA [Finite ι] [Nonempty ι] {κ : Type*} (ctr : κ → ι → ℝ)
    (hinj : Function.Injective ctr) (F : AffineSubspace ℝ (ι → ℝ)) (p : ι → ℝ)
    (T : Finset κ) (hT : ∀ c ∈ T, ctr c ∈ F) :
    ∃ (z : ι → Bool) (T' : Finset κ), T' ⊆ T ∧ (∀ c ∈ T', Points (ctr c) p z) ∧
      (T.filter fun c => Generic F p (ctr c)).card ≤ 2 * T'.card + 1 := by
  obtain ⟨z₀, hz₀⟩ := exists_base_answer F p
  set G := T.filter fun c => Generic F p (ctr c) with hG
  set G' := G.filter fun c => ctr c ≠ p with hG'
  have hone : (G.filter fun c => ¬ ctr c ≠ p).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    rw [not_not] at ha' hb'
    exact hinj (ha'.trans hb'.symm)
  have hsplit : G'.card + (G.filter fun c => ¬ ctr c ≠ p).card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (fun c => ctr c ≠ p)
  set A := G'.filter fun c => Points (ctr c) p z₀ with hA
  set B := G'.filter fun c => Points (ctr c) p (fun i => !z₀ i) with hB
  have hcover : G' ⊆ A ∪ B := by
    intro c hc
    have hc1 := Finset.mem_filter.1 hc
    have hc2 := Finset.mem_filter.1 hc1.1
    rcases hz₀ (ctr c) (hT c hc2.1) hc2.2 hc1.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, h⟩)
  have hcard : G'.card ≤ A.card + B.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
  have hsub : ∀ X : Finset κ, X ⊆ G' → X ⊆ T := fun X hX =>
    hX.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  by_cases hAB : B.card ≤ A.card
  · refine ⟨z₀, A, hsub A (Finset.filter_subset _ _), fun c hc => (Finset.mem_filter.1 hc).2, ?_⟩
    omega
  · refine ⟨fun i => !z₀ i, B, hsub B (Finset.filter_subset _ _),
      fun c hc => (Finset.mem_filter.1 hc).2, ?_⟩
    omega

open Classical in
/-- **Case B.** Let the centres of `T` lie in `F`. The centres of `T` that are not generic at
`p` are shared among at most `2 N²` tie hyperplanes that do not contain `F`: one of them holds
a subset `T'` with at least the fraction `1 / (2 N²)` of them, inside a subspace `F'` of `F`
whose dimension is smaller (if `T'` is not empty). -/
theorem caseB [Fintype ι] [Nonempty ι] {κ : Type*} (ctr : κ → ι → ℝ)
    (F : AffineSubspace ℝ (ι → ℝ)) (p : ι → ℝ) (T : Finset κ) (hT : ∀ c ∈ T, ctr c ∈ F) :
    ∃ (F' : AffineSubspace ℝ (ι → ℝ)) (T' : Finset κ), T' ⊆ T ∧ (∀ c ∈ T', ctr c ∈ F') ∧
      (T'.Nonempty → Module.finrank ℝ F'.direction < Module.finrank ℝ F.direction) ∧
      (T.filter fun c => ¬ Generic F p (ctr c)).card ≤ 2 * Fintype.card ι ^ 2 * T'.card := by
  set NG := T.filter fun c => ¬ Generic F p (ctr c) with hNG
  -- every centre that is not generic lies on a tie hyperplane of a pair that is not linked
  have hex : ∀ c : κ, ∃ t : ι × ι × Bool, c ∈ NG →
      ¬ Linked F p t.1 t.2.1 ∧ ctr c ∈ tie p t.1 t.2.1 t.2.2 := by
    intro c
    by_cases hc : c ∈ NG
    · have hng := (Finset.mem_filter.1 hc).2
      simp only [Generic, not_forall] at hng
      obtain ⟨i, j, hi, hj, hl⟩ := hng
      have habs : |ctr c i - p i| = |ctr c j - p j| := le_antisymm (hj i) (hi j)
      rcases abs_eq_abs.1 habs with h | h
      · exact ⟨(i, j, true), fun _ => ⟨hl, by rw [mem_tie]; simp only [ite_true]; linarith⟩⟩
      · refine ⟨(i, j, false), fun _ => ⟨hl, ?_⟩⟩
        rw [mem_tie]
        simp only [Bool.false_eq_true, ite_false]
        linarith
    · exact ⟨Classical.arbitrary _, fun h => absurd h hc⟩
  choose f hf using hex
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι × Bool))
    (fun y => (NG.filter fun c => f c = y).card) Finset.univ_nonempty
  set T' := NG.filter fun c => f c = y with hT'
  have hcount : NG.card ≤ 2 * Fintype.card ι ^ 2 * T'.card := by
    have h1 : NG.card = ∑ b ∈ (Finset.univ : Finset (ι × ι × Bool)),
        (NG.filter fun c => f c = b).card :=
      Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (f c))
    have h2 : ∑ b ∈ (Finset.univ : Finset (ι × ι × Bool)), (NG.filter fun c => f c = b).card
        ≤ (Finset.univ : Finset (ι × ι × Bool)).card • T'.card :=
      Finset.sum_le_card_nsmul _ _ _ fun b hb => hy b hb
    have h3 : (Finset.univ : Finset (ι × ι × Bool)).card = 2 * Fintype.card ι ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
      ring
    rw [h1]
    rw [h3, smul_eq_mul] at h2
    exact h2
  refine ⟨F ⊓ tie p y.1 y.2.1 y.2.2, T', ?_, ?_, ?_, hcount⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro c hc
    have hc1 := Finset.mem_filter.1 hc
    have hc2 := hf c hc1.1
    rw [hc1.2] at hc2
    exact (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hT c (Finset.mem_filter.1 hc1.1).1, hc2.2⟩
  · rintro ⟨c, hc⟩
    have hc1 := Finset.mem_filter.1 hc
    have hc2 := hf c hc1.1
    rw [hc1.2] at hc2
    have hlt : F ⊓ tie p y.1 y.2.1 y.2.2 < F := by
      refine lt_of_le_of_ne inf_le_left fun heq => hc2.1 ?_
      have hall : ∀ m ∈ F, m ∈ tie p y.1 y.2.1 y.2.2 := fun m hm => by
        rw [← heq] at hm
        exact ((AffineSubspace.mem_inf_iff _ _ _).1 hm).2
      cases hs : y.2.2
      · right
        intro m hm
        have := hall m hm
        rw [mem_tie, hs] at this
        simp only [Bool.false_eq_true, ite_false] at this
        linarith
      · left
        intro m hm
        have := hall m hm
        rw [mem_tie, hs] at this
        simp only [ite_true] at this
        linarith
    have hne : ((F ⊓ tie p y.1 y.2.1 y.2.2 : AffineSubspace ℝ (ι → ℝ)) : Set (ι → ℝ)).Nonempty :=
      ⟨ctr c, (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hT c (Finset.mem_filter.1 hc1.1).1, hc2.2⟩⟩
    exact Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt hne)

/-- Arithmetic of Case A: `t` centres, `g` of them generic, `k` kept. -/
theorem arithA (q n K d t g k : ℕ)
    (h1 : 2 * (2 * (q + 1)) ^ (n + 1) * K ^ d ≤ (t + 1) * q ^ (n + 1))
    (h2 : q * t ≤ (q + 1) * g) (h3 : g ≤ 2 * k + 1) :
    2 * (2 * (q + 1)) ^ n * K ^ d ≤ (k + 1) * q ^ n := by
  have e1 : (t + 1) * q ≤ 2 * (q + 1) * (k + 1) := by nlinarith
  have e2 : 2 * (q + 1) * (2 * (2 * (q + 1)) ^ n * K ^ d)
      ≤ 2 * (q + 1) * ((k + 1) * q ^ n) := by
    calc 2 * (q + 1) * (2 * (2 * (q + 1)) ^ n * K ^ d)
        = 2 * (2 * (q + 1)) ^ (n + 1) * K ^ d := by ring
      _ ≤ (t + 1) * q ^ (n + 1) := h1
      _ = (t + 1) * q * q ^ n := by ring
      _ ≤ 2 * (q + 1) * (k + 1) * q ^ n := Nat.mul_le_mul_right _ e1
      _ = 2 * (q + 1) * ((k + 1) * q ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left e2 (by omega)

/-- Arithmetic of Case B: `t` centres, `t'` kept, the dimension falls from `d` to `d'`. -/
theorem arithB (P Q K d d' t t' : ℕ) (hK : 0 < K)
    (h1 : 2 * P * K ^ d ≤ (t + 1) * Q) (h2 : t + 1 ≤ K * t') (hd : d' < d) :
    2 * P * K ^ d' ≤ (t' + 1) * Q := by
  have e0 : K ^ (d' + 1) ≤ K ^ d := Nat.pow_le_pow_right hK hd
  have e2 : K * (2 * P * K ^ d') ≤ K * ((t' + 1) * Q) := by
    calc K * (2 * P * K ^ d') = 2 * P * K ^ (d' + 1) := by ring
      _ ≤ 2 * P * K ^ d := Nat.mul_le_mul_left _ e0
      _ ≤ (t + 1) * Q := h1
      _ ≤ K * t' * Q := Nat.mul_le_mul_right _ h2
      _ ≤ K * (t' + 1) * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = K * ((t' + 1) * Q) := by ring
  exact Nat.le_of_mul_le_mul_left e2 hK

variable [Fintype ι] [DecidableEq ι]

/-- **The adversary.** Let `Hf c` carry all slots, with the demands `x_i ≥ m_i + g` and
`x_i ≤ m_i - g` for the centre `m = ctr c`, different `c` having different centres. Let `T` be
a finite set of indices whose centres lie in an affine subspace `F` of dimension `d`, and let
`q` be a natural number. A tree of height at most `n` has a branch all of whose answers agree
with some `Hf c`, `c ∈ T`, as soon as
`2 (2 (q + 1)) ^ n (2 (q + 1) N²) ^ d ≤ (|T| + 1) q ^ n`. Agreement is in the preprint's
convention `Hyp.ConsistentAt`, which implies the weak one (`Hyp.ConsistentAt.pos`). -/
theorem adversary [Nonempty ι] (val : V → ℝ) {κ : Type*} (ctr : κ → ι → ℝ)
    (hinj : Function.Injective ctr) (g : ℝ) (Hf : κ → Hyp ι V) (hS : ∀ c s, s ∈ (Hf c).S)
    (hl : ∀ c i, val ((Hf c).a (i, true)) = g + ctr c i)
    (hb : ∀ c i, val ((Hf c).a (i, false)) = g - ctr c i) (q : ℕ) {α : Type*}
    (S : Strat ι α) :
    ∀ n : ℕ, S.height ≤ n → ∀ (F : AffineSubspace ℝ (ι → ℝ)) (T : Finset κ),
      (∀ c ∈ T, ctr c ∈ F) →
      2 * (2 * (q + 1)) ^ n * (2 * (q + 1) * Fintype.card ι ^ 2) ^ Module.finrank ℝ F.direction
        ≤ (T.card + 1) * q ^ n →
      ∃ c ∈ T, ∃ a, S.Reaches (fun p z => (Hf c).ConsistentAt val p z) a := by
  classical
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hK : 0 < 2 * (q + 1) * Fintype.card ι ^ 2 := by positivity
  induction S with
  | done a =>
    intro n _ F T _ hcard
    have hT : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h1 : q ^ n ≤ (2 * (q + 1)) ^ n := Nat.pow_le_pow_left (by omega) n
      have h2 : 0 < (2 * (q + 1)) ^ n := by positivity
      have h3 : 0 < (2 * (q + 1) * Fintype.card ι ^ 2) ^ Module.finrank ℝ F.direction := by
        positivity
      have h4 : (2 * (q + 1)) ^ n
          ≤ (2 * (q + 1)) ^ n * (2 * (q + 1) * Fintype.card ι ^ 2) ^ Module.finrank ℝ F.direction :=
        Nat.le_mul_of_pos_right _ h3
      simp only [Finset.card_empty, zero_add, one_mul] at hcard
      nlinarith
    obtain ⟨c, hc⟩ := hT
    exact ⟨c, hc, a, .done a⟩
  | ask x next ih =>
    intro n hn
    simp only [Strat.height] at hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hnext : ∀ z, (next z).height ≤ n := fun z => by
      have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
        Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
      omega
    suffices h : ∀ d, ∀ F : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ F.direction = d →
        ∀ T : Finset κ, (∀ c ∈ T, ctr c ∈ F) →
        2 * (2 * (q + 1)) ^ (n + 1) * (2 * (q + 1) * Fintype.card ι ^ 2) ^ d
          ≤ (T.card + 1) * q ^ (n + 1) →
        ∃ c ∈ T, ∃ a, (Strat.ask x next).Reaches
          (fun p z => (Hf c).ConsistentAt val p z) a from
      fun F T hT hcard => h _ F rfl T hT hcard
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro F hF T hT hcard
      have hsplit : (T.filter fun c => Generic F x (ctr c)).card
          + (T.filter fun c => ¬ Generic F x (ctr c)).card = T.card :=
        Finset.card_filter_add_card_filter_not (s := T) (fun c => Generic F x (ctr c))
      by_cases hA : q * T.card ≤ (q + 1) * (T.filter fun c => Generic F x (ctr c)).card
      · -- Case A: answer by the better of `z₀` and its complement
        obtain ⟨z, T', hsub, hpts, hhalf⟩ := caseA ctr hinj F x T hT
        obtain ⟨c, hc, a, ha⟩ := ih z n (hnext z) F T' (fun c hc => hT c (hsub hc))
          (by rw [hF]; exact arithA q n _ d _ _ _ hcard hA hhalf)
        exact ⟨c, hsub hc, a,
          .ask (cons_of_max val (Hf c) (ctr c) g (hl c) (hb c) (hS c) x z (hpts c hc)) ha⟩
      · -- Case B: restrict to the fullest tie hyperplane and look at the query again
        obtain ⟨F', T', hsub, hT', hdim, hcount⟩ := caseB ctr F x T hT
        have hbig : T.card + 1 ≤ 2 * (q + 1) * Fintype.card ι ^ 2 * T'.card := by
          have h1 : T.card + 1 ≤ (q + 1) * (T.filter fun c => ¬ Generic F x (ctr c)).card := by
            rw [not_le] at hA
            nlinarith
          calc T.card + 1 ≤ (q + 1) * (T.filter fun c => ¬ Generic F x (ctr c)).card := h1
            _ ≤ (q + 1) * (2 * Fintype.card ι ^ 2 * T'.card) := Nat.mul_le_mul_left _ hcount
            _ = 2 * (q + 1) * Fintype.card ι ^ 2 * T'.card := by ring
        have hne : T'.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          simp at hbig
        have hd' := hdim hne
        rw [hF] at hd'
        obtain ⟨c, hc, a, ha⟩ := ihd _ hd' F' rfl T' hT'
          (arithB _ _ _ d _ _ _ hK hcard hbig hd')
        exact ⟨c, hsub hc, a, ha⟩

end DimLogLower

end SPLP
