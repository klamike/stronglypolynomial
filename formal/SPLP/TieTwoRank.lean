import Mathlib
import SPLP.DimLogAdversary

/-!
# Three tied coordinates cost two degrees of freedom

Preparation for the adversary of `SPLP/TieTwoAdversary.lean`, which tolerates centres whose
farthest coordinates fall into two classes and restricts the set of centres only when three
classes are tied. Everything is relative to a finite set `T` of centres `ctr c`, `c ∈ T` (no
affine subspace is carried along):

* `TieTwo.Cst ctr T i`: coordinate `i` has the same value at all centres of `T`;
* `TieTwo.Rel ctr T i j`: the difference or the sum of the coordinates `i`, `j` is the same at
  all centres of `T`;
* `TieTwo.Lnk ctr T p i j`: the signed distances of the coordinates `i`, `j` to the query `p`
  are equal at all centres of `T`, or opposite at all centres of `T`;
* `TieTwo.Spans ctr T B`: every coordinate that is not constant on `T` is related to a
  coordinate of `B`. The least size of such a `B` is the number of degrees of freedom that the
  relations leave; only upper bounds `B.card ≤ …` are used.

`TieTwo.spans_drop`: let `i`, `j`, `k` be coordinates that are not constant on `T` and pairwise
not linked at `p` on `T`, and let `T' ⊆ T` be a nonempty set of centres on which `i`, `j` and
`i`, `k` are linked at `p` (all of `T'` lies on one tie hyperplane of `i`, `j` and one of `i`,
`k`). Then every spanning set `B` of `T` yields a spanning set of `T'` with two coordinates
fewer.

The statement fails if one of the three coordinates may be constant on `T`, and four pairwise
unlinked coordinates do not give a loss of three (examples in the study's notes, not
formalized).
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieTwo

/-- Coordinate `i` has the same value at all centres of `T`. -/
def Cst (ctr : κ → ι → ℝ) (T : Finset κ) (i : ι) : Prop :=
  ∀ c ∈ T, ∀ c' ∈ T, ctr c i = ctr c' i

/-- The difference of the coordinates `i` and `j` is the same at all centres of `T`, or their
sum is. -/
def Rel (ctr : κ → ι → ℝ) (T : Finset κ) (i j : ι) : Prop :=
  (∀ c ∈ T, ∀ c' ∈ T, ctr c i - ctr c j = ctr c' i - ctr c' j) ∨
    (∀ c ∈ T, ∀ c' ∈ T, ctr c i + ctr c j = ctr c' i + ctr c' j)

/-- Coordinates `i` and `j` are linked at `p` on `T`: their signed distances to `p` are equal
at every centre of `T`, or opposite at every centre of `T`. -/
def Lnk (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (i j : ι) : Prop :=
  (∀ c ∈ T, ctr c i - p i = ctr c j - p j) ∨ (∀ c ∈ T, ctr c i - p i = -(ctr c j - p j))

/-- Every coordinate that is not constant on `T` is related to a coordinate of `B`. -/
def Spans (ctr : κ → ι → ℝ) (T : Finset κ) (B : Finset ι) : Prop :=
  ∀ i, Cst ctr T i ∨ ∃ b ∈ B, Rel ctr T i b

variable {ctr : κ → ι → ℝ} {T T' : Finset κ} {p : ι → ℝ} {i j k : ι}

theorem Cst.mono (h : Cst ctr T i) (hs : T' ⊆ T) : Cst ctr T' i :=
  fun c hc c' hc' => h c (hs hc) c' (hs hc')

theorem Rel.mono (h : Rel ctr T i j) (hs : T' ⊆ T) : Rel ctr T' i j := by
  rcases h with h | h
  · exact Or.inl fun c hc c' hc' => h c (hs hc) c' (hs hc')
  · exact Or.inr fun c hc c' hc' => h c (hs hc) c' (hs hc')

theorem Rel.refl (ctr : κ → ι → ℝ) (T : Finset κ) (i : ι) : Rel ctr T i i :=
  Or.inl fun c _ c' _ => by rw [sub_self, sub_self]

theorem Rel.symm (h : Rel ctr T i j) : Rel ctr T j i := by
  rcases h with h | h
  · exact Or.inl fun c hc c' hc' => by linarith [h c hc c' hc']
  · exact Or.inr fun c hc c' hc' => by linarith [h c hc c' hc']

theorem Rel.trans (h : Rel ctr T i j) (h' : Rel ctr T j k) : Rel ctr T i k := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl fun c hc c' hc' => by linarith [h c hc c' hc', h' c hc c' hc']
  · exact Or.inr fun c hc c' hc' => by linarith [h c hc c' hc', h' c hc c' hc']
  · exact Or.inr fun c hc c' hc' => by linarith [h c hc c' hc', h' c hc c' hc']
  · exact Or.inl fun c hc c' hc' => by linarith [h c hc c' hc', h' c hc c' hc']

/-- A coordinate related to a constant coordinate is constant. -/
theorem Cst.of_rel (h : Rel ctr T i j) (hj : Cst ctr T j) : Cst ctr T i := by
  rcases h with h | h
  · exact fun c hc c' hc' => by linarith [h c hc c' hc', hj c hc c' hc']
  · exact fun c hc c' hc' => by linarith [h c hc c' hc', hj c hc c' hc']

theorem Spans.mono {B : Finset ι} (h : Spans ctr T B) (hs : T' ⊆ T) : Spans ctr T' B := by
  intro i
  rcases h i with h | ⟨b, hb, hr⟩
  · exact Or.inl (h.mono hs)
  · exact Or.inr ⟨b, hb, hr.mono hs⟩

/-- All coordinates span. -/
theorem spans_univ [Fintype ι] (ctr : κ → ι → ℝ) (T : Finset κ) : Spans ctr T Finset.univ :=
  fun i => Or.inr ⟨i, Finset.mem_univ i, Rel.refl ctr T i⟩

theorem Lnk.mono (h : Lnk ctr T p i j) (hs : T' ⊆ T) : Lnk ctr T' p i j := by
  rcases h with h | h
  · exact Or.inl fun c hc => h c (hs hc)
  · exact Or.inr fun c hc => h c (hs hc)

theorem Lnk.refl (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (i : ι) : Lnk ctr T p i i :=
  Or.inl fun _ _ => rfl

theorem Lnk.symm (h : Lnk ctr T p i j) : Lnk ctr T p j i := by
  rcases h with h | h
  · exact Or.inl fun c hc => (h c hc).symm
  · exact Or.inr fun c hc => by linarith [h c hc]

theorem Lnk.trans (h : Lnk ctr T p i j) (h' : Lnk ctr T p j k) : Lnk ctr T p i k := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl fun c hc => by linarith [h c hc, h' c hc]
  · exact Or.inr fun c hc => by linarith [h c hc, h' c hc]
  · exact Or.inr fun c hc => by linarith [h c hc, h' c hc]
  · exact Or.inl fun c hc => by linarith [h c hc, h' c hc]

theorem lnk_equivalence (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) :
    Equivalence (Lnk ctr T p) :=
  ⟨Lnk.refl ctr T p, Lnk.symm, Lnk.trans⟩

/-- Linked coordinates are related. -/
theorem Lnk.rel (h : Lnk ctr T p i j) : Rel ctr T i j := by
  rcases h with h | h
  · exact Or.inl fun c hc c' hc' => by linarith [h c hc, h c' hc']
  · exact Or.inr fun c hc c' hc' => by linarith [h c hc, h c' hc']

/-- A coordinate linked to a constant coordinate is constant. -/
theorem Lnk.cst (h : Lnk ctr T p i j) (hj : Cst ctr T j) : Cst ctr T i :=
  Cst.of_rel h.rel hj

/-- Linked coordinates are equally far from `p` at every centre. -/
theorem Lnk.abs_eq (h : Lnk ctr T p i j) {c : κ} (hc : c ∈ T) :
    |ctr c i - p i| = |ctr c j - p j| := by
  rcases h with h | h
  · rw [h c hc]
  · rw [h c hc, abs_neg]

/-- **A tie inside a class fixes it.** If `i` and `j` are related on `T` but not linked at `p`,
they are constant on every subset of `T` on which they are linked at `p`. -/
theorem cst_of_rel_of_lnk (hrel : Rel ctr T i j) (hn : ¬ Lnk ctr T p i j) (hs : T' ⊆ T)
    (hl : Lnk ctr T' p i j) : Cst ctr T' i := by
  rcases hrel with h | h <;> rcases hl with hl | hl
  · intro c hc c' _
    exact absurd (Or.inl fun d hd => by linarith [h d hd c (hs hc), hl c hc]) hn
  · intro c hc c' hc'
    linarith [h c (hs hc) c' (hs hc'), hl c hc, hl c' hc']
  · intro c hc c' hc'
    linarith [h c (hs hc) c' (hs hc'), hl c hc, hl c' hc']
  · intro c hc c' _
    exact absurd (Or.inr fun d hd => by linarith [h d hd c (hs hc), hl c hc]) hn

/-- Two related coordinates that are not linked at `p` and equally far from `p` at a centre
`c`: the relation and the tie at `c` have opposite signs, and the distance is not zero. -/
theorem rel_pair {c : κ} (hc : c ∈ T) (hrel : Rel ctr T i j) (hn : ¬ Lnk ctr T p i j)
    (habs : |ctr c i - p i| = |ctr c j - p j|) :
    ((∀ c₁ ∈ T, ∀ c₂ ∈ T, ctr c₁ i - ctr c₁ j = ctr c₂ i - ctr c₂ j) ∧
        ctr c i - p i = -(ctr c j - p j) ∧ ctr c i - p i ≠ 0) ∨
      ((∀ c₁ ∈ T, ∀ c₂ ∈ T, ctr c₁ i + ctr c₁ j = ctr c₂ i + ctr c₂ j) ∧
        ctr c i - p i = ctr c j - p j ∧ ctr c i - p i ≠ 0) := by
  rcases hrel with h | h
  · have hne : ctr c i - p i ≠ ctr c j - p j := fun he =>
      hn (Or.inl fun d hd => by linarith [h d hd c hc])
    rcases abs_eq_abs.1 habs with e | e
    · exact absurd e hne
    · exact Or.inl ⟨h, e, fun h0 => hne (by linarith)⟩
  · have hne : ctr c i - p i ≠ -(ctr c j - p j) := fun he =>
      hn (Or.inr fun d hd => by linarith [h d hd c hc])
    rcases abs_eq_abs.1 habs with e | e
    · exact Or.inr ⟨h, e, fun h0 => hne (by linarith)⟩
    · exact absurd e hne

/-- **No three ties inside a class.** Three pairwise related coordinates that are pairwise not
linked at `p` cannot be equally far from `p` at a centre of `T`, unless they are constant. -/
theorem no_triple {c : κ} (hc : c ∈ T) (hci : ¬ Cst ctr T i)
    (rij : Rel ctr T i j) (rik : Rel ctr T i k) (rjk : Rel ctr T j k)
    (nij : ¬ Lnk ctr T p i j) (nik : ¬ Lnk ctr T p i k) (njk : ¬ Lnk ctr T p j k)
    (e1 : |ctr c i - p i| = |ctr c j - p j|) (e2 : |ctr c i - p i| = |ctr c k - p k|) :
    False := by
  rcases rel_pair hc rij nij e1 with ⟨a1, b1, n1⟩ | ⟨a1, b1, n1⟩ <;>
  rcases rel_pair hc rik nik e2 with ⟨a2, b2, -⟩ | ⟨a2, b2, -⟩ <;>
  rcases rel_pair hc rjk njk (e1.symm.trans e2) with ⟨a3, b3, -⟩ | ⟨a3, b3, -⟩ <;>
  first
    | exact n1 (by linarith)
    | exact hci fun c₁ h₁ c₂ h₂ => by
        linarith [a1 c₁ h₁ c₂ h₂, a2 c₁ h₁ c₂ h₂, a3 c₁ h₁ c₂ h₂]

section

variable [DecidableEq ι]

/-- Two spanning coordinates that became constant can be removed. -/
theorem spans_erase_cst {B : Finset ι} {b₁ b₂ : ι} (hs : T' ⊆ T) (hB : Spans ctr T B)
    (h1 : b₁ ∈ B) (h2 : b₂ ∈ B) (hne : b₁ ≠ b₂) (c1 : Cst ctr T' b₁) (c2 : Cst ctr T' b₂) :
    ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 2 ≤ B.card := by
  refine ⟨(B.erase b₁).erase b₂, fun x => ?_, ?_⟩
  · rcases hB x with h | ⟨b, hb, hr⟩
    · exact Or.inl (h.mono hs)
    · by_cases e1 : b = b₁
      · subst e1
        exact Or.inl (Cst.of_rel (hr.mono hs) c1)
      · by_cases e2 : b = b₂
        · subst e2
          exact Or.inl (Cst.of_rel (hr.mono hs) c2)
        · exact Or.inr ⟨b, Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hb⟩⟩, hr.mono hs⟩
  · have hb2 : b₂ ∈ B.erase b₁ := Finset.mem_erase.2 ⟨hne.symm, h2⟩
    have hc2 : 1 < B.card := Finset.one_lt_card.2 ⟨b₁, h1, b₂, h2, hne⟩
    rw [Finset.card_erase_of_mem hb2, Finset.card_erase_of_mem h1]
    omega

/-- Three spanning coordinates whose classes merged: two of them can be removed. -/
theorem spans_erase_merge {B : Finset ι} {b₁ b₂ b₃ : ι} (hs : T' ⊆ T) (hB : Spans ctr T B)
    (h1 : b₁ ∈ B) (h2 : b₂ ∈ B) (h3 : b₃ ∈ B) (n12 : b₁ ≠ b₂) (n13 : b₁ ≠ b₃) (n23 : b₂ ≠ b₃)
    (r2 : Rel ctr T' b₂ b₁) (r3 : Rel ctr T' b₃ b₁) :
    ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 2 ≤ B.card := by
  have hm1 : b₁ ∈ (B.erase b₂).erase b₃ :=
    Finset.mem_erase.2 ⟨n13, Finset.mem_erase.2 ⟨n12, h1⟩⟩
  refine ⟨(B.erase b₂).erase b₃, fun x => ?_, ?_⟩
  · rcases hB x with h | ⟨b, hb, hr⟩
    · exact Or.inl (h.mono hs)
    · by_cases e2 : b = b₂
      · subst e2
        exact Or.inr ⟨b₁, hm1, (hr.mono hs).trans r2⟩
      · by_cases e3 : b = b₃
        · subst e3
          exact Or.inr ⟨b₁, hm1, (hr.mono hs).trans r3⟩
        · exact Or.inr ⟨b, Finset.mem_erase.2 ⟨e3, Finset.mem_erase.2 ⟨e2, hb⟩⟩, hr.mono hs⟩
  · have hb3 : b₃ ∈ B.erase b₂ := Finset.mem_erase.2 ⟨n23.symm, h3⟩
    have hc2 : 1 < B.card := Finset.one_lt_card.2 ⟨b₂, h2, b₃, h3, n23⟩
    rw [Finset.card_erase_of_mem hb3, Finset.card_erase_of_mem h2]
    omega

/-- **Three tied classes cost two spanning coordinates.** Let `i`, `j`, `k` be coordinates that
are not constant on `T` and pairwise not linked at `p` on `T`, and let `T' ⊆ T` be nonempty
with `i`, `j` linked and `i`, `k` linked at `p` on `T'`. Then every spanning set of `T` yields a
spanning set of `T'` with at least two coordinates fewer. -/
theorem spans_drop (hs : T' ⊆ T) (hne : T'.Nonempty)
    (hci : ¬ Cst ctr T i) (hcj : ¬ Cst ctr T j) (hck : ¬ Cst ctr T k)
    (nij : ¬ Lnk ctr T p i j) (nik : ¬ Lnk ctr T p i k) (njk : ¬ Lnk ctr T p j k)
    (lij : Lnk ctr T' p i j) (lik : Lnk ctr T' p i k) (B : Finset ι) (hB : Spans ctr T B) :
    ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 2 ≤ B.card := by
  obtain ⟨bi, hbi, ri⟩ := (hB i).resolve_left hci
  obtain ⟨bj, hbj, rj⟩ := (hB j).resolve_left hcj
  obtain ⟨bk, hbk, rk⟩ := (hB k).resolve_left hck
  have ljk : Lnk ctr T' p j k := lij.symm.trans lik
  by_cases hR : Rel ctr T i j ∨ Rel ctr T i k ∨ Rel ctr T j k
  · -- a tie inside a class: all three coordinates are constant on `T'`
    have hall : Cst ctr T' i ∧ Cst ctr T' j ∧ Cst ctr T' k := by
      rcases hR with h | h | h
      · have ci := cst_of_rel_of_lnk h nij hs lij
        exact ⟨ci, lij.symm.cst ci, lik.symm.cst ci⟩
      · have ci := cst_of_rel_of_lnk h nik hs lik
        exact ⟨ci, lij.symm.cst ci, lik.symm.cst ci⟩
      · have cj := cst_of_rel_of_lnk h njk hs ljk
        have ci := lij.cst cj
        exact ⟨ci, cj, lik.symm.cst ci⟩
    have cbi : Cst ctr T' bi := Cst.of_rel (ri.mono hs).symm hall.1
    have cbj : Cst ctr T' bj := Cst.of_rel (rj.mono hs).symm hall.2.1
    have cbk : Cst ctr T' bk := Cst.of_rel (rk.mono hs).symm hall.2.2
    by_cases e : bi = bj
    · by_cases e' : bi = bk
      · exfalso
        obtain ⟨c, hc⟩ := hne
        have rij : Rel ctr T i j := ri.trans (e ▸ rj.symm)
        have rik : Rel ctr T i k := ri.trans (e' ▸ rk.symm)
        exact no_triple (hs hc) hci rij rik (rij.symm.trans rik) nij nik njk
          (lij.abs_eq hc) (lik.abs_eq hc)
      · exact spans_erase_cst hs hB hbi hbk e' cbi cbk
    · exact spans_erase_cst hs hB hbi hbj e cbi cbj
  · -- three different classes merge into one
    have hR1 : ¬ Rel ctr T i j := fun h => hR (Or.inl h)
    have hR2 : ¬ Rel ctr T i k := fun h => hR (Or.inr (Or.inl h))
    have hR3 : ¬ Rel ctr T j k := fun h => hR (Or.inr (Or.inr h))
    have n12 : bi ≠ bj := fun e => hR1 (ri.trans (e ▸ rj.symm))
    have n13 : bi ≠ bk := fun e => hR2 (ri.trans (e ▸ rk.symm))
    have n23 : bj ≠ bk := fun e => hR3 (rj.trans (e ▸ rk.symm))
    refine spans_erase_merge hs hB hbi hbj hbk n12 n13 n23 ?_ ?_
    · exact ((rj.mono hs).symm.trans lij.rel.symm).trans (ri.mono hs)
    · exact ((rk.mono hs).symm.trans lik.rel.symm).trans (ri.mono hs)

end

end TieTwo

end SPLP
