import Mathlib
import SPLP.TieTwoRank

/-!
# Ties inside a class and ties between `r + 1` classes

Preparation for the adversary of `SPLP/TieManyAdversary.lean`, which tolerates centres whose
farthest coordinates fall into `r` classes. The relations `TieTwo.Cst`, `TieTwo.Rel`,
`TieTwo.Lnk` and the spanning sets `TieTwo.Spans` are those of `SPLP/TieTwoRank.lean`, relative
to a finite set `T` of centres and a query `p`.

* `TieMany.cst_doubled`: let `c`, `c'` be centres of `T`, each with two farthest coordinates
  that are related to the coordinate `b` and not linked at `p`. Then `c` and `c'` have the same
  coordinate `b`. (On the class of `b` every distance to `p` is `|c_b - α|` for a constant `α`
  of the coordinate; the farthest are the two extreme values of `α`, and they are tied only at
  their midpoint.) So restricting to the centres with such a tie in the class of `b` makes the
  class constant, and there are only as many such restrictions as classes:
  `TieMany.spans_erase_one`.
* `TieMany.spans_drop_tuple`: `r + 1` coordinates that are not constant on `T` and pairwise
  not related on `T`, all related to the first one on `T' ⊆ T`: every spanning set of `T` yields
  a spanning set of `T'` with `r` coordinates fewer.
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieMany

open DimLogLower TieTwo

variable {ctr : κ → ι → ℝ} {T T' : Finset κ} {p : ι → ℝ}

/-- A coordinate `x` related to `b`: its signed distance to `p` is `c_b - α` at every centre,
or `-(c_b - α)` at every centre, for a constant `α`. -/
theorem rel_param {b x : ι} {c₀ : κ} (hc₀ : c₀ ∈ T) (h : Rel ctr T x b) (p : ι → ℝ) :
    ∃ α : ℝ, (∀ c ∈ T, ctr c x - p x = ctr c b - α) ∨
      (∀ c ∈ T, ctr c x - p x = -(ctr c b - α)) := by
  rcases h with h | h
  · exact ⟨p x - (ctr c₀ x - ctr c₀ b), Or.inl fun c hc => by linarith [h c hc c₀ hc₀]⟩
  · exact ⟨ctr c₀ x + ctr c₀ b - p x, Or.inr fun c hc => by linarith [h c hc c₀ hc₀]⟩

theorem abs_of_param {b x : ι} {α : ℝ}
    (h : (∀ c ∈ T, ctr c x - p x = ctr c b - α) ∨ (∀ c ∈ T, ctr c x - p x = -(ctr c b - α)))
    {c : κ} (hc : c ∈ T) : |ctr c x - p x| = |ctr c b - α| := by
  rcases h with h | h
  · rw [h c hc]
  · rw [h c hc, abs_neg]

/-- If `|w - a'| ≤ |a|` and `|w + a'| ≤ |a|` then `|w| + |a'| ≤ |a|`. -/
theorem abs_add_abs_le (w a a' : ℝ) (h1 : |w - a'| ≤ |a|) (h2 : |w + a'| ≤ |a|) :
    |w| + |a'| ≤ |a| := by
  have h3 := le_abs_self (w - a')
  have h4 := neg_abs_le (w - a')
  have h5 := le_abs_self (w + a')
  have h6 := neg_abs_le (w + a')
  rcases abs_cases w with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases a' with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rw [e, e'] <;> linarith

/-- **A tie inside a class determines the class.** Two centres `c`, `c'` of `T`, each with two
farthest coordinates that are related to `b` and not linked at `p`, have the same coordinate
`b`. -/
theorem cst_doubled {b i j i' j' : ι} {c c' : κ} (hc : c ∈ T) (hc' : c' ∈ T)
    (ri : Rel ctr T i b) (rj : Rel ctr T j b) (ri' : Rel ctr T i' b) (rj' : Rel ctr T j' b)
    (nij : ¬ Lnk ctr T p i j) (nij' : ¬ Lnk ctr T p i' j')
    (hi : IsMax (ctr c) p i) (hj : IsMax (ctr c) p j)
    (hi' : IsMax (ctr c') p i') (hj' : IsMax (ctr c') p j') : ctr c b = ctr c' b := by
  obtain ⟨αi, hαi⟩ := rel_param hc ri p
  obtain ⟨αj, hαj⟩ := rel_param hc rj p
  obtain ⟨αi', hαi'⟩ := rel_param hc ri' p
  obtain ⟨αj', hαj'⟩ := rel_param hc rj' p
  -- coordinates with the same constant are linked
  have hne : ∀ {x y : ι} {α β : ℝ},
      ((∀ c ∈ T, ctr c x - p x = ctr c b - α) ∨ (∀ c ∈ T, ctr c x - p x = -(ctr c b - α))) →
      ((∀ c ∈ T, ctr c y - p y = ctr c b - β) ∨ (∀ c ∈ T, ctr c y - p y = -(ctr c b - β))) →
      ¬ Lnk ctr T p x y → α ≠ β := by
    intro x y α β hx hy hn he
    subst he
    apply hn
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2
    · exact Or.inl fun d hd => by rw [h1 d hd, h2 d hd]
    · exact Or.inr fun d hd => by rw [h1 d hd, h2 d hd, neg_neg]
    · exact Or.inr fun d hd => by rw [h1 d hd, h2 d hd]
    · exact Or.inl fun d hd => by rw [h1 d hd, h2 d hd]
  have n1 : αi ≠ αj := hne hαi hαj nij
  have n2 : αi' ≠ αj' := hne hαi' hαj' nij'
  -- each centre sits at the midpoint of its two constants
  have e1 : |ctr c b - αi| = |ctr c b - αj| := by
    rw [← abs_of_param hαi hc, ← abs_of_param hαj hc]
    exact le_antisymm (hj i) (hi j)
  have e2 : |ctr c' b - αi'| = |ctr c' b - αj'| := by
    rw [← abs_of_param hαi' hc', ← abs_of_param hαj' hc']
    exact le_antisymm (hj' i') (hi' j')
  have m1 : 2 * ctr c b = αi + αj := by
    rcases abs_eq_abs.1 e1 with h | h
    · exact absurd (by linarith) n1
    · linarith
  have m2 : 2 * ctr c' b = αi' + αj' := by
    rcases abs_eq_abs.1 e2 with h | h
    · exact absurd (by linarith) n2
    · linarith
  -- the constants of one centre are not farther from the other centre than its own
  have f1 : |ctr c b - αi'| ≤ |ctr c b - αi| := by
    rw [← abs_of_param hαi' hc, ← abs_of_param hαi hc]
    exact hi i'
  have f2 : |ctr c b - αj'| ≤ |ctr c b - αi| := by
    rw [← abs_of_param hαj' hc, ← abs_of_param hαi hc]
    exact hi j'
  have g1 : |ctr c' b - αi| ≤ |ctr c' b - αi'| := by
    rw [← abs_of_param hαi hc', ← abs_of_param hαi' hc']
    exact hi' i
  have g2 : |ctr c' b - αj| ≤ |ctr c' b - αi'| := by
    rw [← abs_of_param hαj hc', ← abs_of_param hαi' hc']
    exact hi' j
  -- with `w = c_b - c'_b`, `a = αi - c_b`, `a' = αi' - c'_b`
  have k1 : |ctr c b - ctr c' b| + |αi' - ctr c' b| ≤ |αi - ctr c b| := by
    refine abs_add_abs_le _ _ _ ?_ ?_
    · rw [abs_sub_comm αi (ctr c b)]
      have : ctr c b - ctr c' b - (αi' - ctr c' b) = ctr c b - αi' := by ring
      rw [this]
      exact f1
    · rw [abs_sub_comm αi (ctr c b)]
      have : ctr c b - ctr c' b + (αi' - ctr c' b) = ctr c b - αj' := by linarith
      rw [this]
      exact f2
  have k2 : |ctr c' b - ctr c b| + |αi - ctr c b| ≤ |αi' - ctr c' b| := by
    refine abs_add_abs_le _ _ _ ?_ ?_
    · rw [abs_sub_comm αi' (ctr c' b)]
      have : ctr c' b - ctr c b - (αi - ctr c b) = ctr c' b - αi := by ring
      rw [this]
      exact g1
    · rw [abs_sub_comm αi' (ctr c' b)]
      have : ctr c' b - ctr c b + (αi - ctr c b) = ctr c' b - αj := by linarith
      rw [this]
      exact g2
  have k3 : |ctr c b - ctr c' b| = |ctr c' b - ctr c b| := abs_sub_comm _ _
  have k4 : |ctr c b - ctr c' b| = 0 :=
    le_antisymm (by linarith) (abs_nonneg _)
  have := abs_eq_zero.1 k4
  linarith

section

variable [DecidableEq ι]

/-- A spanning coordinate that became constant can be removed. -/
theorem spans_erase_one {B : Finset ι} {b : ι} (hs : T' ⊆ T) (hB : Spans ctr T B)
    (h1 : b ∈ B) (c1 : Cst ctr T' b) :
    ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 1 ≤ B.card := by
  refine ⟨B.erase b, fun x => ?_, ?_⟩
  · rcases hB x with h | ⟨b', hb', hr⟩
    · exact Or.inl (h.mono hs)
    · by_cases e1 : b' = b
      · subst e1
        exact Or.inl (Cst.of_rel (hr.mono hs) c1)
      · exact Or.inr ⟨b', Finset.mem_erase.2 ⟨e1, hb'⟩, hr.mono hs⟩
  · have hc : 0 < B.card := Finset.card_pos.2 ⟨b, h1⟩
    rw [Finset.card_erase_of_mem h1]
    omega

/-- **`r + 1` tied classes cost `r` spanning coordinates.** Let `t 0, …, t r` be coordinates
that are not constant on `T` and pairwise not related on `T`, and let all of them be related to
`t 0` on `T' ⊆ T`. Then every spanning set of `T` yields a spanning set of `T'` with at least
`r` coordinates fewer. -/
theorem spans_drop_tuple {r : ℕ} (hs : T' ⊆ T) (t : Fin (r + 1) → ι)
    (hnc : ∀ m, ¬ Cst ctr T (t m)) (hnr : ∀ m m', m ≠ m' → ¬ Rel ctr T (t m) (t m'))
    (hl : ∀ m, Rel ctr T' (t m) (t 0)) (B : Finset ι) (hB : Spans ctr T B) :
    ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + r ≤ B.card := by
  choose b hb using fun m => (hB (t m)).resolve_left (hnc m)
  have hinj : Function.Injective b := by
    intro m m' e
    by_contra hne
    exact hnr m m' hne ((hb m).2.trans (e ▸ (hb m').2.symm))
  set S := (Finset.univ.erase (0 : Fin (r + 1))).image b with hS
  have hScard : S.card = r := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSB : S ⊆ B := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hb m).1
  have h0 : b 0 ∈ B \ S := by
    refine Finset.mem_sdiff.2 ⟨(hb 0).1, fun hx => ?_⟩
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_erase.1 hm).1 (hinj e)
  refine ⟨B \ S, fun x => ?_, ?_⟩
  · rcases hB x with h | ⟨b', hb', hr⟩
    · exact Or.inl (h.mono hs)
    · by_cases hx : b' ∈ S
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
        refine Or.inr ⟨b 0, h0, ?_⟩
        exact (((hr.mono hs).trans ((hb m).2.mono hs).symm).trans (hl m)).trans
          ((hb 0).2.mono hs)
      · exact Or.inr ⟨b', Finset.mem_sdiff.2 ⟨hb', hx⟩, hr.mono hs⟩
  · have h1 := Finset.card_sdiff_add_card_eq_card hSB
    omega

end

end TieMany

end SPLP
