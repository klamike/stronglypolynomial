import Mathlib
import SPLP.TupleCount

/-!
# The weight of the experts on `k` slots of a hypothesis after one answer

Experts as in the library's market: tuples (with repetition) of `k` slots with the true
demands of a hypothesis and threshold `0`, updated by `w ↦ w (1 + η · gain)`.

* `chargedRight_iff_of_sep`: for a hypothesis whose top slot `s₀` is labelled right and whose
  wrongly labelled slots all have larger surplus than the rightly labelled slots other than
  `s₀`: a nonempty set of slots is charged rightly iff it contains `s₀` or all its slots are
  labelled right.
* `tupleHyp_gain`: for the instance `tupleHyp M` of `SPLP/TupleCount.lean` (`N = M + 1`
  coordinates, query `0`, answer "all labels `+`", which it agrees with), the gain of the
  expert on the tuple `tup` is `-1` if no entry is the top slot `(0, +)` and some entry is a
  `-` slot, and `1` otherwise.
* `tuple_mass`: **labels at the query.** The sum of `1 + η · gain` over all `(2N)^(k+1)` tuples
  of `k + 1` slots is `(2N)^(k+1) + η ((2N)^(k+1) - 2 ((2N-1)^(k+1) - (N-1)^(k+1)))`.
* `tuple_mass_pairs_two`: for pairs and `N = 2` it is `16`: the weight of the experts aligned
  with the hypothesis is exactly unchanged, for every `η`. `tuple_mass_pairs_three`: for pairs
  and `N = 3` it is `36 - 6 η`: with equal weights the aligned weight is multiplied by
  `1 - η / 6`.
* `pair_rank_two_gain`: **feedback right on the two largest slots**, same hypothesis for
  `N = 2`, equal weights `1/16` on the 16 pairs: after the update the aligned weight is at
  least `1 + η / 2` (an instance of `attached_mass_heavy`).

One hypothesis, one query and one answer in each statement; no statement about a run.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

variable {ι V : Type*}

/-- **Which sets are charged rightly.** Let `s₀` be the slot of strictly largest surplus, let it
carry its own sign in `z`, and let every slot that does not carry its own sign have larger
surplus than every slot other than `s₀` that does. Then a nonempty set of slots is charged
rightly iff it contains `s₀` or all its slots carry their own sign. -/
theorem chargedRight_iff_of_sep (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (z : ι → Bool)
    (s₀ : Slot ι) (htop : ∀ u, u ≠ s₀ → H.surplus val p u < H.surplus val p s₀)
    (hz₀ : z s₀.1 = s₀.2)
    (hsep : ∀ u w : Slot ι, u ≠ s₀ → z u.1 = u.2 → z w.1 ≠ w.2 →
      H.surplus val p u < H.surplus val p w)
    (T : Finset (Slot ι)) (hT : T.Nonempty) :
    ChargedRight val H p z T ↔ s₀ ∈ T ∨ ∀ u ∈ T, z u.1 = u.2 := by
  classical
  constructor
  · intro hc
    by_cases hs : s₀ ∈ T
    · exact Or.inl hs
    · right
      obtain ⟨s, hsT, hmax⟩ := Finset.exists_max_image T (fun u => H.surplus val p u) hT
      have hsr : z s.1 = s.2 := hc s hsT hmax
      have hs₀ : s ≠ s₀ := fun h => hs (h ▸ hsT)
      intro u hu
      by_contra hw
      exact absurd (hmax u hu) (not_le.2 (hsep s u hs₀ hsr hw))
  · rintro (hs | hall) s hsT hmax
    · by_cases hs₀ : s = s₀
      · rw [hs₀]
        exact hz₀
      · exact absurd (hmax s₀ hs) (not_le.2 (htop s hs₀))
    · exact hall s hsT

/-! ### The instance `tupleHyp M` -/

section Instance

variable (M k D l : ℕ) (hist : ℕ → Fin (M + 1) → ℝ)

open Classical in
/-- **The gain of a tuple of slots of `tupleHyp M`** under the labels "all `+`" at the origin:
`-1` if no entry is the top slot `(0, +)` and some entry is a `-` slot, `1` otherwise. -/
theorem tupleHyp_gain (tup : Fin (k + 1) → Slot (Fin (M + 1))) :
    gain (intVal (2 * (M + 1))) l hist (fun _ => (0 : ℝ)) (fun _ => true)
        (trueExp (D := D) (tupleHyp M) tup none)
      = if (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false then -1 else 1 := by
  have hpos : ∃ q, 0 < (tupleHyp M).surplus (intVal (2 * (M + 1))) (fun _ => (0 : ℝ)) (tup q) :=
    ⟨0, tupleHyp_surplus_pos M _⟩
  have hiff := chargedRight_iff_of_sep (intVal (2 * (M + 1))) (tupleHyp M) (fun _ => (0 : ℝ))
    (fun _ => true) (0, true)
    (fun u hu => by
      rw [tupleHyp_surplus, tupleHyp_surplus]
      exact_mod_cast tupleDem_top M u hu) rfl
    (fun u w hu hur hw => by
      rw [tupleHyp_surplus, tupleHyp_surplus]
      have hw' : w.2 = false := by
        cases hd : w.2
        · rfl
        · exact absurd hd.symm hw
      exact_mod_cast tupleDem_sep M u w hu hur.symm hw')
    (Finset.univ.image tup) ⟨tup 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  split_ifs with hw
  · refine gain_trueExp_none_eq_neg_one tup _ _ hpos (fun hc => ?_)
    obtain ⟨hno, q, hq⟩ := hw
    rcases hiff.1 hc with h | h
    · obtain ⟨q', -, hq'⟩ := Finset.mem_image.1 h
      exact hno q' hq'
    · have := h (tup q) (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩)
      rw [hq] at this
      exact absurd this (by decide)
  · refine (gain_trueExp_none_iff tup _ _ hpos).2 (hiff.2 ?_)
    by_cases hno : ∀ q, tup q ≠ (0, true)
    · right
      intro u hu
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hu
      by_contra hne
      refine hw ⟨hno, q, ?_⟩
      cases hd : (tup q).2
      · rfl
      · exact absurd hd.symm hne
    · left
      push Not at hno
      obtain ⟨q, hq⟩ := hno
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq⟩

open Classical in
/-- The number of tuples that lose: `(2N - 1)^(k+1) - (N - 1)^(k+1)` with `N = M + 1`. -/
theorem card_losing_tuples :
    (Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
      (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false)).card
      = (2 * M + 1) ^ (k + 1) - M ^ (k + 1) := by
  set A : Finset (Slot (Fin (M + 1))) := Finset.univ.erase (0, true) with hA
  set L : Finset (Slot (Fin (M + 1))) :=
    (Finset.univ.filter (fun s : Slot (Fin (M + 1)) =>
      (fun _ : Fin (M + 1) => true) s.1 = s.2)).erase (0, true) with hL
  have hLA : L ⊆ A := fun s hs =>
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hs).1, Finset.mem_univ _⟩
  have hcA : A.card = 2 * M + 1 := by
    rw [hA, Finset.card_erase_of_mem (Finset.mem_univ _), card_slots, Fintype.card_fin]
    omega
  have hcL : L.card = M := by
    rw [hL, Finset.card_erase_of_mem (by simp),
      card_right_slots (fun _ : Fin (M + 1) => true), Fintype.card_fin]
    omega
  have e : Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
      (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false)
      = Fintype.piFinset (fun _ : Fin (k + 1) => A) \ Fintype.piFinset (fun _ : Fin (k + 1) => L) := by
    ext tup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Fintype.mem_piFinset, hA, hL, Finset.mem_erase, Finset.mem_filter, and_true]
    constructor
    · rintro ⟨hno, q, hq⟩
      refine ⟨hno, fun hall => ?_⟩
      have := (hall q).2
      rw [hq] at this
      exact absurd this (by decide)
    · rintro ⟨hno, hnot⟩
      refine ⟨hno, ?_⟩
      by_contra hcon
      push Not at hcon
      refine hnot (fun q => ⟨hno q, ?_⟩)
      cases hd : (tup q).2
      · exact absurd hd (hcon q)
      · rfl
  rw [e, Finset.card_sdiff_of_subset (Fintype.piFinset_subset _ _ (fun _ => hLA)),
    Fintype.card_piFinset_const, Fintype.card_piFinset_const, hcA, hcL]

/-- **Labels at the query: the weight of the experts on `k + 1` slots.** For `tupleHyp M`
(`N = M + 1` coordinates), the query `0` and the answer "all labels `+`" taken as feedback,
the sum of `1 + η · gain` over all tuples of `k + 1` slots is
`(2N)^(k+1) + η ((2N)^(k+1) - 2 ((2N - 1)^(k+1) - (N - 1)^(k+1)))`. -/
theorem tuple_mass (η : ℝ) :
    ∑ tup : Fin (k + 1) → Slot (Fin (M + 1)),
        (1 + η * gain (intVal (2 * (M + 1))) l hist (fun _ => (0 : ℝ)) (fun _ => true)
          (trueExp (D := D) (tupleHyp M) tup none))
      = (2 * ((M : ℝ) + 1)) ^ (k + 1) + η * ((2 * ((M : ℝ) + 1)) ^ (k + 1)
          - 2 * ((2 * (M : ℝ) + 1) ^ (k + 1) - (M : ℝ) ^ (k + 1))) := by
  classical
  simp only [tupleHyp_gain]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hall : (Finset.univ : Finset (Fin (k + 1) → Slot (Fin (M + 1)))).card
      = (2 * (M + 1)) ^ (k + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hlose := card_losing_tuples M k
  have hle : M ^ (k + 1) ≤ (2 * M + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1) → Slot (Fin (M + 1)))))
    (fun tup => (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false)
  rw [hall] at hsplit
  have h1 : ((Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
      (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false)).card : ℝ)
      = (2 * (M : ℝ) + 1) ^ (k + 1) - (M : ℝ) ^ (k + 1) := by
    rw [hlose, Nat.cast_sub hle]
    push_cast
    ring
  have h2 : ((Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
      ¬ ((∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false))).card : ℝ)
      = (2 * ((M : ℝ) + 1)) ^ (k + 1) - ((2 * (M : ℝ) + 1) ^ (k + 1) - (M : ℝ) ^ (k + 1)) := by
    rw [← h1]
    have : ((Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
        (∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false)).card : ℝ)
        + ((Finset.univ.filter (fun tup : Fin (k + 1) → Slot (Fin (M + 1)) =>
        ¬ ((∀ q, tup q ≠ (0, true)) ∧ ∃ q, (tup q).2 = false))).card : ℝ)
        = (2 * ((M : ℝ) + 1)) ^ (k + 1) := by
      exact_mod_cast hsplit
    linarith
  have h3 : ((Finset.univ : Finset (Fin (k + 1) → Slot (Fin (M + 1)))).card : ℝ)
      = (2 * ((M : ℝ) + 1)) ^ (k + 1) := by
    rw [hall]
    push_cast
    ring
  rw [h1, h2, h3]
  ring

end Instance

/-- **Pairs, two coordinates, labels at the query: no gain.** The sum of `1 + η · gain` over
the 16 pairs of slots of `tupleHyp 1` is `16` for every `η`: the weight of the experts aligned
with the hypothesis is exactly unchanged by an answer it agrees with. -/
theorem tuple_mass_pairs_two (D l : ℕ) (hist : ℕ → Fin 2 → ℝ) (η : ℝ) :
    ∑ tup : Fin 2 → Slot (Fin 2),
        (1 + η * gain (intVal (2 * (1 + 1))) l hist (fun _ => (0 : ℝ)) (fun _ => true)
          (trueExp (D := D) (tupleHyp 1) tup none)) = 16 := by
  have h := tuple_mass 1 1 D l hist η
  rw [h]
  norm_num

/-- **Pairs, three coordinates, labels at the query: a loss.** The sum of `1 + η · gain` over
the 36 pairs of slots of `tupleHyp 2` is `36 - 6 η`. -/
theorem tuple_mass_pairs_three (D l : ℕ) (hist : ℕ → Fin 3 → ℝ) (η : ℝ) :
    ∑ tup : Fin 2 → Slot (Fin 3),
        (1 + η * gain (intVal (2 * (2 + 1))) l hist (fun _ => (0 : ℝ)) (fun _ => true)
          (trueExp (D := D) (tupleHyp 2) tup none)) = 36 - 6 * η := by
  have h := tuple_mass 2 1 D l hist η
  rw [h]
  norm_num
  ring

/-- **Pairs, two coordinates, feedback right on the two largest slots: a gain.** The two
largest slots of `tupleHyp 1` at the origin are `(0, +)` and `(1, -)`. Under any feedback `v`
with `v 0 = +` and `v 1 = -`, and equal weights `1/4 · 1/4` on the 16 pairs, the weight of the
aligned experts after the update `w ↦ w (1 + η · gain)` is at least `1 + η / 2`. -/
theorem pair_rank_two_gain (D l : ℕ) (hist : ℕ → Fin 2 → ℝ) (v : Fin 2 → Bool)
    (h0 : v 0 = true) (h1 : v 1 = false) (η : ℝ) (hη : 0 ≤ η) :
    1 + η / 2 ≤ ∑ tup : Fin 2 → Slot (Fin 2), (∏ _q : Fin 2, (1 / 4 : ℝ))
        * (1 + η * gain (intVal (2 * (1 + 1))) l hist (fun _ => (0 : ℝ)) v
            (trueExp (D := D) (tupleHyp 1) tup none)) := by
  have hsur : ∀ s : Slot (Fin 2),
      (tupleHyp 1).surplus (intVal (2 * (1 + 1))) (fun _ => (0 : ℝ)) s = (tupleDem 1 s : ℝ) :=
    tupleHyp_surplus 1
  have key := attached_mass_heavy (k := 2) (D := D) (val := intVal (2 * (1 + 1)))
    (H := tupleHyp 1) (l := l) (hist := hist) (d₀ := none) (t := 0)
    (fun tup => thr_trueExp_none _ _ _ _ tup) (fun _ => (0 : ℝ)) v 3 (by norm_num)
    (by
      rintro ⟨i, c⟩ - hs
      rw [hsur] at hs
      fin_cases i <;> cases c <;> simp [tupleDem] at hs ⊢ <;>
        first | exact h0 | exact h1 | (norm_num at hs))
    (fun _ => (1 / 4 : ℝ)) (fun _ => by norm_num)
    (fun s hs => absurd (Finset.mem_univ s) hs)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      norm_num)
    (1 / 2)
    (by
      simp only [hsur]
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, tupleDem]
      norm_num)
    η hη
  have e : 1 - η + 2 * η * (1 - (1 - 1 / 2 : ℝ) ^ 2) = 1 + η / 2 := by ring
  rw [e] at key
  exact key

end SPLP
