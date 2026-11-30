import Mathlib
import SPLP.ChildFeedback
import SPLP.HybridSearch

/-!
# How many `k`-subsets of the slots of a hypothesis one answer charges rightly

Feedback taken from the labels at the query itself. A hypothesis `H` with all `2N` slots, a
query point `p` and a label vector `z` that `H` agrees with. A set `T` of slots of `H` (the
slots of an expert attached to `H`, threshold `0`) is *charged rightly* when every slot of
largest surplus in `T` carries its own sign in `z` (`ChargedRight`).

* `gain_trueExp_none_iff`: this is the library's market. For the expert `trueExp H tup none`
  (true demands of `H` on the slots `tup`, threshold `0`), when some slot of the tuple has
  positive surplus at `y`: its gain under the feedback `v` is `1` exactly when the set of its
  slots is charged rightly, and `-1` otherwise (`gain_trueExp_none_eq_neg_one`).
* `charged_card_ge`: **the lower bound.** If `H` has a slot `s₀` of strictly largest surplus,
  that surplus is positive and `H` agrees with `z`, then at least
  `C(2N - 1, k) + C(N - 1, k + 1)` of the `C(2N, k + 1)` sets of `k + 1` slots are charged
  rightly: those that contain `s₀`, and those made of rightly labelled slots other than `s₀`.
* `charged_card_eq`: **equality** when every wrongly labelled slot has larger surplus than
  every rightly labelled slot other than `s₀`.
* `tupleHyp`, `tuple_count_exact`: an explicit instance of equality for every `N ≥ 1` and
  every `k`: integer demands in `[-2N, 2N]`, the query `0`, all labels `+`. The hypothesis is
  infeasible, agrees with the answer, and all its surpluses are positive and distinct
  (`tupleHyp_infeasible`, `tupleHyp_consistent`, `tupleHyp_surplus_pos`,
  `tupleHyp_surplus_injective`).
* `tuple_count_half_iff`: for `1 ≤ k + 1 ≤ 2N` the count `C(2N - 1, k) + C(N - 1, k + 1)` is
  more than half of `C(2N, k + 1)` exactly when `k + 1 ≥ N + 1`.

So with equal weights on the sets of `k` slots of a hypothesis and feedback from the labels
at the query, the adversary can make at least half of them lose at one answer whenever
`k ≤ N`. Nothing here is a statement about a whole run of a market.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

variable {ι V : Type*}

/-- The set `T` of slots of `H` is charged rightly by the labels `z` at `p`: every slot of
largest surplus in `T` carries its own sign in `z`. -/
def ChargedRight (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (z : ι → Bool) (T : Finset (Slot ι)) :
    Prop :=
  ∀ s ∈ T, (∀ u ∈ T, H.surplus val p u ≤ H.surplus val p s) → z s.1 = s.2

/-! ### The library's market charges this way -/

section Gain

variable {k D : ℕ} [Fintype ι] [DecidableEq ι]
variable {val : V → ℝ} {H : Hyp ι V} {l : ℕ} {hist : ℕ → ι → ℝ}

/-- A slot of largest surplus in the tuple, when some slot of the tuple has positive surplus,
is a maximizing option of the aligned expert with threshold `0`. -/
theorem util_trueExp_none_eq_best (tup : Fin k → Slot ι) (y : ι → ℝ) (q : Fin k)
    (hq : ∀ q', H.surplus val y (tup q') ≤ H.surplus val y (tup q))
    (hpos : 0 ≤ H.surplus val y (tup q)) :
    util (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none) (some q) y
      = best (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none) y := by
  have hthr := thr_trueExp_none (D := D) val H l hist tup
  refine le_antisymm (util_le_best _ _ _ _ _) ?_
  obtain ⟨o, ho⟩ := bestSet_nonempty (bidOf val l hist) (dirOf val l hist)
    (trueExp (D := D) H tup none) y
  have ho' := (Finset.mem_filter.1 ho).2
  rw [← ho', util_trueExp_of_thr tup hthr]
  cases o with
  | none =>
    rw [util_none]
    linarith
  | some q' =>
    rw [util_trueExp_of_thr tup hthr]
    linarith [hq q']

/-- **The market charges rightly exactly the sets that are charged rightly.** The expert with
the true demands of `H` on the slots `tup` and threshold `0`, at a point where some slot of
the tuple has positive surplus: its gain is `1` iff the set of its slots is charged rightly. -/
theorem gain_trueExp_none_iff (tup : Fin k → Slot ι) (y : ι → ℝ) (v : ι → Bool)
    (hpos : ∃ q, 0 < H.surplus val y (tup q)) :
    gain val l hist y v (trueExp (D := D) H tup none) = 1
      ↔ ChargedRight val H y v (Finset.univ.image tup) := by
  have hthr := thr_trueExp_none (D := D) val H l hist tup
  obtain ⟨q₀, hq₀⟩ := hpos
  constructor
  · intro hg s hs hmax
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
    have hq : ∀ q', H.surplus val y (tup q') ≤ H.surplus val y (tup q) := fun q' =>
      hmax _ (Finset.mem_image.2 ⟨q', Finset.mem_univ _, rfl⟩)
    have hb := util_trueExp_none_eq_best (D := D) (l := l) (hist := hist) tup y q hq
      (by linarith [hq q₀])
    have hle := minPay_le (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none) y
      (vreal v) (some q) hb
    rw [pay_trueExp_of_thr tup hthr] at hle
    by_contra hne
    rw [if_neg hne] at hle
    have : gain val l hist y v (trueExp (D := D) H tup none) ≤ -1 := hle
    linarith
  · intro hc
    refine le_antisymm (gain_bounds val l hist _ y v).2 ?_
    refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
    have hbest : H.surplus val y (tup q₀)
        ≤ best (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none) y := by
      have := util_le_best (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none)
        (some q₀) y
      rwa [util_trueExp_of_thr tup hthr, sub_zero] at this
    cases o with
    | none =>
      rw [util_none] at ho
      linarith
    | some q =>
      rw [util_trueExp_of_thr tup hthr, sub_zero] at ho
      have hright : v (tup q).1 = (tup q).2 := by
        refine hc _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩) (fun u hu => ?_)
        obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hu
        have := util_le_best (bidOf val l hist) (dirOf val l hist)
          (trueExp (D := D) H tup none) (some q') y
        rw [util_trueExp_of_thr tup hthr, sub_zero] at this
        linarith
      rw [pay_trueExp_of_thr tup hthr, if_pos hright]

/-- The same expert loses (gain `-1`) when the set of its slots is not charged rightly. -/
theorem gain_trueExp_none_eq_neg_one (tup : Fin k → Slot ι) (y : ι → ℝ) (v : ι → Bool)
    (hpos : ∃ q, 0 < H.surplus val y (tup q))
    (hc : ¬ ChargedRight val H y v (Finset.univ.image tup)) :
    gain val l hist y v (trueExp (D := D) H tup none) = -1 := by
  have hthr := thr_trueExp_none (D := D) val H l hist tup
  obtain ⟨q₀, hq₀⟩ := hpos
  unfold ChargedRight at hc
  push Not at hc
  obtain ⟨s, hs, hmax, hne⟩ := hc
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
  have hq : ∀ q', H.surplus val y (tup q') ≤ H.surplus val y (tup q) := fun q' =>
    hmax _ (Finset.mem_image.2 ⟨q', Finset.mem_univ _, rfl⟩)
  have hb := util_trueExp_none_eq_best (D := D) (l := l) (hist := hist) tup y q hq
    (by linarith [hq q₀])
  have hle := minPay_le (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H tup none) y
    (vreal v) (some q) hb
  rw [pay_trueExp_of_thr tup hthr, if_neg hne] at hle
  exact le_antisymm hle (gain_bounds val l hist _ y v).1

end Gain

/-! ### The count -/

section Count

variable [Fintype ι] [DecidableEq ι]

/-- Exactly one slot of every coordinate carries its own sign: `N` slots are labelled right. -/
theorem card_right_slots (z : ι → Bool) :
    (Finset.univ.filter (fun s : Slot ι => z s.1 = s.2)).card = Fintype.card ι := by
  have e : Finset.univ.filter (fun s : Slot ι => z s.1 = s.2)
      = Finset.univ.map ⟨fun i => (i, z i), fun i j h => (Prod.ext_iff.1 h).1⟩ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      exact ⟨s.1, Prod.ext rfl h⟩
    · rintro ⟨i, rfl⟩
      rfl
  rw [e, Finset.card_map, Finset.card_univ]

theorem card_slots : (Finset.univ : Finset (Slot ι)).card = 2 * Fintype.card ι := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- The sets of `k + 1` slots that contain `s₀`. -/
def topSets (s₀ : Slot ι) (k : ℕ) : Finset (Finset (Slot ι)) :=
  ((Finset.univ.erase s₀).powersetCard k).image (insert s₀)

/-- The sets of `k + 1` slots that carry their own sign in `z` and are not `s₀`. -/
def lowSets (z : ι → Bool) (s₀ : Slot ι) (k : ℕ) : Finset (Finset (Slot ι)) :=
  ((Finset.univ.filter (fun s : Slot ι => z s.1 = s.2)).erase s₀).powersetCard (k + 1)

theorem card_topSets (s₀ : Slot ι) (k : ℕ) :
    (topSets s₀ k).card = (2 * Fintype.card ι - 1).choose k := by
  unfold topSets
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), card_slots]
  intro T hT T' hT' h
  have h1 : s₀ ∉ T := fun hm =>
    (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT).1 hm)).1 rfl
  have h2 : s₀ ∉ T' := fun hm =>
    (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT').1 hm)).1 rfl
  have h' : insert s₀ T = insert s₀ T' := h
  rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h']

theorem card_lowSets (z : ι → Bool) (s₀ : Slot ι) (hz : z s₀.1 = s₀.2) (k : ℕ) :
    (lowSets z s₀ k).card = (Fintype.card ι - 1).choose (k + 1) := by
  unfold lowSets
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (by simp [hz]), card_right_slots]

theorem mem_topSets {s₀ : Slot ι} {k : ℕ} {T : Finset (Slot ι)} :
    T ∈ topSets s₀ k ↔ s₀ ∈ T ∧ T.card = k + 1 := by
  unfold topSets
  constructor
  · intro h
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hT'
    have h1 : s₀ ∉ T' := fun hm => (Finset.mem_erase.1 (hsub hm)).1 rfl
    exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem h1, hcard]⟩
  · rintro ⟨hs, hcard⟩
    refine Finset.mem_image.2 ⟨T.erase s₀, Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
      Finset.insert_erase hs⟩
    · intro u hu
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hu).1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hs, hcard]
      rfl

theorem mem_lowSets {z : ι → Bool} {s₀ : Slot ι} {k : ℕ} {T : Finset (Slot ι)} :
    T ∈ lowSets z s₀ k ↔ (∀ u ∈ T, u ≠ s₀ ∧ z u.1 = u.2) ∧ T.card = k + 1 := by
  unfold lowSets
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub, hcard⟩
    refine ⟨fun u hu => ?_, hcard⟩
    have := Finset.mem_erase.1 (hsub hu)
    exact ⟨this.1, (Finset.mem_filter.1 this.2).2⟩
  · rintro ⟨h, hcard⟩
    refine ⟨fun u hu => ?_, hcard⟩
    exact Finset.mem_erase.2 ⟨(h u hu).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h u hu).2⟩⟩

theorem disjoint_topSets_lowSets (z : ι → Bool) (s₀ : Slot ι) (k : ℕ) :
    Disjoint (topSets s₀ k) (lowSets z s₀ k) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  exact ((mem_lowSets.1 h2).1 s₀ (mem_topSets.1 h1).1).1 rfl

open Classical in
/-- **The lower bound.** `N` coordinates, a hypothesis with all `2N` slots, a slot `s₀` of
strictly largest surplus at `p`, positive, and a label vector `z` that `H` agrees with at `p`.
Then at least `C(2N - 1, k) + C(N - 1, k + 1)` of the sets of `k + 1` slots of `H` are charged
rightly by `z`. -/
theorem charged_card_ge (val : V → ℝ) (H : Hyp ι V) (hS : H.S = Finset.univ) (p : ι → ℝ)
    (z : ι → Bool) (s₀ : Slot ι)
    (htop : ∀ u, u ≠ s₀ → H.surplus val p u < H.surplus val p s₀)
    (hpos : 0 < H.surplus val p s₀) (hz : H.ConsistentAtPos val p z) (k : ℕ) :
    (2 * Fintype.card ι - 1).choose k + (Fintype.card ι - 1).choose (k + 1)
      ≤ ((H.S.powersetCard (k + 1)).filter (fun T => ChargedRight val H p z T)).card := by
  have hz₀ : z s₀.1 = s₀.2 := by
    refine hz s₀ (hS ▸ Finset.mem_univ _) (fun u _ => ?_) hpos
    by_cases hu : u = s₀
    · rw [hu]
    · exact (htop u hu).le
  rw [← card_topSets s₀ k, ← card_lowSets z s₀ hz₀ k,
    ← Finset.card_union_of_disjoint (disjoint_topSets_lowSets z s₀ k)]
  refine Finset.card_le_card (fun T hT => ?_)
  rw [Finset.mem_filter, Finset.mem_powersetCard, hS]
  rcases Finset.mem_union.1 hT with h | h
  · obtain ⟨hs, hcard⟩ := mem_topSets.1 h
    refine ⟨⟨Finset.subset_univ _, hcard⟩, fun s hsT hmax => ?_⟩
    by_cases hs₀ : s = s₀
    · rw [hs₀]
      exact hz₀
    · exact absurd (hmax s₀ hs) (not_le.2 (htop s hs₀))
  · obtain ⟨hall, hcard⟩ := mem_lowSets.1 h
    exact ⟨⟨Finset.subset_univ _, hcard⟩, fun s hsT _ => (hall s hsT).2⟩

open Classical in
/-- **Equality.** If in addition every slot that does not carry its own sign in `z` has larger
surplus than every slot other than `s₀` that does, exactly
`C(2N - 1, k) + C(N - 1, k + 1)` sets of `k + 1` slots are charged rightly. -/
theorem charged_card_eq (val : V → ℝ) (H : Hyp ι V) (hS : H.S = Finset.univ) (p : ι → ℝ)
    (z : ι → Bool) (s₀ : Slot ι)
    (htop : ∀ u, u ≠ s₀ → H.surplus val p u < H.surplus val p s₀)
    (hpos : 0 < H.surplus val p s₀) (hz : H.ConsistentAtPos val p z)
    (hsep : ∀ u w : Slot ι, u ≠ s₀ → z u.1 = u.2 → z w.1 ≠ w.2 →
      H.surplus val p u < H.surplus val p w) (k : ℕ) :
    ((H.S.powersetCard (k + 1)).filter (fun T => ChargedRight val H p z T)).card
      = (2 * Fintype.card ι - 1).choose k + (Fintype.card ι - 1).choose (k + 1) := by
  refine le_antisymm ?_ (charged_card_ge val H hS p z s₀ htop hpos hz k)
  have hz₀ : z s₀.1 = s₀.2 := by
    refine hz s₀ (hS ▸ Finset.mem_univ _) (fun u _ => ?_) hpos
    by_cases hu : u = s₀
    · rw [hu]
    · exact (htop u hu).le
  rw [← card_topSets s₀ k, ← card_lowSets z s₀ hz₀ k,
    ← Finset.card_union_of_disjoint (disjoint_topSets_lowSets z s₀ k)]
  refine Finset.card_le_card (fun T hT => ?_)
  obtain ⟨hTp, hc⟩ := Finset.mem_filter.1 hT
  have hcard := (Finset.mem_powersetCard.1 hTp).2
  by_cases hs : s₀ ∈ T
  · exact Finset.mem_union_left _ (mem_topSets.2 ⟨hs, hcard⟩)
  · refine Finset.mem_union_right _ (mem_lowSets.2 ⟨fun u hu => ?_, hcard⟩)
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨s, hsT, hmax⟩ := Finset.exists_max_image T (fun u => H.surplus val p u) hne
    have hsr : z s.1 = s.2 := hc s hsT hmax
    have hs₀ : s ≠ s₀ := fun h => hs (h ▸ hsT)
    refine ⟨fun h => hs (h ▸ hu), ?_⟩
    by_contra hw
    exact absurd (hmax u hu) (not_le.2 (hsep s u hs₀ hsr hw))

end Count

/-! ### An explicit instance of equality -/

/-- The demands of the instance on `N = M + 1` coordinates: `2N` on the slot `(0, +)`,
`i` on `(i, +)` for `i ≥ 1`, and `N + i` on `(i, -)`. -/
def tupleDem (M : ℕ) (s : Slot (Fin (M + 1))) : ℤ :=
  if s.2 then (if s.1 = 0 then 2 * ((M : ℤ) + 1) else (s.1 : ℕ)) else (M : ℤ) + 1 + (s.1 : ℕ)

/-- The hypothesis of the instance: all `2N` slots, demands `tupleDem`, which lie in
`[1, 2N]`, as integer demands in `[-2N, 2N]`. -/
def tupleHyp (M : ℕ) : Hyp (Fin (M + 1)) (Fin (2 * (2 * (M + 1)) + 1)) where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => clipFin (2 * (M + 1)) (tupleDem M s)

theorem tupleDem_range (M : ℕ) (s : Slot (Fin (M + 1))) :
    1 ≤ tupleDem M s ∧ tupleDem M s ≤ 2 * ((M : ℤ) + 1) := by
  obtain ⟨i, c⟩ := s
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.1 i.2
  have hi0 : i ≠ 0 → 1 ≤ (i : ℕ) := fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))
  unfold tupleDem
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    omega
  · simp only [ite_true]
    by_cases h0 : i = 0
    · simp only [h0, ite_true]
      omega
    · simp only [h0, ite_false]
      have := hi0 h0
      omega

/-- The surpluses of the instance at the origin are its demands. -/
theorem tupleHyp_surplus (M : ℕ) (s : Slot (Fin (M + 1))) :
    (tupleHyp M).surplus (intVal (2 * (M + 1))) (fun _ => (0 : ℝ)) s = (tupleDem M s : ℝ) := by
  have h := tupleDem_range M s
  have e : intVal (2 * (M + 1)) (clipFin (2 * (M + 1)) (tupleDem M s)) = (tupleDem M s : ℝ) := by
    rw [intVal_clipFin]
    have h1 : -((2 * (M + 1) : ℕ) : ℝ) ≤ (tupleDem M s : ℝ) := by
      have : -((2 * (M + 1) : ℕ) : ℤ) ≤ tupleDem M s := by push_cast; omega
      exact_mod_cast this
    have h2 : (tupleDem M s : ℝ) ≤ ((2 * (M + 1) : ℕ) : ℝ) := by
      have : tupleDem M s ≤ ((2 * (M + 1) : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    rw [min_eq_left h2, max_eq_left h1]
  simp only [Hyp.surplus, sp, tupleHyp, mul_zero, sub_zero]
  exact e

theorem tupleHyp_surplus_pos (M : ℕ) (s : Slot (Fin (M + 1))) :
    0 < (tupleHyp M).surplus (intVal (2 * (M + 1))) (fun _ => (0 : ℝ)) s := by
  rw [tupleHyp_surplus]
  have := (tupleDem_range M s).1
  exact_mod_cast (by omega : (0 : ℤ) < tupleDem M s)

theorem tupleDem_top (M : ℕ) (u : Slot (Fin (M + 1))) (hu : u ≠ (0, true)) :
    tupleDem M u < tupleDem M (0, true) := by
  obtain ⟨i, c⟩ := u
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.1 i.2
  unfold tupleDem
  cases c
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    omega
  · have h0 : i ≠ 0 := fun h => hu (by rw [h])
    simp only [ite_true, h0, ite_false]
    omega

theorem tupleDem_sep (M : ℕ) (u w : Slot (Fin (M + 1))) (hu : u ≠ (0, true))
    (hur : u.2 = true) (hw : w.2 = false) : tupleDem M u < tupleDem M w := by
  obtain ⟨i, c⟩ := u
  obtain ⟨j, d⟩ := w
  simp only at hur hw
  subst hur
  subst hw
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.1 i.2
  have h0 : i ≠ 0 := fun h => hu (by rw [h])
  unfold tupleDem
  simp only [ite_true, h0, ite_false, Bool.false_eq_true]
  omega

/-- The surpluses of the instance at the origin are pairwise distinct. -/
theorem tupleHyp_surplus_injective (M : ℕ) :
    Function.Injective
      (fun s => (tupleHyp M).surplus (intVal (2 * (M + 1))) (fun _ => (0 : ℝ)) s) := by
  intro u w h
  simp only [tupleHyp_surplus] at h
  have h' : tupleDem M u = tupleDem M w := by exact_mod_cast h
  obtain ⟨i, c⟩ := u
  obtain ⟨j, d⟩ := w
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.1 i.2
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  by_cases hu : ((i, c) : Slot (Fin (M + 1))) = (0, true)
  · by_contra hne
    have := tupleDem_top M (j, d) (fun h => hne (hu.trans h.symm))
    rw [← hu] at this
    omega
  by_cases hw : ((j, d) : Slot (Fin (M + 1))) = (0, true)
  · have := tupleDem_top M (i, c) hu
    rw [← hw] at this
    omega
  cases c <;> cases d
  · unfold tupleDem at h'
    simp only [Bool.false_eq_true, ite_false] at h'
    have : (i : ℕ) = (j : ℕ) := by omega
    rw [Fin.ext this]
  · have := tupleDem_sep M (j, true) (i, false) hw rfl rfl
    omega
  · have := tupleDem_sep M (i, true) (j, false) hu rfl rfl
    omega
  · have hi0 : i ≠ 0 := fun h => hu (by rw [h])
    have hj0 : j ≠ 0 := fun h => hw (by rw [h])
    unfold tupleDem at h'
    simp only [ite_true, hi0, hj0, ite_false] at h'
    have : (i : ℕ) = (j : ℕ) := by omega
    rw [Fin.ext this]

/-- The instance is infeasible. -/
theorem tupleHyp_infeasible (M : ℕ) : ¬ (tupleHyp M).Feasible (intVal (2 * (M + 1))) := by
  intro h
  have h0 := h 0 (Finset.mem_univ _) (Finset.mem_univ _)
  have h1 := tupleHyp_surplus_pos M (0, true)
  have h2 := tupleHyp_surplus_pos M (0, false)
  simp only [Hyp.surplus, sp, mul_zero, sub_zero] at h1 h2
  linarith

/-- The instance agrees with the answer "all labels `+`" at the origin. -/
theorem tupleHyp_consistent (M : ℕ) :
    (tupleHyp M).ConsistentAtPos (intVal (2 * (M + 1))) (fun _ => (0 : ℝ)) (fun _ => true) := by
  intro s _ hmax _
  by_contra hne
  have hs : s ≠ (0, true) := fun h => hne (by rw [h])
  have h1 := hmax (0, true) (Finset.mem_univ _)
  rw [tupleHyp_surplus, tupleHyp_surplus] at h1
  have h2 := tupleDem_top M s hs
  have h3 : (tupleDem M s : ℝ) < (tupleDem M (0, true) : ℝ) := by exact_mod_cast h2
  linarith

open Classical in
/-- **The count is attained.** `N = M + 1` coordinates, integer demands in `[-2N, 2N]`. For
the hypothesis `tupleHyp M` (infeasible, all surpluses positive and distinct at the origin),
the query `0` and the answer "all labels `+`", which the hypothesis agrees with, exactly
`C(2N - 1, k) + C(N - 1, k + 1)` of the `C(2N, k + 1)` sets of `k + 1` slots are charged
rightly. -/
theorem tuple_count_exact (M k : ℕ) :
    (((tupleHyp M).S.powersetCard (k + 1)).filter (fun T =>
      ChargedRight (intVal (2 * (M + 1))) (tupleHyp M) (fun _ => (0 : ℝ)) (fun _ => true) T)).card
      = (2 * (M + 1) - 1).choose k + (M + 1 - 1).choose (k + 1) := by
  have h := charged_card_eq (intVal (2 * (M + 1))) (tupleHyp M) rfl (fun _ => (0 : ℝ))
    (fun _ => true) (0, true)
    (fun u hu => by
      rw [tupleHyp_surplus, tupleHyp_surplus]
      exact_mod_cast tupleDem_top M u hu)
    (tupleHyp_surplus_pos M _) (tupleHyp_consistent M)
    (fun u w hu hur hw => by
      rw [tupleHyp_surplus, tupleHyp_surplus]
      have hw' : w.2 = false := by
        cases hd : w.2
        · rfl
        · exact absurd hd.symm hw
      exact_mod_cast tupleDem_sep M u w hu hur.symm hw') k
  rw [Fintype.card_fin] at h
  exact h

/-- The number of all sets of `k + 1` slots of the instance. -/
theorem tuple_count_total (M k : ℕ) :
    ((tupleHyp M).S.powersetCard (k + 1)).card = (2 * (M + 1)).choose (k + 1) := by
  show ((Finset.univ : Finset (Slot (Fin (M + 1)))).powersetCard (k + 1)).card = _
  rw [Finset.card_powersetCard, card_slots, Fintype.card_fin]

/-! ### More than half exactly when `k ≥ N + 1` -/

/-- **More than half iff `k ≥ N + 1`.** For `N ≥ 1` and sets of `k + 1` slots with
`k + 1 ≤ 2N`: the count `C(2N - 1, k) + C(N - 1, k + 1)` exceeds half of `C(2N, k + 1)`
exactly when `k + 1 ≥ N + 1`. -/
theorem tuple_count_half_iff (N k : ℕ) (hN : 1 ≤ N) (hk : k + 1 ≤ 2 * N) :
    (2 * N).choose (k + 1) < 2 * ((2 * N - 1).choose k + (N - 1).choose (k + 1))
      ↔ N + 1 ≤ k + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e1 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  have e2 : M + 1 - 1 = M := by omega
  have e3 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
  rw [e1, e2, e3, Nat.choose_succ_succ]
  have h1 := Nat.choose_succ_right_eq (2 * M + 1) k
  have h2 := Nat.choose_succ_right_eq M k
  have h3 : M.choose k ≤ (2 * M + 1).choose k := Nat.choose_le_choose k (by omega)
  have hB : 0 < (2 * M + 1).choose k := Nat.choose_pos (by omega)
  generalize (2 * M + 1).choose (k + 1) = A at *
  generalize (2 * M + 1).choose k = B at *
  constructor
  · intro h
    by_contra hcon
    have hkM : k ≤ M := by omega
    obtain ⟨m, rfl⟩ : ∃ m, M = k + m := ⟨M - k, by omega⟩
    have e4 : 2 * (k + m) + 1 - k = k + 2 * m + 1 := by omega
    have e5 : k + m - k = m := by omega
    rw [e4] at h1
    rw [e5] at h2
    generalize (k + m).choose (k + 1) = Cc at *
    generalize (k + m).choose k = Dd at *
    have h4 : Dd * m ≤ B * m := Nat.mul_le_mul_right m h3
    have h5 : (k + 1) * (B + 2 * Cc) ≤ (k + 1) * A := by nlinarith
    have h6 : B + 2 * Cc ≤ A := Nat.le_of_mul_le_mul_left h5 (by omega)
    omega
  · intro h
    have hC : M.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hC]
    have e4 : 2 * M + 1 - k < k + 1 := by omega
    have h5 : A * (k + 1) < B * (k + 1) := by
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_left e4 hB
    have h6 : A < B := Nat.lt_of_mul_lt_mul_right h5
    omega

end SPLP
