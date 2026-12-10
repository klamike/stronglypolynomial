import Mathlib
import SPLP.AliveRegion
import SPLP.SteepCrossingWide

/-!
# Queries that are still possible leave a surviving point in every box

`SPLP/SteepCrossing.lean` proves, for a full hypothesis with at most one coordinate of
positive length, that a list of answers in which every query is a point that agrees with the
earlier answers, and with all of which the hypothesis agrees, leaves a point of the box of the
hypothesis that agrees with all of them. Here the assumption on the hypothesis is removed:
the statement holds for every infeasible full hypothesis on every finite set of coordinates.
Labels are judged with the weak convention; a list of answers is a list of pairs
(query, label vector), earliest first.

A box is given by a lower bound `L s` on every signed coordinate `sp y s`: the points `y` with
`L s ≤ sp y s` for all slots `s`. The box of the full hypothesis `d` is `L s = d s - half d`;
the point `y` is `L = sp y`.

* `SlotCons L p z`: some slot `(i, z i)` that carries its label has a positive surplus
  `L (i, z i) - sp p (i, z i)`, strictly above the surplus of every slot `(j, ! z j)` that
  does not carry its label.
* `pinAt_consistentAtPos_iff`: the pinned hypothesis at `y` agrees with the answer `z` at `p`
  exactly when `SlotCons (sp y) p z`: for some `i` and all `j` (including `j = i`),
  `sgn (z j) * (p j - y j) < sgn (z i) * (y i - p i)`. All inequalities are strict; on two
  coordinates this is `two_dim_pinAt_iff`.
* `Full.slotCons_of_cons`: an infeasible full hypothesis `d` that agrees with `z` at `p` has
  `SlotCons (fun s => d s - half d) p z`.
* `SlotCons.inter_cube`: **cutting a box by a cube around a point that agrees.** If the box
  `L` and the point `c` both satisfy `SlotCons` for the answer `w` at `q`, so does the
  intersection of the box with the cube of any radius `ρ` around `c`.
* `SlotCons.exists_subbox`: **one answer, one smaller box.** Let the nonempty box `L` satisfy
  `SlotCons` for the answer `z` at `p` and for every answer of a list, and let the point `p`
  satisfy `SlotCons` for every answer of the list. Then there is a nonempty box inside `L`
  that satisfies `SlotCons` for every answer of the list and all of whose points satisfy
  `SlotCons` for the answer `z` at `p`.
* `exists_point_of_slotCons`: **boxes with real ends.** If every query of a list satisfies, as
  a point, `SlotCons` for all earlier answers, every nonempty box that satisfies `SlotCons`
  for all answers of the list contains a point that does.
* `Full.exists_point_of_alive_all`: **every infeasible full hypothesis, every finite set of
  coordinates.** If `d` agrees with every answer of the list and every query of the list, as
  a pinned hypothesis, agrees with all earlier answers, some point of least maximum surplus of
  `d` agrees, as a pinned hypothesis, with every answer of the list.
* `Full.three_dim_exists_point_of_alive`: the case of three coordinates.
* `Full.refuted_of_small_region_all`: `Full.refuted_of_small_region` without the assumption
  on pinned coordinates.
* `Full.two_wide_covered`: the hypotheses hold for the instance of
  `SPLP/SteepCrossingWide.lean`, in which two coordinates have positive length and
  `Full.NoSteep` fails.

These statements do not bound a number of queries.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The box with lower bounds `L` on the signed coordinates agrees with the answer `z` at
`p`: some slot `(i, z i)` that carries its label has a positive surplus, strictly above the
surplus of every slot `(j, ! z j)` that does not carry its label. -/
def SlotCons (L : Slot ι → ℝ) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∃ i, 0 < L (i, z i) - sp p (i, z i) ∧
    ∀ j, L (j, !z j) - sp p (j, !z j) < L (i, z i) - sp p (i, z i)

theorem sp_not (y : ι → ℝ) (j : ι) (b : Bool) : sp y (j, !b) = -sp y (j, b) := by
  cases b <;> simp [sp, sgn]

theorem surplus_pinAt_sp (y p : ι → ℝ) (s : Slot ι) :
    (pinAt y).surplus id p s = sp y s - sp p s + 1 / 2 := by
  simp only [Hyp.surplus, pinAt, id]
  ring

/-- **Agreement of a pinned hypothesis, any number of coordinates.** The pinned hypothesis at
`y` agrees with the answer `z` at `p` exactly when some slot `(i, z i)` lies strictly farther
in front of `p` than every slot `(j, ! z j)`; in particular all inequalities are strict. -/
theorem pinAt_consistentAtPos_iff (y p : ι → ℝ) (z : ι → Bool) :
    (pinAt y).ConsistentAtPos id p z ↔ SlotCons (sp y) p z := by
  constructor
  · intro h
    obtain ⟨⟨m, c⟩, -, hmax⟩ := Finset.exists_max_image (pinAt y).S
      (fun s => (pinAt y).surplus id p s) (pinAt y).ne
    have hpos : 0 < (pinAt y).surplus id p (m, c) := by
      have h1 := hmax (m, true) (Finset.mem_univ _)
      have h2 := hmax (m, false) (Finset.mem_univ _)
      rw [surplus_pinAt_sp] at h1 h2
      have h3 := sp_not y m true
      have h4 := sp_not p m true
      simp only [Bool.not_true] at h3 h4
      linarith
    have hz : z m = c := h (m, c) (Finset.mem_univ _) hmax hpos
    subst hz
    have key : ∀ j, (pinAt y).surplus id p (j, !z j) < (pinAt y).surplus id p (m, z m) := by
      intro j
      refine lt_of_le_of_ne (hmax _ (Finset.mem_univ _)) (fun heq => ?_)
      have := h (j, !z j) (Finset.mem_univ _) (fun u hu => by rw [heq]; exact hmax u hu)
        (by rw [heq]; exact hpos)
      simp at this
    refine ⟨m, ?_, fun j => ?_⟩
    · have h1 := key m
      rw [surplus_pinAt_sp, surplus_pinAt_sp, sp_not, sp_not] at h1
      linarith
    · have h1 := key j
      rw [surplus_pinAt_sp, surplus_pinAt_sp] at h1
      linarith
  · rintro ⟨i, -, hall⟩ ⟨j, c⟩ - hm -
    by_contra hne
    have hc : c = !z j := by
      cases c <;> cases hzj : z j <;> simp_all
    subst hc
    have h1 := hm (i, z i) (Finset.mem_univ _)
    rw [surplus_pinAt_sp, surplus_pinAt_sp] at h1
    have h2 := hall j
    linarith

namespace Full

theorem surplus_eq (d : Slot ι → ℤ) (p : ι → ℝ) (s : Slot ι) :
    (hyp d).surplus TwoDim.icast p s = (d s : ℝ) - sp p s := rfl

/-- An infeasible full hypothesis that agrees with the answer `z` at `p` satisfies `SlotCons`
for its box `L s = d s - half d`. -/
theorem slotCons_of_cons (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) :
    SlotCons (fun s => (d s : ℝ) - half d) p z := by
  obtain ⟨s₀, hs₀, hsup⟩ := Finset.exists_mem_eq_sup' (hyp d).ne
    (fun s => (hyp d).surplus TwoDim.icast p s)
  have htop : (hyp d).top TwoDim.icast p = (hyp d).surplus TwoDim.icast p s₀ := hsup
  have hmax : ∀ u ∈ (hyp d).S,
      (hyp d).surplus TwoDim.icast p u ≤ (hyp d).surplus TwoDim.icast p s₀ := fun u hu => by
    rw [← htop]
    exact (hyp d).surplus_le_top TwoDim.icast p hu
  have hz : z s₀.1 = s₀.2 := h s₀ hs₀ hmax (by rw [← htop]; exact top_pos d hinf p)
  have hlt := half_lt_top d hinf h
  have hs : (hyp d).surplus TwoDim.icast p s₀ =
      (d (s₀.1, z s₀.1) : ℝ) - sp p (s₀.1, z s₀.1) := by
    rw [hz]
    rfl
  refine ⟨s₀.1, ?_, fun j => ?_⟩
  · show 0 < (d (s₀.1, z s₀.1) : ℝ) - half d - sp p (s₀.1, z s₀.1)
    linarith
  · have h1 := surplus_lt_top_of_ne d hinf h j (!z j) (by cases z j <;> simp)
    rw [surplus_eq] at h1
    show (d (j, !z j) : ℝ) - half d - sp p (j, !z j)
      < (d (s₀.1, z s₀.1) : ℝ) - half d - sp p (s₀.1, z s₀.1)
    linarith

end Full

/-- **Cutting a box by a cube around a point that agrees.** If the box `L` and the point `c`
both satisfy `SlotCons` for the answer `w` at `q`, the intersection of the box with the cube
of radius `ρ` around `c` satisfies it too. -/
theorem SlotCons.inter_cube {L : Slot ι → ℝ} {q : ι → ℝ} {w : ι → Bool}
    (hL : SlotCons L q w) {c : ι → ℝ} (hc : SlotCons (sp c) q w) (ρ : ℝ) :
    SlotCons (fun s => max (L s) (sp c s - ρ)) q w := by
  obtain ⟨i, hi, hiall⟩ := hL
  obtain ⟨k, -, hkall⟩ := hc
  have hi1 := le_max_left (L (i, w i)) (sp c (i, w i) - ρ)
  have hk2 := le_max_right (L (k, w k)) (sp c (k, w k) - ρ)
  by_cases hik : max (L (k, w k)) (sp c (k, w k) - ρ) - sp q (k, w k)
      ≤ max (L (i, w i)) (sp c (i, w i) - ρ) - sp q (i, w i)
  · refine ⟨i, ?_, fun j => ?_⟩
    · show 0 < max (L (i, w i)) (sp c (i, w i) - ρ) - sp q (i, w i)
      linarith
    · show max (L (j, !w j)) (sp c (j, !w j) - ρ) - sp q (j, !w j)
        < max (L (i, w i)) (sp c (i, w i) - ρ) - sp q (i, w i)
      have h1 := hiall j
      have h2 := hkall j
      rcases max_choice (L (j, !w j)) (sp c (j, !w j) - ρ) with h | h <;> rw [h] <;> linarith
  · have hik := not_le.1 hik
    refine ⟨k, ?_, fun j => ?_⟩
    · show 0 < max (L (k, w k)) (sp c (k, w k) - ρ) - sp q (k, w k)
      linarith
    · show max (L (j, !w j)) (sp c (j, !w j) - ρ) - sp q (j, !w j)
        < max (L (k, w k)) (sp c (k, w k) - ρ) - sp q (k, w k)
      have h1 := hiall j
      have h2 := hkall j
      rcases max_choice (L (j, !w j)) (sp c (j, !w j) - ρ) with h | h <;> rw [h] <;> linarith

/-- The points that satisfy `SlotCons` for an answer form an open set: every point within
some `ε > 0` of one of them, in every coordinate, is one of them. -/
theorem SlotCons.exists_nhds {p q : ι → ℝ} {w : ι → Bool} (h : SlotCons (sp p) q w) :
    ∃ ε > 0, ∀ c : ι → ℝ, (∀ j, |c j - p j| ≤ ε) → SlotCons (sp c) q w := by
  obtain ⟨i, -, hall⟩ := h
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun j => (sp p (i, w i) - sp q (i, w i)) - (sp p (j, !w j) - sp q (j, !w j)))
    Finset.univ_nonempty
  obtain ⟨g, hg⟩ : ∃ g,
      (sp p (i, w i) - sp q (i, w i)) - (sp p (j₀, !w j₀) - sp q (j₀, !w j₀)) = g := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    have := hall j₀
    linarith
  refine ⟨g / 4, by linarith, fun c hc => ?_⟩
  have hsp : ∀ s : Slot ι, |sp c s - sp p s| ≤ g / 4 := by
    rintro ⟨j, b⟩
    have h1 := abs_le.1 (hc j)
    rw [abs_le]
    cases b <;> simp only [sp, sgn, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
      linarith
  have key : ∀ j, sp c (j, !w j) - sp q (j, !w j) < sp c (i, w i) - sp q (i, w i) := by
    intro j
    have h1 := abs_le.1 (hsp (j, !w j))
    have h2 := abs_le.1 (hsp (i, w i))
    have h3 := hj₀ j (Finset.mem_univ _)
    linarith
  refine ⟨i, ?_, key⟩
  have h1 := key i
  rw [sp_not, sp_not] at h1
  linarith

/-- A point that satisfies `SlotCons` for every answer of a list has a neighbourhood of
such points. -/
theorem slotCons_list_nhds (p : ι → ℝ) (tr : List ((ι → ℝ) × (ι → Bool)))
    (h : ∀ a ∈ tr, SlotCons (sp p) a.1 a.2) :
    ∃ ε > 0, ∀ c : ι → ℝ, (∀ j, |c j - p j| ≤ ε) →
      ∀ a ∈ tr, SlotCons (sp c) a.1 a.2 := by
  induction tr with
  | nil => exact ⟨1, one_pos, fun _ _ a ha => absurd ha (by simp)⟩
  | cons a tr ih =>
    obtain ⟨ε₁, h1, hε₁⟩ := (h a (by simp)).exists_nhds
    obtain ⟨ε₂, h2, hε₂⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨min ε₁ ε₂, lt_min h1 h2, fun c hc b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hε₁ c (fun j => (hc j).trans (min_le_left _ _))
    · exact hε₂ c (fun j => (hc j).trans (min_le_right _ _)) b hb

/-- **One answer, one smaller box.** Let the nonempty box `L` satisfy `SlotCons` for the
answer `z` at `p` and for every answer of the list `tr`, and let the point `p` satisfy
`SlotCons` for every answer of the list. Then some nonempty box `L'` inside `L` satisfies
`SlotCons` for every answer of the list, and every point of `L'` satisfies `SlotCons` for the
answer `z` at `p`. The box `L'` is `L` cut by a cube around a point `p + t z`. -/
theorem SlotCons.exists_subbox {L : Slot ι → ℝ} (hbox : ∀ j, L (j, true) + L (j, false) ≤ 0)
    {p : ι → ℝ} {z : ι → Bool} (h : SlotCons L p z) (tr : List ((ι → ℝ) × (ι → Bool)))
    (htr : ∀ a ∈ tr, SlotCons L a.1 a.2) (hp : ∀ a ∈ tr, SlotCons (sp p) a.1 a.2) :
    ∃ L' : Slot ι → ℝ, (∀ s, L s ≤ L' s) ∧ (∀ j, L' (j, true) + L' (j, false) ≤ 0) ∧
      (∀ a ∈ tr, SlotCons L' a.1 a.2) ∧
      ∀ y : ι → ℝ, (∀ s, L' s ≤ sp y s) → SlotCons (sp y) p z := by
  obtain ⟨i, hi, hall⟩ := h
  -- the greatest surplus of a slot that carries its label, and of one that does not
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun j => L (j, z j) - sp p (j, z j)) Finset.univ_nonempty
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image Finset.univ
    (fun j => L (j, !z j) - sp p (j, !z j)) Finset.univ_nonempty
  obtain ⟨M, hM⟩ : ∃ M, L (m, z m) - sp p (m, z m) = M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, L (n, !z n) - sp p (n, !z n) = B := ⟨_, rfl⟩
  have hm' : ∀ j, L (j, z j) - sp p (j, z j) ≤ M := fun j => by
    have := hm j (Finset.mem_univ _)
    linarith
  have hn' : ∀ j, L (j, !z j) - sp p (j, !z j) ≤ B := fun j => by
    have := hn j (Finset.mem_univ _)
    linarith
  have hMpos : 0 < M := by
    have := hm' i
    linarith
  have hBM : B < M := by
    have := hall n
    have := hm' i
    linarith
  obtain ⟨ε, hε, hnh⟩ := slotCons_list_nhds p tr hp
  obtain ⟨t, ht⟩ : ∃ t, min ε (min M ((M - B) / 2)) = t := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [← ht]
    exact lt_min hε (lt_min hMpos (by linarith))
  have htε : t ≤ ε := by
    rw [← ht]
    exact min_le_left _ _
  have htM : t ≤ M := by
    rw [← ht]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB : 2 * t ≤ M - B := by
    have : t ≤ (M - B) / 2 := by
      rw [← ht]
      exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- the centre of the cube
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, c = fun j => p j + t * sgn (z j) := ⟨_, rfl⟩
  have hcf : ∀ j, sp c (j, z j) = sp p (j, z j) + t := by
    intro j
    have := sgn_mul_self (z j)
    simp only [sp, hc]
    nlinarith
  have hcb : ∀ j, sp c (j, !z j) = sp p (j, !z j) - t := by
    intro j
    rw [sp_not, sp_not, hcf]
    ring
  have hcp : ∀ j, |c j - p j| ≤ ε := by
    intro j
    have e : c j = p j + t * sgn (z j) := by rw [hc]
    rw [e, abs_le]
    cases z j <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
      linarith
  refine ⟨fun s => max (L s) (sp c s - (M - t)), fun s => le_max_left _ _, fun j => ?_,
    fun a ha => (htr a ha).inter_cube (hnh c hcp a ha) _, fun y hy => ?_⟩
  · -- the new box is nonempty
    have key : max (L (j, z j)) (sp c (j, z j) - (M - t))
        + max (L (j, !z j)) (sp c (j, !z j) - (M - t)) ≤ 0 := by
      rw [hcf, hcb]
      have h1 := hm' j
      have h2 := hn' j
      have h3 : L (j, z j) + L (j, !z j) ≤ 0 := by
        have := hbox j
        cases z j <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
      have h4 := sp_not p j (z j)
      rcases max_choice (L (j, z j)) (sp p (j, z j) + t - (M - t)) with e1 | e1 <;>
        rcases max_choice (L (j, !z j)) (sp p (j, !z j) - t - (M - t)) with e2 | e2 <;>
        rw [e1, e2] <;> linarith
    show max (L (j, true)) (sp c (j, true) - (M - t))
      + max (L (j, false)) (sp c (j, false) - (M - t)) ≤ 0
    cases hz : z j <;> simp only [hz, Bool.not_true, Bool.not_false] at key <;> linarith
  · -- every point of the new box agrees with the answer `z` at `p`
    have h1 : max (L (m, z m)) (sp c (m, z m) - (M - t)) ≤ sp y (m, z m) := hy (m, z m)
    have h1' := le_max_left (L (m, z m)) (sp c (m, z m) - (M - t))
    refine ⟨m, by linarith, fun j => ?_⟩
    have h2 : max (L (j, z j)) (sp c (j, z j) - (M - t)) ≤ sp y (j, z j) := hy (j, z j)
    have h2' := le_max_right (L (j, z j)) (sp c (j, z j) - (M - t))
    rw [hcf] at h2 h2'
    rw [sp_not, sp_not]
    linarith

/-- **Boxes with real ends: queries that are still possible leave a surviving point.** Let
every query of the list `tr`, as a point, satisfy `SlotCons` for all earlier answers of the
list. Then every nonempty box `L` that satisfies `SlotCons` for all answers of the list
contains a point that satisfies `SlotCons` for all answers of the list. -/
theorem exists_point_of_slotCons (tr : List ((ι → ℝ) × (ι → Bool))) :
    ∀ L : Slot ι → ℝ, (∀ j, L (j, true) + L (j, false) ≤ 0) →
      (∀ a ∈ tr, SlotCons L a.1 a.2) →
      tr.Pairwise (fun a b => SlotCons (sp b.1) a.1 a.2) →
      ∃ y : ι → ℝ, (∀ s, L s ≤ sp y s) ∧ ∀ a ∈ tr, SlotCons (sp y) a.1 a.2 := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro L hbox _ _
    refine ⟨fun j => L (j, true), ?_, fun a ha => absurd ha (by simp)⟩
    rintro ⟨j, b⟩
    have := hbox j
    cases b <;> simp only [sp, sgn, Bool.false_eq_true, ↓reduceIte] <;> linarith
  | append_singleton tr e ih =>
    intro L hbox hc halive
    rw [List.pairwise_append] at halive
    obtain ⟨hal, -, hlast⟩ := halive
    have hp : ∀ a ∈ tr, SlotCons (sp e.1) a.1 a.2 := fun a ha => hlast a ha e (by simp)
    obtain ⟨L', hLL', hbox', hc', hy'⟩ := (hc e (by simp)).exists_subbox hbox tr
      (fun a ha => hc a (by simp [ha])) hp
    obtain ⟨y, hy, hya⟩ := ih L' hbox' hc' hal
    refine ⟨y, fun s => (hLL' s).trans (hy s), fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hya a ha
    · rw [List.mem_singleton.1 ha]
      exact hy' y hy

namespace Full

/-- **Queries that are still possible leave a surviving point in every box.** Let `d` be an
infeasible full hypothesis on a finite set of coordinates. If `d` agrees with every answer of
the list and every query of the list, as a pinned hypothesis, agrees with all earlier answers
of the list, then some point of least maximum surplus of `d` agrees, as a pinned hypothesis,
with every answer of the list. -/
theorem exists_point_of_alive_all (d : Slot ι → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((ι → ℝ) × (ι → Bool))) (hc : ∀ a ∈ tr, Cons d a.1 a.2)
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) :
    ∃ y : ι → ℝ, (hyp d).top TwoDim.icast y ≤ half d ∧
      ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2 := by
  obtain ⟨y, hy, hya⟩ := exists_point_of_slotCons tr (fun s => (d s : ℝ) - half d)
    (fun j => by
      have := gap_le_half d j
      show (d (j, true) : ℝ) - half d + ((d (j, false) : ℝ) - half d) ≤ 0
      linarith)
    (fun a ha => slotCons_of_cons d hinf (hc a ha))
    (halive.imp fun h => (pinAt_consistentAtPos_iff _ _ _).1 h)
  refine ⟨y, Hyp.top_le (fun s _ => ?_),
    fun a ha => (pinAt_consistentAtPos_iff _ _ _).2 (hya a ha)⟩
  have h1 : (d s : ℝ) - half d ≤ sp y s := hy s
  rw [surplus_eq]
  linarith

/-- **Three coordinates.** For every infeasible full hypothesis `d` on three coordinates: if
`d` agrees with every answer of the list and every query of the list, as a pinned hypothesis,
agrees with all earlier answers of the list, then some point of least maximum surplus of `d`
agrees, as a pinned hypothesis, with every answer of the list. -/
theorem three_dim_exists_point_of_alive (d : Slot (Fin 3) → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((Fin 3 → ℝ) × (Fin 3 → Bool))) (hc : ∀ a ∈ tr, Full.Cons d a.1 a.2)
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) :
    ∃ y : Fin 3 → ℝ, (Full.hyp d).top TwoDim.icast y ≤ Full.half d ∧
      ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2 :=
  exists_point_of_alive_all d hinf tr hc halive

/-- **One more query, every hypothesis.** Let every query of the list `tr`, as a pinned
hypothesis, agree with all earlier answers of the list, and let every point that agrees, as a
pinned hypothesis, with all answers of the list lie within less than `1/2` of the
half-integral point `w` in every coordinate. Then no infeasible full hypothesis agrees with
all answers of the list and with an answer at `w`. -/
theorem refuted_of_small_region_all (d : Slot ι → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((ι → ℝ) × (ι → Bool)))
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2)
    (w : ι → ℝ) (hw : ∀ j, ∃ m : ℤ, 2 * w j = m)
    (hsmall : ∀ y : ι → ℝ, (∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) →
      ∀ j, |y j - w j| < 1 / 2)
    (z : ι → Bool) : ¬ ((∀ a ∈ tr, Cons d a.1 a.2) ∧ Cons d w z) := by
  rintro ⟨hc, hz⟩
  obtain ⟨y, hy, hya⟩ := exists_point_of_alive_all d hinf tr hc halive
  exact not_cons_of_near d hinf y w hy hw (hsmall y hya) z hz

end Full

open WideEx in
/-- **The instance with two coordinates of positive length is covered.** The hypothesis `exW`
(the rectangle `[-4, 0] × [1, 4] × {0}`) and the three answers of
`SPLP/SteepCrossingWide.lean`, for which `Full.NoSteep` fails, satisfy the assumptions of
`Full.exists_point_of_alive_all`. -/
theorem Full.two_wide_covered :
    (∃ i, 0 < exW (i, true) + exW (i, false)) ∧ (∀ a ∈ wideList, Full.Cons exW a.1 a.2) ∧
      wideList.Pairwise
        (fun a b : (Fin 3 → ℝ) × (Fin 3 → Bool) => (pinAt b.1).ConsistentAtPos id a.1 a.2) ∧
      ¬ Full.NoSteep exW wideList ∧
      ∃ y : Fin 3 → ℝ, (Full.hyp exW).top TwoDim.icast y ≤ Full.half exW ∧
        ∀ a ∈ wideList, (pinAt y).ConsistentAtPos id a.1 a.2 :=
  ⟨exW_infeasible, Full.two_wide_instance.2.1, Full.two_wide_instance.2.2.1,
    Full.two_wide_not_noSteep,
    Full.exists_point_of_alive_all exW exW_infeasible wideList Full.two_wide_instance.2.1
      Full.two_wide_instance.2.2.1⟩

end SPLP
