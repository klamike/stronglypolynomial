import Mathlib
import SPLP.AliveSubBox
import SPLP.Halving

/-!
# A query that is still possible and halves the points that are still possible

A list of answers is a list of pairs (query, label vector), earliest first; labels are judged
with the weak convention. A query is *still possible* if, as a point, it agrees with all
earlier answers. `SPLP/AliveSubBox.lean` shows that such lists leave a surviving point in
every box that agrees with all answers as a hypothesis. Here the condition on the box is
weakened so that the box may contain queries, and the result is used to move any query point
to one that is still possible without increasing its max-norm distance to any surviving point.

* `SlotW L p z`: the second half of `SlotCons L p z` (some slot that carries its label has a
  surplus strictly above that of every slot that does not), without positivity. For a point
  it is the same as `SlotCons` (`slotW_point_iff`); every cube around a point that agrees
  satisfies it, whatever the radius (`SlotCons.slotW_cube`); it is kept by intersections
  (`SlotW.inter`, `slotW_sup'`).
* `exists_point_of_slotW`: if every query of a list agrees, as a point, with all earlier
  answers, every nonempty box that satisfies `SlotW` for all answers contains a point that
  agrees with all answers.
* `exists_alive_dominating`: **moving a point into the surviving set.** Let every query of the
  list agree with the earlier answers, let `A` be a nonempty finite set of points that agree
  with all answers, and let `p` be any point. Then some point `p'` that agrees with all
  answers is, in every coordinate, at most as far from each `y ∈ A` as the max-norm distance
  from `y` to `p` (any bound `r y` on it).
* `exists_alive_halving`: **a query that is still possible and halves.** Under the same
  assumptions there is a point `q` that agrees with all answers of the list such that,
  whatever label vector is returned at `q`, at most half of the points of `A` agree with it.
  The point is a minimizer of the sum of the max-norm distances to the points of `A`.

Not proved here: anything about hypotheses that are not points. The point `q` is obtained
from a minimizer by `Classical.choice`; nothing is claimed about computing it or about its
coordinates being half-integral.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The box with lower bounds `L` on the signed coordinates satisfies the weak condition for
the answer `z` at `p`: some slot `(i, z i)` that carries its label has a surplus strictly
above the surplus of every slot `(j, ! z j)` that does not carry its label. Unlike
`SlotCons`, the surplus need not be positive, so the box may contain `p`. -/
def SlotW (L : Slot ι → ℝ) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∃ i, ∀ j, L (j, !z j) - sp p (j, !z j) < L (i, z i) - sp p (i, z i)

theorem SlotCons.slotW {L : Slot ι → ℝ} {p : ι → ℝ} {z : ι → Bool} (h : SlotCons L p z) :
    SlotW L p z := by
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, hi⟩

/-- For a point the weak condition is agreement. -/
theorem slotW_point_iff (y p : ι → ℝ) (z : ι → Bool) :
    SlotW (sp y) p z ↔ SlotCons (sp y) p z := by
  refine ⟨fun h => ?_, fun h => h.slotW⟩
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_, hi⟩
  have h1 := hi i
  rw [sp_not, sp_not] at h1
  linarith

/-- Every cube around a point that agrees satisfies the weak condition. -/
theorem SlotCons.slotW_cube {c q : ι → ℝ} {w : ι → Bool} (h : SlotCons (sp c) q w) (ρ : ℝ) :
    SlotW (fun s => sp c s - ρ) q w := by
  obtain ⟨i, -, hi⟩ := h
  refine ⟨i, fun j => ?_⟩
  have := hi j
  show sp c (j, !w j) - ρ - sp q (j, !w j) < sp c (i, w i) - ρ - sp q (i, w i)
  linarith

/-- The weak condition is kept by intersections of boxes. -/
theorem SlotW.inter {L L' : Slot ι → ℝ} {q : ι → ℝ} {w : ι → Bool} (h : SlotW L q w)
    (h' : SlotW L' q w) : SlotW (fun s => max (L s) (L' s)) q w := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := h'
  have hi1 := le_max_left (L (i, w i)) (L' (i, w i))
  have hk2 := le_max_right (L (k, w k)) (L' (k, w k))
  by_cases hik : max (L (k, w k)) (L' (k, w k)) - sp q (k, w k)
      ≤ max (L (i, w i)) (L' (i, w i)) - sp q (i, w i)
  · refine ⟨i, fun j => ?_⟩
    show max (L (j, !w j)) (L' (j, !w j)) - sp q (j, !w j)
      < max (L (i, w i)) (L' (i, w i)) - sp q (i, w i)
    have h1 := hi j
    have h2 := hk j
    rcases max_choice (L (j, !w j)) (L' (j, !w j)) with h | h <;> rw [h] <;> linarith
  · have hik := not_le.1 hik
    refine ⟨k, fun j => ?_⟩
    show max (L (j, !w j)) (L' (j, !w j)) - sp q (j, !w j)
      < max (L (k, w k)) (L' (k, w k)) - sp q (k, w k)
    have h1 := hi j
    have h2 := hk j
    rcases max_choice (L (j, !w j)) (L' (j, !w j)) with h | h <;> rw [h] <;> linarith

/-- The weak condition is kept by the intersection of a nonempty finite family of boxes. -/
theorem slotW_sup' {κ : Type*} (A : Finset κ) (hA : A.Nonempty) (F : κ → Slot ι → ℝ)
    {q : ι → ℝ} {w : ι → Bool} (h : ∀ y ∈ A, SlotW (F y) q w) :
    SlotW (fun s => A.sup' hA (fun y => F y s)) q w := by
  choose! i hi using h
  obtain ⟨y₀, hy₀, hmax⟩ := A.exists_max_image
    (fun y => F y (i y, w (i y)) - sp q (i y, w (i y))) hA
  refine ⟨i y₀, fun j => ?_⟩
  obtain ⟨y₁, hy₁, hsup⟩ := Finset.exists_mem_eq_sup' hA (fun y => F y (j, !w j))
  have h1 := hi y₁ hy₁ j
  have h2 := hmax y₁ hy₁
  have h3 : F y₀ (i y₀, w (i y₀)) ≤ A.sup' hA (fun y => F y (i y₀, w (i y₀))) :=
    Finset.le_sup' (fun y => F y (i y₀, w (i y₀))) hy₀
  show A.sup' hA (fun y => F y (j, !w j)) - sp q (j, !w j)
    < A.sup' hA (fun y => F y (i y₀, w (i y₀))) - sp q (i y₀, w (i y₀))
  rw [hsup]
  linarith

/-- **One answer, one smaller box, weak condition.** Let the nonempty box `L` satisfy `SlotW`
for the answer `z` at `p` and for every answer of the list `tr`, and let the point `p` agree
with every answer of the list. Then some nonempty box `L'` inside `L` satisfies `SlotW` for
every answer of the list, and every point of `L'` agrees with the answer `z` at `p`. -/
theorem SlotW.exists_subbox {L : Slot ι → ℝ} (hbox : ∀ j, L (j, true) + L (j, false) ≤ 0)
    {p : ι → ℝ} {z : ι → Bool} (h : SlotW L p z) (tr : List ((ι → ℝ) × (ι → Bool)))
    (htr : ∀ a ∈ tr, SlotW L a.1 a.2) (hp : ∀ a ∈ tr, SlotCons (sp p) a.1 a.2) :
    ∃ L' : Slot ι → ℝ, (∀ s, L s ≤ L' s) ∧ (∀ j, L' (j, true) + L' (j, false) ≤ 0) ∧
      (∀ a ∈ tr, SlotW L' a.1 a.2) ∧
      ∀ y : ι → ℝ, (∀ s, L' s ≤ sp y s) → SlotCons (sp y) p z := by
  obtain ⟨i, hall⟩ := h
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
  have hBM : B < M := by
    have := hall n
    have := hm' i
    linarith
  obtain ⟨ε, hε, hnh⟩ := slotCons_list_nhds p tr hp
  obtain ⟨t, ht⟩ : ∃ t, min ε ((M - B) / 2) = t := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [← ht]
    exact lt_min hε (by linarith)
  have htε : t ≤ ε := by
    rw [← ht]
    exact min_le_left _ _
  have htB : 2 * t ≤ M - B := by
    have : t ≤ (M - B) / 2 := by
      rw [← ht]
      exact min_le_right _ _
    linarith
  -- the radius of the cube
  obtain ⟨ρ, hρ⟩ : ∃ ρ, max (M - t) 0 = ρ := ⟨_, rfl⟩
  have hρ1 : M - t ≤ ρ := by rw [← hρ]; exact le_max_left _ _
  have hρ0 : 0 ≤ ρ := by rw [← hρ]; exact le_max_right _ _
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
  refine ⟨fun s => max (L s) (sp c s - ρ), fun s => le_max_left _ _, fun j => ?_,
    fun a ha => (htr a ha).inter ((hnh c hcp a ha).slotW_cube ρ), fun y hy => ?_⟩
  · -- the new box is nonempty
    have key : max (L (j, z j)) (sp c (j, z j) - ρ)
        + max (L (j, !z j)) (sp c (j, !z j) - ρ) ≤ 0 := by
      rw [hcf, hcb]
      have h1 := hm' j
      have h2 := hn' j
      have h3 : L (j, z j) + L (j, !z j) ≤ 0 := by
        have := hbox j
        cases z j <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
      have h4 := sp_not p j (z j)
      rcases max_choice (L (j, z j)) (sp p (j, z j) + t - ρ) with e1 | e1 <;>
        rcases max_choice (L (j, !z j)) (sp p (j, !z j) - t - ρ) with e2 | e2 <;>
        rw [e1, e2] <;> linarith
    show max (L (j, true)) (sp c (j, true) - ρ)
      + max (L (j, false)) (sp c (j, false) - ρ) ≤ 0
    cases hz : z j <;> simp only [hz, Bool.not_true, Bool.not_false] at key <;> linarith
  · -- every point of the new box agrees with the answer `z` at `p`
    have h1 : max (L (m, z m)) (sp c (m, z m) - ρ) ≤ sp y (m, z m) := hy (m, z m)
    have h1' := le_max_left (L (m, z m)) (sp c (m, z m) - ρ)
    have h1'' := le_max_right (L (m, z m)) (sp c (m, z m) - ρ)
    rw [hcf] at h1 h1' h1''
    have hρcase : ρ = M - t ∨ ρ = 0 := by
      rw [← hρ]
      exact max_choice _ _
    have hpos : 0 < sp y (m, z m) - sp p (m, z m) := by
      rcases hρcase with e | e <;> linarith
    refine ⟨m, hpos, fun j => ?_⟩
    have h2 : max (L (j, z j)) (sp c (j, z j) - ρ) ≤ sp y (j, z j) := hy (j, z j)
    have h2' := le_max_right (L (j, z j)) (sp c (j, z j) - ρ)
    rw [hcf] at h2 h2'
    rw [sp_not, sp_not]
    rcases hρcase with e | e <;> linarith

/-- **Boxes that may contain queries: queries that are still possible leave a surviving
point.** Let every query of the list `tr`, as a point, agree with all earlier answers of the
list. Then every nonempty box `L` that satisfies `SlotW` for all answers of the list contains
a point that agrees with all answers of the list. -/
theorem exists_point_of_slotW (tr : List ((ι → ℝ) × (ι → Bool))) :
    ∀ L : Slot ι → ℝ, (∀ j, L (j, true) + L (j, false) ≤ 0) →
      (∀ a ∈ tr, SlotW L a.1 a.2) →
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

/-- **Moving a point into the surviving set.** Let every query of the list `tr`, as a pinned
hypothesis, agree with all earlier answers, let every point of the nonempty finite set `A`
agree with all answers, and let `r y` bound the distance from `y ∈ A` to the point `p` in
every coordinate. Then some point `p'` agrees with all answers of the list and lies within
`r y` of every `y ∈ A` in every coordinate. -/
theorem exists_alive_dominating (tr : List ((ι → ℝ) × (ι → Bool)))
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2)
    (A : Finset (ι → ℝ)) (hA : A.Nonempty)
    (hagree : ∀ y ∈ A, ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2)
    (p : ι → ℝ) (r : (ι → ℝ) → ℝ) (hr : ∀ y ∈ A, ∀ j, |y j - p j| ≤ r y) :
    ∃ p' : ι → ℝ, (∀ a ∈ tr, (pinAt p').ConsistentAtPos id a.1 a.2) ∧
      ∀ y ∈ A, ∀ j, |y j - p' j| ≤ r y := by
  -- the intersection of the cubes of radius `r y` around the points `y` of `A`
  have hin : ∀ y ∈ A, ∀ s : Slot ι, sp y s - r y ≤ sp p s := by
    rintro y hy ⟨j, b⟩
    have := abs_le.1 (hr y hy j)
    cases b <;> simp only [sp, sgn, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hLp : ∀ s : Slot ι, A.sup' hA (fun y => sp y s - r y) ≤ sp p s :=
    fun s => Finset.sup'_le hA _ (fun y hy => hin y hy s)
  obtain ⟨p', hp', hcons⟩ := exists_point_of_slotW tr
    (fun s => A.sup' hA (fun y => sp y s - r y))
    (fun j => by
      have h1 := hLp (j, true)
      have h2 := hLp (j, false)
      have h3 : sp p (j, true) + sp p (j, false) = 0 := by simp [sp, sgn]
      show A.sup' hA (fun y => sp y (j, true) - r y)
        + A.sup' hA (fun y => sp y (j, false) - r y) ≤ 0
      linarith)
    (fun a ha => slotW_sup' A hA (fun y s => sp y s - r y) (fun y hy =>
      ((pinAt_consistentAtPos_iff _ _ _).1 (hagree y hy a ha)).slotW_cube (r y)))
    (halive.imp fun h => (pinAt_consistentAtPos_iff _ _ _).1 h)
  refine ⟨p', fun a ha => (pinAt_consistentAtPos_iff _ _ _).2 (hcons a ha), fun y hy j => ?_⟩
  have h1 : sp y (j, true) - r y ≤ sp p' (j, true) :=
    (Finset.le_sup' (fun y => sp y (j, true) - r y) hy).trans (hp' (j, true))
  have h2 : sp y (j, false) - r y ≤ sp p' (j, false) :=
    (Finset.le_sup' (fun y => sp y (j, false) - r y) hy).trans (hp' (j, false))
  simp only [sp, sgn, Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The maximum surplus of a pinned hypothesis is the max-norm distance plus `1/2` -/

theorem abs_add_half_le_top_pinAt (y q : ι → ℝ) (j : ι) :
    |y j - q j| + 1 / 2 ≤ (pinAt y).top id q := by
  have h1 := (pinAt y).surplus_le_top id q (s := (j, true)) (by simp [pinAt])
  have h2 := (pinAt y).surplus_le_top id q (s := (j, false)) (by simp [pinAt])
  rw [surplus_pinAt] at h1 h2
  simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have : |y j - q j| ≤ (pinAt y).top id q - 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem top_pinAt_le (y q : ι → ℝ) (c : ℝ) (h : ∀ j, |y j - q j| ≤ c) :
    (pinAt y).top id q ≤ c + 1 / 2 := by
  refine Hyp.top_le ?_
  rintro ⟨j, b⟩ -
  rw [surplus_pinAt]
  have := abs_le.1 (h j)
  cases b <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem pinAt_injective : Function.Injective (pinAt : (ι → ℝ) → Hyp ι ℝ) := by
  intro y y' h
  funext j
  have := congrFun (congrArg Hyp.a h) (j, true)
  simp only [pinAt, sp, sgn, ↓reduceIte] at this
  linarith

/-- The sum of the max-norm distances to finitely many points attains its minimum. -/
theorem exists_min_top_pinAt (A : Finset (ι → ℝ)) :
    ∃ p : ι → ℝ, ∀ q, ∑ y ∈ A, (pinAt y).top id p ≤ ∑ y ∈ A, (pinAt y).top id q := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ A, ∀ j, |y j| ≤ B := by
    refine ⟨∑ y ∈ A, ∑ j, |y j|, Finset.sum_nonneg fun y _ => Finset.sum_nonneg
      fun j _ => abs_nonneg _, fun y hy j => ?_⟩
    have h1 : |y j| ≤ ∑ j, |y j| :=
      Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, |y j| ≤ ∑ y ∈ A, ∑ j, |y j| :=
      Finset.single_le_sum (f := fun y => ∑ j, |y j|)
        (fun y _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hy
    linarith
  have hcont : Continuous fun q : ι → ℝ => ∑ y ∈ A, (pinAt y).top id q :=
    continuous_finsetSum _ (fun y _ => (pinAt y).top_continuous id)
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn
    ⟨fun _ => 0, fun i _ => ⟨by linarith, hB0⟩⟩ hcont.continuousOn
  refine ⟨p, fun q => ?_⟩
  have hc : (fun i => max (-B) (min (q i) B)) ∈ Set.univ.pi fun _ : ι => Set.Icc (-B) B :=
    fun i _ => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine (isMinOn_iff.1 hp _ hc).trans (Finset.sum_le_sum fun y hy => ?_)
  -- clamping does not increase the distance to a point of the cube
  have hclamp : ∀ j, |y j - max (-B) (min (q j) B)| ≤ (pinAt y).top id q - 1 / 2 := by
    intro j
    have h1 := abs_le.1 (hB y hy j)
    have h2 := abs_add_half_le_top_pinAt y q j
    have h3 := abs_le.1 (show |y j - q j| ≤ (pinAt y).top id q - 1 / 2 by linarith)
    have h0 : 0 ≤ (pinAt y).top id q - 1 / 2 := by
      have := abs_nonneg (y j - q j)
      linarith
    rw [abs_le]
    rcases max_choice (-B) (min (q j) B) with e | e <;> rw [e]
    · have hle : min (q j) B ≤ -B := by
        have := le_max_right (-B) (min (q j) B)
        rw [e] at this
        exact this
      rcases min_choice (q j) B with e' | e' <;> rw [e'] at hle <;> constructor <;> linarith
    · rcases min_choice (q j) B with e' | e' <;> rw [e']
      · constructor <;> linarith
      · have hq : B ≤ q j := by
          have := min_le_left (q j) B
          rw [e'] at this
          exact this
        constructor <;> linarith
  have := top_pinAt_le y _ _ hclamp
  linarith

open Classical in
/-- **A query that is still possible and halves.** Let every query of the list `tr`, as a
pinned hypothesis, agree with all earlier answers, and let every point of the nonempty finite
set `A` agree with all answers of the list. Then there is a point `q` that agrees with all
answers of the list such that, whatever label vector `z` is returned at `q`, at most half of
the points of `A` agree with it. -/
theorem exists_alive_halving (tr : List ((ι → ℝ) × (ι → Bool)))
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2)
    (A : Finset (ι → ℝ)) (hA : A.Nonempty)
    (hagree : ∀ y ∈ A, ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2) :
    ∃ q : ι → ℝ, (∀ a ∈ tr, (pinAt q).ConsistentAtPos id a.1 a.2) ∧
      ∀ z : ι → Bool,
        2 * (A.filter fun y => (pinAt y).ConsistentAtPos id q z).card ≤ A.card := by
  obtain ⟨p, hp⟩ := exists_min_top_pinAt A
  obtain ⟨q, hq, hdom⟩ := exists_alive_dominating tr halive A hA hagree p
    (fun y => (pinAt y).top id p - 1 / 2) (fun y _ j => by
      have := abs_add_half_le_top_pinAt y p j
      linarith)
  refine ⟨q, hq, fun z => ?_⟩
  have hle : ∀ y ∈ A, (pinAt y).top id q ≤ (pinAt y).top id p := fun y hy => by
    have := top_pinAt_le y q _ (hdom y hy)
    linarith
  have hmin : ∀ q', ∑ H ∈ A.image pinAt, H.top id q ≤ ∑ H ∈ A.image pinAt, H.top id q' := by
    intro q'
    rw [Finset.sum_image (fun _ _ _ _ h => pinAt_injective h),
      Finset.sum_image (fun _ _ _ _ h => pinAt_injective h)]
    exact (Finset.sum_le_sum hle).trans (hp q')
  have hhalf := halving id (A.image pinAt)
    (fun H hH => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hH
      exact pinAt_infeasible y) q hmin z
  rw [Finset.card_image_of_injective _ pinAt_injective, Finset.filter_image,
    Finset.card_image_of_injective _ pinAt_injective] at hhalf
  exact hhalf

end SPLP
