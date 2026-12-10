import Mathlib
import SPLP.AliveSubBox

/-!
# No tree confines the points that agree with a branch; a hypothesis that outlives its points

`Full.refuted_of_small_region_all` (`SPLP/AliveSubBox.lean`) refutes every infeasible full
hypothesis on a branch on which every query agrees with the earlier answers and all points
that agree with all answers lie within less than `1/2` of one half-integral point. This file
shows that the second condition cannot be met on every branch of a tree, and that the points
of the pinned hypotheses do not stand for the boxes under such queries. Labels are judged
with the weak convention.

* `linePt i₀ i₁ s t`: the point with coordinate `t` at `i₀`, `s - t` at `i₁`, `0` elsewhere.
  `lineAns i₀ i₁ s p`: the label vector that labels `i₀` and `i₁` by the sign of
  `s - p i₀ - p i₁` and every other coordinate `j` by the sign of `-p j`.
* `linePt_agrees`: if `s ≠ p i₀ + p i₁`, every point of the line `t ↦ linePt i₀ i₁ s t`
  agrees with the answer `lineAns i₀ i₁ s p` at `p`.
* `exists_line_branch`: every tree has a finite set of exceptional values such that for every
  other `s` some branch has only answers with which all points of the line agree.
* `exists_far_points_branch`: **two far points.** Two or more coordinates, `R ≥ 1`. Every tree
  has a branch and two points of `[-R, R]^N` that agree with all answers of the branch and
  differ by at least `2R - 1` in one coordinate.
* `no_tree_confines`: **no tree confines the points.** So every tree has a branch such that
  the points of `[-R, R]^N` that agree with all its answers do not lie within less than `1/2`
  of one point in every coordinate. This holds for all trees, in particular for those all of
  whose queries agree with the earlier answers.
* `Full.segment_outlives_points`: **a hypothesis that outlives the points of its box.** Three
  coordinates, the hypothesis `x₀ ≥ 1, x₀ ≤ 0, x₁ ≥ 1, x₁ ≤ -1, x₂ ≥ 1, x₂ ≤ -1` (in normal
  form the segment `[0, 1] × {0} × {0}`), the answer `(+, -, -)` at `(1/2, 1/2, 1/2)` and the
  answer `(-, +, +)` at `(1/2, -1/2, -1/2)`. The second query agrees with the first answer,
  the hypothesis agrees with both answers, and no point of its box whose first coordinate is
  an integer agrees with both, although the point `(1/2, 0, 0)` of the box does.
* `Full.exists_cons_of_half_lt`: an infeasible full hypothesis agrees with some answer at
  every point that is not a point of least maximum surplus.
* `Full.segment_survives_lattice_query`: after the two answers of the instance, the hypothesis
  agrees with some answer at every point that agrees with both answers and whose coordinates
  are all integers or all integers plus `1/2`. So no further query on that lattice that agrees
  with the two answers refutes it.

* `no_branch_small_region`: every tree on two or more coordinates has a branch on which the
  hypothesis `hsmall` of `Full.refuted_of_small_region_all` fails for every `w`.

Not proved: whether some tree of height `c k + c'` with `c < 5` on three coordinates, all of
whose queries agree with the earlier answers, refutes every infeasible full hypothesis.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The point with coordinate `t` at `i₀`, `s - t` at `i₁` and `0` elsewhere. -/
noncomputable def linePt (i₀ i₁ : ι) (s t : ℝ) : ι → ℝ :=
  fun j => if j = i₀ then t else if j = i₁ then s - t else 0

/-- The answer of the adversary at `p`: `i₀` and `i₁` carry the sign of `s - p i₀ - p i₁`,
every other coordinate `j` the sign of `-p j`. -/
noncomputable def lineAns (i₀ i₁ : ι) (s : ℝ) (p : ι → ℝ) : ι → Bool :=
  fun j => if j = i₀ ∨ j = i₁ then decide (p i₀ + p i₁ < s) else decide (p j < 0)

/-- Every point of the line agrees with the answer of the adversary at a query whose
coordinates `i₀` and `i₁` do not add up to `s`. -/
theorem linePt_agrees (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (s : ℝ) (p : ι → ℝ)
    (hs : s ≠ p i₀ + p i₁) (t : ℝ) :
    (pinAt (linePt i₀ i₁ s t)).ConsistentAtPos id p (lineAns i₀ i₁ s p) := by
  rw [pinAt_consistentAtPos_iff]
  obtain ⟨y, hy⟩ : ∃ y, y = linePt i₀ i₁ s t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = lineAns i₀ i₁ s p := ⟨_, rfl⟩
  rw [← hy, ← hz]
  have hy0 : y i₀ = t := by simp [hy, linePt]
  have hy1 : y i₁ = s - t := by simp [hy, linePt, hne.symm]
  have hyj : ∀ j, j ≠ i₀ → j ≠ i₁ → y j = 0 := fun j h0 h1 => by simp [hy, linePt, h0, h1]
  -- the signed distances in front of the query
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun j => sp y (j, z j) - sp p (j, z j) := ⟨_, rfl⟩
  have hvj : ∀ j, sp y (j, z j) - sp p (j, z j) = v j := fun j => by rw [hv]
  have hback : ∀ j, sp y (j, !z j) - sp p (j, !z j) = -v j := fun j => by
    rw [sp_not, sp_not, ← hvj]
    ring
  have hsum : 0 < v i₀ + v i₁ := by
    rcases lt_or_gt_of_ne hs with h | h
    · -- `s < p i₀ + p i₁`: both labels are `-`
      have e0 : z i₀ = false := by simp [hz, lineAns, not_lt.2 h.le]
      have e1 : z i₁ = false := by simp [hz, lineAns, not_lt.2 h.le]
      rw [hv]
      simp only [e0, e1, sp, sgn, Bool.false_eq_true, ↓reduceIte, hy0, hy1]
      linarith
    · have e0 : z i₀ = true := by simp [hz, lineAns, h]
      have e1 : z i₁ = true := by simp [hz, lineAns, h]
      rw [hv]
      simp only [e0, e1, sp, sgn, ↓reduceIte, hy0, hy1]
      linarith
  have hother : ∀ j, j ≠ i₀ → j ≠ i₁ → 0 ≤ v j := by
    intro j h0 h1
    rw [hv]
    simp only [sp, hyj j h0 h1]
    by_cases hp : p j < 0
    · have e : z j = true := by simp [hz, lineAns, h0, h1, hp]
      simp only [e, sgn, ↓reduceIte]
      linarith
    · have e : z j = false := by simp [hz, lineAns, h0, h1, hp]
      simp only [e, sgn, Bool.false_eq_true, ↓reduceIte]
      linarith [not_lt.1 hp]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have h0 := hi i₀ (Finset.mem_univ _)
  have h1 := hi i₁ (Finset.mem_univ _)
  refine ⟨i, by rw [hvj]; linarith, fun j => ?_⟩
  rw [hback, hvj]
  by_cases hj0 : j = i₀
  · rw [hj0]; linarith
  by_cases hj1 : j = i₁
  · rw [hj1]; linarith
  have := hother j hj0 hj1
  linarith

/-- Every tree has a finite set of exceptional values such that for every other `s` some
branch of the tree has only answers with which all points of the line
`t ↦ linePt i₀ i₁ s t` agree. -/
theorem exists_line_branch {α : Type*} (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (K : Strat ι α) :
    ∃ F : Finset ℝ, ∀ s ∉ F, ∃ tr u, K.Trace tr u ∧
      ∀ e ∈ tr, ∀ t, (pinAt (linePt i₀ i₁ s t)).ConsistentAtPos id e.1 e.2 := by
  classical
  induction K with
  | done a =>
    exact ⟨∅, fun s _ => ⟨[], a, .done a, fun e he => absurd he (by simp)⟩⟩
  | ask x next ih =>
    choose F hF using ih
    refine ⟨insert (x i₀ + x i₁) (Finset.univ.biUnion F), fun s hs => ?_⟩
    rw [Finset.mem_insert, not_or] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hsF : s ∉ F (lineAns i₀ i₁ s x) := fun h =>
      hs2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩)
    obtain ⟨tr, u, htr, hall⟩ := hF (lineAns i₀ i₁ s x) s hsF
    refine ⟨(x, lineAns i₀ i₁ s x) :: tr, u, .ask htr, fun e he t => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact linePt_agrees i₀ i₁ hne s x hs1 t
    · exact hall e he t

/-- **Two far points on some branch.** Two or more coordinates, `R ≥ 1`. Every tree has a
branch and two points of `[-R, R]^N` that agree, as pinned hypotheses, with all answers of
the branch and differ by at least `2R - 1` in the coordinate `i₀`. -/
theorem exists_far_points_branch {α : Type*} (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (R : ℕ) (hR : 1 ≤ R)
    (K : Strat ι α) :
    ∃ tr u, K.Trace tr u ∧ ∃ y y' : ι → ℝ, (∀ j, |y j| ≤ R) ∧ (∀ j, |y' j| ≤ R) ∧
      (∀ e ∈ tr, (pinAt y).ConsistentAtPos id e.1 e.2) ∧
      (∀ e ∈ tr, (pinAt y').ConsistentAtPos id e.1 e.2) ∧ 2 * (R : ℝ) - 1 ≤ y i₀ - y' i₀ := by
  obtain ⟨F, hF⟩ := exists_line_branch i₀ i₁ hne K
  obtain ⟨s, hs, hsF⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset F
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨tr, u, htr, hall⟩ := hF s hsF
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hbound : ∀ t : ℝ, s - R ≤ t → t ≤ R → ∀ j, |linePt i₀ i₁ s t j| ≤ R := by
    intro t h1 h2 j
    unfold linePt
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  refine ⟨tr, u, htr, linePt i₀ i₁ s R, linePt i₀ i₁ s (s - R),
    hbound R (by linarith) le_rfl, hbound (s - R) le_rfl (by linarith),
    fun e he => hall e he _, fun e he => hall e he _, ?_⟩
  simp only [linePt, ↓reduceIte]
  linarith

/-- **No tree confines the points.** Two or more coordinates, `R ≥ 1`. Every tree has a branch
such that the points of `[-R, R]^N` that agree, as pinned hypotheses, with all answers of the
branch do not all lie within less than `1/2` of one point in every coordinate. -/
theorem no_tree_confines {α : Type*} (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (R : ℕ) (hR : 1 ≤ R)
    (K : Strat ι α) :
    ∃ tr u, K.Trace tr u ∧ ¬ ∃ w : ι → ℝ, ∀ y : ι → ℝ, (∀ j, |y j| ≤ R) →
      (∀ e ∈ tr, (pinAt y).ConsistentAtPos id e.1 e.2) → ∀ j, |y j - w j| < 1 / 2 := by
  obtain ⟨tr, u, htr, y, y', hy, hy', hc, hc', hfar⟩ :=
    exists_far_points_branch i₀ i₁ hne R hR K
  refine ⟨tr, u, htr, ?_⟩
  rintro ⟨w, hw⟩
  have h1 := abs_lt.1 (hw y hy hc i₀)
  have h2 := abs_lt.1 (hw y' hy' hc' i₀)
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  linarith

/-- **The closing step by a small region never applies to a whole tree.** Two or more
coordinates. Every tree has a branch such that for no `w` all points that agree, as pinned
hypotheses, with all answers of the branch lie within less than `1/2` of `w` in every
coordinate (the hypothesis `hsmall` of `Full.refuted_of_small_region_all`). -/
theorem no_branch_small_region {α : Type*} (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (K : Strat ι α) :
    ∃ tr u, K.Trace tr u ∧ ∀ w : ι → ℝ, ¬ ∀ y : ι → ℝ,
      (∀ e ∈ tr, (pinAt y).ConsistentAtPos id e.1 e.2) → ∀ j, |y j - w j| < 1 / 2 := by
  obtain ⟨tr, u, htr, hno⟩ := no_tree_confines i₀ i₁ hne 1 le_rfl K
  exact ⟨tr, u, htr, fun w hw => hno ⟨w, fun y _ hy => hw y hy⟩⟩

/-- Three coordinates: the statement of `no_tree_confines`. -/
theorem three_dim_no_tree_confines {α : Type*} (R : ℕ) (hR : 1 ≤ R) (K : Strat (Fin 3) α) :
    ∃ tr u, K.Trace tr u ∧ ¬ ∃ w : Fin 3 → ℝ, ∀ y : Fin 3 → ℝ, (∀ j, |y j| ≤ R) →
      (∀ e ∈ tr, (pinAt y).ConsistentAtPos id e.1 e.2) → ∀ j, |y j - w j| < 1 / 2 :=
  no_tree_confines 0 1 (by decide) R hR K

/-! ### A hypothesis that outlives the points of its box -/

namespace SegEx

/-- The hypothesis `x₀ ≥ 1, x₀ ≤ 0, x₁ ≥ 1, x₁ ≤ -1, x₂ ≥ 1, x₂ ≤ -1`: in normal form the
segment `[0, 1] × {0} × {0}`. -/
def segD : Slot (Fin 3) → ℤ := fun s => if s.1 = 0 ∧ s.2 = false then 0 else 1

/-- The first query `(1/2, 1/2, 1/2)` and its answer `(+, -, -)`. -/
noncomputable def q₁ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

@[inherit_doc q₁] def z₁ : Fin 3 → Bool := ![true, false, false]

/-- The second query `(1/2, -1/2, -1/2)` and its answer `(-, +, +)`. -/
noncomputable def q₂ : Fin 3 → ℝ := ![1 / 2, -1 / 2, -1 / 2]

@[inherit_doc q₂] def z₂ : Fin 3 → Bool := ![false, true, true]

/-- The point `(1/2, 0, 0)` of the segment. -/
noncomputable def mid : Fin 3 → ℝ := ![1 / 2, 0, 0]

theorem slot_cases (s : Slot (Fin 3)) :
    s = (0, true) ∨ s = (0, false) ∨ s = (1, true) ∨ s = (1, false) ∨ s = (2, true) ∨
      s = (2, false) := by
  obtain ⟨j, b⟩ := s
  fin_cases j <;> cases b <;> simp

theorem segD_infeasible : ∃ i, 0 < segD (i, true) + segD (i, false) := ⟨0, by decide⟩

theorem half_segD : Full.half segD = 1 := by
  have h : (Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin 3 => ((segD (i, true) : ℝ) + (segD (i, false) : ℝ))) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Fin 3)) ?_)
    · fin_cases i <;> norm_num [segD]
    · norm_num [segD]
  unfold Full.half
  rw [h]
  norm_num

theorem cons_q₁ : Full.Cons segD q₁ z₁ := by
  intro s _ hmax _
  have h1 := hmax (1, false) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₁] at h1
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₁] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₁] at h1
  · rfl

theorem cons_q₂ : Full.Cons segD q₂ z₂ := by
  intro s _ hmax _
  have h1 := hmax (1, true) (Finset.mem_univ _)
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₂] at h1
  · rfl
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₂] at h1
  · rfl
  · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
    norm_num [segD, q₂] at h1

/-- The points of least maximum surplus of `segD` are the points of `[0, 1] × {0} × {0}`. -/
theorem box_of_top_le (y : Fin 3 → ℝ)
    (h : (Full.hyp segD).top TwoDim.icast y ≤ Full.half segD) :
    0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0 ∧ y 2 = 0 := by
  rw [half_segD] at h
  have key : ∀ s : Slot (Fin 3), (Full.hyp segD).surplus TwoDim.icast y s ≤ 1 :=
    fun s => ((Full.hyp segD).surplus_le_top TwoDim.icast y (Finset.mem_univ s)).trans h
  have a1 := key (0, true)
  have a2 := key (0, false)
  have a3 := key (1, true)
  have a4 := key (1, false)
  have a5 := key (2, true)
  have a6 := key (2, false)
  rw [Full.surplus_hyp] at a1 a2 a3 a4 a5 a6
  norm_num [segD] at a1 a2 a3 a4 a5 a6
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mid_in_box : (Full.hyp segD).top TwoDim.icast mid ≤ Full.half segD := by
  rw [half_segD]
  refine Hyp.top_le fun s _ => ?_
  rcases slot_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Full.surplus_hyp] <;>
    norm_num [segD, mid]

end SegEx

open SegEx in
/-- **A hypothesis that outlives the points of its box, under queries that are still
possible.** The infeasible hypothesis `segD` (the segment `[0, 1] × {0} × {0}`, demands at
most `1`) agrees with the answer `(+, -, -)` at `(1/2, 1/2, 1/2)` and with the answer
`(-, +, +)` at `(1/2, -1/2, -1/2)`; the second query agrees, as a pinned hypothesis, with the
first answer; no point of least maximum surplus of `segD` whose first coordinate is an
integer agrees with both answers; the point `(1/2, 0, 0)` of least maximum surplus does. -/
theorem Full.segment_outlives_points :
    (∃ i, 0 < segD (i, true) + segD (i, false)) ∧ (∀ s, segD s ≤ 1) ∧
      Full.Cons segD q₁ z₁ ∧ Full.Cons segD q₂ z₂ ∧
      (pinAt q₂).ConsistentAtPos id q₁ z₁ ∧
      (∀ y : Fin 3 → ℝ, (Full.hyp segD).top TwoDim.icast y ≤ Full.half segD →
        (∃ m : ℤ, y 0 = m) →
        ¬ ((pinAt y).ConsistentAtPos id q₁ z₁ ∧ (pinAt y).ConsistentAtPos id q₂ z₂)) ∧
      (Full.hyp segD).top TwoDim.icast mid ≤ Full.half segD ∧
      (pinAt mid).ConsistentAtPos id q₁ z₁ ∧ (pinAt mid).ConsistentAtPos id q₂ z₂ := by
  refine ⟨segD_infeasible, fun s => ?_, cons_q₁, cons_q₂, ?_, fun y hy hm => ?_, mid_in_box,
    ?_, ?_⟩
  · unfold segD
    split_ifs <;> norm_num
  · rw [pinAt_consistentAtPos_iff]
    refine ⟨1, by norm_num [sp, sgn, q₁, q₂, z₁], fun j => ?_⟩
    fin_cases j <;> norm_num [sp, sgn, q₁, q₂, z₁]
  · obtain ⟨h0, h1, h2, h3⟩ := box_of_top_le y hy
    obtain ⟨m, hm⟩ := hm
    have hm01 : m = 0 ∨ m = 1 := by
      rw [hm] at h0 h1
      have h0' : (0 : ℤ) ≤ m := by exact_mod_cast h0
      have h1' : m ≤ (1 : ℤ) := by exact_mod_cast h1
      omega
    rintro ⟨hc1, hc2⟩
    rw [pinAt_consistentAtPos_iff] at hc1 hc2
    rcases hm01 with rfl | rfl
    · obtain ⟨i, -, hall⟩ := hc1
      have := hall 0
      fin_cases i <;> norm_num [sp, sgn, q₁, z₁, hm, h2, h3] at this
    · obtain ⟨i, -, hall⟩ := hc2
      have := hall 0
      fin_cases i <;> norm_num [sp, sgn, q₂, z₂, hm, h2, h3] at this
  · rw [pinAt_consistentAtPos_iff]
    refine ⟨1, by norm_num [sp, sgn, q₁, mid, z₁], fun j => ?_⟩
    fin_cases j <;> norm_num [sp, sgn, q₁, mid, z₁]
  · rw [pinAt_consistentAtPos_iff]
    refine ⟨1, by norm_num [sp, sgn, q₂, mid, z₂], fun j => ?_⟩
    fin_cases j <;> norm_num [sp, sgn, q₂, mid, z₂]

namespace Full

/-- **Outside its box a hypothesis agrees with some answer.** If the maximum surplus of the
full hypothesis `d` at `p` exceeds its least value `half d`, then `d` agrees with the label
vector that labels each coordinate by its slot of larger surplus. -/
theorem exists_cons_of_half_lt (d : Slot ι → ℤ) (p : ι → ℝ)
    (h : half d < (hyp d).top TwoDim.icast p) : ∃ z : ι → Bool, Cons d p z := by
  classical
  refine ⟨fun j => decide ((hyp d).surplus TwoDim.icast p (j, false)
    ≤ (hyp d).surplus TwoDim.icast p (j, true)), ?_⟩
  rintro ⟨j, b⟩ hs hmax -
  have htop : (hyp d).top TwoDim.icast p ≤ (hyp d).surplus TwoDim.icast p (j, b) :=
    Hyp.top_le hmax
  cases b
  · -- the slot `(j, -)` is maximal: the slot `(j, +)` lies strictly below
    have h1 := hmax (j, true) (Finset.mem_univ _)
    have hlt : (hyp d).surplus TwoDim.icast p (j, true)
        < (hyp d).surplus TwoDim.icast p (j, false) := by
      refine lt_of_le_of_ne h1 fun heq => ?_
      have hg := gap_le_half d j
      have e1 := surplus_hyp d p j true
      have e2 := surplus_hyp d p j false
      simp only [↓reduceIte, Bool.false_eq_true] at e1 e2
      rw [e1, e2] at heq
      rw [e2] at htop
      linarith
    simpa using hlt
  · have h1 := hmax (j, false) (Finset.mem_univ _)
    simpa using h1

end Full

open SegEx in
/-- **No query on the lattice of the pinned points refutes the segment any more.** At every
point `p` that agrees, as a pinned hypothesis, with the answer `(+, -, -)` at
`(1/2, 1/2, 1/2)` and with the answer `(-, +, +)` at `(1/2, -1/2, -1/2)`, and whose
coordinates are all integers or all integers plus `1/2`, the hypothesis `segD` agrees with
some answer. -/
theorem Full.segment_survives_lattice_query (p : Fin 3 → ℝ)
    (hlat : (∀ j, ∃ m : ℤ, p j = m) ∨ (∀ j, ∃ m : ℤ, p j = m + 1 / 2))
    (h1 : (pinAt p).ConsistentAtPos id q₁ z₁) (h2 : (pinAt p).ConsistentAtPos id q₂ z₂) :
    ∃ z : Fin 3 → Bool, Full.Cons segD p z := by
  refine Full.exists_cons_of_half_lt segD p ?_
  by_contra hle
  have hle := not_lt.1 hle
  rcases hlat with hint | hhalf
  · exact Full.segment_outlives_points.2.2.2.2.2.1 p hle (hint 0) ⟨h1, h2⟩
  · obtain ⟨-, -, hp1, -⟩ := box_of_top_le p hle
    obtain ⟨m, hm⟩ := hhalf 1
    rw [hp1] at hm
    have : (2 * m + 1 : ℤ) = 0 := by
      have : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega

end SPLP
