import Mathlib
import SPLP.NearestPoint

/-!
# Steep crossings: when a surviving hypothesis contains a surviving point

`SPLP/NearestPoint.lean` shows that a full hypothesis `d` that agrees with a list of answers
whose labels have a common target contains a point that agrees with all of them. Here the
condition is weakened to the absence of a *steep crossing*, and it is shown that a strategy
which only asks points that are still possible never produces a steep crossing for a
hypothesis with at most one coordinate of positive length. Labels are judged with the weak
convention; a list of answers is a list of pairs (query, label vector).

* `Full.boxDist d p`: the distance `top p - half d` from `p` to the box of `d`.
* `Full.NoSteep d tr`: whenever a coordinate `j` is labelled `+` at a query `a` of the list
  and `-` at a query `b`, the query `a` lies above `b` in the coordinate `j` by less than
  `boxDist d a + boxDist d b`.
* `Full.exists_point_of_noSteep`: **without a steep crossing, a point of the box survives.**
  If `d` agrees with every answer of the list and the list has no steep crossing for `d`,
  there is a point `y` of least maximum surplus of `d` such that the pinned hypothesis
  `pinAt y` agrees with every answer of the list. The point need not be half-integral.
* `Full.noSteep_of_alive`: let every coordinate of `d` except possibly `j₀` be pinned (its two
  demands add up to the largest sum). If every query of the list, as a pinned hypothesis,
  agrees with all earlier answers of the list, the list has no steep crossing for `d`.
* `Full.exists_point_of_alive`: so for such `d`, a list of answers in which every query is a
  point that agrees with the earlier answers, and with all of which `d` agrees, leaves a
  point of the box of `d` that agrees with all of them.
* `Full.two_dim_exists_point_of_alive`: on two coordinates this covers every infeasible full
  hypothesis.
* `Full.alive_instance`: an instance with a hypothesis of positive length and a crossing: the
  segment `{1} × [-3, 3]`, the answer `(+, +)` at `(0, 1)` and the answer `(-, -)` at
  `(2, 0)`; the second query agrees with the first answer, and the second coordinate is
  labelled `+` at `1` and `-` at `0`. `Full.alive_instance_pinned`: its first coordinate is
  pinned.

`Full.exists_point_of_alive` for hypotheses with two or more coordinates of positive length
is not proved here; it is `Full.exists_point_of_alive_all` in `SPLP/AliveSubBox.lean`, by a
different argument.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A pinned hypothesis that agrees with `z` at `p` lies, in some coordinate, farther in front
of `p` (seen along the labels) than it lies behind `p` in any given coordinate. -/
theorem pinAt_forward {y p : ι → ℝ} {z : ι → Bool} (h : (pinAt y).ConsistentAtPos id p z)
    (j : ι) : ∃ m, sgn (z j) * (p j - y j) < sgn (z m) * (y m - p m) := by
  obtain ⟨⟨m, c⟩, -, hmax⟩ := Finset.exists_max_image (pinAt y).S
    (fun s => (pinAt y).surplus id p s) (pinAt y).ne
  have hpos : 0 < (pinAt y).surplus id p (m, c) := by
    have h1 := hmax (j, true) (Finset.mem_univ _)
    have h2 := hmax (j, false) (Finset.mem_univ _)
    rw [surplus_pinAt] at h1 h2
    simp only [sgn, ↓reduceIte, Bool.false_eq_true] at h1 h2
    linarith
  have hz : z m = c := h (m, c) (Finset.mem_univ _) hmax hpos
  refine ⟨m, ?_⟩
  have hle := hmax (j, !z j) (Finset.mem_univ _)
  have hne : (pinAt y).surplus id p (j, !z j) ≠ (pinAt y).surplus id p (m, c) := by
    intro heq
    have := h (j, !z j) (Finset.mem_univ _) (fun u hu => by rw [heq]; exact hmax u hu)
      (by rw [heq]; exact hpos)
    simp at this
  have hlt := lt_of_le_of_ne hle hne
  rw [surplus_pinAt, surplus_pinAt] at hlt
  simp only at hlt
  rw [← hz] at hlt
  have hs : sgn (!z j) = -sgn (z j) := by cases z j <;> simp [sgn]
  rw [hs] at hlt
  nlinarith

namespace Full

/-- The distance from `p` to the box of `d`: the excess of the maximum surplus at `p` over
its least value. -/
noncomputable def boxDist (d : Slot ι → ℤ) (p : ι → ℝ) : ℝ :=
  (hyp d).top TwoDim.icast p - half d

theorem boxDist_pos (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) : 0 < boxDist d p := by
  have := half_lt_top d hinf h
  unfold boxDist
  linarith

/-- A coordinate labelled `+` at `p`: the box reaches above `p j - boxDist d p`. -/
theorem lt_hi_of_true (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) (j : ι) (hz : z j = true) :
    p j - boxDist d p < half d - d (j, false) := by
  have := surplus_lt_top_of_ne d hinf h j false (by simp [hz])
  rw [surplus_hyp] at this
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  unfold boxDist
  linarith

/-- A coordinate labelled `-` at `p`: the box reaches below `p j + boxDist d p`. -/
theorem lo_lt_of_false (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    {p : ι → ℝ} {z : ι → Bool} (h : Cons d p z) (j : ι) (hz : z j = false) :
    (d (j, true) : ℝ) - half d < p j + boxDist d p := by
  have := surplus_lt_top_of_ne d hinf h j true (by simp [hz])
  rw [surplus_hyp] at this
  simp only [↓reduceIte] at this
  unfold boxDist
  linarith

/-- In a pinned coordinate the distance to the box is at least the distance to the pin. -/
theorem abs_le_boxDist (d : Slot ι → ℤ) (p : ι → ℝ) (i : ι)
    (hi : (d (i, true) : ℝ) + d (i, false) = 2 * half d) :
    |(d (i, true) : ℝ) - half d - p i| ≤ boxDist d p := by
  have h1 := (hyp d).surplus_le_top TwoDim.icast p (Finset.mem_univ (i, true))
  have h2 := (hyp d).surplus_le_top TwoDim.icast p (Finset.mem_univ (i, false))
  rw [surplus_hyp] at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  unfold boxDist
  rw [abs_le]
  constructor <;> linarith

/-- **No steep crossing.** Whenever a coordinate `j` is labelled `+` at the query `a` and `-`
at the query `b` of the list, `a` lies above `b` in the coordinate `j` by less than the sum
of the distances from the two queries to the box of `d`. -/
def NoSteep (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) : Prop :=
  ∀ a ∈ tr, ∀ b ∈ tr, ∀ j, a.2 j = true → b.2 j = false →
    a.1 j - b.1 j < boxDist d a.1 + boxDist d b.1

open Classical in
/-- The lower end of the box in the coordinate `j` and the lower limits set by the answers
that label `j` with `+`. -/
noncomputable def lowSet (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) (j : ι) :
    Finset ℝ :=
  insert ((d (j, true) : ℝ) - half d)
    ((tr.toFinset.filter fun a => a.2 j = true).image fun a => a.1 j - boxDist d a.1)

open Classical in
/-- The upper end of the box in the coordinate `j` and the upper limits set by the answers
that label `j` with `-`. -/
noncomputable def highSet (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) (j : ι) :
    Finset ℝ :=
  insert (half d - (d (j, false) : ℝ))
    ((tr.toFinset.filter fun a => a.2 j = false).image fun a => a.1 j + boxDist d a.1)

/-- The point chosen in `exists_point_of_noSteep`: in each coordinate the midpoint between
the largest lower limit and the least upper limit. -/
noncomputable def midPoint (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) : ι → ℝ :=
  fun j => ((lowSet d tr j).max' (Finset.insert_nonempty _ _)
    + (highSet d tr j).min' (Finset.insert_nonempty _ _)) / 2

theorem mem_lowSet {d : Slot ι → ℤ} {tr : List ((ι → ℝ) × (ι → Bool))} {j : ι} {l : ℝ}
    (hl : l ∈ lowSet d tr j) :
    l = (d (j, true) : ℝ) - half d ∨ ∃ a ∈ tr, a.2 j = true ∧ l = a.1 j - boxDist d a.1 := by
  classical
  unfold lowSet at hl
  rcases Finset.mem_insert.1 hl with h | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    exact Or.inr ⟨a, List.mem_toFinset.1 ha1, ha2, rfl⟩

theorem mem_highSet {d : Slot ι → ℤ} {tr : List ((ι → ℝ) × (ι → Bool))} {j : ι} {u : ℝ}
    (hu : u ∈ highSet d tr j) :
    u = half d - (d (j, false) : ℝ) ∨
      ∃ a ∈ tr, a.2 j = false ∧ u = a.1 j + boxDist d a.1 := by
  classical
  unfold highSet at hu
  rcases Finset.mem_insert.1 hu with h | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    exact Or.inr ⟨a, List.mem_toFinset.1 ha1, ha2, rfl⟩

theorem low_mem (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) (j : ι)
    {a : (ι → ℝ) × (ι → Bool)} (ha : a ∈ tr) (hz : a.2 j = true) :
    a.1 j - boxDist d a.1 ∈ lowSet d tr j := by
  classical
  unfold lowSet
  exact Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, hz⟩, rfl⟩)

theorem high_mem (d : Slot ι → ℤ) (tr : List ((ι → ℝ) × (ι → Bool))) (j : ι)
    {a : (ι → ℝ) × (ι → Bool)} (ha : a ∈ tr) (hz : a.2 j = false) :
    a.1 j + boxDist d a.1 ∈ highSet d tr j := by
  classical
  unfold highSet
  exact Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, hz⟩, rfl⟩)

/-- **Without a steep crossing, a point of the box survives.** If the infeasible full
hypothesis `d` agrees with every answer of the list `tr` and the list has no steep crossing
for `d`, there is a point `y` of least maximum surplus of `d` such that the pinned hypothesis
at `y` agrees with every answer of the list. -/
theorem exists_point_of_noSteep (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((ι → ℝ) × (ι → Bool))) (hc : ∀ a ∈ tr, Cons d a.1 a.2) (hs : NoSteep d tr) :
    ∃ y : ι → ℝ, (hyp d).top TwoDim.icast y ≤ half d ∧
      ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2 := by
  -- every lower limit lies below every upper limit
  have hF1 : ∀ j, ∀ l ∈ lowSet d tr j, ∀ u ∈ highSet d tr j, l ≤ u := by
    intro j l hl u hu
    have hgap := gap_le_half d j
    rcases mem_lowSet hl with rfl | ⟨a, ha, haz, rfl⟩ <;>
      rcases mem_highSet hu with rfl | ⟨b, hb, hbz, rfl⟩
    · linarith
    · exact (lo_lt_of_false d hinf (hc b hb) j hbz).le
    · exact (lt_hi_of_true d hinf (hc a ha) j haz).le
    · have := hs a ha b hb j haz hbz
      linarith
  have hF2 : ∀ j, ∀ a ∈ tr, a.2 j = true → ∀ u ∈ highSet d tr j,
      a.1 j - boxDist d a.1 < u := by
    intro j a ha haz u hu
    rcases mem_highSet hu with rfl | ⟨b, hb, hbz, rfl⟩
    · exact lt_hi_of_true d hinf (hc a ha) j haz
    · have := hs a ha b hb j haz hbz
      linarith
  have hF3 : ∀ j, ∀ b ∈ tr, b.2 j = false → ∀ l ∈ lowSet d tr j,
      l < b.1 j + boxDist d b.1 := by
    intro j b hb hbz l hl
    rcases mem_lowSet hl with rfl | ⟨a, ha, haz, rfl⟩
    · exact lo_lt_of_false d hinf (hc b hb) j hbz
    · have := hs a ha b hb j haz hbz
      linarith
  have hlw : ∀ j, (lowSet d tr j).max' (Finset.insert_nonempty _ _) ∈ lowSet d tr j :=
    fun j => Finset.max'_mem _ _
  have huw : ∀ j, (highSet d tr j).min' (Finset.insert_nonempty _ _) ∈ highSet d tr j :=
    fun j => Finset.min'_mem _ _
  have hlo : ∀ j, (d (j, true) : ℝ) - half d ∈ lowSet d tr j := fun j => by
    unfold lowSet
    exact Finset.mem_insert_self _ _
  have hhi : ∀ j, half d - (d (j, false) : ℝ) ∈ highSet d tr j := fun j => by
    unfold highSet
    exact Finset.mem_insert_self _ _
  -- the chosen point lies in the box
  have hbox1 : ∀ j, (d (j, true) : ℝ) - half d ≤ midPoint d tr j := by
    intro j
    have h1 := Finset.le_max' (lowSet d tr j) _ (hlo j)
    have h2 := hF1 j _ (hlo j) _ (huw j)
    unfold midPoint
    linarith
  have hbox2 : ∀ j, midPoint d tr j ≤ half d - (d (j, false) : ℝ) := by
    intro j
    have h1 := Finset.min'_le (highSet d tr j) _ (hhi j)
    have h2 := hF1 j _ (hlw j) _ (hhi j)
    unfold midPoint
    linarith
  have htop : (hyp d).top TwoDim.icast (midPoint d tr) ≤ half d := by
    refine Hyp.top_le ?_
    rintro ⟨j, b⟩ -
    rw [surplus_hyp]
    have h1 := hbox1 j
    have h2 := hbox2 j
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  refine ⟨midPoint d tr, htop, fun a ha => ?_⟩
  refine Hyp.pinAt_consistentAtPos TwoDim.icast (hyp d) (hc a ha) (top_pos d hinf a.1)
    (fun j => ?_)
  have hD : boxDist d a.1 ≤
      (hyp d).top TwoDim.icast a.1 - (hyp d).top TwoDim.icast (midPoint d tr) := by
    unfold boxDist
    linarith
  refine lt_of_lt_of_le ?_ hD
  cases haz : a.2 j
  · -- label `-`: the point lies below `a.1 j + boxDist`
    have h1 := Finset.min'_le (highSet d tr j) _ (high_mem d tr j ha haz)
    have h2 := hF3 j a ha haz _ (hlw j)
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    unfold midPoint
    linarith
  · -- label `+`: the point lies above `a.1 j - boxDist`
    have h1 := Finset.le_max' (lowSet d tr j) _ (low_mem d tr j ha haz)
    have h2 := hF2 j a ha haz _ (huw j)
    simp only [sgn, ↓reduceIte]
    unfold midPoint
    linarith

/-- **Queries that are still possible make no steep crossing**, for a hypothesis with at most
one coordinate of positive length. Let every coordinate other than `j₀` be pinned, let `d`
agree with every answer of the list, and let every query of the list, as a pinned hypothesis,
agree with all earlier answers of the list. Then the list has no steep crossing for `d`. -/
theorem noSteep_of_alive (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (j₀ : ι) (hpin : ∀ i, i ≠ j₀ → (d (i, true) : ℝ) + d (i, false) = 2 * half d)
    (tr : List ((ι → ℝ) × (ι → Bool))) (hc : ∀ a ∈ tr, Cons d a.1 a.2)
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) :
    NoSteep d tr := by
  intro a ha b hb j haz hbz
  have hDa := boxDist_pos d hinf (hc a ha)
  have hDb := boxDist_pos d hinf (hc b hb)
  by_cases hj : j = j₀
  · have hab : a ≠ b := by
      rintro rfl
      rw [haz] at hbz
      exact absurd hbz (by simp)
    have hsym : (pinAt b.1).ConsistentAtPos id a.1 a.2 ∨
        (pinAt a.1).ConsistentAtPos id b.1 b.2 := by
      have h' : tr.Pairwise (fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2 ∨
          (pinAt a.1).ConsistentAtPos id b.1 b.2) := halive.imp (fun h => Or.inl h)
      have : Std.Symm (fun a b : (ι → ℝ) × (ι → Bool) =>
          (pinAt b.1).ConsistentAtPos id a.1 a.2 ∨ (pinAt a.1).ConsistentAtPos id b.1 b.2) :=
        ⟨fun _ _ hxy => hxy.symm⟩
      exact h'.forall ha hb hab
    -- a coordinate `m` in which the later query lies far in front of the earlier one
    have key : ∀ m, m ≠ j → ∀ e : ℝ, (e = 1 ∨ e = -1) →
        e * (b.1 m - a.1 m) ≤ boxDist d a.1 + boxDist d b.1 := by
      intro m hm e he
      have h1 := abs_le.1 (abs_le_boxDist d a.1 m (hpin m (fun h => hm (h.trans hj.symm))))
      have h2 := abs_le.1 (abs_le_boxDist d b.1 m (hpin m (fun h => hm (h.trans hj.symm))))
      rcases he with rfl | rfl <;> linarith
    have hsgn : ∀ c : Bool, sgn c = 1 ∨ sgn c = -1 := fun c => by cases c <;> simp [sgn]
    rcases hsym with h | h
    · obtain ⟨m, hm⟩ := pinAt_forward h j
      rw [haz] at hm
      simp only [sgn, ↓reduceIte] at hm
      by_cases hmj : m = j
      · subst hmj
        rw [haz] at hm
        simp only [↓reduceIte] at hm
        linarith
      · have := key m hmj _ (hsgn (a.2 m))
        simp only [sgn] at this
        linarith
    · obtain ⟨m, hm⟩ := pinAt_forward h j
      rw [hbz] at hm
      simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hmj : m = j
      · subst hmj
        rw [hbz] at hm
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        linarith
      · have := key m hmj (-sgn (b.2 m)) (by rcases hsgn (b.2 m) with h | h <;> simp [h])
        simp only [sgn] at this
        linarith
  · have h1 := lt_hi_of_true d hinf (hc a ha) j haz
    have h2 := lo_lt_of_false d hinf (hc b hb) j hbz
    have h3 := hpin j hj
    linarith

/-- **A strategy that asks only points that are still possible.** Let every coordinate of the
infeasible full hypothesis `d` other than `j₀` be pinned. If `d` agrees with every answer of
the list and every query of the list, as a pinned hypothesis, agrees with all earlier answers
of the list, then some point of least maximum surplus of `d` agrees, as a pinned hypothesis,
with every answer of the list. -/
theorem exists_point_of_alive (d : Slot ι → ℤ) (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (j₀ : ι) (hpin : ∀ i, i ≠ j₀ → (d (i, true) : ℝ) + d (i, false) = 2 * half d)
    (tr : List ((ι → ℝ) × (ι → Bool))) (hc : ∀ a ∈ tr, Cons d a.1 a.2)
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) :
    ∃ y : ι → ℝ, (hyp d).top TwoDim.icast y ≤ half d ∧
      ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2 :=
  exists_point_of_noSteep d hinf tr hc (noSteep_of_alive d hinf j₀ hpin tr hc halive)

/-- **Two coordinates.** For every infeasible full hypothesis `d` on two coordinates: if `d`
agrees with every answer of the list and every query of the list, as a pinned hypothesis,
agrees with all earlier answers of the list, then some point of least maximum surplus of `d`
agrees, as a pinned hypothesis, with every answer of the list. -/
theorem two_dim_exists_point_of_alive (d : Slot (Fin 2) → ℤ)
    (hinf : ∃ i, 0 < d (i, true) + d (i, false))
    (tr : List ((Fin 2 → ℝ) × (Fin 2 → Bool))) (hc : ∀ a ∈ tr, Cons d a.1 a.2)
    (halive : tr.Pairwise fun a b => (pinAt b.1).ConsistentAtPos id a.1 a.2) :
    ∃ y : Fin 2 → ℝ, (hyp d).top TwoDim.icast y ≤ half d ∧
      ∀ a ∈ tr, (pinAt y).ConsistentAtPos id a.1 a.2 := by
  obtain ⟨i, hi⟩ := exists_gap_eq_half d
  refine exists_point_of_alive d hinf (if i = 0 then 1 else 0) (fun i' hi' => ?_) tr hc halive
  have : i' = i := by
    fin_cases i <;> fin_cases i' <;> simp_all
  rw [this]
  exact hi

end Full

/-! ### An instance with a crossing -/

namespace TargetEx

/-- The first query of the instance, `(0, 1)`. -/
noncomputable def q₁ : Fin 2 → ℝ := ![0, 1]

/-- The second query of the instance, `(2, 0)`. -/
noncomputable def q₂ : Fin 2 → ℝ := ![2, 0]

end TargetEx

open TargetEx in
/-- **An instance.** The hypothesis `x₀ ≥ 2, x₀ ≤ 0, x₁ ≥ -2, x₁ ≤ 2` (the segment
`{1} × [-3, 3]`, whose second coordinate is not pinned) agrees with the answer `(+, +)` at
`(0, 1)` and with the answer `(-, -)` at `(2, 0)`; the second query, as a pinned hypothesis,
agrees with the first answer; and the second coordinate is labelled `+` at `1` and `-` at
`0`, a crossing. So `Full.exists_point_of_alive` applies to a list with a crossing. -/
theorem Full.alive_instance :
    Full.Cons exD q₁ (fun _ => true) ∧ Full.Cons exD q₂ (fun _ => false) ∧
      (pinAt q₂).ConsistentAtPos id q₁ (fun _ => true) ∧ q₂ 1 < q₁ 1 ∧
      [(q₁, fun _ => true), (q₂, fun _ => false)].Pairwise
        (fun a b : (Fin 2 → ℝ) × (Fin 2 → Bool) => (pinAt b.1).ConsistentAtPos id a.1 a.2) := by
  have h3 : (pinAt q₂).ConsistentAtPos id q₁ (fun _ => true) := by
    intro s _ hmax _
    have h1 := hmax (0, true) (Finset.mem_univ _)
    rcases slot_cases s with rfl | rfl | rfl | rfl
    · rfl
    · rw [surplus_pinAt, surplus_pinAt] at h1
      norm_num [q₁, q₂, sgn] at h1
    · rfl
    · rw [surplus_pinAt, surplus_pinAt] at h1
      norm_num [q₁, q₂, sgn] at h1
  refine ⟨?_, ?_, h3, by norm_num [q₁, q₂], ?_⟩
  · intro s _ hmax _
    have h1 := hmax (0, true) (Finset.mem_univ _)
    rcases slot_cases s with rfl | rfl | rfl | rfl
    · rfl
    · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
      norm_num [exD, q₁] at h1
    · rfl
    · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
      norm_num [exD, q₁] at h1
  · intro s _ hmax _
    have h1 := hmax (0, false) (Finset.mem_univ _)
    rcases slot_cases s with rfl | rfl | rfl | rfl
    · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
      norm_num [exD, q₂] at h1
    · rfl
    · rw [Full.surplus_hyp, Full.surplus_hyp] at h1
      norm_num [exD, q₂] at h1
    · rfl
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact h3

open TargetEx in
/-- In the instance every coordinate other than the second is pinned, so the assumption of
`Full.noSteep_of_alive` and `Full.exists_point_of_alive` on the hypothesis holds with
`j₀ = 1`. -/
theorem Full.alive_instance_pinned :
    ∀ i : Fin 2, i ≠ 1 → (exD (i, true) : ℝ) + exD (i, false) = 2 * Full.half exD := by
  have h1 : (Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin 2 => ((exD (i, true) : ℝ) + (exD (i, false) : ℝ))) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_)) ?_
    · fin_cases i <;> norm_num [exD]
    · have h := Finset.le_sup' (fun i : Fin 2 => ((exD (i, true) : ℝ) + (exD (i, false) : ℝ)))
        (Finset.mem_univ (0 : Fin 2))
      refine le_trans ?_ h
      norm_num [exD]
  intro i hi
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd rfl hi
  subst hi0
  unfold Full.half
  rw [h1]
  norm_num [exD]

end SPLP
