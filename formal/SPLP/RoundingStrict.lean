import Mathlib
import SPLP.RoundingGrid
import SPLP.Descent

/-!
# Rounding with exact labels: counterexamples at positive surplus

Demands are rounded down to multiples of a grid step `g` (`Hyp.floorTo`, see
`SPLP/RoundingGrid.lean`). Everything here uses one family on two coordinates, for an offset
`0 ≤ d < g`:

* `hypA g d`: slots `(0,+)` and `(1,+)` with demands `g` and `g + d`,
* `hypB g d`: slots `(0,-)` and `(1,-)` with demands `g + d` and `g`.

Each hypothesis can be met (`hypA_met`, `hypB_met`); no point is within less than `g` of
meeting both (`not_both_near`). Rounded down, all four demands are `g`, so at the origin each
rounded hypothesis has both slots tied at surplus `g > 0` (`floorTo_hypA_surplus`,
`floorTo_hypB_surplus`). The label rules `oraA d`, `oraB d` are
defined at every real point, are consistent with `hypA g d` and `hypB g d` respectively at
every real point in the sense of `Hyp.ConsistentAt`, the stronger convention
(`oraA_consistent`, `oraB_consistent`), and differ only on the line `p 1 - p 0 = d`
(`oraA_eq_oraB`).

What the examples show. The rounded hypotheses are judged with the weak convention
`Hyp.ConsistentAtPos`, at points where their maximum surplus is positive.

* `single_fail`: one hypothesis. For `0 < d < g` the label of `oraA d` at the origin is not a
  label for the rounded hypothesis. An oracle that is exact for the true demands is not an
  oracle for the rounded demands, at a grid point.
* `halfGrid_fail`: at a point of the half grid the same happens although one slot has strictly
  the largest rounded surplus (`g = 4`). So `Hyp.floorTo_consistentAtPos_of_unique` needs grid
  points.
* `rank_offGrid_fail`: the rank rounding of `SPLP/RoundingGrid.lean` is not label-equivalent
  to the original hypothesis at a point off the grid (`g = 10`).
* `common_oracle_off_line`, `onGrid_off_line`, `no_common_label`: two hypotheses. For
  `0 < d < g` one label rule is consistent with both `hypA g d` and `hypB g d` at every point
  off the line `p 1 - p 0 = d`, in particular at every point of the grid `g ℤ²`, and no label
  vector is consistent with both rounded hypotheses at the origin. So no rule that reads
  labels at grid points only, however many, yields labels for the rounded hypothesis of every
  hypothesis consistent with what it read.

What they do not show.

* The two-hypothesis example does not extend to a label rule defined on all half-integral
  points. By `floorTo_labels_of_lockstep` the answers along the half-step run from the origin
  determine one label vector, at every grid point, for the rounded form of every integer
  hypothesis consistent with them (in the convention `Hyp.ConsistentAt`); with
  `no_common_label` this excludes a common rule for `hypA g d` and `hypB g d` on those points
  (this last inference is not formalized). The run takes a number of queries linear in the
  range, so `floorTo_labels_of_lockstep` is a statement about information, not about cost; the
  cost is treated in `SPLP/RoundingLower.lean`.
* Nothing here is about a run of the price search, and nothing excludes a scheme that never
  needs labels for the rounded hypothesis at a point where its maximum is tied.
-/

namespace SPLP

/-- **A fine label rule determines the rounded labels.** Let `z n` be the labels received
along the half-step run from the origin and let `n ≥ B₀`, where `B₀` bounds twice every demand
of `H`. If the integer hypothesis `H` is consistent with these labels, then at every grid
point `x` the direction from `x` to the point reached after `n` steps is a label for `H`
rounded down. The label vector does not depend on `H`. -/
theorem floorTo_labels_of_lockstep {ι : Type*} {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ)
    (z : ℕ → ι → Bool)
    (hcons : ∀ n, H.ConsistentAt ival (halfRun z (fun _ => 0) n) (z n))
    (B₀ : ℕ) (hB₀ : ∀ s ∈ H.S, 2 * (H.a s : ℝ) ≤ B₀) (n : ℕ) (hn : B₀ ≤ n)
    {x : ι → ℝ} (hx : OnGrid g x) :
    (H.floorTo g).ConsistentAtPos ival x (dirLabel x (halfRun z (fun _ => 0) n)) := by
  have hI : H.IntAt ival (fun _ => (0 : ℝ)) :=
    H.intAt_of_int ival _ (fun v => ⟨v, rfl⟩) (fun _ => ⟨0, by simp⟩)
  have hB : ∀ s ∈ H.S, 2 * H.surplus ival (fun _ => (0 : ℝ)) s ≤ B₀ := by
    intro s hs
    have h := hB₀ s hs
    simp only [Hyp.surplus, sp, ival, mul_zero, sub_zero]
    exact h
  have hmeet := lockstep_meets_demands z (fun _ => 0) hI hcons B₀ hB n hn
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  exact H.floorTo_consistentAtPos_of_near hg hx (fun s hs => lt_of_le_of_lt (hmeet s hs) hgr)

namespace RoundingStrict

/-- Points and label vectors on two coordinates. -/
abbrev Pt := Fin 2 → ℝ

/-- Label vectors on two coordinates. -/
abbrev Ans := Fin 2 → Bool

/-- Slots `(0,+)`, `(1,+)` with demands `g` and `g + d`. -/
def hypA (g d : ℤ) : Hyp (Fin 2) ℤ where
  S := {(0, true), (1, true)}
  ne := ⟨(0, true), by simp⟩
  a := fun s => if s.1 = 0 then g else g + d

/-- Slots `(0,-)`, `(1,-)` with demands `g + d` and `g`. -/
def hypB (g d : ℤ) : Hyp (Fin 2) ℤ where
  S := {(0, false), (1, false)}
  ne := ⟨(0, false), by simp⟩
  a := fun s => if s.1 = 0 then g + d else g

/-- A label rule on all real points for `hypA g d`. -/
noncomputable def oraA (d : ℤ) (p : Pt) : Ans :=
  fun i => if i = 0 then decide ((d : ℝ) ≤ p 1 - p 0) else decide (p 1 - p 0 ≤ (d : ℝ))

/-- A label rule on all real points for `hypB g d`. -/
noncomputable def oraB (d : ℤ) (p : Pt) : Ans :=
  fun i => if i = 0 then decide ((d : ℝ) < p 1 - p 0) else decide (p 1 - p 0 < (d : ℝ))

theorem mem_hypA {g d : ℤ} {s : Slot (Fin 2)} :
    s ∈ (hypA g d).S ↔ s = (0, true) ∨ s = (1, true) := by
  simp [hypA]

theorem mem_hypB {g d : ℤ} {s : Slot (Fin 2)} :
    s ∈ (hypB g d).S ↔ s = (0, false) ∨ s = (1, false) := by
  simp [hypB]

theorem oraA_zero (d : ℤ) (p : Pt) : oraA d p 0 = decide ((d : ℝ) ≤ p 1 - p 0) := by
  simp [oraA]

theorem oraA_one (d : ℤ) (p : Pt) : oraA d p 1 = decide (p 1 - p 0 ≤ (d : ℝ)) := by
  simp [oraA]

theorem oraB_zero (d : ℤ) (p : Pt) : oraB d p 0 = decide ((d : ℝ) < p 1 - p 0) := by
  simp [oraB]

theorem oraB_one (d : ℤ) (p : Pt) : oraB d p 1 = decide (p 1 - p 0 < (d : ℝ)) := by
  simp [oraB]

theorem hypA_surplus_zero (g d : ℤ) (x : Pt) :
    (hypA g d).surplus ival x (0, true) = g - x 0 := by
  simp [Hyp.surplus, hypA, sp, sgn, ival]

theorem hypA_surplus_one (g d : ℤ) (x : Pt) :
    (hypA g d).surplus ival x (1, true) = g + d - x 1 := by
  simp [Hyp.surplus, hypA, sp, sgn, ival]

theorem hypB_surplus_zero (g d : ℤ) (x : Pt) :
    (hypB g d).surplus ival x (0, false) = g + d + x 0 := by
  simp [Hyp.surplus, hypB, sp, sgn, ival]

theorem hypB_surplus_one (g d : ℤ) (x : Pt) :
    (hypB g d).surplus ival x (1, false) = g + x 1 := by
  simp [Hyp.surplus, hypB, sp, sgn, ival]

/-- The point `(g + d, g + d)` meets `hypA g d`. -/
theorem hypA_met {g d : ℤ} (hd0 : 0 ≤ d) :
    ∀ s ∈ (hypA g d).S, (hypA g d).surplus ival (fun _ => ((g + d : ℤ) : ℝ)) s ≤ 0 := by
  intro s hs
  have hd : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  rcases mem_hypA.1 hs with rfl | rfl
  · rw [hypA_surplus_zero]
    push_cast
    linarith
  · rw [hypA_surplus_one]
    push_cast
    linarith

/-- The point `(-(g + d), -(g + d))` meets `hypB g d`. -/
theorem hypB_met {g d : ℤ} (hd0 : 0 ≤ d) :
    ∀ s ∈ (hypB g d).S, (hypB g d).surplus ival (fun _ => -((g + d : ℤ) : ℝ)) s ≤ 0 := by
  intro s hs
  have hd : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  rcases mem_hypB.1 hs with rfl | rfl
  · rw [hypB_surplus_zero]
    push_cast
    linarith
  · rw [hypB_surplus_one]
    push_cast
    linarith

/-- At every point, `hypA g d` or `hypB g d` has a surplus of at least `g`: no point is within
less than `g` of meeting both. -/
theorem not_both_near {g d : ℤ} (hd0 : 0 ≤ d) (x : Pt) :
    (g : ℝ) ≤ (hypA g d).surplus ival x (0, true) ∨
      (g : ℝ) ≤ (hypB g d).surplus ival x (0, false) := by
  have hd : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  rw [hypA_surplus_zero, hypB_surplus_zero]
  rcases le_or_gt (x 0) 0 with h | h
  · left
    linarith
  · right
    linarith

/-- `oraA d` is consistent with `hypA g d` at every real point. -/
theorem oraA_consistent (g d : ℤ) (p : Pt) : (hypA g d).ConsistentAt ival p (oraA d p) := by
  intro s hs hmax _
  have m0 := hmax (0, true) (mem_hypA.2 (Or.inl rfl))
  have m1 := hmax (1, true) (mem_hypA.2 (Or.inr rfl))
  rcases mem_hypA.1 hs with rfl | rfl
  · rw [hypA_surplus_one, hypA_surplus_zero] at m1
    show oraA d p 0 = true
    rw [oraA_zero]
    exact decide_eq_true (by linarith)
  · rw [hypA_surplus_one, hypA_surplus_zero] at m0
    show oraA d p 1 = true
    rw [oraA_one]
    exact decide_eq_true (by linarith)

/-- `oraB d` is consistent with `hypB g d` at every real point. -/
theorem oraB_consistent (g d : ℤ) (p : Pt) : (hypB g d).ConsistentAt ival p (oraB d p) := by
  intro s hs hmax _
  have m0 := hmax (0, false) (mem_hypB.2 (Or.inl rfl))
  have m1 := hmax (1, false) (mem_hypB.2 (Or.inr rfl))
  rcases mem_hypB.1 hs with rfl | rfl
  · rw [hypB_surplus_one, hypB_surplus_zero] at m1
    show oraB d p 0 = false
    rw [oraB_zero]
    exact decide_eq_false (by intro h; linarith)
  · rw [hypB_surplus_one, hypB_surplus_zero] at m0
    show oraB d p 1 = false
    rw [oraB_one]
    exact decide_eq_false (by intro h; linarith)

/-- Off the line `p 1 - p 0 = d` the two rules agree. -/
theorem oraA_eq_oraB {d : ℤ} {p : Pt} (hp : p 1 - p 0 ≠ (d : ℝ)) : oraA d p = oraB d p := by
  have h0 : oraA d p 0 = oraB d p 0 := by
    rw [oraA_zero, oraB_zero, decide_eq_decide]
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hp), le_of_lt⟩
  have h1 : oraA d p 1 = oraB d p 1 := by
    rw [oraA_one, oraB_one, decide_eq_decide]
    exact ⟨fun h => lt_of_le_of_ne h hp, le_of_lt⟩
  have key : ∀ i : Fin 2, oraA d p i = oraB d p i := Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact funext key

/-! ### The rounded hypotheses at the origin -/

theorem floor_demand {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g) :
    g * ((g + d) / g) = g := by
  have h : (g + d) / g = 1 := by
    have h1 := Int.add_ediv_of_dvd_left (b := d) (dvd_refl g)
    rw [Int.ediv_self hg.ne', Int.ediv_eq_zero_of_lt hd0 hdg] at h1
    simpa using h1
  rw [h, mul_one]

theorem floorTo_hypA_surplus {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g)
    (s : Slot (Fin 2)) : ((hypA g d).floorTo g).surplus ival (fun _ => 0) s = g := by
  have h0 : g * (g / g) = g := by rw [Int.ediv_self hg.ne', mul_one]
  have h1 := floor_demand hg hd0 hdg
  simp only [Hyp.surplus, Hyp.floorTo, hypA, sp, ival, mul_zero, sub_zero]
  split_ifs
  · rw [h0]
  · rw [h1]

theorem floorTo_hypB_surplus {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g)
    (s : Slot (Fin 2)) : ((hypB g d).floorTo g).surplus ival (fun _ => 0) s = g := by
  have h0 : g * (g / g) = g := by rw [Int.ediv_self hg.ne', mul_one]
  have h1 := floor_demand hg hd0 hdg
  simp only [Hyp.surplus, Hyp.floorTo, hypB, sp, ival, mul_zero, sub_zero]
  split_ifs
  · rw [h1]
  · rw [h0]

/-- A label for the rounded `hypA` at the origin has `+` on the first coordinate. -/
theorem floorTo_hypA_label {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g) {z : Ans}
    (h : ((hypA g d).floorTo g).ConsistentAtPos ival (fun _ => 0) z) (i : Fin 2) :
    z i = true := by
  have hi : (i, true) ∈ (hypA g d).S := by
    fin_cases i <;> simp [hypA]
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  exact h (i, true) hi
    (fun u _ => le_of_eq
      ((floorTo_hypA_surplus hg hd0 hdg u).trans (floorTo_hypA_surplus hg hd0 hdg (i, true)).symm))
    (by rw [floorTo_hypA_surplus hg hd0 hdg]; exact hgr)

/-- A label for the rounded `hypB` at the origin has `-` on every coordinate. -/
theorem floorTo_hypB_label {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g) {z : Ans}
    (h : ((hypB g d).floorTo g).ConsistentAtPos ival (fun _ => 0) z) (i : Fin 2) :
    z i = false := by
  have hi : (i, false) ∈ (hypB g d).S := by
    fin_cases i <;> simp [hypB]
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  exact h (i, false) hi
    (fun u _ => le_of_eq
      ((floorTo_hypB_surplus hg hd0 hdg u).trans (floorTo_hypB_surplus hg hd0 hdg (i, false)).symm))
    (by rw [floorTo_hypB_surplus hg hd0 hdg]; exact hgr)

/-! ### Counterexamples -/

/-- **One hypothesis.** For `0 < d < g` the rule `oraA d` is consistent with `hypA g d` at
every real point (`oraA_consistent`), both slots of the rounded hypothesis have surplus `g > 0`
at the origin (`floorTo_hypA_surplus`), and the label of `oraA d` at the origin is not a label
for the rounded hypothesis. -/
theorem single_fail {g d : ℤ} (hd0 : 0 < d) (hdg : d < g) :
    ¬ ((hypA g d).floorTo g).ConsistentAtPos ival (fun _ => 0) (oraA d (fun _ => 0)) := by
  intro h
  have h0 := floorTo_hypA_label (by omega) hd0.le hdg h 0
  rw [oraA_zero] at h0
  have h1 : (d : ℝ) ≤ (0 : ℝ) - 0 := of_decide_eq_true h0
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd0
  linarith

/-- The point `(0, 2)`. -/
def pt02 : Pt := fun i => if i = 0 then 0 else 2

theorem pt02_zero : pt02 0 = 0 := by simp [pt02]

theorem pt02_one : pt02 1 = 2 := by simp [pt02]

/-- **Half-grid points.** Grid step `4`, demands `4` and `7`, query point `(0, 2)` on the half
grid `2 ℤ²`. The rounded surpluses are `4` and `2`, so the slot `(0,+)` is the unique rounded
maximizer, with positive surplus; the true surpluses are `4` and `5`, and the label of
`oraA 3` at this point is not a label for the rounded hypothesis. -/
theorem halfGrid_fail :
    ((hypA 4 3).floorTo 4).surplus ival pt02 (0, true) = 4 ∧
    ((hypA 4 3).floorTo 4).surplus ival pt02 (1, true) = 2 ∧
    ¬ ((hypA 4 3).floorTo 4).ConsistentAtPos ival pt02 (oraA 3 pt02) := by
  have e0 : ((hypA 4 3).floorTo 4).surplus ival pt02 (0, true) = 4 := by
    norm_num [Hyp.surplus, Hyp.floorTo, hypA, sp, sgn, ival, pt02]
  have e1 : ((hypA 4 3).floorTo 4).surplus ival pt02 (1, true) = 2 := by
    norm_num [Hyp.surplus, Hyp.floorTo, hypA, sp, sgn, ival, pt02]
  refine ⟨e0, e1, fun h => ?_⟩
  have h0 := h (0, true) ((mem_hypA (g := 4) (d := 3)).2 (Or.inl rfl)) (fun u hu => by
    have hu' : u ∈ (hypA 4 3).S := hu
    rcases mem_hypA.1 hu' with rfl | rfl
    · exact le_refl _
    · rw [e0, e1]; norm_num) (by rw [e0]; norm_num)
  have h1 : oraA 3 pt02 0 = true := h0
  rw [oraA_zero, pt02_zero, pt02_one] at h1
  have h2 : ((3 : ℤ) : ℝ) ≤ 2 - 0 := of_decide_eq_true h1
  norm_num at h2

/-- The rank that sends the remainders `0, 3, 7` modulo `10` to `0, 1, 2`. -/
def rank10 (r : ℤ) : ℤ := if r = 3 then 1 else if r = 7 then 2 else 0

/-- `rank10` is a rank for the remainders of `hypA 13 4` (demands `13` and `17`) modulo `10`. -/
theorem rankFor_rank10 : RankFor 10 rank10 (hypA 13 4) := by
  have e0 : (hypA 13 4).a (0, true) % 10 = 3 := by simp [hypA]
  have e1 : (hypA 13 4).a (1, true) % 10 = 7 := by simp [hypA]
  have r3 : rank10 3 = 1 := by simp [rank10]
  have r7 : rank10 7 = 2 := by simp [rank10]
  refine ⟨fun s hs u hu h => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rcases mem_hypA.1 hs with rfl | rfl <;> rcases mem_hypA.1 hu with rfl | rfl <;>
      simp only [e0, e1, r3, r7] at h ⊢ <;> omega
  · rcases mem_hypA.1 hs with rfl | rfl <;> simp only [e0, e1, r3, r7] <;> omega
  · rcases mem_hypA.1 hs with rfl | rfl <;> simp only [e0, e1, r3, r7] <;> omega
  · rcases mem_hypA.1 hs with rfl | rfl <;> simp only [e0, e1, r3, r7] <;> omega

/-- **Rank rounding off the grid.** Grid step `10`, demands `13` and `17`, ranked demands `11`
and `12`. At the point `(0, 2)` the label of `oraA 4`, which is consistent with the original
hypothesis at every real point, is not a label for the ranked hypothesis: the true surpluses
are `13` and `15`, the ranked ones `11` and `10`. -/
theorem rank_offGrid_fail :
    ¬ ((hypA 13 4).rankTo 10 rank10).ConsistentAtPos ival pt02 (oraA 4 pt02) := by
  have e0 : ((hypA 13 4).rankTo 10 rank10).surplus ival pt02 (0, true) = 11 := by
    norm_num [Hyp.surplus, Hyp.rankTo, hypA, sp, sgn, ival, pt02, rank10]
  have e1 : ((hypA 13 4).rankTo 10 rank10).surplus ival pt02 (1, true) = 10 := by
    norm_num [Hyp.surplus, Hyp.rankTo, hypA, sp, sgn, ival, pt02, rank10]
  intro h
  have h0 := h (0, true) ((mem_hypA (g := 13) (d := 4)).2 (Or.inl rfl)) (fun u hu => by
    have hu' : u ∈ (hypA 13 4).S := hu
    rcases mem_hypA.1 hu' with rfl | rfl
    · exact le_refl _
    · rw [e0, e1]; norm_num) (by rw [e0]; norm_num)
  have h1 : oraA 4 pt02 0 = true := h0
  rw [oraA_zero, pt02_zero, pt02_one] at h1
  have h2 : ((4 : ℤ) : ℝ) ≤ 2 - 0 := of_decide_eq_true h1
  norm_num at h2

/-- **Two hypotheses, one label rule.** At every real point off the line `p 1 - p 0 = d` the
rule `oraB d` is consistent with both `hypA g d` and `hypB g d`. -/
theorem common_oracle_off_line (g d : ℤ) {p : Pt} (hp : p 1 - p 0 ≠ (d : ℝ)) :
    (hypA g d).ConsistentAt ival p (oraB d p) ∧ (hypB g d).ConsistentAt ival p (oraB d p) := by
  refine ⟨?_, oraB_consistent g d p⟩
  rw [← oraA_eq_oraB hp]
  exact oraA_consistent g d p

/-- For `0 < d < g` no point of the grid `g ℤ²` lies on the line `p 1 - p 0 = d`. -/
theorem onGrid_off_line {g d : ℤ} (hd0 : 0 < d) (hdg : d < g) {p : Pt} (hp : OnGrid g p) :
    p 1 - p 0 ≠ (d : ℝ) := by
  obtain ⟨m0, h0⟩ := hp 0
  obtain ⟨m1, h1⟩ := hp 1
  intro h
  rw [h0, h1] at h
  have hz : g * (m1 - m0) = d := by
    have : ((g * (m1 - m0) : ℤ) : ℝ) = (d : ℝ) := by
      push_cast
      linear_combination h
    exact_mod_cast this
  have hg : 0 < g := by omega
  rcases le_or_gt (m1 - m0) 0 with hk | hk
  · have : g * (m1 - m0) ≤ g * 0 := mul_le_mul_of_nonneg_left hk hg.le
    omega
  · have : g * 1 ≤ g * (m1 - m0) := mul_le_mul_of_nonneg_left (by omega) hg.le
    omega

/-- **The rounded hypotheses have no common label at the origin**, where both have maximum
surplus `g > 0` (`floorTo_hypA_surplus`, `floorTo_hypB_surplus`). -/
theorem no_common_label {g d : ℤ} (hg : 0 < g) (hd0 : 0 ≤ d) (hdg : d < g) (z : Ans) :
    ¬ (((hypA g d).floorTo g).ConsistentAtPos ival (fun _ => 0) z ∧
       ((hypB g d).floorTo g).ConsistentAtPos ival (fun _ => 0) z) := by
  rintro ⟨hA, hB⟩
  have h1 := floorTo_hypA_label hg hd0 hdg hA 0
  have h2 := floorTo_hypB_label hg hd0 hdg hB 0
  rw [h1] at h2
  exact absurd h2 (by decide)

end RoundingStrict

end SPLP
