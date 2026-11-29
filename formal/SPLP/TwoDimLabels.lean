import Mathlib
import SPLP.Refute
import SPLP.Summary

/-!
# Two coordinates: what one answer says about an infeasible hypothesis

Preparation for `SPLP/TwoDim.lean`. A hypothesis on two coordinates with all four slots and
integer demands `d` is written with `l₀ = d (0, +)`, `b₀ = d (0, -)`, `l₁ = d (1, +)`,
`b₁ = d (1, -)` (so the demands are `x i ≥ l i` and `x i ≤ -b i`); it is infeasible when
`l₀ + b₀ > 0` or `l₁ + b₁ > 0`. Labels are judged with the weak convention.

* `TwoDim.rot_step`: at a point with `p 0 + p 1 = σ` and `p 0 - p 1 = δ`, equal labels compare
  `σ` with one of `l₀ - b₁`, `l₁ - b₀`, and different labels compare `δ` with one of
  `l₀ - l₁`, `b₁ - b₀`.
* `TwoDim.coord1_step`, `TwoDim.coord0_step`: where the slots of one coordinate lie strictly
  below slots of the other, the label of the other coordinate compares twice its query
  coordinate with `l - b`, and equality is impossible.
* `Strat.exists_query_bound`, `Strat.Reaches.mono_of_forall`, `Strat.height_ask_le`: general
  facts about decision trees.
-/

namespace SPLP

open Finset

namespace Strat

variable {ι α : Type*}

/-- Weakening the constraint on the answers, for answers at points of the tree. -/
theorem Reaches.mono_of_forall {ok ok' : (ι → ℝ) → (ι → Bool) → Prop} {P : (ι → ℝ) → Prop}
    {Q : α → Prop} {S : Strat ι α} {a : α} (hS : S.Forall P Q)
    (h : ∀ p z, P p → ok p z → ok' p z) (hr : S.Reaches ok a) : S.Reaches ok' a := by
  induction hr with
  | done a => exact .done a
  | ask hok _ ih =>
    rw [forall_ask_iff] at hS
    exact .ask (h _ _ hS.1 hok) (ih (hS.2 _))

/-- The queries of a tree are bounded. -/
theorem exists_query_bound [Fintype ι] [DecidableEq ι] (S : Strat ι α) :
    ∃ Q : ℝ, 0 ≤ Q ∧ S.Forall (fun p => ∀ i, |p i| ≤ Q) (fun _ => True) := by
  induction S with
  | done a => exact ⟨0, le_rfl, .done trivial⟩
  | ask x next ih =>
    choose Qf hQ0 hQ using ih
    refine ⟨∑ i, |x i| + ∑ z, Qf z,
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun z _ => hQ0 z),
      .ask ?_ (fun z => ?_)⟩
    · intro i
      have h1 : |x i| ≤ ∑ i, |x i| :=
        Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ z, Qf z := Finset.sum_nonneg fun z _ => hQ0 z
      linarith
    · refine Strat.Forall.mono (fun p hp i => ?_) (fun _ h => h) (hQ z)
      have h1 : Qf z ≤ ∑ z, Qf z :=
        Finset.single_le_sum (f := Qf) (fun z _ => hQ0 z) (Finset.mem_univ z)
      have h2 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith [hp i]

theorem height_ask_le [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {next : (ι → Bool) → Strat ι α}
    {m : ℕ} (h : ∀ z, (next z).height ≤ m) : (Strat.ask x next).height ≤ m + 1 := by
  simp only [height]
  exact Nat.succ_le_succ (Finset.sup_le fun z _ => h z)

end Strat

namespace TwoDim

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- The integers as demand values. -/
def icast : ℤ → ℝ := fun n => (n : ℝ)

/-- The hypothesis with all four slots and integer demands `d`. -/
def full (d : Slot (Fin 2) → ℤ) : Hyp (Fin 2) ℤ where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := d

/-- Agreement of the full hypothesis `d` with a label. -/
def Cons (d : Slot (Fin 2) → ℤ) (p : Fin 2 → ℝ) (z : Fin 2 → Bool) : Prop :=
  (full d).ConsistentAtPos icast p z

/-- A point of the plane. -/
def pt (x y : ℝ) : Fin 2 → ℝ := ![x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

theorem surplus_full (d : Slot (Fin 2) → ℤ) (p : Fin 2 → ℝ) (i : Fin 2) (b : Bool) :
    (full d).surplus icast p (i, b) = (d (i, b) : ℝ) - (if b then p i else -p i) := by
  cases b <;> simp [Hyp.surplus, full, icast, sp, sgn]

/-! ### What one answer says about an infeasible hypothesis -/

/-- An infeasible full hypothesis has a slot of positive surplus at every point. -/
theorem exists_pos (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (p : Fin 2 → ℝ) :
    ∃ s ∈ (full d).S, 0 < (full d).surplus icast p s := by
  rcases hinf with h | h
  · have h' : (0 : ℝ) < d (0, true) + d (0, false) := by exact_mod_cast h
    by_cases hc : (0 : ℝ) < d (0, true) - p 0
    · exact ⟨(0, true), Finset.mem_univ _, by rw [surplus_full]; simpa using hc⟩
    · refine ⟨(0, false), Finset.mem_univ _, ?_⟩
      rw [surplus_full]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
  · have h' : (0 : ℝ) < d (1, true) + d (1, false) := by exact_mod_cast h
    by_cases hc : (0 : ℝ) < d (1, true) - p 1
    · exact ⟨(1, true), Finset.mem_univ _, by rw [surplus_full]; simpa using hc⟩
    · refine ⟨(1, false), Finset.mem_univ _, ?_⟩
      rw [surplus_full]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith

/-- **Phase 1, one answer.** At a point with `p 0 + p 1 = σ` and `p 0 - p 1 = δ`, an answer
with equal labels compares `σ` with one of `l₀ - b₁`, `l₁ - b₀`, and an answer with different
labels compares `δ` with one of `l₀ - l₁`, `b₁ - b₀`. -/
theorem rot_step (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    {p : Fin 2 → ℝ} {z : Fin 2 → Bool} (σ δ : ℤ) (hσ : p 0 + p 1 = σ) (hδ : p 0 - p 1 = δ)
    (h : Cons d p z) :
    (z 0 = true → z 1 = true →
      σ < d (0, true) - d (1, false) ∨ σ < d (1, true) - d (0, false)) ∧
    (z 0 = false → z 1 = false →
      d (0, true) - d (1, false) < σ ∨ d (1, true) - d (0, false) < σ) ∧
    (z 0 = true → z 1 = false →
      δ < d (0, true) - d (1, true) ∨ δ < d (1, false) - d (0, false)) ∧
    (z 0 = false → z 1 = true →
      d (0, true) - d (1, true) < δ ∨ d (1, false) - d (0, false) < δ) := by
  obtain ⟨⟨i, b⟩, -, hz, -, hw⟩ := Hyp.exists_right_above_wrong h (exists_pos d hinf p)
  have W : ∀ (j : Fin 2) (c : Bool), z j ≠ c →
      (d (j, c) : ℝ) - (if c then p j else -p j) < (d (i, b) : ℝ) - (if b then p i else -p i) := by
    intro j c hjc
    have := hw (j, c) (Finset.mem_univ _) hjc
    rwa [surplus_full, surplus_full] at this
  have e1 : (σ : ℝ) = p 0 + p 1 := hσ.symm
  have e2 : (δ : ℝ) = p 0 - p 1 := hδ.symm
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · rcases fin2_cases i with rfl | rfl <;> cases b
    · exact absurd hz (by simp [h0])
    · left
      have := W 1 false (by simp [h1])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : (σ : ℝ) < ((d (0, true) - d (1, false) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact absurd hz (by simp [h1])
    · right
      have := W 0 false (by simp [h0])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : (σ : ℝ) < ((d (1, true) - d (0, false) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · rcases fin2_cases i with rfl | rfl <;> cases b
    · right
      have := W 1 true (by simp [h1])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : ((d (1, true) - d (0, false) : ℤ) : ℝ) < σ := by push_cast; linarith
      exact_mod_cast this
    · exact absurd hz (by simp [h0])
    · left
      have := W 0 true (by simp [h0])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : ((d (0, true) - d (1, false) : ℤ) : ℝ) < σ := by push_cast; linarith
      exact_mod_cast this
    · exact absurd hz (by simp [h1])
  · rcases fin2_cases i with rfl | rfl <;> cases b
    · exact absurd hz (by simp [h0])
    · left
      have := W 1 true (by simp [h1])
      simp only [↓reduceIte] at this
      have : (δ : ℝ) < ((d (0, true) - d (1, true) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · right
      have := W 0 false (by simp [h0])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : (δ : ℝ) < ((d (1, false) - d (0, false) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact absurd hz (by simp [h1])
  · rcases fin2_cases i with rfl | rfl <;> cases b
    · right
      have := W 1 false (by simp [h1])
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      have : ((d (1, false) - d (0, false) : ℤ) : ℝ) < δ := by push_cast; linarith
      exact_mod_cast this
    · exact absurd hz (by simp [h0])
    · exact absurd hz (by simp [h1])
    · left
      have := W 0 true (by simp [h0])
      simp only [↓reduceIte] at this
      have : ((d (0, true) - d (1, true) : ℤ) : ℝ) < δ := by push_cast; linarith
      exact_mod_cast this

/-- **Phase 2, coordinate 1.** Where both slots of coordinate 0 lie strictly below a slot of
coordinate 1 and coordinate 1 is infeasible, the label of coordinate 1 at height `c / 2`
compares `c` with `l₁ - b₁`; equality is impossible. -/
theorem coord1_step (d : Slot (Fin 2) → ℤ) {p : Fin 2 → ℝ} {z : Fin 2 → Bool} (c : ℤ)
    (hp : p 1 = c / 2)
    (h1 : (d (0, true) : ℝ) - p 0 < d (1, true) - p 1 ∨
      (d (0, true) : ℝ) - p 0 < d (1, false) + p 1)
    (h2 : (d (0, false) : ℝ) + p 0 < d (1, true) - p 1 ∨
      (d (0, false) : ℝ) + p 0 < d (1, false) + p 1)
    (hinf : 0 < d (1, true) + d (1, false)) (h : Cons d p z) :
    (c < d (1, true) - d (1, false) ∧ z 1 = true) ∨
      (d (1, true) - d (1, false) < c ∧ z 1 = false) := by
  have hinf' : (0 : ℝ) < d (1, true) + d (1, false) := by exact_mod_cast hinf
  have top : (c : ℝ) ≤ d (1, true) - d (1, false) → z 1 = true := by
    intro hc
    refine h (1, true) (Finset.mem_univ _) ?_ ?_
    · rintro ⟨i, b⟩ -
      rw [surplus_full, surplus_full]
      rcases fin2_cases i with rfl | rfl <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · rw [surplus_full]
      simp only [↓reduceIte]
      linarith
  have bot : (d (1, true) - d (1, false) : ℝ) ≤ c → z 1 = false := by
    intro hc
    refine h (1, false) (Finset.mem_univ _) ?_ ?_
    · rintro ⟨i, b⟩ -
      rw [surplus_full, surplus_full]
      rcases fin2_cases i with rfl | rfl <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · rw [surplus_full]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
  rcases lt_trichotomy c (d (1, true) - d (1, false)) with hc | hc | hc
  · exact Or.inl ⟨hc, top (by exact_mod_cast hc.le)⟩
  · have e : (c : ℝ) = d (1, true) - d (1, false) := by exact_mod_cast hc
    have t := top e.le
    have f := bot e.ge
    rw [t] at f
    exact absurd f (by simp)
  · exact Or.inr ⟨hc, bot (by exact_mod_cast hc.le)⟩

/-- **Phase 2, coordinate 0.** The mirror image of `coord1_step`. -/
theorem coord0_step (d : Slot (Fin 2) → ℤ) {p : Fin 2 → ℝ} {z : Fin 2 → Bool} (c : ℤ)
    (hp : p 0 = c / 2)
    (h1 : (d (1, true) : ℝ) - p 1 < d (0, true) - p 0 ∨
      (d (1, true) : ℝ) - p 1 < d (0, false) + p 0)
    (h2 : (d (1, false) : ℝ) + p 1 < d (0, true) - p 0 ∨
      (d (1, false) : ℝ) + p 1 < d (0, false) + p 0)
    (hinf : 0 < d (0, true) + d (0, false)) (h : Cons d p z) :
    (c < d (0, true) - d (0, false) ∧ z 0 = true) ∨
      (d (0, true) - d (0, false) < c ∧ z 0 = false) := by
  have hinf' : (0 : ℝ) < d (0, true) + d (0, false) := by exact_mod_cast hinf
  have top : (c : ℝ) ≤ d (0, true) - d (0, false) → z 0 = true := by
    intro hc
    refine h (0, true) (Finset.mem_univ _) ?_ ?_
    · rintro ⟨i, b⟩ -
      rw [surplus_full, surplus_full]
      rcases fin2_cases i with rfl | rfl <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · rw [surplus_full]
      simp only [↓reduceIte]
      linarith
  have bot : (d (0, true) - d (0, false) : ℝ) ≤ c → z 0 = false := by
    intro hc
    refine h (0, false) (Finset.mem_univ _) ?_ ?_
    · rintro ⟨i, b⟩ -
      rw [surplus_full, surplus_full]
      rcases fin2_cases i with rfl | rfl <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · rw [surplus_full]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
  rcases lt_trichotomy c (d (0, true) - d (0, false)) with hc | hc | hc
  · exact Or.inl ⟨hc, top (by exact_mod_cast hc.le)⟩
  · have e : (c : ℝ) = d (0, true) - d (0, false) := by exact_mod_cast hc
    have t := top e.le
    have f := bot e.ge
    rw [t] at f
    exact absurd f (by simp)
  · exact Or.inr ⟨hc, bot (by exact_mod_cast hc.le)⟩

end TwoDim

end SPLP
