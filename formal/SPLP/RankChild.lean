import Mathlib
import SPLP.MarketChild

/-!
# The rank-`r` feedback guarantee of a child search, and what rank 2 costs

A child search `C` run from a proposal `y` returns a point `x` and a label `z`; the experts are
charged by `feedback y x z`. Labels are judged with the weak convention
`Hyp.ConsistentAtPos`.

* `FeedbackRank val r C y`: on every branch of `C` that an infeasible hypothesis `H` agrees
  with, the feedback is right on every slot of `H` whose surplus at `y` is positive and has
  fewer than `r` slots of `H` strictly above it. Rank 1 asks for the slots of largest surplus
  only; rank 2 also for the slots of second largest surplus.
* Witnesses. `feedbackRank_one_labelChild`: the child that asks one label at `y` has rank 1,
  for every valuation. `feedbackRank_walk`: for integer demands in `[-R, R]` the half-step
  walk of `2R` steps from the origin followed by one label has every rank at every proposal
  with integer coordinates (it costs `2R + 1` queries).
* `card_add_one_le_of_refutes_gap`: a decision tree that refutes `m` hypotheses of a family
  indexed by integers `d`, where the member `d` agrees with the constant label `+` at `p`
  when `2 p_i < d` and with the constant label `-` when `d < 2 p_i`, has `m + 1 ≤ 2 ^ height`
  (a query separates the family at one point and can refute at most the member there).
* `feedbackRank_two_height`: **rank 2 costs `log₂ (2R)` queries.** Integer demands in
  `[-R, R]`, `R ≥ 1`, at least one coordinate. Every child search with the rank-2 guarantee at
  the proposal `0` has `2R ≤ 2 ^ height`. The reason: a hypothesis `x_i ≥ a`, `x_i ≤ -b` with
  `a, b ≥ 1` has both its slots among its two largest at `0`, no feedback is right on both, so
  the child must refute it; there are `2R - 1` such hypotheses with distinct `a - b`.
  For comparison rank 1 costs one query.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*}

open Classical in
/-- **The rank-`r` feedback guarantee** of the child search `C` at the proposal `y`: on every
branch of `C` that an infeasible hypothesis `H` agrees with (weak convention), the feedback
computed from the child's result carries the sign of every slot of `H` whose surplus at `y` is
positive and has fewer than `r` slots of `H` with strictly larger surplus at `y`. -/
def FeedbackRank (val : V → ℝ) (r : ℕ) (C : Strat ι ((ι → ℝ) × (ι → Bool))) (y : ι → ℝ) :
    Prop :=
  ∀ H : Hyp ι V, ¬ H.Feasible val →
    ∀ xz, C.Reaches (fun p z => H.ConsistentAtPos val p z) xz →
      ∀ s ∈ H.S, 0 < H.surplus val y s →
        (H.S.filter (fun u => H.surplus val y s < H.surplus val y u)).card < r →
        feedback y xz.1 xz.2 s.1 = s.2

/-- The child that asks one label at the proposal and returns the proposal with it. -/
def labelChild (y : ι → ℝ) : Strat ι ((ι → ℝ) × (ι → Bool)) :=
  .ask y (fun z => .done (y, z))

/-- **Witness, rank 1.** One label at the proposal gives the rank-1 guarantee. -/
theorem feedbackRank_one_labelChild (val : V → ℝ) (y : ι → ℝ) :
    FeedbackRank val 1 (labelChild y) y := by
  classical
  intro H _ xz h s hs hpos hcard
  unfold labelChild at h
  cases h with
  | @ask x next z a hok rest =>
    cases rest
    have hfb : feedback y y z s.1 = z s.1 := by simp [feedback]
    show feedback y y z s.1 = s.2
    rw [hfb]
    refine hok s hs (fun u hu => ?_) hpos
    by_contra hlt
    have hmem : u ∈ H.S.filter (fun u => H.surplus val y s < H.surplus val y u) :=
      Finset.mem_filter.2 ⟨hu, not_le.1 hlt⟩
    have : 0 < (H.S.filter (fun u => H.surplus val y s < H.surplus val y u)).card :=
      Finset.card_pos.2 ⟨u, hmem⟩
    omega

/-- **Witness, every rank.** For integer demands in `[-R, R]` the half-step walk of `2R` steps
from the origin, followed by one label, has the rank-`r` guarantee at every proposal with
integer coordinates, for every `r`. -/
theorem feedbackRank_walk [Fintype ι] [DecidableEq ι] (R r : ℕ) (y : ι → ℝ)
    (hy : ∀ i, ∃ n : ℤ, y i = n) :
    FeedbackRank (intVal R) r (walkChild (ι := ι) (2 * R) (fun _ => (0 : ℝ))) y := by
  intro H _ xz h s hs hpos _
  refine feedback_of_childBrings (intVal R) H _ (1 / 2) (by norm_num)
    (walkChild_origin_brings R H) _ xz h s hs ?_
  obtain ⟨n, hn⟩ := H.intAt_of_int (intVal R) y
    (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) hy s hs
  rw [hn] at hpos ⊢
  have h0 : (0 : ℤ) < n := by exact_mod_cast hpos
  have h1 : (1 : ℤ) ≤ n := h0
  have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  linarith

/-- The same at the proposal `0`. -/
theorem feedbackRank_walk_origin [Fintype ι] [DecidableEq ι] (R r : ℕ) :
    FeedbackRank (intVal R) r (walkChild (ι := ι) (2 * R) (fun _ => (0 : ℝ)))
      (fun _ => (0 : ℝ)) :=
  feedbackRank_walk R r _ (fun _ => ⟨0, by simp⟩)

/-! ### One-coordinate hypotheses -/

section Gap

variable [DecidableEq ι]

/-- The hypothesis with the two slots of the coordinate `i₀`, demand `a` on `(i₀, +)` and `b`
on `(i₀, -)`. -/
def gapHyp (i₀ : ι) (a b : V) : Hyp ι V where
  S := {(i₀, true), (i₀, false)}
  ne := ⟨(i₀, true), by simp⟩
  a := fun s => if s.2 then a else b

theorem gapHyp_surplus_true (val : V → ℝ) (i₀ : ι) (a b : V) (p : ι → ℝ) :
    (gapHyp i₀ a b).surplus val p (i₀, true) = val a - p i₀ := by
  simp [Hyp.surplus, gapHyp, sp, sgn]

theorem gapHyp_surplus_false (val : V → ℝ) (i₀ : ι) (a b : V) (p : ι → ℝ) :
    (gapHyp i₀ a b).surplus val p (i₀, false) = val b + p i₀ := by
  simp [Hyp.surplus, gapHyp, sp, sgn]

theorem gapHyp_mem (i₀ : ι) (a b : V) (s : Slot ι) :
    s ∈ (gapHyp i₀ a b).S ↔ s = (i₀, true) ∨ s = (i₀, false) := by
  simp [gapHyp]

/-- Where the `+` slot is strictly larger, the constant label `+` agrees. -/
theorem gapHyp_cons_true (val : V → ℝ) (i₀ : ι) (a b : V) (p : ι → ℝ)
    (h : val b + p i₀ < val a - p i₀) :
    (gapHyp i₀ a b).ConsistentAtPos val p (fun _ => true) := by
  intro s hs hmax _
  rcases (gapHyp_mem i₀ a b s).1 hs with rfl | rfl
  · rfl
  · exfalso
    have := hmax (i₀, true) ((gapHyp_mem i₀ a b _).2 (Or.inl rfl))
    rw [gapHyp_surplus_true, gapHyp_surplus_false] at this
    linarith

/-- Where the `-` slot is strictly larger, the constant label `-` agrees. -/
theorem gapHyp_cons_false (val : V → ℝ) (i₀ : ι) (a b : V) (p : ι → ℝ)
    (h : val a - p i₀ < val b + p i₀) :
    (gapHyp i₀ a b).ConsistentAtPos val p (fun _ => false) := by
  intro s hs hmax _
  rcases (gapHyp_mem i₀ a b s).1 hs with rfl | rfl
  · exfalso
    have := hmax (i₀, false) ((gapHyp_mem i₀ a b _).2 (Or.inr rfl))
    rw [gapHyp_surplus_true, gapHyp_surplus_false] at this
    linarith
  · rfl

end Gap

/-! ### Counting: a query refutes at most one member of a family ordered along a coordinate -/

/-- **A tree that refutes `m` members of an ordered family has `m + 1 ≤ 2 ^ height`.** Let
`G d`, for the integers `d` with `P d`, be hypotheses such that `G d` agrees with the constant
label `+` at every point `p` with `2 p_i < d` and with the constant label `-` at every point
with `d < 2 p_i`. If no branch of the tree `T` agrees with `G d`, for every `d` of a finite set
`D` of such integers, then `|D| + 1 ≤ 2 ^ height T`. -/
theorem card_add_one_le_of_refutes_gap [Fintype ι] [DecidableEq ι] {α : Type*} (val : V → ℝ)
    (i₀ : ι) (G : ℤ → Hyp ι V) (P : ℤ → Prop)
    (hT : ∀ d, P d → ∀ p : ι → ℝ, 2 * p i₀ < (d : ℝ) →
      (G d).ConsistentAtPos val p (fun _ => true))
    (hF : ∀ d, P d → ∀ p : ι → ℝ, (d : ℝ) < 2 * p i₀ →
      (G d).ConsistentAtPos val p (fun _ => false)) :
    ∀ (T : Strat ι α) (D : Finset ℤ), (∀ d ∈ D, P d) →
      (∀ d ∈ D, ∀ a, ¬ T.Reaches (fun p z => (G d).ConsistentAtPos val p z) a) →
      D.card + 1 ≤ 2 ^ T.height := by
  intro T
  induction T with
  | done a =>
    intro D _ hD
    have hE : D = ∅ := by
      by_contra hne
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.2 hne
      exact hD d hd a (.done a)
    simp [hE, Strat.height]
  | ask p next ih =>
    intro D hDP hD
    classical
    set c : ℝ := 2 * p i₀ with hc
    set Dp := D.filter (fun d : ℤ => c < (d : ℝ)) with hDp
    set Dm := D.filter (fun d : ℤ => (d : ℝ) < c) with hDm
    set D0 := D.filter (fun d : ℤ => (d : ℝ) = c) with hD0
    have hp := ih (fun _ => true) Dp (fun d hd => hDP d (Finset.mem_filter.1 hd).1)
      (fun d hd a h => hD d (Finset.mem_filter.1 hd).1 a
        (.ask (hT d (hDP d (Finset.mem_filter.1 hd).1) p (Finset.mem_filter.1 hd).2) h))
    have hm := ih (fun _ => false) Dm (fun d hd => hDP d (Finset.mem_filter.1 hd).1)
      (fun d hd a h => hD d (Finset.mem_filter.1 hd).1 a
        (.ask (hF d (hDP d (Finset.mem_filter.1 hd).1) p (Finset.mem_filter.1 hd).2) h))
    have h0 : D0.card ≤ 1 := Finset.card_le_one.2 (fun x hx y hy => by
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := (Finset.mem_filter.1 hy).2
      exact_mod_cast h1.trans h2.symm)
    have hsub : D ⊆ Dp ∪ Dm ∪ D0 := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_filter, hDp, hDm, hD0]
      rcases lt_trichotomy c (d : ℝ) with h | h | h
      · exact Or.inl (Or.inl ⟨hd, h⟩)
      · exact Or.inr ⟨hd, h.symm⟩
      · exact Or.inl (Or.inr ⟨hd, h⟩)
    have hcard : D.card ≤ Dp.card + Dm.card + D0.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hht : ∀ z, (next z).height ≤ Finset.univ.sup (fun z => (next z).height) := fun z =>
      Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
    have e : (Strat.ask p next).height = Finset.univ.sup (fun z => (next z).height) + 1 := rfl
    rw [e, pow_succ]
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hht (fun _ => true))
    have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hht (fun _ => false))
    omega

/-! ### Rank 2 costs `log₂ (2R)` queries -/

/-- The demand value `1 + n` as an element of `Fin (2R + 1)` (clamped at `R`). -/
def gapVal (R n : ℕ) : Fin (2 * R + 1) := ⟨min (R + 1 + n) (2 * R), by omega⟩

theorem intVal_gapVal (R n : ℕ) (h : n + 1 ≤ R) : intVal R (gapVal R n) = 1 + (n : ℝ) := by
  have e : min (R + 1 + n) (2 * R) = R + 1 + n := by omega
  simp only [intVal, gapVal, e]
  push_cast
  ring

/-- **Rank 2 costs `log₂ (2R)` queries.** Integer demands in `[-R, R]` with `R ≥ 1`, a
coordinate `i₀`. Every child search with the rank-2 feedback guarantee at the proposal `0` has
`2R ≤ 2 ^ height`. -/
theorem feedbackRank_two_height [Fintype ι] [DecidableEq ι] (R : ℕ) (hR : 1 ≤ R) (i₀ : ι)
    (C : Strat ι ((ι → ℝ) × (ι → Bool)))
    (hC : FeedbackRank (intVal R) 2 C (fun _ => (0 : ℝ))) : 2 * R ≤ 2 ^ C.height := by
  classical
  let G : ℤ → Hyp ι (Fin (2 * R + 1)) := fun d =>
    gapHyp i₀ (gapVal R d.toNat) (gapVal R (-d).toNat)
  let P : ℤ → Prop := fun d => -((R : ℤ) - 1) ≤ d ∧ d ≤ (R : ℤ) - 1
  have hva : ∀ d, P d → intVal R (gapVal R d.toNat) = 1 + (d.toNat : ℝ) := fun d hd =>
    intVal_gapVal R _ (by have := hd.1; have := hd.2; omega)
  have hvb : ∀ d, P d → intVal R (gapVal R (-d).toNat) = 1 + ((-d).toNat : ℝ) := fun d hd =>
    intVal_gapVal R _ (by have := hd.1; have := hd.2; omega)
  have hdiff : ∀ d : ℤ, (d.toNat : ℝ) - ((-d).toNat : ℝ) = (d : ℝ) := by
    intro d
    have h := Int.toNat_sub_toNat_neg d
    exact_mod_cast h
  have hT : ∀ d, P d → ∀ p : ι → ℝ, 2 * p i₀ < (d : ℝ) →
      (G d).ConsistentAtPos (intVal R) p (fun _ => true) := fun d hd p h =>
    gapHyp_cons_true _ _ _ _ p (by rw [hva d hd, hvb d hd]; have := hdiff d; linarith)
  have hF : ∀ d, P d → ∀ p : ι → ℝ, (d : ℝ) < 2 * p i₀ →
      (G d).ConsistentAtPos (intVal R) p (fun _ => false) := fun d hd p h =>
    gapHyp_cons_false _ _ _ _ p (by rw [hva d hd, hvb d hd]; have := hdiff d; linarith)
  have hmt : ∀ d, (i₀, true) ∈ (G d).S := fun d => (gapHyp_mem _ _ _ _).2 (Or.inl rfl)
  have hmf : ∀ d, (i₀, false) ∈ (G d).S := fun d => (gapHyp_mem _ _ _ _).2 (Or.inr rfl)
  have hat : ∀ d, (G d).a (i₀, true) = gapVal R d.toNat := fun d => rfl
  have haf : ∀ d, (G d).a (i₀, false) = gapVal R (-d).toNat := fun d => rfl
  -- the child refutes every member of the family
  have href : ∀ d, P d → ∀ a, ¬ C.Reaches
      (fun p z => (G d).ConsistentAtPos (intVal R) p z) a := by
    intro d hd xz h
    have hn1 : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ ((-d).toNat : ℝ) := Nat.cast_nonneg _
    have hinf : ¬ (G d).Feasible (intVal R) := by
      intro hf
      have := hf i₀ (hmt d) (hmf d)
      rw [hat, haf, hva d hd, hvb d hd] at this
      linarith
    have hneed : ∀ s ∈ (G d).S, feedback (fun _ => (0 : ℝ)) xz.1 xz.2 s.1 = s.2 := by
      intro s hs
      refine hC (G d) hinf xz h s hs ?_ ?_
      · rcases (gapHyp_mem _ _ _ s).1 hs with rfl | rfl
        · rw [gapHyp_surplus_true, hva d hd]
          linarith
        · rw [gapHyp_surplus_false, hvb d hd]
          linarith
      · have hsub : (G d).S.filter (fun u => (G d).surplus (intVal R) (fun _ => (0 : ℝ)) s
            < (G d).surplus (intVal R) (fun _ => (0 : ℝ)) u) ⊆ (G d).S.erase s := by
          intro u hu
          obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
          refine Finset.mem_erase.2 ⟨?_, hu1⟩
          rintro rfl
          exact lt_irrefl _ hu2
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        have h2 : (G d).S.card ≤ 2 := Finset.card_le_two
        omega
    have t := hneed (i₀, true) (hmt d)
    have f := hneed (i₀, false) (hmf d)
    simp only at t f
    rw [t] at f
    exact absurd f (by decide)
  have hcount := card_add_one_le_of_refutes_gap (intVal R) i₀ G P hT hF C
    (Finset.Icc (-((R : ℤ) - 1)) ((R : ℤ) - 1)) (fun d hd => Finset.mem_Icc.1 hd)
    (fun d hd => href d (Finset.mem_Icc.1 hd))
  have hc : (Finset.Icc (-((R : ℤ) - 1)) ((R : ℤ) - 1)).card = 2 * R - 1 := by
    rw [Int.card_Icc]
    omega
  rw [hc] at hcount
  omega

end SPLP
