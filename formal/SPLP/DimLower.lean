import Mathlib
import SPLP.Halving

/-!
# The number of queries grows with the number of coordinates

`two_dim_lower` bounds the number of queries from below in terms of the range of the demands,
on two coordinates. Here the bound is in terms of the number `N` of coordinates: **every
decision tree of height at most `N` fails, as soon as the demands may be integers of absolute
value up to `N + 1`.** Labels are judged with the weak convention `Hyp.ConsistentAtPos`.

The adversary uses the `2 ^ N` hypotheses `x_i ≥ c_i + 1`, `x_i ≤ c_i - 1` on all coordinates,
where `c_i = ± h_i` and the `h_i > 0` are pairwise different. Their maximum surplus at `p` is
`1 + max_i |p_i - c_i|`, attained on the coordinates farthest from `c`. At a query `p` the
adversary fixes the sign of one more coordinate `i*`, an undetermined coordinate with the
largest possible distance `h_i + |p_i|`, to the far side, and answers every undetermined
coordinate as if it were on its far side. A coordinate on its near side is then strictly
closer than `i*`, so its label does not matter; two coordinates can both be forced only if
`p_i = 0` and `h_i` equals the largest distance, which happens for at most one `i` because
the `h_i` differ, and then that coordinate is taken as `i*`.

* `DimLower.cons_of_far`: the label test for these hypotheses.
* `DimLower.step`: one answer fixes at most one more sign.
* `DimLower.adversary`: a tree of height at most `N - |D|` has a branch that agrees with one
  of the hypotheses, whatever signs were fixed on the set `D`.
* `dim_lower_intVal`: for integer demands in `[-R, R]` with `N + 1 ≤ R`, every tree of height
  at most `N` has a branch that agrees with an infeasible hypothesis.
  `dim_lower_intVal_misses`: so its result misses a demand of a hypothesis that agrees with
  all answers. For comparison: `lockstep_meets_demands` (about `2R` queries for every `N`)
  and `halving_strategy_intVal` (`2N(k + 3) + 1` queries for `R ≤ 2 ^ k`).
-/

namespace SPLP

open Finset

variable {ι V : Type*}

namespace DimLower

/-- The centre `± h i` chosen by the sign `σ i`. -/
def ctr (h : ι → ℝ) (σ : ι → Bool) (i : ι) : ℝ := if σ i then h i else -h i

/-- **Label test.** Let `H` carry all slots, with the demands `x_i ≥ c_i + 1` and
`x_i ≤ c_i - 1`. If every coordinate either has the label pointing from `p_i` to `c_i` or is
strictly closer to its centre than some other coordinate, `H` agrees with the answer. -/
theorem cons_of_far (val : V → ℝ) (H : Hyp ι V) (c : ι → ℝ)
    (hl : ∀ i, val (H.a (i, true)) = c i + 1) (hb : ∀ i, val (H.a (i, false)) = 1 - c i)
    (hS : ∀ s, s ∈ H.S) (p : ι → ℝ) (z : ι → Bool)
    (h : ∀ i, (z i = true ∧ p i < c i) ∨ (z i = false ∧ c i < p i) ∨
      ∃ j, |p i - c i| < |p j - c j|) :
    H.ConsistentAtPos val p z := by
  have st : ∀ j, H.surplus val p (j, true) = c j - p j + 1 := fun j => by
    rw [Hyp.surplus_true, hl]; ring
  have sf : ∀ j, H.surplus val p (j, false) = p j - c j + 1 := fun j => by
    rw [Hyp.surplus_false, hb]; ring
  rintro ⟨i, b⟩ - hmax -
  have hfar : ∀ j, |p j - c j| + 1 ≤ H.surplus val p (i, b) := by
    intro j
    have h1 := hmax (j, true) (hS _)
    have h2 := hmax (j, false) (hS _)
    rw [st] at h1
    rw [sf] at h2
    rcases abs_cases (p j - c j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have h1 := hmax (i, true) (hS _)
  have h2 := hmax (i, false) (hS _)
  cases b
  · rw [st, sf] at h1
    rcases h i with ⟨_, hlt⟩ | ⟨hz, _⟩ | ⟨j, hj⟩
    · linarith
    · exact hz
    · have h3 := hfar j
      rw [sf] at h3
      have h4 := le_abs_self (p i - c i)
      linarith
  · rw [st, sf] at h2
    rcases h i with ⟨hz, _⟩ | ⟨_, hlt⟩ | ⟨j, hj⟩
    · exact hz
    · linarith
    · have h3 := hfar j
      rw [st] at h3
      have h4 := neg_abs_le (p i - c i)
      linarith

variable [Fintype ι] [DecidableEq ι]

/-- **One answer fixes at most one more sign.** Let the signs `σ₀` be fixed on a proper subset
`D` of the coordinates. For every query `x` there are an answer `z`, one more coordinate and
a sign for it, such that every sign vector that agrees with the fixed signs passes the label
test of `cons_of_far` at `x` with the answer `z`. -/
theorem step (h : ι → ℝ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i)
    (D : Finset ι) (hD : D ≠ univ) (σ₀ : ι → Bool) (x : ι → ℝ) :
    ∃ (z : ι → Bool) (D' : Finset ι) (σ₁ : ι → Bool), D ⊆ D' ∧ D'.card ≤ D.card + 1 ∧
      (∀ i ∈ D, σ₁ i = σ₀ i) ∧
      ∀ σ : ι → Bool, (∀ i ∈ D', σ i = σ₁ i) →
        ∀ i, (z i = true ∧ x i < ctr h σ i) ∨ (z i = false ∧ ctr h σ i < x i) ∨
          ∃ j, |x i - ctr h σ i| < |x j - ctr h σ j| := by
  have hU : (univ \ D).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hD (Finset.eq_univ_of_forall fun i => by
      by_contra hi
      have : i ∈ univ \ D := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty i))
  obtain ⟨i₁, hi₁, hmax₁⟩ := Finset.exists_max_image (univ \ D) (fun i => h i + |x i|) hU
  -- the coordinate whose sign is fixed now
  obtain ⟨k, hkD, hkmax, hkstar⟩ : ∃ k, k ∉ D ∧ (∀ i, i ∉ D → h i + |x i| ≤ h k + |x k|) ∧
      ∀ i, i ∉ D → x i = 0 → h i = h k + |x k| → i = k := by
    by_cases hex : ∃ i, i ∉ D ∧ x i = 0 ∧ h i = h i₁ + |x i₁|
    · obtain ⟨k, hk, hk0, hkh⟩ := hex
      have hk' : h k + |x k| = h i₁ + |x i₁| := by rw [hk0, abs_zero, add_zero, hkh]
      refine ⟨k, hk, fun i hi => ?_, fun i _ _ hih => ?_⟩
      · rw [hk']
        exact hmax₁ i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
      · rw [hk0, abs_zero, add_zero] at hih
        exact hinj hih
    · refine ⟨i₁, (Finset.mem_sdiff.1 hi₁).2,
        fun i hi => hmax₁ i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩), fun i hi hi0 hih => ?_⟩
      exact absurd ⟨i, hi, hi0, hih⟩ hex
  refine ⟨fun i => if i ∈ D then decide (x i < ctr h σ₀ i) else decide (x i ≤ 0),
    insert k D, Function.update σ₀ k (decide (x k ≤ 0)), Finset.subset_insert k D,
    Finset.card_insert_le k D, fun i hi => ?_, fun σ hσ i => ?_⟩
  · rw [Function.update_of_ne]
    rintro rfl
    exact hkD hi
  have hσk : σ k = decide (x k ≤ 0) := by
    rw [hσ k (Finset.mem_insert_self k D), Function.update_self]
  have hσD : ∀ j ∈ D, σ j = σ₀ j := by
    intro j hj
    rw [hσ j (Finset.mem_insert_of_mem hj), Function.update_of_ne]
    rintro rfl
    exact hkD hj
  -- the coordinate `k` is at its largest possible distance
  have hdk : |x k - ctr h σ k| = h k + |x k| := by
    have hk := hpos k
    simp only [ctr, hσk]
    by_cases hx : x k ≤ 0
    · simp only [hx, decide_true, ↓reduceIte]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
      ring
    · have hx' : 0 < x k := not_le.1 hx
      simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_pos hx']
      ring
  have hposk : 0 < h k + |x k| := by
    have := hpos k
    have := abs_nonneg (x k)
    linarith
  by_cases hiD : i ∈ D
  · have hc : ctr h σ i = ctr h σ₀ i := by simp only [ctr, hσD i hiD]
    simp only [hiD, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    rw [hc]
    rcases lt_trichotomy (x i) (ctr h σ₀ i) with hlt | heq | hgt
    · exact Or.inl ⟨hlt, hlt⟩
    · refine Or.inr (Or.inr ⟨k, ?_⟩)
      rw [hdk, heq, sub_self, abs_zero]
      exact hposk
    · exact Or.inr (Or.inl ⟨hgt.le, hgt⟩)
  · have hi := hpos i
    have hik := hkmax i hiD
    simp only [hiD, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    by_cases hx : x i ≤ 0
    · by_cases hs : σ i = true
      · refine Or.inl ⟨hx, ?_⟩
        simp only [ctr, hs, ↓reduceIte]
        linarith
      · refine Or.inr (Or.inr ⟨k, ?_⟩)
        rw [hdk]
        have hc : ctr h σ i = -h i := by simp [ctr, hs]
        rw [hc]
        rw [abs_of_nonpos hx] at hik
        rcases hx.lt_or_eq with hneg | hzero
        · have : |x i - -h i| < h i - x i := by
            rw [abs_lt]; constructor <;> linarith
          linarith
        · have habs : |x i - -h i| = h i := by
            rw [hzero]; simp [abs_of_pos hi]
          rw [habs]
          rcases hik.lt_or_eq with hlt | heq
          · rw [hzero] at hlt; linarith
          · exfalso
            have hik' : i = k := hkstar i hiD hzero (by rw [hzero] at heq; linarith)
            rw [hik', hσk] at hs
            rw [hik'] at hx
            simp [hx] at hs
    · have hx' : 0 < x i := not_le.1 hx
      by_cases hs : σ i = true
      · refine Or.inr (Or.inr ⟨k, ?_⟩)
        rw [hdk]
        have hc : ctr h σ i = h i := by simp [ctr, hs]
        rw [hc]
        rw [abs_of_pos hx'] at hik
        have : |x i - h i| < h i + x i := by
          rw [abs_lt]; constructor <;> linarith
        linarith
      · refine Or.inr (Or.inl ⟨hx', ?_⟩)
        have hc : ctr h σ i = -h i := by simp [ctr, hs]
        rw [hc]
        linarith

/-- **The adversary.** Let `Hf σ` carry all slots, with the demands `x_i ≥ c_i + 1` and
`x_i ≤ c_i - 1`, `c_i = ± h i` according to `σ i`, the `h i` positive and pairwise different.
Whatever signs are fixed on a set `D` of coordinates, a tree of height at most `N - |D|` has
a branch all of whose answers agree with some `Hf σ` with these signs. -/
theorem adversary (val : V → ℝ) (h : ι → ℝ) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h i) (Hf : (ι → Bool) → Hyp ι V) (hS : ∀ σ s, s ∈ (Hf σ).S)
    (hl : ∀ σ i, val ((Hf σ).a (i, true)) = ctr h σ i + 1)
    (hb : ∀ σ i, val ((Hf σ).a (i, false)) = 1 - ctr h σ i) {α : Type*} (S : Strat ι α) :
    ∀ (D : Finset ι) (σ₀ : ι → Bool), D.card + S.height ≤ Fintype.card ι →
      ∃ σ, (∀ i ∈ D, σ i = σ₀ i) ∧
        ∃ a, S.Reaches (fun p z => (Hf σ).ConsistentAtPos val p z) a := by
  induction S with
  | done a => exact fun D σ₀ _ => ⟨σ₀, fun _ _ => rfl, a, .done a⟩
  | ask x next ih =>
    intro D σ₀ hcard
    simp only [Strat.height] at hcard
    have hD : D ≠ univ := by
      intro hDu
      rw [hDu, Finset.card_univ] at hcard
      omega
    obtain ⟨z, D', σ₁, hsub, hc', hag, hall⟩ := step h hinj hpos D hD σ₀ x
    have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
      Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
    obtain ⟨σ, hσ, a, ha⟩ := ih z D' σ₁ (by omega)
    refine ⟨σ, fun i hi => (hσ i (hsub hi)).trans (hag i hi), a, .ask ?_ ha⟩
    exact cons_of_far val (Hf σ) (ctr h σ) (hl σ) (hb σ) (hS σ) x z (hall σ hσ)

/-- The scale of coordinate `i`: its position in an enumeration of the coordinates, from 1. -/
noncomputable def scale (i : ι) : ℕ := (Fintype.equivFin ι i : ℕ) + 1

omit [DecidableEq ι] in
theorem scale_le (i : ι) : scale i ≤ Fintype.card ι := (Fintype.equivFin ι i).2

omit [DecidableEq ι] in
theorem scale_injective : Function.Injective (scale (ι := ι)) := by
  intro i j hij
  simp only [scale, Nat.add_right_cancel_iff] at hij
  exact (Fintype.equivFin ι).injective (Fin.ext hij)

/-- The hypothesis with centre `± scale i` on every coordinate, for integer demands in
`[-R, R]`. -/
noncomputable def signHyp [Nonempty ι] (R : ℕ) (σ : ι → Bool) : Hyp ι (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => ⟨min (if σ s.1 = s.2 then R + 1 + scale s.1 else R + 1 - scale s.1) (2 * R),
    by omega⟩

omit [DecidableEq ι] in
theorem signHyp_val [Nonempty ι] (R : ℕ) (hR : Fintype.card ι + 1 ≤ R) (σ : ι → Bool)
    (i : ι) (b : Bool) :
    intVal R ((signHyp R σ).a (i, b))
      = if σ i = b then (scale i : ℝ) + 1 else 1 - (scale i : ℝ) := by
  have hs := scale_le i
  simp only [intVal, signHyp]
  split_ifs with hσ
  · rw [min_eq_left (by omega)]
    push_cast
    ring
  · rw [min_eq_left (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

end DimLower

open DimLower in
/-- **At least `N + 1` queries on `N` coordinates.** Integer demands in `[-R, R]` with
`N + 1 ≤ R`. Every decision tree of height at most `N` has a branch all of whose answers
agree (weak convention) with an infeasible hypothesis. -/
theorem dim_lower_intVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hR : Fintype.card ι + 1 ≤ R) {α : Type*} (S : Strat ι α)
    (hS : S.height ≤ Fintype.card ι) :
    ∃ H : Hyp ι (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
      ∃ a, S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) a := by
  have hl : ∀ (σ : ι → Bool) (i : ι), intVal R ((signHyp R σ).a (i, true))
      = ctr (fun i => (scale i : ℝ)) σ i + 1 := by
    intro σ i
    rw [signHyp_val R hR]
    simp only [ctr]
    cases σ i with
    | false => simp; ring
    | true => simp
  have hb : ∀ (σ : ι → Bool) (i : ι), intVal R ((signHyp R σ).a (i, false))
      = 1 - ctr (fun i => (scale i : ℝ)) σ i := by
    intro σ i
    rw [signHyp_val R hR]
    simp only [ctr]
    cases σ i with
    | false => simp; ring
    | true => simp
  obtain ⟨σ, -, a, ha⟩ := adversary (intVal R) (fun i => (scale i : ℝ))
    (fun i j hij => scale_injective (Nat.cast_injective (R := ℝ) hij))
    (fun i => by simp only [scale]; positivity) (signHyp R) (fun _ _ => Finset.mem_univ _)
    hl hb S ∅ (fun _ => true) (by simpa using hS)
  refine ⟨signHyp R σ, fun hfeas => ?_, a, ha⟩
  have h := hfeas (Classical.arbitrary ι) (Finset.mem_univ _) (Finset.mem_univ _)
  rw [hl, hb] at h
  linarith

/-- `dim_lower_intVal` in the form of `two_dim_lower_intVal`: for integer demands in `[-R, R]`
with `N + 1 ≤ R`, no decision tree of height at most `N` solves the price problem on `N`
coordinates: some hypothesis agrees with all answers of a branch whose result misses one of
its demands. -/
theorem dim_lower_intVal_misses [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ)
    (hR : Fintype.card ι + 1 ≤ R) (S : Strat ι (ι → ℝ)) (hS : S.height ≤ Fintype.card ι) :
    ∃ (H : Hyp ι (Fin (2 * R + 1))) (x : ι → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, hinf, x, hx⟩ := dim_lower_intVal R hR S hS
  exact ⟨H, x, hx, not_meets_of_infeasible (intVal R) H hinf x⟩

end SPLP
