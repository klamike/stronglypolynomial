import Mathlib
import SPLP.ChildFeedback

/-!
# A market of single-slot experts with a child search: a complete `CompScheme`

One step of the scheme: propose a minimizer `y` of the market potential of the current
weights, ask the label at `y`, run a child search `C y`, compute the feedback
`feedback y x z` from the child's result `(x, z)` and multiply the weight of every expert by
`1 + gain / 2`. Labels are judged with the weak convention `Hyp.ConsistentAtPos`.

The experts are the single-slot experts `Expert ι V 1 0` (a slot and a guessed demand; there
are `2 N |V|` of them), bidding through the valuation `shiftVal val τ` (every demand lowered
by `τ`), which is the library's market with all thresholds equal to `τ`.

* `mQuery`, `mUpd`, `mStep`: proposal, update and step; `mStep_height` (height of the child
  plus one), `mUpd_total_le` (the total weight does not grow, whatever the feedback: the
  market lemma).
* `geo H s`: the geometric mean of the weights of the experts aligned with `H` (the slots of
  `H` with their true demands). `geo_le_total`, and `logMean_grow`: if the feedback is right
  on every slot of `H` whose surplus at the proposal is at least `τ` and some slot of `H` has
  surplus above `τ`, the logarithm of `geo H` grows by `log (3/2) / |H.S|`.
* The attached weight of the `CompScheme` is this geometric mean, not the sum of the aligned
  weights: along a step that `H` agrees with, the sum grows only by the factor
  `1 + (share of the expert on the winning slot) / 2`, which has no bound above `1` that is
  uniform in the state (this remark is not a theorem of this file).
* `marketChild`: the `CompScheme` with `ρ = 1`, `θ = exp (-(log (3/2) / (2 N)))`. Its weights
  live on `Option (Hyp ι V)`: `some H` carries `geo H / (number of hypotheses)`, `none`
  carries the rest of the total weight of the market. The hypotheses on the child are
  `ChildBrings val H (C y) τ` for every infeasible `H` and every `y`, and that an infeasible
  hypothesis agreeing with a label at `y` has a slot of surplus above `τ` at `y`.
* `marketChild_strategy`: the strategy from `CompScheme.strategy`: height at most
  `(m + 1) * n` when the child has height at most `m` and
  `θ ^ n * (number of experts * number of hypotheses) < 1`.
* Witness and instance: integer demands in `[-R, R]`, `τ = 1/2`, child = the half-step walk
  of `2R` steps from the origin followed by one label (`walkChild_origin_brings`,
  `intVal_top_gt_half`). `market_walk_strategy_intVal`: height at most
  `(2R + 2) * (2N * (2b + 1))`, `b = a + j + 3 + 2N (j + 3)`, when `R ≤ 2^j`, `N ≤ 2^a`.
  This is worse than the plain walk (`2R` queries); the child alone already solves the
  problem. The point is the end-to-end chain market + child + feedback ⇒ strategy, with a
  pool of `2N(2R+1)` experts.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*}

/-- The valuation lowered by `τ`. Experts that bid through it have threshold `τ`. -/
def shiftVal (val : V → ℝ) (τ : ℝ) : V → ℝ := fun v => val v - τ

theorem Hyp.surplus_shiftVal (val : V → ℝ) (τ : ℝ) (H : Hyp ι V) (y : ι → ℝ) (s : Slot ι) :
    H.surplus (shiftVal val τ) y s = H.surplus val y s - τ := by
  simp only [Hyp.surplus, shiftVal]
  ring

section Market

variable [Fintype ι] [DecidableEq ι] [Fintype V]

/-- States of the scheme: positive weights on the single-slot experts. -/
abbrev MState (ι V : Type*) := {w : Expert ι V 1 0 → ℝ // ∀ e, 0 < w e}

/-- The proposal of a state: a minimizer of the market potential of its weights. -/
noncomputable def mQuery (val' : V → ℝ) (s : MState ι V) : ι → ℝ :=
  Classical.epsilon fun y : ι → ℝ =>
    ∀ y', Phi val' 0 (fun _ _ => 0) s.1 y ≤ Phi val' 0 (fun _ _ => 0) s.1 y'

theorem mQuery_min [Nonempty V] (val' : V → ℝ) (s : MState ι V) :
    ∀ y', Phi val' 0 (fun _ _ => 0) s.1 (mQuery val' s)
      ≤ Phi val' 0 (fun _ _ => 0) s.1 y' :=
  Classical.epsilon_spec (exists_Phi_min Nat.one_pos val' 0 (fun _ _ => 0) s.1 s.2)

/-- The update: every weight is multiplied by `1 + gain / 2`, the gain being that of the
expert at the proposal under the feedback `v`. -/
noncomputable def mUpd (val' : V → ℝ) (s : MState ι V) (v : ι → Bool) : MState ι V :=
  ⟨fun e => s.1 e * (1 + 1 / 2 * gain val' 0 (fun _ _ => 0) (mQuery val' s) v e), fun e => by
    have h := (gain_bounds val' 0 (fun _ _ => 0) e (mQuery val' s) v).1
    exact mul_pos (s.2 e) (by linarith)⟩

/-- One step: ask the label at the proposal, run the child search from the proposal, update
the weights with the feedback computed from the child's result. -/
noncomputable def mStep (val' : V → ℝ) (C : (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool)))
    (s : MState ι V) : Strat ι (MState ι V) :=
  .ask (mQuery val' s) (fun _ =>
    (C (mQuery val' s)).map (fun xz => mUpd val' s (feedback (mQuery val' s) xz.1 xz.2)))

theorem mStep_reaches {ok : (ι → ℝ) → (ι → Bool) → Prop} (val' : V → ℝ)
    (C : (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool))) (s s' : MState ι V)
    (h : (mStep val' C s).Reaches ok s') :
    ∃ z₀ xz, ok (mQuery val' s) z₀ ∧ (C (mQuery val' s)).Reaches ok xz ∧
      s' = mUpd val' s (feedback (mQuery val' s) xz.1 xz.2) := by
  unfold mStep at h
  cases h with
  | ask hok rest =>
    obtain ⟨xz, h1, h2⟩ := (Strat.reaches_map_iff _ _ _).1 rest
    exact ⟨_, xz, hok, h1, h2⟩

/-- A step costs one query more than the child. -/
theorem mStep_height (val' : V → ℝ) (C : (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool))) (m : ℕ)
    (hm : ∀ y, (C y).height ≤ m) (s : MState ι V) : (mStep val' C s).height ≤ m + 1 := by
  unfold mStep
  refine Strat.height_ask_le (fun _ => ?_)
  have h2 := hm (mQuery val' s)
  refine le_trans (Strat.height_bind_le _ _ 0 (fun _ => by simp [Strat.height])) ?_
  omega

/-- **The total weight does not grow**, whatever the feedback: the proposal minimizes the
market potential (`market_gain_le`). -/
theorem mUpd_total_le [Nonempty V] (val' : V → ℝ) (s : MState ι V) (v : ι → Bool) :
    ∑ e, (mUpd val' s v).1 e ≤ ∑ e, s.1 e := by
  have h := market_gain_le val' 0 (fun _ _ => 0) s.1 (fun e => (s.2 e).le) (mQuery val' s)
    (mQuery_min val' s) v
  have e1 : ∑ e, (mUpd val' s v).1 e
      = ∑ e, s.1 e + 1 / 2 * ∑ e, s.1 e * gain val' 0 (fun _ _ => 0) (mQuery val' s) v e := by
    simp only [mUpd]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  linarith

/-- Mean of the logarithms of the weights of the experts aligned with `H`: one expert for
each slot of `H`, guessing its true demand. -/
noncomputable def logMean (H : Hyp ι V) (s : MState ι V) : ℝ :=
  (∑ t ∈ H.S, Real.log (s.1 (trueExp (D := 0) H (fun _ : Fin 1 => t) none))) / H.S.card

/-- Geometric mean of the weights of the experts aligned with `H`. -/
noncomputable def geo (H : Hyp ι V) (s : MState ι V) : ℝ := Real.exp (logMean H s)

theorem geo_pos (H : Hyp ι V) (s : MState ι V) : 0 < geo H s := Real.exp_pos _

/-- The geometric mean of some weights is at most the total weight. -/
theorem geo_le_total (H : Hyp ι V) (s : MState ι V) : geo H s ≤ ∑ e, s.1 e := by
  have hWpos : 0 < ∑ e, s.1 e := by
    obtain ⟨t, -⟩ := H.ne
    exact lt_of_lt_of_le (s.2 (trueExp (D := 0) H (fun _ : Fin 1 => t) none))
      (Finset.single_le_sum (fun e _ => (s.2 e).le) (Finset.mem_univ _))
  have hc : (0 : ℝ) < H.S.card := by exact_mod_cast H.ne.card_pos
  have hle : ∀ t ∈ H.S, Real.log (s.1 (trueExp (D := 0) H (fun _ : Fin 1 => t) none))
      ≤ Real.log (∑ e, s.1 e) := fun t _ =>
    Real.log_le_log (s.2 _) (Finset.single_le_sum (fun e _ => (s.2 e).le) (Finset.mem_univ _))
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h1 : logMean H s ≤ Real.log (∑ e, s.1 e) := by
    unfold logMean
    rw [div_le_iff₀ hc]
    linarith
  calc geo H s ≤ Real.exp (Real.log (∑ e, s.1 e)) := Real.exp_le_exp.2 h1
    _ = ∑ e, s.1 e := Real.exp_log hWpos

/-- **The aligned experts gain in geometric mean.** Experts with threshold `τ`. If the
feedback `v` is right on every slot of `H` whose surplus at the proposal is at least `τ`, and
some slot of `H` has surplus above `τ` there, then the mean logarithm of the aligned weights
grows by at least `log (3/2) / |H.S|`: no aligned expert loses, and the one on that slot
wins. -/
theorem logMean_grow (val : V → ℝ) (τ : ℝ) (H : Hyp ι V) (s : MState ι V) (v : ι → Bool)
    (hv : ∀ t ∈ H.S, τ ≤ H.surplus val (mQuery (shiftVal val τ) s) t → v t.1 = t.2)
    (htop : ∃ t ∈ H.S, τ < H.surplus val (mQuery (shiftVal val τ) s) t) :
    logMean H s + Real.log (3 / 2) / H.S.card ≤ logMean H (mUpd (shiftVal val τ) s v) := by
  classical
  set y := mQuery (shiftVal val τ) s with hy
  have hv' : ∀ t ∈ H.S, 0 ≤ H.surplus (shiftVal val τ) y t → v t.1 = t.2 := by
    intro t ht h
    rw [Hyp.surplus_shiftVal] at h
    exact hv t ht (by linarith)
  have hthr : ∀ t : Slot ι, thr (shiftVal val τ) 0 (fun _ _ => (0 : ℝ))
      (trueExp (D := 0) H (fun _ : Fin 1 => t) none) = some 0 := fun t =>
    thr_trueExp_none _ H 0 _ _
  have hg0 : ∀ t ∈ H.S, 0 ≤ gain (shiftVal val τ) 0 (fun _ _ => 0) y v
      (trueExp (D := 0) H (fun _ : Fin 1 => t) none) := fun t ht =>
    gain_trueExp_nonneg_of_right (fun _ => t) (hthr t) y v hv' (fun _ => ht)
  obtain ⟨t₀, ht₀, hgt⟩ := htop
  have hg1 : gain (shiftVal val τ) 0 (fun _ _ => 0) y v
      (trueExp (D := 0) H (fun _ : Fin 1 => t₀) none) = 1 :=
    gain_trueExp_eq_one_of_hit (fun _ => t₀) (hthr t₀) y v hv' (fun _ => ht₀)
      ⟨0, by rw [Hyp.surplus_shiftVal]; linarith⟩
  have hterm : ∀ t ∈ H.S, Real.log (s.1 (trueExp (D := 0) H (fun _ : Fin 1 => t) none))
      + (if t = t₀ then Real.log (3 / 2) else 0)
      ≤ Real.log ((mUpd (shiftVal val τ) s v).1 (trueExp (D := 0) H (fun _ : Fin 1 => t) none)) := by
    intro t ht
    have hpos : (0 : ℝ) < 1 + 1 / 2 * gain (shiftVal val τ) 0 (fun _ _ => 0) y v
        (trueExp (D := 0) H (fun _ : Fin 1 => t) none) := by
      have := hg0 t ht
      linarith
    show _ ≤ Real.log (s.1 (trueExp (D := 0) H (fun _ : Fin 1 => t) none)
      * (1 + 1 / 2 * gain (shiftVal val τ) 0 (fun _ _ => 0) y v
        (trueExp (D := 0) H (fun _ : Fin 1 => t) none)))
    rw [Real.log_mul (s.2 _).ne' hpos.ne']
    by_cases h : t = t₀
    · subst h
      simp only [↓reduceIte, hg1]
      norm_num
    · simp only [h, ↓reduceIte, add_zero]
      have h1 : (1 : ℝ) ≤ 1 + 1 / 2 * gain (shiftVal val τ) 0 (fun _ _ => 0) y v
          (trueExp (D := 0) H (fun _ : Fin 1 => t) none) := by
        have := hg0 t ht
        linarith
      have := Real.log_nonneg h1
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' H.S t₀] at hsum
  simp only [ht₀, ↓reduceIte] at hsum
  have hc : (0 : ℝ) < H.S.card := by exact_mod_cast H.ne.card_pos
  unfold logMean
  rw [← add_div]
  exact div_le_div_of_nonneg_right hsum hc.le

/-- The weights of the `CompScheme`: `some H` carries the geometric mean of the experts
aligned with `H`, divided by the number of hypotheses; `none` carries the rest of the total
weight of the market. -/
noncomputable def mcW (s : MState ι V) : Option (Hyp ι V) → ℝ
  | none => (∑ e, s.1 e) - (∑ H : Hyp ι V, geo H s) / Fintype.card (Hyp ι V)
  | some H => geo H s / Fintype.card (Hyp ι V)

theorem sum_mcW (s : MState ι V) : ∑ o, mcW s o = ∑ e, s.1 e := by
  rw [Fintype.sum_option]
  simp only [mcW]
  rw [← Finset.sum_div]
  ring

theorem mcW_nonneg (s : MState ι V) (o : Option (Hyp ι V)) : 0 ≤ mcW s o := by
  cases o with
  | some H => exact div_nonneg (geo_pos H s).le (Nat.cast_nonneg _)
  | none =>
    simp only [mcW]
    rcases Nat.eq_zero_or_pos (Fintype.card (Hyp ι V)) with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, div_zero, sub_zero]
      exact Finset.sum_nonneg (fun e _ => (s.2 e).le)
    · have hc : (0 : ℝ) < Fintype.card (Hyp ι V) := by exact_mod_cast hpos
      rw [sub_nonneg, div_le_iff₀ hc]
      have h := Finset.sum_le_sum (fun H (_ : H ∈ (Finset.univ : Finset (Hyp ι V))) =>
        geo_le_total H s)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      linarith

/-- **A market with a child search is a `CompScheme`.** Single-slot experts with threshold
`τ > 0`; the step `mStep` with a child `C`. Hypotheses: (a) for every proposal `y` and every
infeasible `H`, the child satisfies `ChildBrings val H (C y) τ`; (b) an infeasible hypothesis
that agrees with a label at `y` has a slot of surplus above `τ` at `y`. Then, along a step
that an infeasible `H` agrees with, the total weight does not grow (`ρ = 1`) and the weight
attached to `H` (the geometric mean of its aligned experts, over the number of hypotheses)
grows by `exp (log (3/2) / (2N))` (`θ` is the inverse). -/
noncomputable def marketChild [Nonempty V] (val : V → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (C : (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool)))
    (hC : ∀ y (H : Hyp ι V), ¬ H.Feasible val → ChildBrings val H (C y) τ)
    (htop : ∀ H : Hyp ι V, ¬ H.Feasible val → ∀ y z, H.ConsistentAtPos val y z →
      ∃ t ∈ H.S, τ < H.surplus val y t) :
    CompScheme (ι := ι) val (MState ι V) (Option (Hyp ι V)) 1
      (Real.exp (-(Real.log (3 / 2) / (2 * Fintype.card ι)))) where
  step := mStep (shiftVal val τ) C
  w := mcW
  att := fun H => {some H}
  w_nonneg := mcW_nonneg
  total_le := fun s s' H _ h => by
    obtain ⟨z₀, xz, -, -, rfl⟩ := mStep_reaches _ C s s' h
    rw [sum_mcW, sum_mcW, one_mul]
    exact mUpd_total_le _ s _
  mass_le := fun s s' H hH h => by
    obtain ⟨z₀, xz, hz₀, hreach, rfl⟩ := mStep_reaches _ C s s' h
    simp only [Finset.sum_singleton, mcW]
    set y := mQuery (shiftVal val τ) s with hy
    have hgrow := logMean_grow val τ H s (feedback y xz.1 xz.2)
      (feedback_of_childBrings val H (C y) τ hτ (hC y H hH) y xz hreach)
      (htop H hH y z₀ hz₀)
    have hcard : (H.S.card : ℝ) ≤ 2 * Fintype.card ι := by
      have h1 : H.S.card ≤ Fintype.card (Slot ι) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_bool] at h1
      have h2 : (H.S.card : ℝ) ≤ ((Fintype.card ι * 2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hc : (0 : ℝ) < H.S.card := by exact_mod_cast H.ne.card_pos
    have hL : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have hdiv : Real.log (3 / 2) / (2 * Fintype.card ι) ≤ Real.log (3 / 2) / H.S.card :=
      div_le_div_of_nonneg_left hL hc hcard
    have hexp : geo H s ≤ Real.exp (-(Real.log (3 / 2) / (2 * Fintype.card ι)))
        * geo H (mUpd (shiftVal val τ) s (feedback y xz.1 xz.2)) := by
      unfold geo
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hexp (Nat.cast_nonneg _)

/-- **The strategy of a market with a child search.** Demand values at most `B`, child of
height at most `m` with the two properties of `marketChild`. If
`exp (-(log (3/2) / (2N))) ^ n * (number of experts * number of hypotheses) < 1`, there is a
decision tree of height at most `(m + 1) * n` whose result meets every demand of every
hypothesis that agrees with all answers on the branch (weak convention). It is
`CompScheme.strategy` applied to `marketChild` from the state with all weights `1`. -/
theorem marketChild_strategy [Nonempty V] (val : V → ℝ) (B : ℝ) (hB : ∀ v, val v ≤ B)
    (τ : ℝ) (hτ : 0 < τ) (C : (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool)))
    (hC : ∀ y (H : Hyp ι V), ¬ H.Feasible val → ChildBrings val H (C y) τ)
    (htop : ∀ H : Hyp ι V, ¬ H.Feasible val → ∀ y z, H.ConsistentAtPos val y z →
      ∃ t ∈ H.S, τ < H.surplus val y t)
    (m : ℕ) (hm : ∀ y, (C y).height ≤ m) (n : ℕ)
    (hn : Real.exp (-(Real.log (3 / 2) / (2 * Fintype.card ι))) ^ n
      * ((Fintype.card (Expert ι V 1 0) : ℝ) * Fintype.card (Hyp ι V)) < 1) :
    ∃ T : Strat ι (ι → ℝ), T.height ≤ (m + 1) * n ∧
      ∀ H : Hyp ι V, ∀ x, T.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  let s₀ : MState ι V := ⟨fun _ => 1, fun _ => one_pos⟩
  refine (marketChild val τ hτ C hC htop).strategy B hB zero_le_one (Real.exp_pos _).le
    (m + 1) (mStep_height _ C m hm) n s₀ ?_
  intro H _
  have hc : (0 : ℝ) < Fintype.card (Hyp ι V) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨H⟩
  have htot : ∑ o, (marketChild val τ hτ C hC htop).w s₀ o
      = Fintype.card (Expert ι V 1 0) := by
    show ∑ o, mcW s₀ o = _
    rw [sum_mcW]
    simp [s₀]
  have hmass : ∑ o ∈ (marketChild val τ hτ C hC htop).att H,
      (marketChild val τ hτ C hC htop).w s₀ o = 1 / Fintype.card (Hyp ι V) := by
    show ∑ o ∈ ({some H} : Finset (Option (Hyp ι V))), mcW s₀ o = _
    simp [mcW, geo, logMean, s₀]
  rw [htot, hmass, one_mul, lt_div_iff₀ hc]
  linarith

/-- **The two hypotheses on the child force it to solve the problem.** If a child search `C`
satisfies `ChildBrings val H C τ` and every label that `H` agrees with at a point comes with a
slot of `H` of surplus above `τ` there (the two hypotheses `hC`, `htop` of `marketChild`, for
one hypothesis `H`), then `H` agrees with no branch of `C`: the child alone refutes `H`. So
`marketChild_strategy` is an end-to-end check of the chain market + child + feedback, not a
reduction of the cost of the child. -/
theorem child_refutes_of_brings_top (val : V → ℝ) (τ : ℝ) (H : Hyp ι V)
    (C : Strat ι ((ι → ℝ) × (ι → Bool))) (hC : ChildBrings val H C τ)
    (htop : ∀ y z, H.ConsistentAtPos val y z → ∃ t ∈ H.S, τ < H.surplus val y t) :
    ∀ xz, ¬ C.Reaches (fun p z => H.ConsistentAtPos val p z) xz := by
  intro xz h
  obtain ⟨h1, h2⟩ := hC xz h
  obtain ⟨t, ht, hlt⟩ := htop _ _ h2
  exact absurd (h1 t ht) (not_le.2 hlt)

end Market

/-! ### Instance: integer demands, threshold `1/2`, the walk from the origin as child -/

section IntVal

variable [Fintype ι] [DecidableEq ι]

/-- An infeasible hypothesis with integer demands that agrees with a label at `y` has a slot
of surplus above `1/2` at `y`: the two slots of a contradictory coordinate have surpluses
adding up to at least `1`, and if both were `1/2` and maximal the label would have to carry
both signs. -/
theorem intVal_top_gt_half (R : ℕ) (H : Hyp ι (Fin (2 * R + 1)))
    (hH : ¬ H.Feasible (intVal R)) (y : ι → ℝ) (z : ι → Bool)
    (hz : H.ConsistentAtPos (intVal R) y z) :
    ∃ t ∈ H.S, 1 / 2 < H.surplus (intVal R) y t := by
  obtain ⟨i, h⟩ := not_forall.1 hH
  obtain ⟨hp, h⟩ := Classical.not_imp.1 h
  obtain ⟨hm, hlt⟩ := Classical.not_imp.1 h
  have hlt := not_le.1 hlt
  have hge : (1 : ℝ) ≤ intVal R (H.a (i, true)) + intVal R (H.a (i, false)) := by
    have e : intVal R (H.a (i, true)) + intVal R (H.a (i, false))
        = (((H.a (i, true) : ℕ) + (H.a (i, false) : ℕ) - 2 * R : ℤ) : ℝ) := by
      simp only [intVal]
      push_cast
      ring
    rw [e] at hlt ⊢
    have h0 : (0 : ℤ) < ((H.a (i, true) : ℕ) + (H.a (i, false) : ℕ) - 2 * R : ℤ) := by
      exact_mod_cast hlt
    have h1 : (1 : ℤ) ≤ ((H.a (i, true) : ℕ) + (H.a (i, false) : ℕ) - 2 * R : ℤ) := by omega
    exact_mod_cast h1
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have h1 := hcon _ hp
  have h2 := hcon _ hm
  have e1 := H.surplus_true (intVal R) y i
  have e2 := H.surplus_false (intVal R) y i
  have ht : H.surplus (intVal R) y (i, true) = 1 / 2 := by linarith
  have hf : H.surplus (intVal R) y (i, false) = 1 / 2 := by linarith
  have zt : z i = true := hz (i, true) hp (fun u hu => by rw [ht]; exact hcon u hu)
    (by rw [ht]; norm_num)
  have zf : z i = false := hz (i, false) hm (fun u hu => by rw [hf]; exact hcon u hu)
    (by rw [hf]; norm_num)
  rw [zt] at zf
  exact absurd zf (by decide)

/-- The half-step walk of `2R` steps from the origin, followed by one label, brings every
surplus of a hypothesis with integer demands in `[-R, R]` down to `1/2`. -/
theorem walkChild_origin_brings (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) :
    ChildBrings (intVal R) H (walkChild (2 * R) (fun _ => (0 : ℝ))) (1 / 2) := by
  have h := walkChild_brings (intVal R) H (fun _ => (0 : ℝ)) (intVal_intAt_origin R H)
    (2 * R) (intVal_surplus_origin_le R H) (2 * R)
  have e : (((max (((2 * R : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ)) 1 : ℤ) : ℝ)) / 2 = 1 / 2 := by
    rw [sub_self]
    norm_num
  rw [e] at h
  exact h

/-- **Market + child + feedback ⇒ strategy, integer demands.** Demands in `[-R, R]` with
`R ≤ 2^j`, `N ≤ 2^a` coordinates. The scheme `marketChild` with the `2N(2R+1)` single-slot
experts of threshold `1/2` and, as child, the half-step walk of `2R` steps from the origin
followed by one label, run for `2N(2b + 1)` steps with `b = a + j + 3 + 2N(j + 3)`, gives a
decision tree of height at most `(2R + 2) * (2N(2b + 1))` whose result meets every demand of
every hypothesis that agrees with all answers on the branch (weak convention). The bound is
worse than the `2R` of the walk alone. -/
theorem market_walk_strategy_intVal (R j a : ℕ) (hR : R ≤ 2 ^ j)
    (hN : Fintype.card ι ≤ 2 ^ a) :
    ∃ T : Strat ι (ι → ℝ),
      T.height ≤ (2 * R + 2)
        * (2 * Fintype.card ι * (2 * (a + j + 3 + 2 * Fintype.card ι * (j + 3)) + 1)) ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        T.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  classical
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  set N := Fintype.card ι with hNdef
  set b := a + j + 3 + 2 * N * (j + 3) with hb
  have hstrat := marketChild_strategy (ι := ι) (intVal R) R hB (1 / 2) (by norm_num)
    (fun _ => walkChild (2 * R) (fun _ => (0 : ℝ)))
    (fun _ H _ => walkChild_origin_brings R H)
    (fun H hH y z hz => intVal_top_gt_half R H hH y z hz)
    (2 * R + 1) (fun _ => walkChild_height (2 * R) _) (2 * N * (2 * b + 1))
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- no coordinates: no hypotheses, the tree that asks nothing will do
    refine ⟨.done (fun _ => 0), by simp [Strat.height], ?_⟩
    intro H
    obtain ⟨t, -⟩ := H.ne
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hN0
    exact (this.false t.1).elim
  have hmain := hstrat ?_
  · simpa [Nat.add_assoc] using hmain
  -- the numerical condition
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hθ : Real.exp (-(Real.log (3 / 2) / (2 * (N : ℝ)))) ^ (2 * N * (2 * b + 1))
      = (2 / 3 : ℝ) ^ (2 * b + 1) := by
    rw [← Real.exp_nat_mul]
    have e : ((2 * N * (2 * b + 1) : ℕ) : ℝ) * -(Real.log (3 / 2) / (2 * (N : ℝ)))
        = ((2 * b + 1 : ℕ) : ℝ) * -Real.log (3 / 2) := by
      push_cast
      field_simp
    rw [e, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hθ]
  -- the number of experts and of hypotheses
  have hcardE : Fintype.card (Expert ι (Fin (2 * R + 1)) 1 0) = N * 2 * (2 * R + 1) := by
    simp [Expert, Fintype.card_prod, hNdef, Nat.mul_assoc]
  have hcardH := Hyp.card_le (ι := ι) (V := Fin (2 * R + 1))
  rw [Fintype.card_fin] at hcardH
  have h2R : 2 * R + 1 ≤ 2 ^ (j + 2) := by
    have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hE : N * 2 * (2 * R + 1) ≤ 2 ^ (a + j + 3) := by
    calc N * 2 * (2 * R + 1) ≤ 2 ^ a * 2 * 2 ^ (j + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 2 hN) h2R
      _ = 2 ^ (a + j + 3) := by ring
  have hH : Fintype.card (Hyp ι (Fin (2 * R + 1))) ≤ 2 ^ (2 * N * (j + 3)) := by
    refine hcardH.trans ?_
    calc 2 ^ (2 * N) * (2 * R + 1) ^ (2 * N)
        ≤ 2 ^ (2 * N) * (2 ^ (j + 2)) ^ (2 * N) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2R _)
      _ = 2 ^ (2 * N * (j + 3)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hprod : (Fintype.card (Expert ι (Fin (2 * R + 1)) 1 0) : ℝ)
      * Fintype.card (Hyp ι (Fin (2 * R + 1))) ≤ (2 : ℝ) ^ b := by
    have h1 : Fintype.card (Expert ι (Fin (2 * R + 1)) 1 0)
        * Fintype.card (Hyp ι (Fin (2 * R + 1))) ≤ 2 ^ b := by
      rw [hcardE, hb, pow_add]
      exact Nat.mul_le_mul hE hH
    exact_mod_cast h1
  have hpow : (2 / 3 : ℝ) ^ (2 * b + 1) * (2 : ℝ) ^ b ≤ 2 / 3 := by
    have e : (2 / 3 : ℝ) ^ (2 * b + 1) * (2 : ℝ) ^ b = (8 / 9 : ℝ) ^ b * (2 / 3) := by
      rw [pow_succ, pow_mul, mul_assoc, mul_comm (2 / 3 : ℝ) ((2 : ℝ) ^ b), ← mul_assoc,
        ← mul_pow]
      norm_num
    rw [e]
    have : (8 / 9 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  calc (2 / 3 : ℝ) ^ (2 * b + 1) * ((Fintype.card (Expert ι (Fin (2 * R + 1)) 1 0) : ℝ)
        * Fintype.card (Hyp ι (Fin (2 * R + 1))))
      ≤ (2 / 3 : ℝ) ^ (2 * b + 1) * (2 : ℝ) ^ b :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 2 / 3 := hpow
    _ < 1 := by norm_num

end IntVal

end SPLP
