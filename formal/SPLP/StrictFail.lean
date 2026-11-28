import Mathlib
import SPLP.StrictGains

/-!
# The price search is not correct verbatim under weak consistency

`Hyp.ConsistentAtPos` constrains a label only where the maximum surplus is positive.
`strict_fails_d1_every_run` and `strict_verbatim_fails_d1` give a counterexample to the
price-search theorem with `Exec.Consistent` replaced by `Exec.ConsistentPos`, for good
constants.

`KD1` are good constants of arity `16` whose recursion has depth `1` on one coordinate. With
one coordinate, one demand value `1`, the hypothesis `x ≥ 1` (`hypGe`) and the labelling rule
"`true` iff `x < 1`" (`ruleLt`), every valid run whose labels come from the rule is weakly
consistent with the hypothesis and returns a price `< 1`. The rule answers `false` at the
queries `x = 1`, where the demand is met with surplus exactly `0`: allowed by
`ConsistentAtPos`, forbidden by `ConsistentAt`. The proposals alternate between `1` and a
price below `1`, with a majority below `1` (`d1_output_lt_one`).

The counterexample is for depth `1`. Nothing here decides the arity-4 constants `K4`, whose
recursion has depth at least `3`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### Runs of depth one -/

/-- **Depth one, one coordinate, demand value `1`, labels `true` iff `x < 1`.** Under mild
numerical conditions on the investment share, the learning rate and the rounding error, every
valid run returns a price below `1`. -/
theorem d1_output_lt_one {k D : ℕ} (hD : D = 1) (hk : 2 ≤ k) (A : Alg Unit)
    (hval : A.val = val1) (hc0 : 0 < A.c) (hc1 : A.c < 1) (hη0 : 0 < A.η) (hη1 : A.η < 1)
    {ep : ℝ} (hep1 : ep < 1)
    (hrnd : ∀ x : ℝ, 0 < x → (1 - ep) * x ≤ A.rnd x ∧ A.rnd x ≤ x) (hr₀ : 0 < A.r₀)
    (h1 : (1 - A.c) * (1 - A.η) + A.c ≤ (1 - ep) * ((1 - A.c) * (1 + A.η) + A.c))
    (h2 : (1 - A.c) * (1 + A.η) + A.c
      < 2 * ((1 - A.c) * (1 - A.η) + A.c) * (1 - ep) ^ (A.r₀ + 1))
    (X : Exec Unit (Expert Unit Unit k D)) (hist₀ : ℕ → Unit → ℝ)
    (hX : X.Valid A 0 hist₀ (fun _ => 1)) (hlab : X.LabelsFrom ruleLt []) :
    X.x () < 1 := by
  classical
  subst hD
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  cases X with
  | leaf x wOut => exact absurd hX.1 (by norm_num)
  | node T y z child w x =>
    have hX' := hX
    obtain ⟨-, hT, hw0, hprobe, hmed⟩ := hX
    have hT' : T = A.r₀ := by simpa using hT
    rw [← hT'] at h2 hr₀
    have hpos := node_wealth_aux A hc0 hc1 hη0 hη1 hep1 hrnd hX' (fun _ => one_pos)
      (fun τ => Exec.wealth A hc0 hc1 hη0 hη1 hep1 hrnd (child τ))
    -- the children are leaves returning the proposal
    have hch : ∀ τ : Fin T, (child τ).x = y τ ∧ (child τ).wOut = fun e => A.c * w τ e := by
      intro τ
      obtain ⟨hw, hm⟩ := valid_at_depth A (child τ) _ _ (hprobe τ).2.1
      refine ⟨?_, hw⟩
      funext i
      have := isMedian_fin_one (hm i)
      simpa using this
    have hz : ∀ τ : Fin T, z τ = fun _ => decide (y τ () < 1) := by
      intro τ
      have h := (hlab τ).1
      rw [(hch τ).1] at h
      exact h
    have hstep : ∀ (n : ℕ) (hn : n < T) (e : Expert Unit Unit k 1),
        w (n + 1) e = A.rnd ((1 - A.c) * w n e
          * (1 + A.η * gain val1 0 hist₀ (y ⟨n, hn⟩) (fun _ => decide (y ⟨n, hn⟩ () < 1)) e)
          + A.c * w n e) := by
      intro n hn e
      have h := (hprobe ⟨n, hn⟩).2.2 e
      rw [(hch ⟨n, hn⟩).1, (hch ⟨n, hn⟩).2, feedback_self, hz ⟨n, hn⟩, hval] at h
      exact h
    have hfacts : ∀ (n : ℕ) (hn : n < T), w n eMix = w n eMinus →
        0 ≤ y ⟨n, hn⟩ () ∧ y ⟨n, hn⟩ () ≤ 1 ∧
          (y ⟨n, hn⟩ () = 1 → 2 * w n eMinus ≤ w n ePlus) := by
      intro n hn heq
      have hmin := (hprobe ⟨n, hn⟩).1
      rw [hval] at hmin
      have hc : 0 < 1 - A.c := by linarith
      have hw' : ∀ e, 0 < (1 - A.c) * w n e :=
        fun e => mul_pos hc ((hpos n hn.le).1 e)
      obtain ⟨f1, f2, f3⟩ := probe_facts hist₀ hk (fun e => (1 - A.c) * w n e) hw'
        (by show (1 - A.c) * w n eMix = (1 - A.c) * w n eMinus; rw [heq]) (y ⟨n, hn⟩) hmin
      refine ⟨f1, f2, fun h => ?_⟩
      have h3 : 2 * ((1 - A.c) * w n eMinus) ≤ (1 - A.c) * w n ePlus := f3 h
      have h4 : (1 - A.c) * (2 * w n eMinus) ≤ (1 - A.c) * w n ePlus := by linarith
      exact le_of_mul_le_mul_left h4 hc
    -- the two experts holding a slot `-` keep equal wealth
    have heqw : ∀ n, n ≤ T → w n eMix = w n eMinus := by
      intro n
      induction n with
      | zero => intro _; rw [hw0]
      | succ n ih =>
        intro hn
        have hn' : n < T := hn
        have heq := ih hn'.le
        obtain ⟨f1, f2, -⟩ := hfacts n hn' heq
        have hg : gain val1 0 hist₀ (y ⟨n, hn'⟩) (fun _ => decide (y ⟨n, hn'⟩ () < 1))
              (eMix : Expert Unit Unit k 1)
            = gain val1 0 hist₀ (y ⟨n, hn'⟩) (fun _ => decide (y ⟨n, hn'⟩ () < 1))
              (eMinus : Expert Unit Unit k 1) := by
          by_cases hlt : y ⟨n, hn'⟩ () < 1
          · rw [gain_minus_true hist₀ eMix rfl ⟨1, hk1⟩ (by simp [eMix]) f1 (decide_eq_true hlt),
              gain_minus_true hist₀ eMinus rfl ⟨0, hk0⟩ rfl f1 (decide_eq_true hlt)]
          · have hy0 : 0 < y ⟨n, hn'⟩ () := by linarith [not_lt.1 hlt]
            rw [gain_minus_false hist₀ eMix rfl ⟨1, hk1⟩ (by simp [eMix]) hy0
                (decide_eq_false hlt),
              gain_minus_false hist₀ eMinus rfl ⟨0, hk0⟩ rfl hy0 (decide_eq_false hlt)]
        rw [hstep n hn' eMix, hstep n hn' eMinus, hg, heq]
    -- the counting argument
    have hd0 : 0 < (1 - A.c) * (1 - A.η) + A.c := by nlinarith
    have hdu : (1 - A.c) * (1 - A.η) + A.c ≤ (1 - A.c) * (1 + A.η) + A.c := by nlinarith
    have hcount := count_lemma T hr₀ (fun n => w n ePlus) (fun n => w n eMinus)
      (fun n => ∃ hn : n < T, ¬ y ⟨n, hn⟩ () < 1)
      ((1 - A.c) * (1 + A.η) + A.c) ((1 - A.c) * (1 - A.η) + A.c) (1 - ep) hd0 hdu
      (by linarith) h1 h2 (by show w 0 ePlus = w 0 eMinus; rw [hw0]) (fun n hn => (hpos n hn).1 _)
      (fun n hn => (hpos n hn).1 _) ?_ ?_
    · -- more than half of the proposals are below `1`
      by_contra hx
      rw [not_lt] at hx
      have hm : T ≤ 2 * (univ.filter (fun τ : Fin T => x () ≤ (child τ).x ())).card :=
        (hmed ()).2
      have hle : (univ.filter (fun τ : Fin T => x () ≤ (child τ).x ())).card
          ≤ ((range T).filter (fun n => ∃ hn : n < T, ¬ y ⟨n, hn⟩ () < 1)).card := by
        rw [← card_filter_fin_eq_range T (fun n => ∃ hn : n < T, ¬ y ⟨n, hn⟩ () < 1)]
        apply Finset.card_le_card
        intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [(hch τ).1] at hτ
        exact ⟨τ.2, not_lt.2 (hx.trans hτ)⟩
      omega
    · -- a probe below `1`
      intro n hn hB
      have hlt : y ⟨n, hn⟩ () < 1 := by
        by_contra hcon
        exact hB ⟨hn, hcon⟩
      obtain ⟨f1, -, -⟩ := hfacts n hn (heqw n hn.le)
      have hP := (hpos n hn.le).1 (ePlus : Expert Unit Unit k 1)
      have hM := (hpos n hn.le).1 (eMinus : Expert Unit Unit k 1)
      have e1 := hstep n hn ePlus
      have e2 := hstep n hn eMinus
      rw [gain_plus_true hist₀ ePlus rfl (fun _ => rfl) hk0 hlt (decide_eq_true hlt)] at e1
      rw [gain_minus_true hist₀ eMinus rfl ⟨0, hk0⟩ rfl f1 (decide_eq_true hlt)] at e2
      have a1 : (1 - A.c) * w n ePlus * (1 + A.η * 1) + A.c * w n ePlus
          = ((1 - A.c) * (1 + A.η) + A.c) * w n ePlus := by ring
      have a2 : (1 - A.c) * w n eMinus * (1 + A.η * -1) + A.c * w n eMinus
          = ((1 - A.c) * (1 - A.η) + A.c) * w n eMinus := by ring
      rw [a1] at e1
      rw [a2] at e2
      have r1 := hrnd _ (mul_pos (lt_of_lt_of_le hd0 hdu) hP)
      have r2 := hrnd _ (mul_pos hd0 hM)
      rw [e1, e2]
      exact ⟨r1.2, r1.1, r2.2, r2.1⟩
    · -- a probe at `1`
      intro n hn hB
      obtain ⟨hn₂, hge⟩ := hB
      obtain ⟨f1, f2, f3⟩ := hfacts n hn (heqw n hn.le)
      have hy1 : y ⟨n, hn⟩ () = 1 := le_antisymm f2 (not_lt.1 hge)
      have hP := (hpos n hn.le).1 (ePlus : Expert Unit Unit k 1)
      have hM := (hpos n hn.le).1 (eMinus : Expert Unit Unit k 1)
      have e1 := hstep n hn ePlus
      have e2 := hstep n hn eMinus
      rw [gain_plus_false hist₀ ePlus rfl (fun _ => rfl) hk0 hy1 (decide_eq_false hge)] at e1
      rw [gain_minus_false hist₀ eMinus rfl ⟨0, hk0⟩ rfl (by linarith)
        (decide_eq_false hge)] at e2
      have a1 : (1 - A.c) * w n ePlus * (1 + A.η * -1) + A.c * w n ePlus
          = ((1 - A.c) * (1 - A.η) + A.c) * w n ePlus := by ring
      have a2 : (1 - A.c) * w n eMinus * (1 + A.η * 1) + A.c * w n eMinus
          = ((1 - A.c) * (1 + A.η) + A.c) * w n eMinus := by ring
      rw [a1] at e1
      rw [a2] at e2
      have r1 := hrnd _ (mul_pos hd0 hP)
      have r2 := hrnd _ (mul_pos (lt_of_lt_of_le hd0 hdu) hM)
      rw [e1, e2]
      exact ⟨f3 hy1, r1.2, r1.1, r2.2, r2.1⟩

/-! ### Good constants of depth one -/

/-- Good constants of arity `16` whose recursion has depth `1` on one coordinate:
`ρ²/β = 64/15 > 4`. Learning rate `1/32`, investment share `2^-12`, `2^65` probes per node,
wealth rounded to `201` significant bits. -/
def KD1 : Consts 16 where
  β := 15
  δ := 1 / 16
  γ := 63 / 1024
  η := 1 / 32
  θ := 1 / 2
  ω₀ := 1
  C := 2 ^ 60
  a := 12
  r := 2 ^ 65
  p := 200

theorem KD1_good : KD1.Good := by
  constructor <;>
    norm_num [KD1, Consts.ρ, Consts.q, Consts.lp, Consts.lam, Consts.ε, Consts.Pm, Consts.c,
      Consts.cp, Consts.fee, Consts.ep, Consts.epp]

/-- The recursion of `KD1` on one coordinate has depth `1`. -/
theorem KD1_depth : KD1.depth KD1_good (Fintype.card Unit) = 1 := by
  rw [Fintype.card_unit]
  have hB := KD1.b_real KD1_good
  have hpos := depth_pos hB (M := 2 * 1) (by norm_num)
  have hmin := depth_min hB (M := 2 * 1) (by norm_num)
  show SPLP.depth hB (2 * 1) = 1
  by_contra hne
  have h2 : 1 ≤ SPLP.depth hB (2 * 1) - 1 := by omega
  have h3 := (pow_le_pow_right₀ hB.le h2).trans hmin
  have h4 : ((KD1.ρ : ℝ) ^ 2 / (KD1.β : ℝ)) = 64 / 15 := by norm_num [KD1, Consts.ρ]
  rw [pow_one, h4] at h3
  norm_num at h3

/-- The root of `KD1` on this instance makes fewer than `2^67` probes. -/
theorem KD1_r₀_le : ((KD1.alg KD1_good Unit Unit val1).r₀ : ℝ) + 1 ≤ 2 ^ 67 := by
  have h := KD1.r₀_le KD1_good Unit Unit (KD1.depth KD1_good (Fintype.card Unit))
  have hcard : Fintype.card (Expert Unit Unit 16 (KD1.depth KD1_good (Fintype.card Unit)))
      = 196608 := by
    rw [card_expert, KD1_depth, Fintype.card_unit]
    norm_num
  have hq : KD1.Pm / KD1.σ ≤ (2500 : ℚ) := by
    norm_num [KD1, Consts.σ, Consts.ε, Consts.q, Consts.lp, Consts.lam, Consts.Pm]
  have hq' : (KD1.Pm : ℝ) / (KD1.σ : ℝ) ≤ 2500 := by exact_mod_cast hq
  rw [hcard] at h
  have hlog0 : 0 ≤ Real.log (1 + ((196608 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hlog : Real.log (1 + ((196608 : ℕ) : ℝ)) ≤ 196608 := by
    have := Real.log_le_sub_one_of_pos (x := 1 + ((196608 : ℕ) : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  have hmul : (KD1.Pm : ℝ) / (KD1.σ : ℝ) * Real.log (1 + ((196608 : ℕ) : ℝ))
      ≤ 2500 * 196608 :=
    (mul_le_mul_of_nonneg_right hq' hlog0).trans (by linarith)
  have hr : ((KD1.r : ℕ) : ℝ) = 2 ^ 65 := by norm_num [KD1]
  have h' : ((KD1.alg KD1_good Unit Unit val1).r₀ : ℝ)
      ≤ (KD1.r : ℕ) + 1
        + (KD1.Pm : ℝ) / (KD1.σ : ℝ) * Real.log (1 + ((196608 : ℕ) : ℝ)) := h
  rw [hr] at h'
  norm_num at hmul ⊢
  linarith

/-! ### The counterexample -/

/-- **Every run fails.** For the good constants `KD1`, on one coordinate with the single
demand value `1`: every valid run whose labels come from the rule "`true` iff `x < 1`" is
weakly consistent with the hypothesis `x ≥ 1`, and returns a price below `1`. -/
theorem strict_fails_d1_every_run (hist₀ : ℕ → Unit → ℝ)
    (X : Exec Unit (Expert Unit Unit 16 (KD1.depth KD1_good (Fintype.card Unit))))
    (hX : X.Valid (KD1.alg KD1_good Unit Unit val1) 0 hist₀ (fun _ => 1))
    (hlab : X.LabelsFrom ruleLt []) :
    X.ConsistentPos val1 hypGe ∧ ∃ s ∈ hypGe.S, sp X.x s < val1 (hypGe.a s) := by
  refine ⟨consistentPos_of_ruleLt X [] hlab, ((), true), Finset.mem_singleton_self _, ?_⟩
  have hc : (KD1.alg KD1_good Unit Unit val1).c = 1 / 4096 := by
    show ((KD1.c : ℚ) : ℝ) = 1 / 4096
    norm_num [KD1, Consts.c]
  have hη : (KD1.alg KD1_good Unit Unit val1).η = 1 / 32 := by
    show ((KD1.η : ℚ) : ℝ) = 1 / 32
    norm_num [KD1]
  have hep : (KD1.params KD1_good Unit Unit val1).ep = 1 / 2 ^ 200 := by
    show ((KD1.ep : ℚ) : ℝ) = 1 / 2 ^ 200
    norm_num [KD1, Consts.ep]
  have hr₀ : 0 < (KD1.alg KD1_good Unit Unit val1).r₀ := by
    have h1 : KD1.r ≤ (KD1.alg KD1_good Unit Unit val1).r₀ := le_max_left _ _
    have h2 : 0 < KD1.r := by norm_num [KD1]
    omega
  have hlt : X.x () < 1 := by
    refine d1_output_lt_one KD1_depth (by norm_num) (KD1.alg KD1_good Unit Unit val1) rfl
      (KD1.params KD1_good Unit Unit val1).hc0 (KD1.params KD1_good Unit Unit val1).hc1
      (KD1.params KD1_good Unit Unit val1).hη0 (KD1.params KD1_good Unit Unit val1).hη1
      (KD1.params KD1_good Unit Unit val1).hep1 (KD1.params KD1_good Unit Unit val1).hrnd
      hr₀ ?_ ?_ X hist₀ hX hlab
    · rw [hc, hη, hep]
      norm_num
    · have hB := one_add_mul_le_pow
        (show (-2 : ℝ) ≤ -(KD1.params KD1_good Unit Unit val1).ep by rw [hep]; norm_num)
        ((KD1.alg KD1_good Unit Unit val1).r₀ + 1)
      rw [← sub_eq_add_neg] at hB
      have hsmall : (((KD1.alg KD1_good Unit Unit val1).r₀ + 1 : ℕ) : ℝ)
          * (KD1.params KD1_good Unit Unit val1).ep ≤ 1 / 4 := by
        rw [hep]
        push_cast
        have h := mul_le_mul_of_nonneg_right KD1_r₀_le
          (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
        refine h.trans ?_
        norm_num
      have hpow : (3 : ℝ) / 4
          ≤ (1 - (KD1.params KD1_good Unit Unit val1).ep)
            ^ ((KD1.alg KD1_good Unit Unit val1).r₀ + 1) := by
        refine le_trans ?_ hB
        linarith
      rw [hc, hη]
      have hnum : (1 - (1 : ℝ) / 4096) * (1 + 1 / 32) + 1 / 4096
          < 2 * ((1 - 1 / 4096) * (1 - 1 / 32) + 1 / 4096) * (3 / 4) := by norm_num
      exact lt_of_lt_of_le hnum (mul_le_mul_of_nonneg_left hpow (by norm_num))
  show sgn true * X.x () < 1
  rw [sgn_true]
  linarith

/-- In such a run some queried point meets the demand (here: a query at the price `1`), as
`Exec.consistentPos_cases` predicts: the returned price is the only thing that is wrong. -/
theorem strict_fails_d1_queryMeets (hist₀ : ℕ → Unit → ℝ)
    (X : Exec Unit (Expert Unit Unit 16 (KD1.depth KD1_good (Fintype.card Unit))))
    (hX : X.Valid (KD1.alg KD1_good Unit Unit val1) 0 hist₀ (fun _ => 1))
    (hlab : X.LabelsFrom ruleLt []) : X.QueryMeets val1 hypGe := by
  obtain ⟨hc, s, hs, hlt⟩ := strict_fails_d1_every_run hist₀ X hX hlab
  rcases X.consistentPos_cases hc with h | h
  · exfalso
    have h1 := price_search_correct (KD1.params KD1_good Unit Unit val1) X hist₀ hX hypGe h s hs
    have h2 : val1 (hypGe.a s) - sp X.x s ≤ 0 := h1
    linarith
  · exact h

/-- **The price-search theorem is false verbatim under weak consistency.** There are good
constants, an instance, a valid run of the algorithm and a hypothesis that agrees with every
label of the run wherever its maximum surplus is positive, such that the returned prices miss
a demand of the hypothesis. -/
theorem strict_verbatim_fails_d1 (hist₀ : ℕ → Unit → ℝ) :
    ∃ X : Exec Unit (Expert Unit Unit 16 (KD1.depth KD1_good (Fintype.card Unit))),
      X.Valid (KD1.alg KD1_good Unit Unit val1) 0 hist₀ (fun _ => 1) ∧
      ∃ H : Hyp Unit Unit, X.ConsistentPos val1 H ∧ ¬ ∀ s ∈ H.S, val1 (H.a s) ≤ sp X.x s := by
  obtain ⟨X, hX, hlab⟩ := KD1.exists_run KD1_good (by norm_num) val1 ruleLt hist₀
  obtain ⟨hc, s, hs, hlt⟩ := strict_fails_d1_every_run hist₀ X hX hlab
  exact ⟨X, hX, hypGe, hc, fun h => absurd (h s hs) (not_le.2 hlt)⟩

end SPLP
