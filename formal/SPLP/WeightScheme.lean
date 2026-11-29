import Mathlib
import SPLP.HalvingRobustTree

/-!
# What a weight scheme must satisfy to drive the halving argument

`strategy_of_shrinks` (in `SPLP/HalvingRobustTree.lean`) counts the surviving hypotheses, that
is, it uses the uniform weight on them. This file states the multiplicative-weights version:
the weights may live on any finite set `E` of "experts", every hypothesis `H` has a set
`att H` of experts attached to it, and the scheme is a state machine (state `s`, query point
`query s`, next state `upd s z` after the answer `z`). Labels are judged with the weak
convention `Hyp.ConsistentAtPos`.

* `schemeTree query upd n s`: the decision tree of depth `n` of the state machine.
* `schemeTree_no_reach_of_share`: for one hypothesis `H` and any real function `share` of the
  state with `share ≤ 1`: if every answer that `H` agrees with has
  `share s ≤ κ * share (upd s z)` and `κ ^ n < share s₀`, no branch of the tree of depth `n`
  from `s₀` agrees with `H`.
* `WeightScheme val σ E ρ θ`: nonnegative weights `w s e` with
  (i) `total_le`: every answer leaves total weight at most `ρ` times the total before
  (what a balanced query delivers, see `total_le_of_balance` and `total_le_of_min`), and
  (ii) `mass_le`: for an infeasible hypothesis that agrees with the answer, the weight of its
  attached experts shrinks at most by the factor `θ`.
* `WeightScheme.share_le_one`, `WeightScheme.share_grow`: the share (attached weight over
  total weight) is at most `1` and grows by the factor `1 / (ρ θ)` at each such answer.
* `WeightScheme.no_reach`, `WeightScheme.strategy`: (iii) if
  `(ρ θ) ^ n * (total weight) < (weight attached to H)` at the initial state for every
  infeasible `H`, the tree of depth `n` refutes every infeasible hypothesis, and there is a
  price strategy of height at most `n`.
* `total_le_of_balance`: (i) from the balance certificate of `halving_of_balance`, for weights
  on hypotheses and any update that creates no weight beyond the agreeing members. The
  certificate consists of the `2N` masses "weight of the members whose maximizing slot is
  `(i, ±)`" at the query, so (i) is computable when these masses are.
* Witness: `bayesScheme` (uniform weight on the infeasible hypotheses in play, Bayesian
  update, exact minimizers) is a `WeightScheme` with `ρ = 1/2`, `θ = 1`;
  `weightScheme_strategy_intVal` recovers the height `2N(k + 3) + 1` of
  `halving_strategy_intVal` from `WeightScheme.strategy`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-- The decision tree of a state machine: ask at `query s`, move to `upd s z` on the answer
`z`, `n` times. -/
def schemeTree {σ : Type*} (query : σ → ι → ℝ) (upd : σ → (ι → Bool) → σ) :
    ℕ → σ → Strat ι Unit
  | 0, _ => .done ()
  | n + 1, s => .ask (query s) (fun z => schemeTree query upd n (upd s z))

theorem schemeTree_height [Fintype ι] [DecidableEq ι] {σ : Type*} (query : σ → ι → ℝ)
    (upd : σ → (ι → Bool) → σ) : ∀ n s, (schemeTree query upd n s).height ≤ n := by
  intro n
  induction n with
  | zero => intro s; simp [schemeTree, Strat.height]
  | succ n ih =>
    intro s
    rw [schemeTree]
    simp only [Strat.height]
    exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih _)

/-- **A share that grows refutes.** Let `share` be a real function of the state with
`share s ≤ 1`, and let `share s ≤ κ * share (upd s z)` for every answer `z` that the
hypothesis `H` agrees with at `query s`. If `κ ^ n < share s`, no branch of the tree of depth
`n` from `s` agrees with `H`. -/
theorem schemeTree_no_reach_of_share (val : V → ℝ) {σ : Type*} (query : σ → ι → ℝ)
    (upd : σ → (ι → Bool) → σ) (H : Hyp ι V) (share : σ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hle : ∀ s, share s ≤ 1)
    (hgrow : ∀ s z, H.ConsistentAtPos val (query s) z → share s ≤ κ * share (upd s z)) :
    ∀ n s, κ ^ n < share s →
      ∀ a, ¬ (schemeTree query upd n s).Reaches (fun p z => H.ConsistentAtPos val p z) a := by
  intro n
  induction n with
  | zero =>
    intro s hs a _
    rw [pow_zero] at hs
    exact absurd (hle s) (not_le.2 hs)
  | succ n ih =>
    intro s hs a h
    rw [schemeTree] at h
    cases h with
    | @ask x next z a hok rest =>
      refine ih (upd s z) ?_ a rest
      have h1 := hgrow s z hok
      rw [pow_succ] at hs
      rcases hκ.eq_or_lt with h0 | hpos
      · rw [← h0] at hs h1
        simp only [mul_zero, zero_mul] at hs h1
        exact absurd h1 (not_le.2 hs)
      · have h2 : κ ^ n * κ < κ * share (upd s z) := lt_of_lt_of_le hs h1
        rw [mul_comm] at h2
        exact lt_of_mul_lt_mul_left h2 hκ

/-- A weight scheme. States `σ`, experts `E`, nonnegative weights `w s e`; the experts
`att H` are attached to the hypothesis `H`.
(i) `total_le`: every answer leaves total weight at most `ρ` times the total before.
(ii) `mass_le`: for an infeasible hypothesis that agrees with the answer, the weight of its
attached experts before the answer is at most `θ` times that weight after it. -/
structure WeightScheme (val : V → ℝ) (σ E : Type*) [Fintype E] (ρ θ : ℝ) where
  /-- The query point of a state. -/
  query : σ → ι → ℝ
  /-- The state after an answer. -/
  upd : σ → (ι → Bool) → σ
  /-- The weights of a state. -/
  w : σ → E → ℝ
  /-- The experts attached to a hypothesis. -/
  att : Hyp ι V → Finset E
  w_nonneg : ∀ s e, 0 ≤ w s e
  total_le : ∀ s z, ∑ e, w (upd s z) e ≤ ρ * ∑ e, w s e
  mass_le : ∀ s z (H : Hyp ι V), ¬ H.Feasible val → H.ConsistentAtPos val (query s) z →
    ∑ e ∈ att H, w s e ≤ θ * ∑ e ∈ att H, w (upd s z) e

namespace WeightScheme

variable {val : V → ℝ} {σ E : Type*} [Fintype E] {ρ θ : ℝ}

/-- The share of a hypothesis: weight of its attached experts over the total weight. -/
noncomputable def share (S : WeightScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) : ℝ :=
  (∑ e ∈ S.att H, S.w s e) / ∑ e, S.w s e

theorem mass_le_total (S : WeightScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    ∑ e ∈ S.att H, S.w s e ≤ ∑ e, S.w s e :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => S.w_nonneg s e)

theorem mass_nonneg (S : WeightScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    0 ≤ ∑ e ∈ S.att H, S.w s e :=
  Finset.sum_nonneg (fun e _ => S.w_nonneg s e)

theorem total_nonneg (S : WeightScheme (ι := ι) val σ E ρ θ) (s : σ) :
    0 ≤ ∑ e, S.w s e :=
  Finset.sum_nonneg (fun e _ => S.w_nonneg s e)

/-- The share is at most `1`. -/
theorem share_le_one (S : WeightScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    S.share H s ≤ 1 :=
  div_le_one_of_le₀ (S.mass_le_total H s) (S.total_nonneg s)

/-- **The share grows by `1 / (ρ θ)`.** For an infeasible hypothesis that agrees with the
answer, the share before the answer is at most `ρ θ` times the share after it. -/
theorem share_grow (S : WeightScheme (ι := ι) val σ E ρ θ) (hθ : 0 ≤ θ)
    (H : Hyp ι V) (hH : ¬ H.Feasible val) (s : σ) (z : ι → Bool)
    (hz : H.ConsistentAtPos val (S.query s) z) :
    S.share H s ≤ ρ * θ * S.share H (S.upd s z) := by
  have hm := S.mass_le s z H hH hz
  have ht := S.total_le s z
  have hW' := S.total_nonneg (S.upd s z)
  have hW := S.total_nonneg s
  have hM' := S.mass_nonneg H (S.upd s z)
  have hM := S.mass_nonneg H s
  have hMW' := S.mass_le_total H (S.upd s z)
  simp only [share]
  rcases hW'.eq_or_lt with h0 | hpos
  · -- no weight is left: the attached weight was zero already
    have hM'0 : ∑ e ∈ S.att H, S.w (S.upd s z) e = 0 := le_antisymm (h0 ▸ hMW') hM'
    have hM0 : ∑ e ∈ S.att H, S.w s e = 0 := by
      rw [hM'0, mul_zero] at hm
      exact le_antisymm hm hM
    rw [hM0, hM'0]
    simp
  · have hWpos : 0 < ∑ e, S.w s e := by
      by_contra hcon
      have : ∑ e, S.w s e = 0 := le_antisymm (not_lt.1 hcon) hW
      rw [this, mul_zero] at ht
      exact absurd ht (not_le.2 hpos)
    rw [div_le_iff₀ hWpos]
    have h1 : ρ * θ * ((∑ e ∈ S.att H, S.w (S.upd s z) e) / ∑ e, S.w (S.upd s z) e)
        * ∑ e, S.w s e
        = θ * (∑ e ∈ S.att H, S.w (S.upd s z) e) * (ρ * ∑ e, S.w s e)
          / ∑ e, S.w (S.upd s z) e := by
      field_simp
    rw [h1, le_div_iff₀ hpos]
    have h2 : 0 ≤ θ * ∑ e ∈ S.att H, S.w (S.upd s z) e := mul_nonneg hθ hM'
    calc (∑ e ∈ S.att H, S.w s e) * ∑ e, S.w (S.upd s z) e
        ≤ (θ * ∑ e ∈ S.att H, S.w (S.upd s z) e) * ∑ e, S.w (S.upd s z) e :=
          mul_le_mul_of_nonneg_right hm hW'
      _ ≤ (θ * ∑ e ∈ S.att H, S.w (S.upd s z) e) * (ρ * ∑ e, S.w s e) :=
          mul_le_mul_of_nonneg_left ht h2

/-- **Refutation by a weight scheme.** If at the state `s₀` the weight attached to the
infeasible hypothesis `H` exceeds `(ρ θ) ^ n` times the total weight, no branch of the tree of
depth `n` from `s₀` agrees with `H`. -/
theorem no_reach (S : WeightScheme (ι := ι) val σ E ρ θ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (n : ℕ)
    (s₀ : σ) (H : Hyp ι V) (hH : ¬ H.Feasible val)
    (hinit : (ρ * θ) ^ n * ∑ e, S.w s₀ e < ∑ e ∈ S.att H, S.w s₀ e) :
    ∀ a, ¬ (schemeTree S.query S.upd n s₀).Reaches
      (fun p z => H.ConsistentAtPos val p z) a := by
  have hκ : 0 ≤ ρ * θ := mul_nonneg hρ hθ
  have hWpos : 0 < ∑ e, S.w s₀ e := by
    by_contra hcon
    have h0 : ∑ e, S.w s₀ e = 0 := le_antisymm (not_lt.1 hcon) (S.total_nonneg s₀)
    have h1 := S.mass_le_total H s₀
    rw [h0, mul_zero] at hinit
    rw [h0] at h1
    exact absurd h1 (not_le.2 hinit)
  refine schemeTree_no_reach_of_share val S.query S.upd H (S.share H) (ρ * θ) hκ
    (S.share_le_one H) (fun s z hz => S.share_grow hθ H hH s z hz) n s₀ ?_
  simp only [share]
  rw [lt_div_iff₀ hWpos]
  exact hinit

/-- **Strategy from a weight scheme.** Finitely many coordinates, demand values bounded above.
If at the state `s₀` the weight attached to every infeasible hypothesis exceeds `(ρ θ) ^ n`
times the total weight, there is a decision tree of height at most `n` whose result meets
every demand of every hypothesis that agrees with all answers on the branch (weak
convention). Its queries are the points `query s` of the states reached from `s₀`. -/
theorem strategy [Fintype ι] [DecidableEq ι] (S : WeightScheme (ι := ι) val σ E ρ θ) (B : ℝ)
    (hB : ∀ v, val v ≤ B) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (n : ℕ) (s₀ : σ)
    (hinit : ∀ H : Hyp ι V, ¬ H.Feasible val →
      (ρ * θ) ^ n * ∑ e, S.w s₀ e < ∑ e ∈ S.att H, S.w s₀ e) :
    ∃ T : Strat ι (ι → ℝ), T.height ≤ n ∧
      ∀ H : Hyp ι V, ∀ x, T.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨T, hT, hcorr⟩ := Strat.exists_of_refuter val B hB (schemeTree S.query S.upd n s₀)
    (fun H hH a => S.no_reach hρ hθ n s₀ H hH (hinit H hH) a)
  exact ⟨T, hT ▸ schemeTree_height S.query S.upd n s₀, hcorr⟩

end WeightScheme

/-! ### Property (i) from a balance certificate -/

open Classical in
/-- **(i) from a balance certificate.** Weights `w ≥ 0` on a finite set `A` of hypotheses with
positive maximum surplus at `p`, a selection of maximizing slots whose net weight on the
coordinates has 1-norm at most `β` times the total (as in `halving_of_balance`), an answer
`z`, and new weights `w'` whose total is at most the weight of the members agreeing with `z`.
Then the new total is at most `(1 + β) / 2` times the old one. Here `netMass A w lam i` is the
weight of the members whose maximizing slot is `(i, +)` minus the weight of those whose
maximizing slot is `(i, -)`, ties split by `lam`: so (i) asks for these `2N` masses, up to an
error of `β` times the total weight in 1-norm. -/
theorem total_le_of_balance [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (A : Finset (Hyp ι V)) (w w' : Hyp ι V → ℝ) (hw : ∀ H ∈ A, 0 ≤ w H) (p : ι → ℝ)
    (hpos : ∀ H ∈ A, 0 < H.top val p) (lam : Hyp ι V → Slot ι → ℝ)
    (hlam0 : ∀ H ∈ A, ∀ s ∈ H.S, 0 ≤ lam H s) (hlam1 : ∀ H ∈ A, ∑ s ∈ H.S, lam H s = 1)
    (hsupp : ∀ H ∈ A, ∀ s ∈ H.S, lam H s ≠ 0 → H.surplus val p s = H.top val p)
    (β : ℝ) (hbal : ∑ i, |netMass A w lam i| ≤ β * ∑ H ∈ A, w H) (z : ι → Bool)
    (hupd : ∑ H ∈ A, w' H ≤ ∑ H ∈ A.filter (fun H => H.ConsistentAtPos val p z), w H) :
    ∑ H ∈ A, w' H ≤ (1 + β) / 2 * ∑ H ∈ A, w H := by
  have h := halving_of_balance val A w hw p hpos lam hlam0 hlam1 hsupp β hbal z
  linarith

/-! ### Witness: uniform weights, Bayesian update -/

section Bayes

variable [Fintype ι] [DecidableEq ι] [Fintype V]

open Classical in
/-- **Witness.** The uniform weight on the infeasible hypotheses in play, with the query at an
exact minimizer of the summed maximum surplus and the Bayesian update (drop the members that
disagree with the answer), is a weight scheme with `ρ = 1/2` and `θ = 1`. The states are the
finite sets of infeasible hypotheses; the experts are the hypotheses, each attached to
itself. -/
noncomputable def bayesScheme (val : V → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B) :
    WeightScheme (ι := ι) val {A : Finset (Hyp ι V) // ∀ H ∈ A, ¬ H.Feasible val}
      (Hyp ι V) (1 / 2) 1 where
  query := fun A => Classical.epsilon fun p : ι → ℝ =>
    ∀ q, ∑ H ∈ A.1, H.top val p ≤ ∑ H ∈ A.1, H.top val q
  upd := fun A z => ⟨A.1.filter (fun H => H.ConsistentAtPos val
    (Classical.epsilon fun p : ι → ℝ =>
      ∀ q, ∑ H ∈ A.1, H.top val p ≤ ∑ H ∈ A.1, H.top val q) z),
    fun H hH => A.2 H (Finset.mem_filter.1 hH).1⟩
  w := fun A H => if H ∈ A.1 then 1 else 0
  att := fun H => {H}
  w_nonneg := fun A H => by split_ifs <;> norm_num
  total_le := fun A z => by
    have hmin := Classical.epsilon_spec (exists_min_top val B hB0 hB A.1 A.2)
    have h := halving val A.1 A.2 _ hmin z
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h' : (2 * (A.1.filter (fun H => H.ConsistentAtPos val
        (Classical.epsilon fun p : ι → ℝ =>
          ∀ q, ∑ H ∈ A.1, H.top val p ≤ ∑ H ∈ A.1, H.top val q) z)).card : ℝ)
        ≤ (A.1.card : ℝ) := by
      exact_mod_cast h
    linarith
  mass_le := fun A z H _ hz => by
    simp only [Finset.sum_singleton, one_mul, Finset.mem_filter]
    by_cases hA : H ∈ A.1
    · simp [hA, hz]
    · simp [hA]

/-- **The witness recovers flat halving.** For integer demands in `[-R, R]`, `R ≤ 2 ^ k`, on
`N` coordinates, `WeightScheme.strategy` applied to `bayesScheme` from the set of all
infeasible hypotheses gives a decision tree of height at most `2N(k + 3) + 1` whose result
meets every demand of every hypothesis that agrees with all answers on the branch: the bound
of `halving_strategy_intVal`. -/
theorem weightScheme_strategy_intVal (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (k + 3) + 1 ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  classical
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  set m := 2 * Fintype.card ι * (k + 3) with hm
  have hcard := Hyp.card_le (ι := ι) (V := Fin (2 * R + 1))
  rw [Fintype.card_fin] at hcard
  have h1 : 2 * R + 1 ≤ 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have h2 : Fintype.card (Hyp ι (Fin (2 * R + 1))) ≤ 2 ^ m := by
    refine hcard.trans ?_
    calc 2 ^ (2 * Fintype.card ι) * (2 * R + 1) ^ (2 * Fintype.card ι)
        ≤ 2 ^ (2 * Fintype.card ι) * (2 ^ (k + 2)) ^ (2 * Fintype.card ι) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 2 ^ m := by
          rw [← pow_mul, ← pow_add, hm]
          congr 1
          ring
  let s₀ : {A : Finset (Hyp ι (Fin (2 * R + 1))) // ∀ H ∈ A, ¬ H.Feasible (intVal R)} :=
    ⟨Finset.univ.filter (fun H => ¬ H.Feasible (intVal R)),
      fun H hH => (Finset.mem_filter.1 hH).2⟩
  refine (bayesScheme (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB).strategy R hB
    (by norm_num) (by norm_num) (m + 1) s₀ ?_
  intro H hH
  have hmem : H ∈ s₀.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩
  have h3 : (s₀.1.card : ℝ) ≤ (2 : ℝ) ^ m := by
    have : s₀.1.card ≤ 2 ^ m := (Finset.card_le_univ _).trans h2
    exact_mod_cast this
  have hsum : ∑ e, (bayesScheme (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB).w s₀ e
      = (s₀.1.card : ℝ) := by
    simp [bayesScheme]
  have hmass : ∑ e ∈ (bayesScheme (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB).att H,
      (bayesScheme (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB).w s₀ e = 1 := by
    simp [bayesScheme, hmem]
  rw [hsum, hmass]
  have h4 : (1 / 2 * 1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = 1 / 2 := by
    rw [mul_one, pow_succ, mul_assoc, mul_comm (1 / 2 : ℝ) ((2 : ℝ) ^ m), ← mul_assoc,
      ← mul_pow]
    norm_num
  calc (1 / 2 * 1 : ℝ) ^ (m + 1) * (s₀.1.card : ℝ)
      ≤ (1 / 2 * 1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 1 / 2 := h4
    _ < 1 := by norm_num

end Bayes

end SPLP
