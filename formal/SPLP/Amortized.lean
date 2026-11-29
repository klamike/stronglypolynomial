import Mathlib
import SPLP.WeightScheme
import SPLP.TwoDimLabels

/-!
# Weight schemes that gain only over a block of answers, or over a child search

`schemeTree_no_reach_of_share` and `WeightScheme` (in `SPLP/WeightScheme.lean`) ask for a gain
at every single answer. Here one step of a scheme is itself a strategy `step s : Strat ι σ`
(a child search) whose result is the next state; the gain is asked only between the state
before a step and the state after it. Labels are judged by an arbitrary predicate `ok` in the
general statements and with the weak convention `Hyp.ConsistentAtPos` in the others.

* `Strat.reaches_bind_iff`, `Strat.height_bind_le`, `Strat.bind_assoc`: sequencing.
* `Strat.iter step n s`: run the composite step `n` times from `s`; `Strat.iter_height_le`
  (height at most `m * n` when every step has height at most `m`), `Strat.iter_add`,
  `Strat.iter_mul`.
* `Strat.iter_no_reach_of_share`: for a real function `share ≤ 1` of the state: if
  `share s ≤ κ * share s'` whenever the step from `s` can end in `s'` along answers allowed by
  `ok`, and `κ ^ n < share s`, then no branch of `n` steps from `s` is allowed by `ok`.
* `askStep query upd`: the step that asks once; `schemeTree_eq_iter_map` identifies
  `schemeTree` with the iteration of `askStep`, so the one-answer theorem is the case of steps
  of height one.
* `schemeTree_no_reach_of_block`: the block form for a state machine. If the share grows by
  the factor `1 / κ` over every block of `m` answers that `H` agrees with (nothing is asked of
  the single answers inside a block), the tree of depth `m * n` refutes `H` when
  `κ ^ n < share s`.
* `CompScheme val σ E ρ θ`: weights with a composite step. (i) and (ii) of `WeightScheme` are
  asked only between the two ends of a step, and only along answers that an infeasible
  hypothesis agrees with. `CompScheme.no_reach`, `CompScheme.strategy` (height at most
  `m * n`).
* Witnesses. `WeightScheme.toComp`: `m` answers of a `WeightScheme` form one step of a
  `CompScheme` with constants `ρ ^ m`, `θ ^ m`; `bayesBlock` is this for `bayesScheme` and
  `m = 2`. `walk_block_grow`, `walk_refutes_by_blocks`, `walk_strategy_by_blocks`: the
  half-step walk (move every price by `1/2` in the direction of its label) with blocks of two
  answers and the share `(1/2) ^ (⌈top surplus⌉ - 1)`, which is defined only where all
  surpluses are integers, that is at the ends of the blocks; `R` blocks refute every
  infeasible hypothesis with integer demands in `[-R, R]`. `walkShare_not_one_answer`: this
  share does not satisfy the one-answer hypothesis of `schemeTree_no_reach_of_share` (it is
  `1` at the origin and `0` after one consistent half step, for the hypothesis `gapH`).
-/

namespace SPLP

open Finset

variable {ι V : Type*}

namespace Strat

variable {α β γ : Type*}

/-- A branch of `S.bind f` is a branch of `S` followed by a branch of the continuation. -/
theorem reaches_bind_iff {ok : (ι → ℝ) → (ι → Bool) → Prop} (S : Strat ι α)
    (f : α → Strat ι β) (b : β) :
    (S.bind f).Reaches ok b ↔ ∃ a, S.Reaches ok a ∧ (f a).Reaches ok b := by
  induction S with
  | done a =>
    constructor
    · intro h
      exact ⟨a, .done a, h⟩
    · rintro ⟨a', h1, h2⟩
      cases h1
      exact h2
  | ask x next ih =>
    constructor
    · intro h
      rw [bind] at h
      cases h with
      | ask hok rest =>
        obtain ⟨a, h1, h2⟩ := (ih _).1 rest
        exact ⟨a, .ask hok h1, h2⟩
    · rintro ⟨a, h1, h2⟩
      rw [bind]
      cases h1 with
      | ask hok rest => exact .ask hok ((ih _).2 ⟨a, rest, h2⟩)

theorem reaches_map_iff {ok : (ι → ℝ) → (ι → Bool) → Prop} (S : Strat ι α) (f : α → β)
    (b : β) : (S.map f).Reaches ok b ↔ ∃ a, S.Reaches ok a ∧ b = f a := by
  unfold map
  rw [reaches_bind_iff]
  constructor
  · rintro ⟨a, h1, h2⟩
    cases h2
    exact ⟨a, h1, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    exact ⟨a, h1, .done _⟩

theorem bind_assoc (S : Strat ι α) (f : α → Strat ι β) (g : β → Strat ι γ) :
    (S.bind f).bind g = S.bind (fun a => (f a).bind g) := by
  induction S with
  | done a => rfl
  | ask x next ih =>
    simp only [bind]
    congr 1
    funext z
    exact ih z

/-- Heights add under sequencing. -/
theorem height_bind_le [Fintype ι] [DecidableEq ι] (S : Strat ι α) (f : α → Strat ι β)
    (m : ℕ) (hf : ∀ a, (f a).height ≤ m) : (S.bind f).height ≤ S.height + m := by
  induction S with
  | done a => simpa [bind, height] using hf a
  | ask x next ih =>
    rw [bind]
    have h1 : ∀ z, ((next z).bind f).height
        ≤ (Finset.univ.sup fun z => (next z).height) + m := fun z =>
      (ih z).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)) m)
    have h := height_ask_le (x := x) h1
    simp only [height] at h ⊢
    omega

/-- Run the composite step `n` times: the result of a step is the state of the next one. -/
def iter {σ : Type*} (step : σ → Strat ι σ) : ℕ → σ → Strat ι σ
  | 0, s => .done s
  | n + 1, s => (step s).bind (iter step n)

/-- `n` steps of height at most `m` have height at most `m * n`. -/
theorem iter_height_le [Fintype ι] [DecidableEq ι] {σ : Type*} (step : σ → Strat ι σ) (m : ℕ)
    (hm : ∀ s, (step s).height ≤ m) : ∀ n s, (iter step n s).height ≤ m * n := by
  intro n
  induction n with
  | zero => intro s; simp [iter, height]
  | succ n ih =>
    intro s
    rw [iter]
    have h := height_bind_le (step s) (iter step n) (m * n) ih
    have h2 := hm s
    rw [Nat.mul_succ]
    omega

theorem iter_add {σ : Type*} (step : σ → Strat ι σ) (a b : ℕ) :
    ∀ s, iter step (a + b) s = (iter step a s).bind (iter step b) := by
  induction a with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro s
    rw [Nat.succ_add, iter, iter, bind_assoc]
    congr 1
    funext s₁
    exact ih s₁

/-- `n` blocks of `m` steps are `m * n` steps. -/
theorem iter_mul {σ : Type*} (step : σ → Strat ι σ) (m : ℕ) :
    ∀ n s, iter (iter step m) n s = iter step (m * n) s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [iter, Nat.mul_succ, Nat.add_comm, iter_add]
    congr 1
    funext s₁
    exact ih s₁

/-- **A share that grows over every composite step refutes.** Let `share` be a real function
of the state with `share s ≤ 1`, and let `share s ≤ κ * share s'` whenever the strategy
`step s` has a branch, all of whose answers satisfy `ok`, that ends with the state `s'`. If
`κ ^ n < share s`, no branch of `n` successive steps from `s` has all its answers satisfying
`ok`. Nothing is assumed about the single answers inside a step. -/
theorem iter_no_reach_of_share {σ : Type*} (ok : (ι → ℝ) → (ι → Bool) → Prop)
    (step : σ → Strat ι σ) (share : σ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (hle : ∀ s, share s ≤ 1)
    (hgrow : ∀ s s', (step s).Reaches ok s' → share s ≤ κ * share s') :
    ∀ n s, κ ^ n < share s → ∀ s', ¬ (iter step n s).Reaches ok s' := by
  intro n
  induction n with
  | zero =>
    intro s hs s' _
    rw [pow_zero] at hs
    exact absurd (hle s) (not_le.2 hs)
  | succ n ih =>
    intro s hs s' h
    rw [iter] at h
    obtain ⟨s₁, h1, h2⟩ := (reaches_bind_iff _ _ _).1 h
    refine ih s₁ ?_ s' h2
    have hg := hgrow s s₁ h1
    rw [pow_succ] at hs
    rcases hκ.eq_or_lt with h0 | hpos
    · rw [← h0] at hs hg
      simp only [mul_zero, zero_mul] at hs hg
      exact absurd hg (not_le.2 hs)
    · have h3 : κ ^ n * κ < κ * share s₁ := lt_of_lt_of_le hs hg
      rw [mul_comm] at h3
      exact lt_of_mul_lt_mul_left h3 hκ

end Strat

/-! ### State machines as composite steps of height one, and blocks of answers -/

/-- The step of a state machine: ask at `query s` and move to `upd s z`. -/
def askStep {σ : Type*} (query : σ → ι → ℝ) (upd : σ → (ι → Bool) → σ) (s : σ) : Strat ι σ :=
  .ask (query s) (fun z => .done (upd s z))

theorem reaches_askStep_iff {σ : Type*} {ok : (ι → ℝ) → (ι → Bool) → Prop}
    (query : σ → ι → ℝ) (upd : σ → (ι → Bool) → σ) (s s' : σ) :
    (askStep query upd s).Reaches ok s' ↔ ∃ z, ok (query s) z ∧ s' = upd s z := by
  constructor
  · intro h
    rw [askStep] at h
    cases h with
    | ask hok rest =>
      cases rest
      exact ⟨_, hok, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact .ask hz (.done _)

theorem askStep_height [Fintype ι] [DecidableEq ι] {σ : Type*} (query : σ → ι → ℝ)
    (upd : σ → (ι → Bool) → σ) (s : σ) : (askStep query upd s).height ≤ 1 := by
  rw [askStep]
  exact Strat.height_ask_le (m := 0) (fun z => by simp [Strat.height])

/-- The tree of a state machine is the iteration of its one-answer step, with the final state
forgotten. -/
theorem schemeTree_eq_iter_map {σ : Type*} (query : σ → ι → ℝ) (upd : σ → (ι → Bool) → σ) :
    ∀ n s, schemeTree query upd n s
      = (Strat.iter (askStep query upd) n s).map (fun _ => ()) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [schemeTree, Strat.iter, askStep]
    simp only [Strat.map, Strat.bind]
    congr 1
    funext z
    exact ih (upd s z)

/-- **Block form.** A state machine, a hypothesis `H` and a real function `share ≤ 1` of the
state. If `share s ≤ κ * share s'` whenever `s'` is reached from `s` by `m` answers that `H`
agrees with (weak convention), and `κ ^ n < share s`, then no branch of the tree of depth
`m * n` from `s` agrees with `H`. For `m = 1` this is `schemeTree_no_reach_of_share`. -/
theorem schemeTree_no_reach_of_block (val : V → ℝ) {σ : Type*} (query : σ → ι → ℝ)
    (upd : σ → (ι → Bool) → σ) (H : Hyp ι V) (share : σ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (m : ℕ)
    (hle : ∀ s, share s ≤ 1)
    (hgrow : ∀ s s', (Strat.iter (askStep query upd) m s).Reaches
      (fun p z => H.ConsistentAtPos val p z) s' → share s ≤ κ * share s') :
    ∀ n s, κ ^ n < share s →
      ∀ a, ¬ (schemeTree query upd (m * n) s).Reaches
        (fun p z => H.ConsistentAtPos val p z) a := by
  intro n s hs a h
  rw [schemeTree_eq_iter_map, Strat.reaches_map_iff, ← Strat.iter_mul] at h
  obtain ⟨s', h', -⟩ := h
  exact Strat.iter_no_reach_of_share _ _ share κ hκ hle hgrow n s hs s' h'

/-! ### Weights with a composite step -/

/-- The real inequality behind `WeightScheme.share_grow`: attached weight `M ≤ θ M'`, total
weight `W' ≤ ρ W`, attached at most total. -/
theorem share_grow_real {M M' W W' ρ θ : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hW : 0 ≤ W) (hW' : 0 ≤ W') (hMW' : M' ≤ W') (hm : M ≤ θ * M') (ht : W' ≤ ρ * W) :
    M / W ≤ ρ * θ * (M' / W') := by
  rcases hW'.eq_or_lt with h0 | hpos
  · have hM'0 : M' = 0 := le_antisymm (h0 ▸ hMW') hM'
    have hM0 : M = 0 := by
      rw [hM'0, mul_zero] at hm
      exact le_antisymm hm hM
    rw [hM0, hM'0]
    simp
  · have hWpos : 0 < W := by
      by_contra hcon
      have : W = 0 := le_antisymm (not_lt.1 hcon) hW
      rw [this, mul_zero] at ht
      exact absurd ht (not_le.2 hpos)
    rw [div_le_iff₀ hWpos]
    have h1 : ρ * θ * (M' / W') * W = θ * M' * (ρ * W) / W' := by
      field_simp
    rw [h1, le_div_iff₀ hpos]
    have h2 : 0 ≤ θ * M' := mul_nonneg hθ hM'
    calc M * W' ≤ (θ * M') * W' := mul_le_mul_of_nonneg_right hm hW'
      _ ≤ (θ * M') * (ρ * W) := mul_le_mul_of_nonneg_left ht h2

/-- A weight scheme whose step is a strategy (a child search, or a block of answers). States
`σ`, experts `E`, nonnegative weights `w s e`; the experts `att H` are attached to `H`. For an
infeasible hypothesis `H` and a branch of `step s` that `H` agrees with (weak convention) and
that ends in the state `s'`:
(i) `total_le`: the total weight at `s'` is at most `ρ` times the total weight at `s`;
(ii) `mass_le`: the weight attached to `H` at `s` is at most `θ` times that weight at `s'`.
Nothing is asked of the answers inside a step. -/
structure CompScheme (val : V → ℝ) (σ E : Type*) [Fintype E] (ρ θ : ℝ) where
  /-- The search made from a state; its result is the next state. -/
  step : σ → Strat ι σ
  /-- The weights of a state. -/
  w : σ → E → ℝ
  /-- The experts attached to a hypothesis. -/
  att : Hyp ι V → Finset E
  w_nonneg : ∀ s e, 0 ≤ w s e
  total_le : ∀ s s' (H : Hyp ι V), ¬ H.Feasible val →
    (step s).Reaches (fun p z => H.ConsistentAtPos val p z) s' →
    ∑ e, w s' e ≤ ρ * ∑ e, w s e
  mass_le : ∀ s s' (H : Hyp ι V), ¬ H.Feasible val →
    (step s).Reaches (fun p z => H.ConsistentAtPos val p z) s' →
    ∑ e ∈ att H, w s e ≤ θ * ∑ e ∈ att H, w s' e

namespace CompScheme

variable {val : V → ℝ} {σ E : Type*} [Fintype E] {ρ θ : ℝ}

/-- The share of a hypothesis: weight of its attached experts over the total weight. -/
noncomputable def share (S : CompScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) : ℝ :=
  (∑ e ∈ S.att H, S.w s e) / ∑ e, S.w s e

theorem mass_le_total (S : CompScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    ∑ e ∈ S.att H, S.w s e ≤ ∑ e, S.w s e :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => S.w_nonneg s e)

theorem mass_nonneg (S : CompScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    0 ≤ ∑ e ∈ S.att H, S.w s e :=
  Finset.sum_nonneg (fun e _ => S.w_nonneg s e)

theorem total_nonneg (S : CompScheme (ι := ι) val σ E ρ θ) (s : σ) :
    0 ≤ ∑ e, S.w s e :=
  Finset.sum_nonneg (fun e _ => S.w_nonneg s e)

theorem share_le_one (S : CompScheme (ι := ι) val σ E ρ θ) (H : Hyp ι V) (s : σ) :
    S.share H s ≤ 1 :=
  div_le_one_of_le₀ (S.mass_le_total H s) (S.total_nonneg s)

/-- **The share grows by `1 / (ρ θ)` over a step.** For an infeasible hypothesis that agrees
with a branch of the step from `s` to `s'`, the share at `s` is at most `ρ θ` times the share
at `s'`. -/
theorem share_grow (S : CompScheme (ι := ι) val σ E ρ θ) (hθ : 0 ≤ θ)
    (H : Hyp ι V) (hH : ¬ H.Feasible val) (s s' : σ)
    (h : (S.step s).Reaches (fun p z => H.ConsistentAtPos val p z) s') :
    S.share H s ≤ ρ * θ * S.share H s' :=
  share_grow_real hθ (S.mass_nonneg H s) (S.mass_nonneg H s') (S.total_nonneg s)
    (S.total_nonneg s') (S.mass_le_total H s') (S.mass_le s s' H hH h) (S.total_le s s' H hH h)

/-- **Refutation by a scheme with composite steps.** If at the state `s₀` the weight attached
to the infeasible hypothesis `H` exceeds `(ρ θ) ^ n` times the total weight, no branch of `n`
successive steps from `s₀` agrees with `H`. -/
theorem no_reach (S : CompScheme (ι := ι) val σ E ρ θ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (n : ℕ)
    (s₀ : σ) (H : Hyp ι V) (hH : ¬ H.Feasible val)
    (hinit : (ρ * θ) ^ n * ∑ e, S.w s₀ e < ∑ e ∈ S.att H, S.w s₀ e) :
    ∀ s', ¬ (Strat.iter S.step n s₀).Reaches (fun p z => H.ConsistentAtPos val p z) s' := by
  have hWpos : 0 < ∑ e, S.w s₀ e := by
    by_contra hcon
    have h0 : ∑ e, S.w s₀ e = 0 := le_antisymm (not_lt.1 hcon) (S.total_nonneg s₀)
    have h1 := S.mass_le_total H s₀
    rw [h0, mul_zero] at hinit
    rw [h0] at h1
    exact absurd h1 (not_le.2 hinit)
  refine Strat.iter_no_reach_of_share _ S.step (S.share H) (ρ * θ) (mul_nonneg hρ hθ)
    (S.share_le_one H) (fun s s' h => S.share_grow hθ H hH s s' h) n s₀ ?_
  simp only [share]
  rw [lt_div_iff₀ hWpos]
  exact hinit

/-- **Strategy from a scheme with composite steps.** Finitely many coordinates, demand values
bounded above, every step of height at most `m`. If at the state `s₀` the weight attached to
every infeasible hypothesis exceeds `(ρ θ) ^ n` times the total weight, there is a decision
tree of height at most `m * n` whose result meets every demand of every hypothesis that
agrees with all answers on the branch (weak convention). -/
theorem strategy [Fintype ι] [DecidableEq ι] (S : CompScheme (ι := ι) val σ E ρ θ) (B : ℝ)
    (hB : ∀ v, val v ≤ B) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (m : ℕ)
    (hm : ∀ s, (S.step s).height ≤ m) (n : ℕ) (s₀ : σ)
    (hinit : ∀ H : Hyp ι V, ¬ H.Feasible val →
      (ρ * θ) ^ n * ∑ e, S.w s₀ e < ∑ e ∈ S.att H, S.w s₀ e) :
    ∃ T : Strat ι (ι → ℝ), T.height ≤ m * n ∧
      ∀ H : Hyp ι V, ∀ x, T.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨T, hT, hcorr⟩ := Strat.exists_of_refuter val B hB (Strat.iter S.step n s₀)
    (fun H hH a => S.no_reach hρ hθ n s₀ H hH (hinit H hH) a)
  exact ⟨T, hT ▸ Strat.iter_height_le S.step m hm n s₀, hcorr⟩

end CompScheme

/-! ### Witness 1: blocks of a one-answer scheme -/

namespace WeightScheme

variable {val : V → ℝ} {σ E : Type*} [Fintype E] {ρ θ : ℝ}

theorem iter_total_le (S : WeightScheme (ι := ι) val σ E ρ θ) (hρ : 0 ≤ ρ)
    (ok : (ι → ℝ) → (ι → Bool) → Prop) :
    ∀ m s s', (Strat.iter (askStep S.query S.upd) m s).Reaches ok s' →
      ∑ e, S.w s' e ≤ ρ ^ m * ∑ e, S.w s e := by
  intro m
  induction m with
  | zero =>
    intro s s' h
    cases h
    simp
  | succ m ih =>
    intro s s' h
    rw [Strat.iter] at h
    obtain ⟨s₁, h1, h2⟩ := (Strat.reaches_bind_iff _ _ _).1 h
    obtain ⟨z, -, rfl⟩ := (reaches_askStep_iff _ _ _ _).1 h1
    calc ∑ e, S.w s' e ≤ ρ ^ m * ∑ e, S.w (S.upd s z) e := ih _ _ h2
      _ ≤ ρ ^ m * (ρ * ∑ e, S.w s e) :=
          mul_le_mul_of_nonneg_left (S.total_le s z) (pow_nonneg hρ m)
      _ = ρ ^ (m + 1) * ∑ e, S.w s e := by ring

theorem iter_mass_le (S : WeightScheme (ι := ι) val σ E ρ θ) (hθ : 0 ≤ θ) (H : Hyp ι V)
    (hH : ¬ H.Feasible val) :
    ∀ m s s', (Strat.iter (askStep S.query S.upd) m s).Reaches
        (fun p z => H.ConsistentAtPos val p z) s' →
      ∑ e ∈ S.att H, S.w s e ≤ θ ^ m * ∑ e ∈ S.att H, S.w s' e := by
  intro m
  induction m with
  | zero =>
    intro s s' h
    cases h
    simp
  | succ m ih =>
    intro s s' h
    rw [Strat.iter] at h
    obtain ⟨s₁, h1, h2⟩ := (Strat.reaches_bind_iff _ _ _).1 h
    obtain ⟨z, hz, rfl⟩ := (reaches_askStep_iff _ _ _ _).1 h1
    calc ∑ e ∈ S.att H, S.w s e ≤ θ * ∑ e ∈ S.att H, S.w (S.upd s z) e := S.mass_le s z H hH hz
      _ ≤ θ * (θ ^ m * ∑ e ∈ S.att H, S.w s' e) :=
          mul_le_mul_of_nonneg_left (ih _ _ h2) hθ
      _ = θ ^ (m + 1) * ∑ e ∈ S.att H, S.w s' e := by ring

/-- **Blocks of a one-answer scheme.** `m` answers of a weight scheme with constants `ρ`, `θ`
form one step of a scheme with composite steps and constants `ρ ^ m`, `θ ^ m`. -/
def toComp (S : WeightScheme (ι := ι) val σ E ρ θ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (m : ℕ) :
    CompScheme (ι := ι) val σ E (ρ ^ m) (θ ^ m) where
  step := Strat.iter (askStep S.query S.upd) m
  w := S.w
  att := S.att
  w_nonneg := S.w_nonneg
  total_le := fun s s' _ _ h => S.iter_total_le hρ _ m s s' h
  mass_le := fun s s' H hH h => S.iter_mass_le hθ H hH m s s' h

theorem toComp_step_height [Fintype ι] [DecidableEq ι] (S : WeightScheme (ι := ι) val σ E ρ θ)
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (m : ℕ) (s : σ) : ((S.toComp hρ hθ m).step s).height ≤ m := by
  have h := Strat.iter_height_le (askStep S.query S.upd) 1 (askStep_height S.query S.upd) m s
  rwa [Nat.one_mul] at h

end WeightScheme

/-- **Witness.** Exact halving (`bayesScheme`) in blocks of two answers is a scheme with
composite steps of height two and constants `ρ = (1/2)^2`, `θ = 1^2`. -/
noncomputable def bayesBlock [Fintype ι] [DecidableEq ι] [Fintype V] (val : V → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B) :
    CompScheme (ι := ι) val {A : Finset (Hyp ι V) // ∀ H ∈ A, ¬ H.Feasible val}
      (Hyp ι V) ((1 / 2) ^ 2) (1 ^ 2) :=
  (bayesScheme (ι := ι) val B hB0 hB).toComp (by norm_num) (by norm_num) 2

/-! ### Witness 2: the half-step walk in blocks of two answers -/

open Classical in
/-- The share of a hypothesis along the half-step walk: `(1/2) ^ (⌈top surplus⌉ - 1)` at a
point where all surpluses are integers, and `0` elsewhere. -/
noncomputable def walkShare (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) : ℝ :=
  if H.IntAt val p then (1 / 2 : ℝ) ^ (⌈H.top val p⌉₊ - 1) else 0

theorem walkShare_nonneg (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) : 0 ≤ walkShare val H p := by
  unfold walkShare
  split_ifs
  · positivity
  · exact le_rfl

theorem walkShare_le_one (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) : walkShare val H p ≤ 1 := by
  unfold walkShare
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact zero_le_one

/-- **The walk gains over two answers.** Let `H` be infeasible. If two successive answers of
the half-step walk from `p` agree with `H` (weak convention) and lead to `p''`, then
`walkShare p ≤ (1/2) * walkShare p''`: where the surpluses at `p` are integers, they are
integers at `p''` and the largest one has dropped by at least `1`. -/
theorem walk_block_grow [Fintype ι] [DecidableEq ι] (val : V → ℝ) (H : Hyp ι V)
    (hH : ¬ H.Feasible val) (p p'' : ι → ℝ)
    (h : (Strat.iter (askStep (fun q : ι → ℝ => q) (descentStep (1 / 2))) 2 p).Reaches
      (fun q z => H.ConsistentAtPos val q z) p'') :
    walkShare val H p ≤ 1 / 2 * walkShare val H p'' := by
  by_cases hint : H.IntAt val p
  swap
  · have h0 : walkShare val H p = 0 := by simp [walkShare, hint]
    rw [h0]
    exact mul_nonneg (by norm_num) (walkShare_nonneg val H p'')
  -- unfold the two answers
  rw [Strat.iter] at h
  obtain ⟨p₁, h1, h2⟩ := (Strat.reaches_bind_iff _ _ _).1 h
  obtain ⟨z₀, hz₀, rfl⟩ := (reaches_askStep_iff _ _ _ _).1 h1
  rw [Strat.iter] at h2
  obtain ⟨p₂, h3, h4⟩ := (Strat.reaches_bind_iff _ _ _).1 h2
  obtain ⟨z₁, hz₁, rfl⟩ := (reaches_askStep_iff _ _ _ _).1 h3
  cases h4
  set t : ℕ := ⌈H.top val p⌉₊ with ht
  have htop := H.top_pos_of_infeasible val hH p
  have ht1 : 1 ≤ t := Nat.ceil_pos.2 htop
  let z : ℕ → ι → Bool := fun n => if n = 0 then z₀ else z₁
  have hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p s ≤ ((2 * t : ℕ) : ℝ) := by
    intro s hs
    have h5 := H.surplus_le_top val p hs
    have h6 : H.top val p ≤ (t : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hrun : halfRun z p 2 = descentStep (1 / 2) (descentStep (1 / 2) p z₀) z₁ := rfl
  have hcons : ∀ m, m < 2 → H.ConsistentAtPos val (halfRun z p m) (z m) := by
    intro m hm
    interval_cases m
    · exact hz₀
    · exact hz₁
  obtain ⟨hlat, hbd⟩ := lockstep_pos_inv z p hint (2 * t) hB₀ 2 hcons
  rw [hrun] at hlat hbd
  set q := descentStep (1 / 2) (descentStep (1 / 2) p z₀) z₁ with hq
  -- at the end of the block: integer surpluses, at most `t - 1`
  have hkey : ∀ s ∈ H.S, ∃ c : ℤ, H.surplus val q s = c ∧ c ≤ (t : ℤ) - 1 := by
    intro s hs
    obtain ⟨m, hm, hpar⟩ := hlat s hs
    have hb := hbd s hs
    rw [hm] at hb
    have hmb : m ≤ max (((2 * t : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) 1 := by exact_mod_cast hb
    obtain ⟨c, hc⟩ := hpar
    refine ⟨c + 1, ?_, ?_⟩
    · have : (m : ℝ) = 2 * (c + 1) := by
        have : m = 2 * (c + 1) := by push_cast at hc; omega
        exact_mod_cast this
      push_cast
      linarith
    · push_cast at hmb hc
      omega
  have hint'' : H.IntAt val q := fun s hs => by
    obtain ⟨c, hc, -⟩ := hkey s hs
    exact ⟨c, hc⟩
  have htop'' : H.top val q ≤ ((t - 1 : ℕ) : ℝ) := by
    refine Hyp.top_le (fun s hs => ?_)
    obtain ⟨c, hc, hle⟩ := hkey s hs
    rw [hc]
    have : (c : ℝ) ≤ (t : ℝ) - 1 := by exact_mod_cast hle
    rw [Nat.cast_sub ht1]
    simpa using this
  have hpos'' := H.top_pos_of_infeasible val hH q
  have ht''1 : 1 ≤ ⌈H.top val q⌉₊ := Nat.ceil_pos.2 hpos''
  have ht''le : ⌈H.top val q⌉₊ ≤ t - 1 := Nat.ceil_le.2 htop''
  have e1 : walkShare val H p = (1 / 2 : ℝ) ^ (t - 1) := by simp [walkShare, hint, ht]
  have e2 : walkShare val H q = (1 / 2 : ℝ) ^ (⌈H.top val q⌉₊ - 1) := by
    simp [walkShare, hint'']
  rw [e1, e2, ← pow_succ']
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  omega

/-- **The half-step walk refutes in `R` blocks of two answers.** Integer demands in `[-R, R]`.
No branch of the tree of depth `2 * R` of the walk from the origin (ask at the current point,
move every price by `1/2` in the direction of its label) agrees with an infeasible
hypothesis. The proof is `schemeTree_no_reach_of_block` with blocks of two answers and the
share `walkShare`. -/
theorem walk_refutes_by_blocks [Fintype ι] [DecidableEq ι] (R : ℕ)
    (H : Hyp ι (Fin (2 * R + 1))) (hH : ¬ H.Feasible (intVal R)) :
    ∀ a, ¬ (schemeTree (fun q : ι → ℝ => q) (descentStep (1 / 2)) (2 * R)
      (fun _ => (0 : ℝ))).Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) a := by
  refine schemeTree_no_reach_of_block (intVal R) _ _ H (walkShare (intVal R) H) (1 / 2)
    (by norm_num) 2 (walkShare_le_one _ H) (walk_block_grow (intVal R) H hH) R _ ?_
  have hint := intVal_intAt_origin (ι := ι) R H
  have htop : H.top (intVal R) (fun _ => (0 : ℝ)) ≤ (R : ℝ) := by
    refine Hyp.top_le (fun s hs => ?_)
    have := intVal_surplus_origin_le R H s hs
    push_cast at this
    linarith
  have hpos := H.top_pos_of_infeasible (intVal R) hH (fun _ => (0 : ℝ))
  have h1 : 1 ≤ ⌈H.top (intVal R) (fun _ => (0 : ℝ))⌉₊ := Nat.ceil_pos.2 hpos
  have h2 : ⌈H.top (intVal R) (fun _ => (0 : ℝ))⌉₊ ≤ R := Nat.ceil_le.2 htop
  have e : walkShare (intVal R) H (fun _ => (0 : ℝ))
      = (1 / 2 : ℝ) ^ (⌈H.top (intVal R) (fun _ => (0 : ℝ))⌉₊ - 1) := by
    simp [walkShare, hint]
  rw [e]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- The strategy of height at most `2 R` that the walk in blocks gives. -/
theorem walk_strategy_by_blocks [Fintype ι] [DecidableEq ι] (R : ℕ) :
    ∃ T : Strat ι (ι → ℝ), T.height ≤ 2 * R ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        T.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  obtain ⟨T, hT, hcorr⟩ := Strat.exists_of_refuter (intVal R) R hB
    (schemeTree (fun q : ι → ℝ => q) (descentStep (1 / 2)) (2 * R) (fun _ => (0 : ℝ)))
    (fun H hH a => walk_refutes_by_blocks R H hH a)
  exact ⟨T, hT ▸ schemeTree_height _ _ _ _, hcorr⟩

/-! ### The share of the walk is not a one-answer share -/

/-- One coordinate, demands `x ≥ 1` and `x ≤ 0` read through `intVal 1`. -/
def gapH : Hyp Unit (Fin (2 * 1 + 1)) where
  S := {((), true), ((), false)}
  ne := ⟨((), true), by simp⟩
  a := fun s => if s.2 then ⟨2, by norm_num⟩ else ⟨1, by norm_num⟩

theorem gapH_surplus_true (p : Unit → ℝ) :
    gapH.surplus (intVal 1) p ((), true) = 1 - p () := by
  simp [Hyp.surplus, gapH, intVal, sp, sgn]
  norm_num

theorem gapH_surplus_false (p : Unit → ℝ) :
    gapH.surplus (intVal 1) p ((), false) = p () := by
  simp [Hyp.surplus, gapH, intVal, sp, sgn]

/-- **The share of the walk is not a one-answer share.** For the hypothesis `gapH` the label
`+` at the origin is consistent, `walkShare` is `1` at the origin and `0` after the half step:
the hypothesis `share s ≤ κ * share (upd s z)` of `schemeTree_no_reach_of_share` fails for
every `κ`, while the block form applies (`walk_block_grow`). -/
theorem walkShare_not_one_answer :
    ¬ gapH.Feasible (intVal 1) ∧
    gapH.ConsistentAtPos (intVal 1) (fun _ => (0 : ℝ)) (fun _ => true) ∧
    walkShare (intVal 1) gapH (fun _ => (0 : ℝ)) = 1 ∧
    walkShare (intVal 1) gapH (descentStep (1 / 2) (fun _ => (0 : ℝ)) (fun _ => true)) = 0 := by
  have hmem : ∀ s : Slot Unit, s ∈ gapH.S ↔ s = ((), true) ∨ s = ((), false) := by
    intro s; simp [gapH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := h () (by simp [gapH]) (by simp [gapH])
    simp [gapH, intVal] at this
  · intro s hs hmax hpos
    rcases (hmem s).1 hs with rfl | rfl
    · rfl
    · have := hmax ((), true) (by simp [gapH])
      rw [gapH_surplus_true, gapH_surplus_false] at this
      norm_num at this
  · have hint : gapH.IntAt (intVal 1) (fun _ => (0 : ℝ)) := by
      intro s hs
      rcases (hmem s).1 hs with rfl | rfl
      · exact ⟨1, by rw [gapH_surplus_true]; norm_num⟩
      · exact ⟨0, by rw [gapH_surplus_false]; norm_num⟩
    have htop : gapH.top (intVal 1) (fun _ => (0 : ℝ)) = 1 := by
      apply le_antisymm
      · refine Hyp.top_le (fun s hs => ?_)
        rcases (hmem s).1 hs with rfl | rfl
        · rw [gapH_surplus_true]; norm_num
        · rw [gapH_surplus_false]; norm_num
      · have := gapH.surplus_le_top (intVal 1) (fun _ => (0 : ℝ)) ((hmem ((), true)).2 (Or.inl rfl))
        rw [gapH_surplus_true] at this
        linarith
    simp [walkShare, hint, htop]
  · have hnot : ¬ gapH.IntAt (intVal 1)
        (descentStep (1 / 2) (fun _ => (0 : ℝ)) (fun _ => true)) := by
      intro h
      obtain ⟨n, hn⟩ := h ((), true) ((hmem ((), true)).2 (Or.inl rfl))
      rw [gapH_surplus_true] at hn
      simp [descentStep, sgn] at hn
      have h2 : (2 * n : ℤ) = 1 := by
        have : (2 : ℝ) * n = 1 := by linarith
        exact_mod_cast this
      omega
    unfold walkShare
    rw [if_neg hnot]

end SPLP
