import Mathlib
import SPLP.TwoDimLower
import SPLP.Halving

/-!
# The value of the maximum surplus is not visible to the label oracle

Labels constrain only the *position* of the slots of maximum surplus, never the value of that
maximum. Two families make this precise.

* `bothHyp i v`: the two slots `(i, +)`, `(i, -)` with the same demand `v`. Its maximum
  surplus at `x` is `val v + |x i|` (`bothHyp_top`). The label vectors that agree with it at a
  point do not depend on `v` as long as `0 ≤ val v` (`bothHyp_consistentAt_iff`; with the weak
  convention as long as `0 < val v`, `bothHyp_consistentAtPos_iff`). So every strategy has
  exactly the same branches and results for all these hypotheses
  (`bothHyp_reaches_iff`, `bothHyp_reaches_pos_iff`), although their maximum surpluses differ
  by `val v' - val v` at every point. `max_surplus_hidden` is the instance with integer demands
  in `[-R, R]`: the hypothesis with `v = 0` is feasible, the one with `v = R` is not.
* `plusHyp i v`: the single slot `(i, +)` with demand `v`, a feasible hypothesis. The constant
  answer `+` agrees with it at every point, whatever `v` is (`plusHyp_consistentAt`). Hence
  no strategy computes the maximum surplus at any point `p`, whatever the number of its
  queries (`no_strategy_outputs_top`).

Nothing here bounds a number of queries; the lower bounds for solving the price problem on
two coordinates are `two_dim_lower_intVal` and `two_dim_lower_pow_two`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### Strategies cannot separate hypotheses with the same consistent labels -/

theorem Strat.reaches_congr {α : Type*} {ok ok' : (ι → ℝ) → (ι → Bool) → Prop}
    (h : ∀ p z, ok p z ↔ ok' p z) (S : Strat ι α) (a : α) :
    S.Reaches ok a ↔ S.Reaches ok' a :=
  ⟨Strat.Reaches.weaken (fun p z => (h p z).1), Strat.Reaches.weaken (fun p z => (h p z).2)⟩

/-- The result of a strategy when every query is answered by the rule `ρ`. -/
def Strat.runWith {α : Type*} (ρ : (ι → ℝ) → (ι → Bool)) : Strat ι α → α
  | .done a => a
  | .ask x next => (next (ρ x)).runWith ρ

/-- The branch that follows a rule is a branch on which every answer satisfies `ok`, when the
rule does. -/
theorem Strat.reaches_runWith {α : Type*} {ok : (ι → ℝ) → (ι → Bool) → Prop}
    (ρ : (ι → ℝ) → (ι → Bool)) (h : ∀ p, ok p (ρ p)) (S : Strat ι α) :
    S.Reaches ok (S.runWith ρ) := by
  induction S with
  | done a => exact .done a
  | ask x next ih => exact .ask (h x) (ih (ρ x))

/-! ### Both slots of one coordinate, with a common demand -/

section Both

variable [DecidableEq ι]

/-- The hypothesis with the two slots of coordinate `i`, both with demand `v`:
`x i ≥ val v` and `-x i ≥ val v`. -/
def bothHyp (i : ι) (v : V) : Hyp ι V where
  S := {(i, true), (i, false)}
  ne := ⟨(i, true), by simp⟩
  a := fun _ => v

theorem bothHyp_surplus_true (val : V → ℝ) (i : ι) (v : V) (x : ι → ℝ) :
    (bothHyp i v).surplus val x (i, true) = val v - x i := by
  simp [Hyp.surplus, sp, sgn, bothHyp]

theorem bothHyp_surplus_false (val : V → ℝ) (i : ι) (v : V) (x : ι → ℝ) :
    (bothHyp i v).surplus val x (i, false) = val v + x i := by
  simp [Hyp.surplus, sp, sgn, bothHyp]

/-- The maximum surplus of `bothHyp i v` at `x` is `val v + |x i|`. -/
theorem bothHyp_top (val : V → ℝ) (i : ι) (v : V) (x : ι → ℝ) :
    (bothHyp i v).top val x = val v + |x i| := by
  have h1 := bothHyp_surplus_true val i v x
  have h2 := bothHyp_surplus_false val i v x
  refine le_antisymm (Hyp.top_le ?_) ?_
  · intro s hs
    simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [h1]; have := neg_abs_le (x i); linarith
    · rw [h2]; have := le_abs_self (x i); linarith
  · rcases abs_cases (x i) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, ← h2]; exact (bothHyp i v).surplus_le_top val x (by simp [bothHyp])
    · have e : val v + -x i = val v - x i := by ring
      rw [h, e, ← h1]; exact (bothHyp i v).surplus_le_top val x (by simp [bothHyp])

/-- The label vectors that agree with `bothHyp i v` at `x`, for `0 ≤ val v`: the label of
coordinate `i` points to `0`, and no label vector agrees at `x i = 0`. The right-hand side
does not mention `v`. -/
theorem bothHyp_consistentAt_iff (val : V → ℝ) (i : ι) (v : V) (hv : 0 ≤ val v) (x : ι → ℝ)
    (z : ι → Bool) :
    (bothHyp i v).ConsistentAt val x z ↔ (x i < 0 ∧ z i = true) ∨ (0 < x i ∧ z i = false) := by
  have h1 := bothHyp_surplus_true val i v x
  have h2 := bothHyp_surplus_false val i v x
  constructor
  · intro h
    have ht : 0 ≤ x i → False ∨ z i = false := by
      intro hx
      right
      refine h (i, false) (by simp [bothHyp]) ?_ (by rw [h2]; linarith)
      intro u hu
      simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [h1, h2]; linarith
      · exact le_rfl
    have hf : x i ≤ 0 → z i = true := by
      intro hx
      refine h (i, true) (by simp [bothHyp]) ?_ (by rw [h1]; linarith)
      intro u hu
      simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      · rw [h1, h2]; linarith
    rcases lt_trichotomy (x i) 0 with hx | hx | hx
    · exact Or.inl ⟨hx, hf hx.le⟩
    · have a := hf hx.le
      rcases ht hx.ge with b | b
      · exact b.elim
      · rw [a] at b; exact absurd b (by simp)
    · rcases ht hx.le with b | b
      · exact b.elim
      · exact Or.inr ⟨hx, b⟩
  · rintro (⟨hx, hz⟩ | ⟨hx, hz⟩) s hs hmax _
    · simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hz
      · exfalso
        have := hmax (i, true) (by simp [bothHyp])
        rw [h1, h2] at this
        linarith
    · simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exfalso
        have := hmax (i, false) (by simp [bothHyp])
        rw [h1, h2] at this
        linarith
      · exact hz

/-- The same with labels constrained only at positive maximum surplus, for `0 < val v`. -/
theorem bothHyp_consistentAtPos_iff (val : V → ℝ) (i : ι) (v : V) (hv : 0 < val v)
    (x : ι → ℝ) (z : ι → Bool) :
    (bothHyp i v).ConsistentAtPos val x z ↔
      (x i < 0 ∧ z i = true) ∨ (0 < x i ∧ z i = false) := by
  have h1 := bothHyp_surplus_true val i v x
  have h2 := bothHyp_surplus_false val i v x
  constructor
  · intro h
    have ht : 0 ≤ x i → z i = false := by
      intro hx
      refine h (i, false) (by simp [bothHyp]) ?_ (by rw [h2]; linarith)
      intro u hu
      simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [h1, h2]; linarith
      · exact le_rfl
    have hf : x i ≤ 0 → z i = true := by
      intro hx
      refine h (i, true) (by simp [bothHyp]) ?_ (by rw [h1]; linarith)
      intro u hu
      simp only [bothHyp, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      · rw [h1, h2]; linarith
    rcases lt_trichotomy (x i) 0 with hx | hx | hx
    · exact Or.inl ⟨hx, hf hx.le⟩
    · have a := hf hx.le
      have b := ht hx.ge
      rw [a] at b; exact absurd b (by simp)
    · exact Or.inr ⟨hx, ht hx.le⟩
  · intro h
    exact ((bothHyp_consistentAt_iff val i v hv.le x z).2 h).pos

/-- **Same labels, different maximum surplus.** For `0 ≤ val v` and `0 ≤ val v'` the
hypotheses `bothHyp i v` and `bothHyp i v'` agree with exactly the same label vectors at
every point. -/
theorem bothHyp_consistentAt_congr (val : V → ℝ) (i : ι) (v v' : V) (hv : 0 ≤ val v)
    (hv' : 0 ≤ val v') (x : ι → ℝ) (z : ι → Bool) :
    (bothHyp i v).ConsistentAt val x z ↔ (bothHyp i v').ConsistentAt val x z := by
  rw [bothHyp_consistentAt_iff val i v hv, bothHyp_consistentAt_iff val i v' hv']

/-- Every strategy has the same branches and results for `bothHyp i v` and `bothHyp i v'`. -/
theorem bothHyp_reaches_iff {α : Type*} (val : V → ℝ) (i : ι) (v v' : V) (hv : 0 ≤ val v)
    (hv' : 0 ≤ val v') (S : Strat ι α) (a : α) :
    S.Reaches (fun p z => (bothHyp i v).ConsistentAt val p z) a ↔
      S.Reaches (fun p z => (bothHyp i v').ConsistentAt val p z) a :=
  Strat.reaches_congr (fun p z => bothHyp_consistentAt_congr val i v v' hv hv' p z) S a

/-- The same with labels constrained only at positive maximum surplus. -/
theorem bothHyp_reaches_pos_iff {α : Type*} (val : V → ℝ) (i : ι) (v v' : V) (hv : 0 < val v)
    (hv' : 0 < val v') (S : Strat ι α) (a : α) :
    S.Reaches (fun p z => (bothHyp i v).ConsistentAtPos val p z) a ↔
      S.Reaches (fun p z => (bothHyp i v').ConsistentAtPos val p z) a :=
  Strat.reaches_congr (fun p z => by
    rw [bothHyp_consistentAtPos_iff val i v hv, bothHyp_consistentAtPos_iff val i v' hv']) S a

/-- `bothHyp i v` is feasible exactly when `val v ≤ 0`. -/
theorem bothHyp_feasible_iff (val : V → ℝ) (i : ι) (v : V) :
    (bothHyp i v).Feasible val ↔ val v ≤ 0 := by
  constructor
  · intro h
    have := h i (by simp [bothHyp]) (by simp [bothHyp])
    simp only [bothHyp] at this
    linarith
  · intro h j _ _
    simp only [bothHyp]
    linarith

end Both

/-! ### The instance with integer demands in `[-R, R]` -/

/-- The demand value `0` and the demand value `R` of `intVal R`. -/
theorem intVal_mid (R : ℕ) : intVal R ⟨R, by omega⟩ = 0 := by simp [intVal]

theorem intVal_last (R : ℕ) : intVal R ⟨2 * R, by omega⟩ = R := by
  simp [intVal]; ring

/-- **The maximum surplus is hidden.** Integer demands in `[-R, R]`, any coordinate `i`. There
are two hypotheses `H`, `H'` such that

* a label vector agrees with `H` at a point exactly when it agrees with `H'` there;
* hence every strategy reaches the same results on the same branches for both;
* at every point the maximum surplus of `H'` exceeds that of `H` by `R`;
* `H` is feasible, and for `R ≥ 1` the hypothesis `H'` is not. -/
theorem max_surplus_hidden [DecidableEq ι] (R : ℕ) (i : ι) :
    ∃ H H' : Hyp ι (Fin (2 * R + 1)),
      (∀ x z, H.ConsistentAt (intVal R) x z ↔ H'.ConsistentAt (intVal R) x z) ∧
      (∀ (α : Type) (S : Strat ι α) (a : α),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) a ↔
          S.Reaches (fun p z => H'.ConsistentAt (intVal R) p z) a) ∧
      (∀ x, H'.top (intVal R) x = H.top (intVal R) x + R) ∧
      H.Feasible (intVal R) ∧ (1 ≤ R → ¬ H'.Feasible (intVal R)) := by
  have h0 := intVal_mid R
  have h1 := intVal_last R
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨bothHyp i ⟨R, by omega⟩, bothHyp i ⟨2 * R, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x z => bothHyp_consistentAt_congr _ i _ _ h0.ge (by rw [h1]; exact hR) x z
  · exact fun α S a => bothHyp_reaches_iff _ i _ _ h0.ge (by rw [h1]; exact hR) S a
  · intro x
    rw [bothHyp_top, bothHyp_top, h0, h1]
    ring
  · rw [bothHyp_feasible_iff, h0]
  · intro hR1
    rw [bothHyp_feasible_iff, h1]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith

/-- The same under the weak convention (labels constrained only at positive maximum
surplus), for the demands `1` and `R`: the two hypotheses agree with the same label vectors
at every point, every strategy has the same branches for both, and their maximum surpluses
differ by `R - 1` at every point. -/
theorem max_surplus_hidden_pos [DecidableEq ι] (R : ℕ) (hR : 1 ≤ R) (i : ι) :
    ∃ H H' : Hyp ι (Fin (2 * R + 1)),
      (∀ x z, H.ConsistentAtPos (intVal R) x z ↔ H'.ConsistentAtPos (intVal R) x z) ∧
      (∀ (α : Type) (S : Strat ι α) (a : α),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) a ↔
          S.Reaches (fun p z => H'.ConsistentAtPos (intVal R) p z) a) ∧
      (∀ x, H'.top (intVal R) x = H.top (intVal R) x + (R - 1)) := by
  have h0 : intVal R ⟨R + 1, by omega⟩ = 1 := by simp [intVal]
  have h1 := intVal_last R
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpos : (0 : ℝ) < intVal R ⟨2 * R, by omega⟩ := by rw [h1]; linarith
  have hpos0 : (0 : ℝ) < intVal R ⟨R + 1, by omega⟩ := by rw [h0]; norm_num
  refine ⟨bothHyp i ⟨R + 1, by omega⟩, bothHyp i ⟨2 * R, by omega⟩, ?_, ?_, ?_⟩
  · intro x z
    rw [bothHyp_consistentAtPos_iff _ i _ hpos0, bothHyp_consistentAtPos_iff _ i _ hpos]
  · exact fun α S a => bothHyp_reaches_pos_iff _ i _ _ hpos0 hpos S a
  · intro x
    rw [bothHyp_top, bothHyp_top, h0, h1]
    ring

/-! ### One slot: a feasible family and one rule that fits all of it -/

/-- The hypothesis with the single slot `(i, +)` and demand `v`: `x i ≥ val v`. -/
def plusHyp (i : ι) (v : V) : Hyp ι V where
  S := {(i, true)}
  ne := ⟨(i, true), by simp⟩
  a := fun _ => v

/-- The constant answer `+` agrees with `plusHyp i v` at every point, whatever `v` is. -/
theorem plusHyp_consistentAt (val : V → ℝ) (i : ι) (v : V) (x : ι → ℝ) :
    (plusHyp i v).ConsistentAt val x (fun _ => true) := by
  intro s hs _ _
  simp only [plusHyp, Finset.mem_singleton] at hs
  rw [hs]

/-- The maximum surplus of `plusHyp i v` at `x` is `val v - x i`. -/
theorem plusHyp_top (val : V → ℝ) (i : ι) (v : V) (x : ι → ℝ) :
    (plusHyp i v).top val x = val v - x i := by
  simp [Hyp.top, plusHyp, Hyp.surplus, sp, sgn]

/-- **No strategy computes the maximum surplus.** For two demand values with
`val v ≠ val v'`, any strategy with real results, of any height, and any point `p`: on one of
the two one-slot hypotheses `x i ≥ val v`, `x i ≥ val v'` there is a branch, all of whose
answers agree with the hypothesis (also in the strong convention), that ends with a result
different from the maximum surplus of the hypothesis at `p`. The branch is the one on which
every answer is `+`, and it is the same for both. -/
theorem no_strategy_outputs_top (val : V → ℝ) (i : ι) (v v' : V) (hv : val v ≠ val v')
    (S : Strat ι ℝ) (p : ι → ℝ) :
    ∃ H : Hyp ι V, (H = plusHyp i v ∨ H = plusHyp i v') ∧
      ∃ a, S.Reaches (fun q z => H.ConsistentAt val q z) a ∧ a ≠ H.top val p := by
  have hr : ∀ u : V, S.Reaches (fun q z => (plusHyp i u).ConsistentAt val q z)
      (S.runWith (fun _ _ => true)) := fun u =>
    Strat.reaches_runWith (fun _ _ => true) (fun q => plusHyp_consistentAt val i u q) S
  by_cases h : S.runWith (fun _ _ => true) = (plusHyp i v).top val p
  · refine ⟨plusHyp i v', Or.inr rfl, _, hr v', ?_⟩
    rw [h, plusHyp_top, plusHyp_top]
    intro e
    exact hv (by linarith)
  · exact ⟨plusHyp i v, Or.inl rfl, _, hr v, h⟩

end SPLP
