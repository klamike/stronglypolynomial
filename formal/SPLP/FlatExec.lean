import Mathlib
import SPLP.FlatMarket
import SPLP.Total

/-!
# The library's algorithm with arity 1 and depth 1 fails

`SPLP/FlatMarket.lean` shows that a market over single guesses without recursion cycles.
Here the same instance is run through the library's own definition of the algorithm,
`Exec.Valid`, with arity `k = 1` and depth `D = 1`: the root makes `r₀` probes, every child
is a leaf and returns the proposal itself, so the label is queried at the proposal and is
the feedback. Wealth is not rounded (`rnd = id`); the share `c` goes to the leaf and comes
back unchanged, so the effective rate is `(1 - c) η`.

* `flatAlg r₀ c η`: these parameters, with the demand values `-1, 0, 1`.
* `depth_one_cycle`: for `c < 1` and `1/3 < (1 - c) η < 1`, in every valid run from unit
  wealth whose labels come from `Flat.awayRule`, probe `τ` proposes `(0, 0)` for even `τ`
  and `(-1, 1)` for odd `τ`.
* `arity_one_depth_one_fails`: every such run is consistent with the feasible hypothesis
  `Flat.cycHyp` (`x 0 ≥ 0`, `x 1 ≥ 1`), and for an odd number `r₀` of root probes its
  returned prices have `x 1 ≤ 0`, so they miss the demand `x 1 ≥ 1`.
* `arity_one_depth_one_run_exists`: such runs exist (for `0 < c < 1`, `0 < η < 1`).

Scope: one hypothesis, one label rule, depth 1, rates with `(1 - c) η > 1/3`, an odd number
of probes for the statement about the returned prices.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

section LevelZero

variable {ι V : Type*} {k D : ℕ} [Fintype ι] [DecidableEq ι]

/-- At level `0` the threshold of an expert does not depend on the path. -/
theorem thr_zero_hist (val : V → ℝ) (hist hist' : ℕ → ι → ℝ) (e : Expert ι V k D) :
    thr val 0 hist e = thr val 0 hist' e := by
  obtain ⟨s, a, t⟩ := e
  cases t with
  | none => rfl
  | some t => simp [thr]

/-- At level `0` the gain does not depend on the path. -/
theorem gain_zero_hist (val : V → ℝ) (hist hist' : ℕ → ι → ℝ) (y : ι → ℝ) (v : ι → Bool)
    (e : Expert ι V k D) : gain val 0 hist y v e = gain val 0 hist' y v e := by
  have hb : bidOf val 0 hist = (bidOf val 0 hist' : Expert ι V k D → Option (Fin k) → ℝ) := by
    funext e o
    cases o with
    | none => rfl
    | some q => simp only [bidOf, thr_zero_hist val hist hist' e]
  have hd : dirOf val 0 hist
      = (dirOf val 0 hist' : Expert ι V k D → Option (Fin k) → ι → ℝ) := by
    funext e o
    cases o with
    | none => rfl
    | some q => simp only [dirOf, thr_zero_hist val hist hist' e]
  unfold gain
  rw [hb, hd]

/-- The potential is linear in the wealth. -/
theorem Phi_smul [Fintype V] (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ)
    (w : Expert ι V k D → ℝ) (a : ℝ) (y : ι → ℝ) :
    Phi val l hist (fun e => a * w e) y = a * Phi val l hist w y := by
  unfold Phi potential
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => mul_assoc _ _ _)

omit [Fintype ι] [DecidableEq ι] in
/-- Feedback from the proposal itself is the label. -/
theorem feedback_self (y : ι → ℝ) (z : ι → Bool) : feedback y y z = z := by
  funext i
  simp [feedback]

end LevelZero

/-- The number of odd indices below `T` is `⌊T / 2⌋`. -/
theorem card_bodd (T : ℕ) :
    (univ.filter (fun τ : Fin T => (τ : ℕ).bodd = true)).card = T.div2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Fin.sum_univ_castSucc, Nat.div2_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Bool.eq_false_or_eq_true n.bodd with h | h <;> simp [h]

namespace Flat

/-- The algorithm with arity 1 on the demand values `-1, 0, 1`: `r₀` root probes, share `c`,
rate `η`, no rounding. -/
def flatAlg (r₀ : ℕ) (c η : ℝ) : Alg (Fin 3) where
  val := intVal 1
  r := 0
  r₀ := r₀
  c := c
  η := η
  rnd := id

/-- A valid record at level `1 = D` is a leaf: it returns the last proposal and its input
wealth, and every hypothesis is consistent with it. -/
theorem valid_level_one (A : Alg (Fin 3)) (C : Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1))
    (hist : ℕ → Fin 2 → ℝ) (wIn : Expert (Fin 2) (Fin 3) 1 1 → ℝ)
    (h : C.Valid A 1 hist wIn) :
    C.x = hist 0 ∧ C.wOut = wIn ∧ ∀ H : Hyp (Fin 2) (Fin 3), C.Consistent A.val H := by
  cases C with
  | leaf x wOut =>
    obtain ⟨-, hw, hmed⟩ := h
    refine ⟨funext fun i => ?_, hw, fun _ => trivial⟩
    obtain ⟨m1, m2⟩ := hmed i
    beta_reduce at m1 m2
    have c1 : 0 < (univ.filter (fun j : Fin 1 => hist j i ≤ x i)).card := by omega
    have c2 : 0 < (univ.filter (fun j : Fin 1 => x i ≤ hist j i)).card := by omega
    obtain ⟨j1, hj1⟩ := Finset.card_pos.1 c1
    obtain ⟨j2, hj2⟩ := Finset.card_pos.1 c2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rw [Subsingleton.elim j1 0] at hj1
    rw [Subsingleton.elim j2 0] at hj2
    exact le_antisymm hj2 hj1
  | node T y z child w x => exact absurd h.1 (by norm_num)

variable {r₀ : ℕ} {c η : ℝ}

/-- One probe of the root keeps the invariant of `SPLP/FlatMarket.lean`, with the rate
`(1 - c) η`. -/
theorem node_step (hc : c < 1) (h1 : 1 / 3 < (1 - c) * η) (h2 : (1 - c) * η < 1)
    {T : ℕ} {y : Fin T → Fin 2 → ℝ} {z : Fin T → Fin 2 → Bool}
    {child : Fin T → Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1)}
    {w : ℕ → Expert (Fin 2) (Fin 3) 1 1 → ℝ} {x : Fin 2 → ℝ} {hist₀ : ℕ → Fin 2 → ℝ}
    (hX : (Exec.node T y z child w x).Valid (flatAlg r₀ c η) 0 hist₀ (fun _ => 1))
    (hL : (Exec.node T y z child w x).LabelsFrom (fun _ p => awayRule p) [])
    (τ : Fin T) {Q : ℝ} (hQ : 0 < Q) (hI : Inv ((1 - c) * η) Q (τ : ℕ).bodd (w τ)) :
    y τ = cycP τ ∧ (child τ).x = cycP τ ∧
      Inv ((1 - c) * η)
        (if (τ : ℕ).bodd then Q * (1 - (1 - c) * η) * (1 + (1 - c) * η) else Q)
        (!(τ : ℕ).bodd) (w (τ + 1)) := by
  obtain ⟨-, -, -, hprobe, -⟩ := hX
  obtain ⟨hmin, hchild, hupd⟩ := hprobe τ
  have hc' : 0 < 1 - c := by linarith
  have hy : y τ = cycPt (τ : ℕ).bodd := by
    refine (min_iff hI hQ h1 h2 hist₀ (y τ)).1 (fun y' => ?_)
    have := hmin y'
    rw [Phi_smul, Phi_smul] at this
    exact le_of_mul_le_mul_left this hc'
  obtain ⟨hx, hwo, -⟩ := valid_level_one _ _ _ _ hchild
  have hx' : (child τ).x = y τ := by rw [hx, Function.update_self]
  have hz : z τ = awayRule (y τ) := by rw [← hx']; exact (hL τ).1
  refine ⟨hy, by rw [hx', hy]; rfl, ?_⟩
  refine inv_step hI (fun e => ?_)
  have := hupd e
  rw [hwo, hx', feedback_self, hz, hy,
    gain_zero_hist _ hist₀ (fun _ _ => 0)] at this
  simp only [flatAlg, id] at this
  rw [this]
  ring

/-- **The cycle in the library's algorithm.** Arity 1, depth 1, `c < 1` and
`1/3 < (1 - c) η < 1`: in every valid run from unit wealth with the labels of `awayRule`,
probe `τ` proposes `(0, 0)` for even `τ` and `(-1, 1)` for odd `τ`, and the child returns
the same point. -/
theorem depth_one_cycle (hc : c < 1) (h1 : 1 / 3 < (1 - c) * η) (h2 : (1 - c) * η < 1)
    {T : ℕ} {y : Fin T → Fin 2 → ℝ} {z : Fin T → Fin 2 → Bool}
    {child : Fin T → Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1)}
    {w : ℕ → Expert (Fin 2) (Fin 3) 1 1 → ℝ} {x : Fin 2 → ℝ} {hist₀ : ℕ → Fin 2 → ℝ}
    (hX : (Exec.node T y z child w x).Valid (flatAlg r₀ c η) 0 hist₀ (fun _ => 1))
    (hL : (Exec.node T y z child w x).LabelsFrom (fun _ p => awayRule p) []) (τ : Fin T) :
    y τ = cycP τ ∧ (child τ).x = cycP τ := by
  have hq := q_pos h1 h2
  have key : ∀ n, n ≤ T →
      Inv ((1 - c) * η) (((1 - (1 - c) * η) * (1 + (1 - c) * η)) ^ n.div2) n.bodd (w n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hw0 : w 0 = fun _ => 1 := hX.2.2.1
      simpa using inv_init (η := (1 - c) * η) (w := w 0) (fun e => by rw [hw0])
    | succ n ih =>
      intro hn
      have hstep := (node_step hc h1 h2 hX hL ⟨n, hn⟩ (pow_pos hq _) (ih (Nat.le_of_lt hn))).2.2
      rw [q_step] at hstep
      rw [Nat.bodd_succ]
      exact hstep
  have := node_step hc h1 h2 hX hL τ (pow_pos hq _) (key τ (Nat.le_of_lt τ.2))
  exact ⟨this.1, this.2.1⟩

/-- **The library's algorithm with arity 1 and depth 1 fails.** For `c < 1` and
`1/3 < (1 - c) η < 1`, every valid run from unit wealth whose labels are given by `awayRule`
is consistent with the hypothesis `cycHyp` (`x 0 ≥ 0`, `x 1 ≥ 1`), and if the number `r₀` of
root probes is odd, its returned prices have `x 1 ≤ 0`: they do not meet the demands of
`cycHyp`. -/
theorem arity_one_depth_one_fails (r₀ : ℕ) (c η : ℝ) (hc : c < 1)
    (h1 : 1 / 3 < (1 - c) * η) (h2 : (1 - c) * η < 1)
    (X : Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1)) (hist₀ : ℕ → Fin 2 → ℝ)
    (hX : X.Valid (flatAlg r₀ c η) 0 hist₀ (fun _ => 1))
    (hL : X.LabelsFrom (fun _ p => awayRule p) []) :
    X.Consistent (intVal 1) cycHyp ∧
      (Odd r₀ → X.x 1 ≤ 0 ∧ ¬ ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp X.x s) := by
  cases X with
  | leaf x wOut => exact absurd hX.1 (by norm_num)
  | node T y z child w x =>
    have hcyc := depth_one_cycle hc h1 h2 hX hL
    obtain ⟨-, hT, -, hprobe, hmed⟩ := hX
    have hT' : T = r₀ := by simpa [flatAlg] using hT
    refine ⟨fun τ => ⟨?_, ?_⟩, fun hodd => ?_⟩
    · rw [(hL τ).1]
      exact awayRule_consistent _
    · exact (valid_level_one _ _ _ _ (hprobe τ).2.1).2.2 cycHyp
    · have hx1 : x 1 ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        obtain ⟨-, m2⟩ := hmed 1
        beta_reduce at m2
        have hsub : (univ.filter (fun τ : Fin T => x 1 ≤ (child τ).x 1))
            ⊆ univ.filter (fun τ : Fin T => (τ : ℕ).bodd = true) := by
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [(hcyc τ).2] at hτ
          by_contra hb
          have hb' : (τ : ℕ).bodd = false := by simpa using hb
          simp [cycP, cycPt, pOf, hb'] at hτ
          linarith
        have hcard := Finset.card_le_card hsub
        rw [card_bodd, Nat.div2_val] at hcard
        have := Nat.odd_iff.1 hodd
        omega
      refine ⟨hx1, fun hall => ?_⟩
      have h := hall (1, true) (by simp [cycHyp])
      have e := cycHyp_surplus_one x
      simp only [Hyp.surplus] at e
      have hx1' : (Exec.node T y z child w x).x 1 ≤ 0 := hx1
      have hsp : sp (Exec.node T y z child w x).x (1, true) = x 1 := by
        simp [sp, sgn, Exec.x]
      rw [hsp] at h
      have e' : intVal 1 (cycHyp.a (1, true)) = 1 := by
        have : sp x (1, true) = x 1 := by simp [sp, sgn]
        rw [this] at e
        linarith
      rw [e'] at h
      linarith

/-- Runs of the kind considered in `arity_one_depth_one_fails` exist. -/
theorem arity_one_depth_one_run_exists (r₀ : ℕ) (c η : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hist₀ : ℕ → Fin 2 → ℝ) :
    ∃ X : Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1),
      X.Valid (flatAlg r₀ c η) 0 hist₀ (fun _ => 1) ∧
        X.LabelsFrom (fun _ p => awayRule p) [] :=
  exists_valid (D := 1) one_pos (flatAlg r₀ c η) hc0 hc1 hη0 hη1 (ep := 0) zero_lt_one
    (fun x _ => ⟨by simp [flatAlg], by simp [flatAlg]⟩) _ hist₀

/-- **A concrete instance.** With `c = 1/4`, `η = 1/2` and any odd number of root probes:
runs with the labels of `awayRule` exist, every one of them is consistent with the feasible
hypothesis `cycHyp`, and none returns prices that meet its demands. Compare
`price_search_k4_total`, where every valid run meets the demands of every consistent
hypothesis. -/
theorem arity_one_depth_one_example (r₀ : ℕ) (hodd : Odd r₀) (hist₀ : ℕ → Fin 2 → ℝ) :
    (∃ X : Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1),
      X.Valid (flatAlg r₀ (1 / 4) (1 / 2)) 0 hist₀ (fun _ => 1) ∧
        X.LabelsFrom (fun _ p => awayRule p) []) ∧
    ∀ X : Exec (Fin 2) (Expert (Fin 2) (Fin 3) 1 1),
      X.Valid (flatAlg r₀ (1 / 4) (1 / 2)) 0 hist₀ (fun _ => 1) →
      X.LabelsFrom (fun _ p => awayRule p) [] →
        X.Consistent (intVal 1) cycHyp ∧
          ¬ ∀ s ∈ cycHyp.S, intVal 1 (cycHyp.a s) ≤ sp X.x s := by
  refine ⟨arity_one_depth_one_run_exists r₀ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hist₀, fun X hX hL => ?_⟩
  have h := arity_one_depth_one_fails r₀ (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) X hist₀ hX hL
  exact ⟨h.1, (h.2 hodd).2⟩

end Flat

end SPLP
