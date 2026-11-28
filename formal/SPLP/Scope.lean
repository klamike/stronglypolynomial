import SPLP.Summary
import SPLP.Strategy
import SPLP.Strict

/-!
# Scope of the correctness theorems

The correctness theorems of this library (`price_search_k4_total` and its siblings,
`price_search_k4_approx_const_total`, `exists_strategy_k4`) have the form "every valid run
meets all demands of every hypothesis `H` with which it is consistent". `Exec.Consistent` is
built from `Hyp.ConsistentAt`, which follows the preprint: **every** slot of maximum surplus
must carry its own sign as label, and this is required whenever the maximum is **nonnegative**,
so also at a query point that already meets every demand with equality. This file states, as
theorems, for which hypotheses the correctness theorems say something.

Write `a₊`, `a₋` for the demands of a hypothesis on the two slots of a coordinate `i` (the
constraints `x i ≥ a₊` and `-x i ≥ a₋`).

## Not covered

* `no_label_at_solution`: if `a₊ + a₋ = 0` on some coordinate (the hypothesis pins `x i` to
  one value), then at **no** point meeting all demands is **any** label vector consistent with
  the hypothesis. A run consistent with such a hypothesis never queries at a solution.
* `no_consistent_run_k4`: for one coordinate, one demand value `0` and the hypothesis `x = 0`
  (`Scope.pinH`, feasible by `Scope.pinH_feasible`), no valid arity-4 run is consistent with the
  hypothesis. `price_search_k4_total` is silent about it. The general form
  `Scope.no_consistent_run_gen` covers every arity and all parameters with positive probe
  counts.
* `Hyp.not_meets_of_sum_pos`, `no_consistent_run_of_sum_pos`: if `a₊ + a₋ > 0` on some
  coordinate, no point meets the demands, and (by the correctness theorem itself) no valid
  arity-4 run is consistent with the hypothesis.

## Covered

* `Hyp.OpenBoxes`: on every coordinate that carries both slots, `a₊ + a₋ < 0` (the box has
  nonempty interior in that coordinate). Coordinates with one slot or none are unrestricted.
* `truthful_consistent`: for such a hypothesis the rule `Hyp.truthful` is consistent with it
  at every point. `Hyp.openBoxes_iff`: conversely, a hypothesis for which every point admits
  a consistent label vector has open boxes.
* `k4_nonvacuous`, `k4_approx_const_nonvacuous`, `strategy_nonvacuous`: for every hypothesis
  with open boxes there is a valid run (a branch of the decision tree) consistent with it, so
  the correctness theorem applies and the returned prices meet all its demands.
* `concrete_run`: the instance `N = 2`, integer demands in `[-2, 2]`, hypothesis
  `-1 ≤ x 0 ≤ 1`, `x 1 ≥ 2` (`Scope.exH`).

## Not decided here

For a feasible hypothesis with a pinned coordinate in an instance other than that of
`no_consistent_run_k4`, this file does not decide whether a consistent valid run exists. It
also does not decide whether the correctness theorems hold with the weaker convention
`Hyp.ConsistentAtPos` of `SPLP/Strict.lean` (labels constrained only when the maximum surplus
is positive). Neither question is formalized.
-/

namespace SPLP

open Finset

/-! ### Exclusion: pinned coordinates -/

section Pinned

variable {ι V : Type*}

/-- **No label at a solution of a pinned hypothesis.** If the hypothesis contains both slots
of a coordinate `i` with demands summing to zero, then at every point `x` at which all its
surpluses are at most zero, no label vector is consistent with it: both slots of `i` have
maximum surplus `0`, and `Hyp.ConsistentAt` asks for `z i = true` and `z i = false`. -/
theorem no_label_at_solution (val : V → ℝ) (H : Hyp ι V) (i : ι)
    (hp : (i, true) ∈ H.S) (hm : (i, false) ∈ H.S)
    (hpin : val (H.a (i, true)) + val (H.a (i, false)) = 0) (x : ι → ℝ)
    (hsol : ∀ s ∈ H.S, H.surplus val x s ≤ 0) (z : ι → Bool) :
    ¬ H.ConsistentAt val x z := by
  intro hc
  have h1 := hsol _ hp
  have h2 := hsol _ hm
  have e1 : H.surplus val x (i, true) = val (H.a (i, true)) - x i := by
    simp [Hyp.surplus, sp, sgn]
  have e2 : H.surplus val x (i, false) = val (H.a (i, false)) + x i := by
    simp [Hyp.surplus, sp, sgn]
  have z1 : H.surplus val x (i, true) = 0 := by rw [e1] at h1 ⊢; rw [e2] at h2; linarith
  have z2 : H.surplus val x (i, false) = 0 := by rw [e2] at h2 ⊢; rw [e1] at h1; linarith
  have a1 := hc (i, true) hp (fun u hu => by rw [z1]; exact hsol u hu) (by rw [z1])
  have a2 := hc (i, false) hm (fun u hu => by rw [z2]; exact hsol u hu) (by rw [z2])
  simp only at a1 a2
  rw [a1] at a2
  exact absurd a2 (by decide)

/-- If the two demands on a coordinate sum to more than zero, no point meets both. -/
theorem Hyp.not_meets_of_sum_pos (val : V → ℝ) (H : Hyp ι V) (i : ι)
    (hp : (i, true) ∈ H.S) (hm : (i, false) ∈ H.S)
    (hsum : 0 < val (H.a (i, true)) + val (H.a (i, false))) (x : ι → ℝ) :
    ¬ ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  intro h
  have h1 := h _ hp
  have h2 := h _ hm
  simp only [sp, sgn] at h1 h2
  norm_num at h1 h2
  linarith

end Pinned

namespace Scope

/-- One coordinate, one demand value, both slots demanded. With the valuation `fun _ => 0`
this is the hypothesis `x = 0`. -/
def pinH : Hyp Unit Unit where
  S := {((), true), ((), false)}
  ne := ⟨((), true), by simp⟩
  a := fun _ => ()

/-- `pinH` is feasible: the price `0` meets both demands. -/
theorem pinH_feasible :
    ∀ s ∈ pinH.S, (fun _ : Unit => (0 : ℝ)) (pinH.a s) ≤ sp (fun _ : Unit => (0 : ℝ)) s := by
  intro s _
  simp [sp]

/-- At the price `0` no label vector is consistent with `pinH`
(an instance of `no_label_at_solution`). -/
theorem pinH_no_label (z : Unit → Bool) :
    ¬ pinH.ConsistentAt (fun _ => (0 : ℝ)) (fun _ => 0) z :=
  no_label_at_solution (fun _ => (0 : ℝ)) pinH () (by simp [pinH]) (by simp [pinH])
    (by simp) (fun _ => 0) (fun s _ => by simp [Hyp.surplus, sp]) z

/-! #### The market potential when all demands and all earlier proposals are `0` -/

/-- At the price `0` every option of every expert has utility `0`. -/
theorem util_zero {k D : ℕ} (l : ℕ) (hist : ℕ → Unit → ℝ)
    (hh : ∀ j, j < l → hist j = fun _ => 0) (e : Expert Unit Unit k D)
    (o : Option (Fin k)) :
    util (bidOf (fun _ : Unit => (0 : ℝ)) l hist) (dirOf (fun _ : Unit => (0 : ℝ)) l hist) e o
      (fun _ => 0) = 0 := by
  cases o with
  | none => exact util_none _ _ _ _ _
  | some q =>
    cases h : thr (fun _ : Unit => (0 : ℝ)) l hist e with
    | none => exact util_some_of_inactive h q _
    | some τ =>
      rw [util_some_of_thr h]
      have hτ : τ = 0 := by
        obtain ⟨s, v, o⟩ := e
        cases o with
        | none =>
          have h' : (some (0 : ℝ)) = some τ := h
          exact (Option.some.inj h').symm
        | some t =>
          obtain ⟨j, p, b⟩ := t
          have h' : (if (j : ℕ) < l then some ((0 : ℝ) - sp (hist j) p) else none) = some τ := h
          by_cases hj : (j : ℕ) < l
          · rw [ite_eq_left hj, hh j hj] at h'
            have := Option.some.inj h'
            simp [sp] at this
            exact this.symm
          · rw [ite_eq_right hj] at h'
            exact absurd h' (by simp)
      simp [hτ, sp]

theorem best_zero {k D : ℕ} (l : ℕ) (hist : ℕ → Unit → ℝ)
    (hh : ∀ j, j < l → hist j = fun _ => 0) (e : Expert Unit Unit k D) :
    best (bidOf (fun _ : Unit => (0 : ℝ)) l hist) (dirOf (fun _ : Unit => (0 : ℝ)) l hist) e
      (fun _ => 0) = 0 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun o _ => (util_zero l hist hh e o).le)
  · exact best_nonneg _ _ _ _ _

/-- The potential vanishes at the price `0`. -/
theorem Phi_zero {k D : ℕ} (l : ℕ) (hist : ℕ → Unit → ℝ)
    (hh : ∀ j, j < l → hist j = fun _ => 0) (w : Expert Unit Unit k D → ℝ) :
    Phi (fun _ : Unit => (0 : ℝ)) l hist w (fun _ => 0) = 0 := by
  unfold Phi potential
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [best_zero l hist hh e, mul_zero]

/-- The potential is positive away from the price `0`, for positive wealth. -/
theorem Phi_pos {k D : ℕ} (hk : 0 < k) (l : ℕ) (hist : ℕ → Unit → ℝ)
    (w : Expert Unit Unit k D → ℝ) (hw : ∀ e, 0 < w e) (y : Unit → ℝ)
    (hy : y ≠ fun _ => 0) : 0 < Phi (fun _ : Unit => (0 : ℝ)) l hist w y := by
  have hy0 : y () ≠ 0 := by
    intro h0
    apply hy
    funext u
    cases u
    exact h0
  have hterm : ∀ s : Slot Unit, w (anchor s () : Expert Unit Unit k D)
      * best (bidOf (fun _ : Unit => (0 : ℝ)) l hist) (dirOf (fun _ : Unit => (0 : ℝ)) l hist)
          (anchor s () : Expert Unit Unit k D) y
      ≤ Phi (fun _ : Unit => (0 : ℝ)) l hist w y := by
    intro s
    unfold Phi potential
    exact Finset.single_le_sum
      (f := fun e => w e * best (bidOf (fun _ : Unit => (0 : ℝ)) l hist)
        (dirOf (fun _ : Unit => (0 : ℝ)) l hist) e y)
      (fun e _ => mul_nonneg (hw e).le (best_nonneg _ l hist e y)) (Finset.mem_univ _)
  have key : ∀ s : Slot Unit, 0 < (0 : ℝ) - sp y s →
      0 < Phi (fun _ : Unit => (0 : ℝ)) l hist w y := by
    intro s hs
    have hb := best_anchor_ge (D := D) (fun _ : Unit => (0 : ℝ)) l hist hk s () y
    have hb' : 0 < best (bidOf (fun _ : Unit => (0 : ℝ)) l hist)
        (dirOf (fun _ : Unit => (0 : ℝ)) l hist) (anchor s () : Expert Unit Unit k D) y :=
      lt_of_lt_of_le hs hb
    exact lt_of_lt_of_le (mul_pos (hw _) hb') (hterm s)
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · exact key ((), true) (by simp [sp, sgn]; exact hneg)
  · exact key ((), false) (by simp [sp, sgn]; exact hpos)

/-- The only minimizer of the potential is the price `0`. -/
theorem minimizer_eq_zero {k D : ℕ} (hk : 0 < k) (l : ℕ) (hist : ℕ → Unit → ℝ)
    (hh : ∀ j, j < l → hist j = fun _ => 0) (w : Expert Unit Unit k D → ℝ)
    (hw : ∀ e, 0 < w e) (y : Unit → ℝ)
    (hmin : ∀ y', Phi (fun _ : Unit => (0 : ℝ)) l hist w y
      ≤ Phi (fun _ : Unit => (0 : ℝ)) l hist w y') : y = fun _ => 0 := by
  by_contra hy
  have h1 := Phi_pos hk l hist w hw y hy
  have h2 := hmin (fun _ => 0)
  rw [Phi_zero l hist hh w] at h2
  linarith

/-- A weak median of a nonempty constant-`0` family is `0`. -/
theorem median_zero {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : IsMedian (fun _ : Fin n => (0 : ℝ)) x) :
    x = 0 := by
  obtain ⟨h1, h2⟩ := hx
  apply le_antisymm
  · by_contra hcon
    have hempty : (univ.filter (fun _ : Fin n => x ≤ (0 : ℝ))) = ∅ :=
      Finset.filter_false_of_mem (fun _ _ => hcon)
    rw [hempty, Finset.card_empty] at h2
    omega
  · by_contra hcon
    have hempty : (univ.filter (fun _ : Fin n => (0 : ℝ) ≤ x)) = ∅ :=
      Finset.filter_false_of_mem (fun _ _ => hcon)
    rw [hempty, Finset.card_empty] at h1
    omega

/-- **No consistent run, general parameters.** One coordinate, all demands `0`, any arity
`k ≥ 1`, any depth `D ≥ 1`, any parameters with `0 < c < 1` and positive probe counts. A valid
record below a node whose path carries only zero proposals and whose incoming wealth is
positive returns the price `0` if it is a leaf, and is not consistent with `pinH` if it is an
internal node: its first proposal is `0`, so by induction the first probe below it that sits
above a leaf queries at the price `0`, where `pinH_no_label` applies. -/
theorem no_consistent_run_gen {k D : ℕ} (hk : 0 < k) (hD : 0 < D) (A : Alg Unit)
    (hval : A.val = fun _ => 0) (hc0 : 0 < A.c) (hc1 : A.c < 1) (hr : 0 < A.r) (hr₀ : 0 < A.r₀)
    (X : Exec Unit (Expert Unit Unit k D)) :
    ∀ (l : ℕ) (hist : ℕ → Unit → ℝ) (wIn : Expert Unit Unit k D → ℝ),
      X.Valid A l hist wIn → (∀ j, j < l → hist j = fun _ => 0) → (∀ e, 0 < wIn e) →
      (l = D → X.x = fun _ => 0) ∧ (l < D → ¬ X.Consistent A.val pinH) := by
  induction X with
  | leaf x wOut =>
    intro l hist wIn hv hh _
    obtain ⟨hl, -, hmed⟩ := hv
    refine ⟨fun _ => ?_, fun hlt => absurd hl (by omega)⟩
    show x = fun _ => 0
    funext i
    have hm := hmed i
    have hfam : (fun j : Fin l => hist j i) = fun _ => (0 : ℝ) := by
      funext j
      rw [hh j j.2]
    rw [hfam] at hm
    exact median_zero (by omega) hm
  | node T y z child w x ih =>
    intro l hist wIn hv hh hpos
    obtain ⟨hl, hT, hw0, hprobe, -⟩ := hv
    refine ⟨fun h => absurd h (by omega), fun _ hcons => ?_⟩
    have hTpos : 0 < T := by
      rw [hT]
      split_ifs
      · exact hr₀
      · exact hr
    obtain ⟨hmin, hcv, -⟩ := hprobe ⟨0, hTpos⟩
    have hw : w ((⟨0, hTpos⟩ : Fin T) : ℕ) = wIn := hw0
    rw [hw] at hmin hcv
    rw [hval] at hmin
    have hy : y ⟨0, hTpos⟩ = fun _ => 0 :=
      minimizer_eq_zero hk l hist hh (fun e => (1 - A.c) * wIn e)
        (fun e => mul_pos (by linarith) (hpos e)) _ hmin
    have hh' : ∀ j, j < l + 1 → Function.update hist l (y ⟨0, hTpos⟩) j = fun _ => 0 := by
      intro j hj
      by_cases hjl : j = l
      · subst hjl
        rw [Function.update_self, hy]
      · rw [Function.update_of_ne hjl]
        exact hh j (by omega)
    obtain ⟨hx, hnc⟩ := ih ⟨0, hTpos⟩ (l + 1) _ _ hcv hh' (fun e => mul_pos hc0 (hpos e))
    obtain ⟨hlab, hcc⟩ := hcons ⟨0, hTpos⟩
    by_cases hlD : l + 1 = D
    · rw [hx hlD, hval] at hlab
      exact pinH_no_label _ hlab
    · exact hnc (by omega) hcc

end Scope

/-- **A feasible hypothesis with no consistent run.** One coordinate, one demand value `0`,
the hypothesis `x = 0` (`Scope.pinH`). No valid run of the arity-4 algorithm of
`price_search_k4_total`, from any initial path `hist₀`, is consistent with it. The correctness
half of `price_search_k4_total` therefore says nothing about this hypothesis, although the
price `0` meets its demands (`Scope.pinH_feasible`). -/
theorem no_consistent_run_k4 (hist₀ : ℕ → Unit → ℝ)
    (X : Exec Unit (Expert Unit Unit 4 (K4.depth K4_good (Fintype.card Unit))))
    (hX : X.Valid (K4.alg K4_good Unit Unit (fun _ => 0)) 0 hist₀ (fun _ => 1)) :
    ¬ X.Consistent (fun _ => 0) Scope.pinH := by
  have hD : 0 < K4.depth K4_good (Fintype.card Unit) :=
    depth_pos (K4.b_real K4_good) (by simp)
  have hr : 0 < (K4.alg K4_good Unit Unit (fun _ => 0)).r := by
    show 0 < K4.r
    norm_num [K4]
  have hr₀ : 0 < (K4.alg K4_good Unit Unit (fun _ => 0)).r₀ := by
    show 0 < K4.r₀ Unit Unit (K4.depth K4_good (Fintype.card Unit))
    unfold Consts.r₀
    exact lt_of_lt_of_le (by norm_num [K4]) (le_max_left _ _)
  exact (Scope.no_consistent_run_gen (by norm_num) hD (K4.alg K4_good Unit Unit (fun _ => 0))
    rfl (K4.params K4_good Unit Unit (fun _ => 0)).hc0
    (K4.params K4_good Unit Unit (fun _ => 0)).hc1 hr hr₀ X 0 hist₀ (fun _ => 1) hX
    (fun j hj => absurd hj (by omega)) (fun _ => one_pos)).2 hD

/-! ### Non-vacuity: hypotheses with open boxes -/

section Oracle

variable {ι V : Type*}

/-- Every coordinate that carries both slots has demands summing to less than zero: the
constraints `x i ≥ a₊`, `-x i ≥ a₋` leave an interval `a₊ ≤ x i ≤ -a₋` of positive length.
Coordinates with one slot or none are not restricted. -/
def Hyp.OpenBoxes (val : V → ℝ) (H : Hyp ι V) : Prop :=
  ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S → val (H.a (i, true)) + val (H.a (i, false)) < 0

open Classical in
/-- The truthful rule of a hypothesis: label `+` exactly when the `+` slot of the coordinate
belongs to the hypothesis and has maximum, nonnegative surplus. -/
noncomputable def Hyp.truthful (val : V → ℝ) (H : Hyp ι V) (x : ι → ℝ) : ι → Bool :=
  fun i => decide ((i, true) ∈ H.S ∧
    (∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x (i, true)) ∧
    0 ≤ H.surplus val x (i, true))

/-- **A truthful rule is consistent everywhere.** For a hypothesis with open boxes the labels
`H.truthful val x` are consistent with `H` at every point `x`. -/
theorem truthful_consistent (val : V → ℝ) (H : Hyp ι V) (hO : H.OpenBoxes val) (x : ι → ℝ) :
    H.ConsistentAt val x (H.truthful val x) := by
  rintro ⟨i, b⟩ hs hmax h0
  cases b with
  | true =>
    simp only [Hyp.truthful, decide_eq_true_eq]
    exact ⟨hs, hmax, h0⟩
  | false =>
    simp only [Hyp.truthful, decide_eq_false_iff_not]
    rintro ⟨hp, -, h0p⟩
    have hsum := hO i hp hs
    simp only [Hyp.surplus, sp, sgn] at h0 h0p
    norm_num at h0 h0p
    linarith

/-- **Open boxes are exactly the hypotheses with a consistent label at every point.** If some
two-sided coordinate has demands summing to at least zero, the point that centres every
two-sided coordinate and puts every one-sided slot at the largest half-sum has two opposite
slots of maximum nonnegative surplus. -/
theorem Hyp.openBoxes_iff (val : V → ℝ) (H : Hyp ι V) :
    H.OpenBoxes val ↔ ∀ x : ι → ℝ, ∃ z : ι → Bool, H.ConsistentAt val x z := by
  classical
  constructor
  · exact fun hO x => ⟨H.truthful val x, truthful_consistent val H hO x⟩
  · intro h i hp hm
    by_contra hcon
    rw [not_lt] at hcon
    let f : ι → ℝ := fun j => val (H.a (j, true)) + val (H.a (j, false))
    let I : Finset ι :=
      (H.S.filter (fun s => (s.1, true) ∈ H.S ∧ (s.1, false) ∈ H.S)).image Prod.fst
    have hI : ∀ j, j ∈ I ↔ (j, true) ∈ H.S ∧ (j, false) ∈ H.S := by
      intro j
      constructor
      · intro hj
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
        exact (Finset.mem_filter.1 hs).2
      · intro hj
        exact Finset.mem_image.2 ⟨(j, true), Finset.mem_filter.2 ⟨hj.1, hj⟩, rfl⟩
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I f ⟨i, (hI i).2 ⟨hp, hm⟩⟩
    obtain ⟨hp₀, hm₀⟩ := (hI i₀).1 hi₀
    have hc : 0 ≤ f i₀ / 2 := by
      have h1 : f i ≤ f i₀ := hmax i ((hI i).2 ⟨hp, hm⟩)
      have h2 : 0 ≤ f i := hcon
      linarith
    let x : ι → ℝ := fun j =>
      if (j, true) ∈ H.S then
        (if (j, false) ∈ H.S then (val (H.a (j, true)) - val (H.a (j, false))) / 2
          else val (H.a (j, true)) - f i₀ / 2)
      else f i₀ / 2 - val (H.a (j, false))
    obtain ⟨z, hz⟩ := h x
    have hle : ∀ s ∈ H.S, H.surplus val x s ≤ f i₀ / 2 := by
      rintro ⟨j, b⟩ hs
      cases b with
      | true =>
        have e : H.surplus val x (j, true) = val (H.a (j, true)) - x j := by
          simp [Hyp.surplus, sp, sgn]
        rw [e]
        by_cases h2 : (j, false) ∈ H.S
        · have hx : x j = (val (H.a (j, true)) - val (H.a (j, false))) / 2 := by
            simp only [x, ite_eq_left hs, ite_eq_left h2]
          have hf : f j ≤ f i₀ := hmax j ((hI j).2 ⟨hs, h2⟩)
          have hfj : f j = val (H.a (j, true)) + val (H.a (j, false)) := rfl
          rw [hx]
          linarith
        · have hx : x j = val (H.a (j, true)) - f i₀ / 2 := by
            simp only [x, ite_eq_left hs, ite_eq_right h2]
          rw [hx]
          linarith
      | false =>
        have e : H.surplus val x (j, false) = val (H.a (j, false)) + x j := by
          simp [Hyp.surplus, sp, sgn]
        rw [e]
        by_cases h1 : (j, true) ∈ H.S
        · have hx : x j = (val (H.a (j, true)) - val (H.a (j, false))) / 2 := by
            simp only [x, ite_eq_left h1, ite_eq_left hs]
          have hf : f j ≤ f i₀ := hmax j ((hI j).2 ⟨h1, hs⟩)
          have hfj : f j = val (H.a (j, true)) + val (H.a (j, false)) := rfl
          rw [hx]
          linarith
        · have hx : x j = f i₀ / 2 - val (H.a (j, false)) := by
            simp only [x, ite_eq_right h1]
          rw [hx]
          linarith
    have hx₀ : x i₀ = (val (H.a (i₀, true)) - val (H.a (i₀, false))) / 2 := by
      simp only [x, ite_eq_left hp₀, ite_eq_left hm₀]
    have hf₀ : f i₀ = val (H.a (i₀, true)) + val (H.a (i₀, false)) := rfl
    have e1 : H.surplus val x (i₀, true) = f i₀ / 2 := by
      have e : H.surplus val x (i₀, true) = val (H.a (i₀, true)) - x i₀ := by
        simp [Hyp.surplus, sp, sgn]
      rw [e, hx₀, hf₀]
      ring
    have e2 : H.surplus val x (i₀, false) = f i₀ / 2 := by
      have e : H.surplus val x (i₀, false) = val (H.a (i₀, false)) + x i₀ := by
        simp [Hyp.surplus, sp, sgn]
      rw [e, hx₀, hf₀]
      ring
    have a1 := hz (i₀, true) hp₀ (fun u hu => by rw [e1]; exact hle u hu) (by rw [e1]; exact hc)
    have a2 := hz (i₀, false) hm₀ (fun u hu => by rw [e2]; exact hle u hu) (by rw [e2]; exact hc)
    simp only at a1 a2
    rw [a1] at a2
    exact absurd a2 (by decide)

/-- A rule consistent with `H` at every point makes every run that takes its labels from the
rule consistent with `H`. -/
theorem consistent_of_labelsFrom {E : Type*} (val : V → ℝ) (H : Hyp ι V)
    (oracle : List ℕ → (ι → ℝ) → (ι → Bool))
    (h : ∀ pos x, H.ConsistentAt val x (oracle pos x)) (X : Exec ι E) :
    ∀ pos, X.LabelsFrom oracle pos → X.Consistent val H := by
  induction X with
  | leaf x wOut => intro _ _; trivial
  | node T y z child w x ih =>
    intro pos hL τ
    obtain ⟨hz, hc⟩ := hL τ
    exact ⟨by rw [hz]; exact h _ _, ih τ _ hc⟩

/-- Every strategy has a branch on which all answers satisfy `ok`, if `ok` can be met at every
query point. -/
theorem Strat.exists_reaches {α : Type*} (ok : (ι → ℝ) → (ι → Bool) → Prop)
    (hok : ∀ x, ∃ z, ok x z) (S : Strat ι α) : ∃ a, S.Reaches ok a := by
  induction S with
  | done a => exact ⟨a, .done a⟩
  | ask x next ih =>
    obtain ⟨z, hz⟩ := hok x
    obtain ⟨a, ha⟩ := ih z
    exact ⟨a, .ask hz ha⟩

end Oracle

section Main

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty ι] [Nonempty V]

/-- **`price_search_k4_total` applies to every hypothesis with open boxes.** For such a
hypothesis there is a valid arity-4 run consistent with it, and its returned prices meet all
demands of the hypothesis. The run takes its labels from the truthful rule. -/
theorem k4_nonvacuous (val : V → ℝ) (H : Hyp ι V) (hO : H.OpenBoxes val) (hist₀ : ℕ → ι → ℝ) :
    ∃ X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))),
      X.Valid (K4.alg K4_good ι V val) 0 hist₀ (fun _ => 1) ∧ X.Consistent val H ∧
      (∀ s ∈ H.S, val (H.a s) ≤ sp X.x s) := by
  obtain ⟨X, hv, hL⟩ := (price_search_k4_total val hist₀).1 (fun _ x => H.truthful val x)
  have hc := consistent_of_labelsFrom val H _ (fun _ x => truthful_consistent val H hO x) X [] hL
  exact ⟨X, hv, hc, ((price_search_k4_total val hist₀).2 X hv).1 H hc⟩

/-- **An infeasible hypothesis has no consistent run.** If the two demands on some coordinate
sum to more than zero, no valid arity-4 run is consistent with the hypothesis: by
`price_search_k4_total` its returned prices would meet both demands. -/
theorem no_consistent_run_of_sum_pos (val : V → ℝ) (H : Hyp ι V) (i : ι)
    (hp : (i, true) ∈ H.S) (hm : (i, false) ∈ H.S)
    (hsum : 0 < val (H.a (i, true)) + val (H.a (i, false))) (hist₀ : ℕ → ι → ℝ)
    (X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))))
    (hX : X.Valid (K4.alg K4_good ι V val) 0 hist₀ (fun _ => 1)) :
    ¬ X.Consistent val H :=
  fun hc => H.not_meets_of_sum_pos val i hp hm hsum X.x
    (((price_search_k4_total val hist₀).2 X hX).1 H hc)

/-- **`price_search_k4_approx_const_total` applies to every hypothesis with open boxes.** For
such a hypothesis there is a run with markets cleared up to the tolerance `2^-25` and `2 r₀`
root probes that is consistent with it, and its returned prices meet all demands. -/
theorem k4_approx_const_nonvacuous (val : V → ℝ) (H : Hyp ι V) (hO : H.OpenBoxes val)
    (hist₀ : ℕ → ι → ℝ) :
    ∃ X : Exec ι (Expert ι V 4 (K4.depth K4_good (Fintype.card ι))),
      X.ValidWith (approxMarket val (1 / 2 ^ 25))
          (K4.algRoot ι V val (2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι)))) 0 hist₀
          (fun _ => 1) ∧ X.Consistent val H ∧
      (∀ s ∈ H.S, val (H.a s) ≤ sp X.x s) := by
  obtain ⟨X, hv, hL⟩ :=
    (price_search_k4_approx_const_total val hist₀).1 (fun _ x => H.truthful val x)
  have hc := consistent_of_labelsFrom val H _ (fun _ x => truthful_consistent val H hO x) X [] hL
  exact ⟨X, hv, hc, ((price_search_k4_approx_const_total val hist₀).2 X hv).1 H hc⟩

/-- **`exists_strategy_k4` applies to every hypothesis with open boxes.** There is one decision
tree of height at most `2 r₀ (2N)^46` that has, for every hypothesis with open boxes, a branch
whose answers are consistent with the hypothesis, and the result of that branch meets all its
demands. -/
theorem strategy_nonvacuous (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * K4.r₀ ι V (K4.depth K4_good (Fintype.card ι))
        * (2 * Fintype.card ι) ^ 46 ∧
      ∀ H : Hyp ι V, H.OpenBoxes val →
        ∃ x, S.Reaches (fun p z => H.ConsistentAt val p z) x ∧
          ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hh, -, hc⟩ := exists_strategy_k4 (ι := ι) val hint
  refine ⟨S, hh, fun H hO => ?_⟩
  obtain ⟨x, hx⟩ := Strat.exists_reaches (fun p z => H.ConsistentAt val p z)
    (fun p => ⟨H.truthful val p, truthful_consistent val H hO p⟩) S
  exact ⟨x, hx, hc H x hx⟩

end Main

/-! ### A concrete instance: two coordinates, integer demands in `[-2, 2]` -/

namespace Scope

/-- The hypothesis `-1 ≤ x 0 ≤ 1`, `x 1 ≥ 2` with demands read through `intVal 2`
(the value `v : Fin 5` stands for the integer `v - 2`). The origin does not meet it. -/
def exH : Hyp (Fin 2) (Fin (2 * 2 + 1)) where
  S := {(0, true), (0, false), (1, true)}
  ne := ⟨(0, true), by simp⟩
  a := fun s => if s.1 = 0 then 1 else 4

/-- `exH` has open boxes: its only two-sided coordinate has demands `-1` and `-1`. -/
theorem exH_open : exH.OpenBoxes (intVal 2) := by
  intro i hp hm
  have hi : i = 0 := by simpa [exH] using hm
  subst hi
  norm_num [exH, intVal]

end Scope

/-- **A concrete run.** Two coordinates, integer demands in `[-2, 2]`: there is a valid arity-4
run from the origin that is consistent with `Scope.exH` and returns prices with
`-1 ≤ x 0 ≤ 1` and `2 ≤ x 1`. -/
theorem concrete_run :
    ∃ X : Exec (Fin 2)
        (Expert (Fin 2) (Fin (2 * 2 + 1)) 4 (K4.depth K4_good (Fintype.card (Fin 2)))),
      X.Valid (K4.alg K4_good (Fin 2) (Fin (2 * 2 + 1)) (intVal 2)) 0 (fun _ _ => 0)
        (fun _ => 1) ∧
      X.Consistent (intVal 2) Scope.exH ∧ -1 ≤ X.x 0 ∧ X.x 0 ≤ 1 ∧ 2 ≤ X.x 1 := by
  obtain ⟨X, hv, hc, hm⟩ := k4_nonvacuous (intVal 2) Scope.exH Scope.exH_open (fun _ _ => 0)
  refine ⟨X, hv, hc, ?_, ?_, ?_⟩
  · have := hm (0, true) (by simp [Scope.exH])
    simp [Scope.exH, intVal, sp, sgn] at this
    linarith
  · have := hm (0, false) (by simp [Scope.exH])
    simp [Scope.exH, intVal, sp, sgn] at this
    linarith
  · have := hm (1, true) (by simp [Scope.exH])
    simp [Scope.exH, intVal, sp, sgn] at this
    linarith

end SPLP
