import Mathlib
import SPLP.LineChild
import SPLP.HybridSearch

/-!
# Steps of geometric sizes in the label directions do not give rank 2 (two coordinates)

The "geometric lockstep" child asks a label at the current point and moves every coordinate
by `2 ^ k` half steps in the direction of its label, for `k = K, K - 1, …, 0`, then asks one
more label at the point reached (`K + 2` queries).

* `geoWalk`, `geoChild`: the child. `geoChild_height`: it has height `K + 2`.
* `Strat.exists_reaches_of_map_eq`: a branch of a tree is a branch of every tree with the same
  queries (the same tree once the results are forgotten).
* `FeedbackRank.not_reaches_of_pair`: a child with the rank-2 guarantee at `y` refutes every
  hypothesis that has both slots of one coordinate among its two largest at `y`, with positive
  surplus. No feedback vector is right on both.
* `geoChild_reaches`: let `H` be a hypothesis on two coordinates `i ≠ j` whose surpluses at
  `y` are `t + 1` on `(i, b)`, `t` on `(j, +)` and on `(j, -)`, and less than `t` on
  `(i, ¬b)`. Then for every `K` a branch of `geoChild K y` agrees with `H`: the label
  `(b, -)` at `y`, then `(¬b, +)` at the `K` points `y + 2^(k-1) (±e_i - e_j)`, then `(b, +)`
  at the last point. The slot `(j, +)`, labelled wrongly at `y`, rises while the top slot
  falls, and stays on top until the last point, where the two tie.
* `geo_not_rank_two_val`: so for `t > 0` no strategy with the queries of `geoChild K y`,
  whatever it returns, has the rank-2 guarantee at `y`.
* `geo_not_rank_two`: **integer demands in `[-R, R]`, `R ≥ 2`, two coordinates.** At every
  proposal with integer coordinates in `[-R, R]` other than the four corners of the box, and
  for every `K`, no strategy with the queries of the geometric lockstep child has the rank-2
  feedback guarantee. `geoChild_not_rank_two`: in particular the child itself has not.
  For `R = 2` these are 21 of the 25 proposals. Nothing is proved about the four corners.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

variable {ι V : Type*}

/-- The geometric walk: ask at `p` and move every coordinate by `2 ^ k` half steps in the
direction of its label, for `k` down to `0`; then ask one more label and return the point
reached with that label. `geoWalk k` makes `k` moves and asks `k + 1` labels. -/
noncomputable def geoWalk : ℕ → (ι → ℝ) → Strat ι ((ι → ℝ) × (ι → Bool))
  | 0, p => .ask p (fun z => .done (p, z))
  | k + 1, p => .ask p (fun z => geoWalk k (fun l => p l + 2 ^ k / 2 * sgn (z l)))

/-- **The geometric lockstep child**: moves of `2 ^ K, …, 2, 1` half steps from the proposal
`y`, each in the direction of the labels at the current point, then one label. -/
noncomputable def geoChild (K : ℕ) (y : ι → ℝ) : Strat ι ((ι → ℝ) × (ι → Bool)) :=
  geoWalk (K + 1) y

theorem geoWalk_height [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (p : ι → ℝ), (geoWalk k p).height = k + 1 := by
  intro k
  induction k with
  | zero => intro p; simp [geoWalk, Strat.height]
  | succ k ih =>
    intro p
    rw [geoWalk]
    simp only [Strat.height, ih]
    rw [Finset.sup_const Finset.univ_nonempty]

/-- The geometric lockstep child asks `K + 2` labels on every branch. -/
theorem geoChild_height [Fintype ι] [DecidableEq ι] (K : ℕ) (y : ι → ℝ) :
    (geoChild K y).height = K + 2 :=
  geoWalk_height (K + 1) y

/-- A branch of a tree is a branch of every tree with the same queries: if `C'` and `C` are
the same tree once the results are forgotten, and some branch of `C` has all its answers in
`ok`, so has some branch of `C'`. -/
theorem Strat.exists_reaches_of_map_eq {α β : Type*} {ok : (ι → ℝ) → (ι → Bool) → Prop}
    {C : Strat ι α} {a : α} (h : C.Reaches ok a) :
    ∀ C' : Strat ι β, C'.map (fun _ => ()) = C.map (fun _ => ()) → ∃ b, C'.Reaches ok b := by
  induction h with
  | done a =>
    intro C' hC'
    cases C' with
    | done b => exact ⟨b, .done b⟩
    | ask x next => simp [Strat.map, Strat.bind] at hC'
  | @ask x next z a hok rest ih =>
    intro C' hC'
    cases C' with
    | done b => simp [Strat.map, Strat.bind] at hC'
    | ask x' next' =>
      simp only [Strat.map, Strat.bind, Strat.ask.injEq] at hC'
      obtain ⟨hx, hn⟩ := hC'
      obtain ⟨b, hb⟩ := ih (next' z) (congrFun hn z)
      exact ⟨b, .ask (hx ▸ hok) hb⟩

/-- **A rank-2 child refutes a hypothesis with both slots of a coordinate among its two
largest.** If `C` has the rank-2 guarantee at `y`, and the slots `(j, +)` and `(j, -)` of `H`
have positive surplus at `y` and only the slot `s₀` of `H` can have a larger surplus than
either, then `H` is infeasible and no branch of `C` agrees with `H`. -/
theorem FeedbackRank.not_reaches_of_pair (val : V → ℝ)
    (C : Strat ι ((ι → ℝ) × (ι → Bool))) (y : ι → ℝ) (hC : FeedbackRank val 2 C y)
    (H : Hyp ι V) (j : ι) (s₀ : Slot ι) (ht : (j, true) ∈ H.S) (hf : (j, false) ∈ H.S)
    (hpt : 0 < H.surplus val y (j, true)) (hpf : 0 < H.surplus val y (j, false))
    (hat : ∀ u ∈ H.S, H.surplus val y (j, true) < H.surplus val y u → u = s₀)
    (haf : ∀ u ∈ H.S, H.surplus val y (j, false) < H.surplus val y u → u = s₀) :
    ∀ xz, ¬ C.Reaches (fun p z => H.ConsistentAtPos val p z) xz := by
  classical
  intro xz hreach
  have hinf : ¬ H.Feasible val := by
    intro hfe
    have h := hfe j ht hf
    simp only [Hyp.surplus, sp, sgn] at hpt hpf
    norm_num at hpt hpf
    linarith
  have hcard : ∀ s : Slot ι, (∀ u ∈ H.S, H.surplus val y s < H.surplus val y u → u = s₀) →
      (H.S.filter (fun u => H.surplus val y s < H.surplus val y u)).card < 2 := by
    intro s hs
    have hsub : H.S.filter (fun u => H.surplus val y s < H.surplus val y u) ⊆ {s₀} := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_singleton.2 (hs u hu1 hu2)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have t := hC H hinf xz hreach (j, true) ht hpt (hcard _ hat)
  have f := hC H hinf xz hreach (j, false) hf hpf (hcard _ haf)
  simp only at t f
  rw [t] at f
  exact absurd f (by decide)

/-! ### The branch of the geometric walk -/

/-- The direction `sgn b · e_i - e_j` on two coordinates (`-1` on every coordinate but `i`). -/
noncomputable def geoDir (i : Fin 2) (b : Bool) : Fin 2 → ℝ := fun l => if l = i then sgn b else -1

theorem fin_two_eq_or {i j : Fin 2} (hij : i ≠ j) (l : Fin 2) : l = i ∨ l = j := by
  revert i j l
  decide

section Branch

variable (val : V → ℝ) (H : Hyp (Fin 2) V) (y : Fin 2 → ℝ) (i j : Fin 2) (b : Bool) (t : ℝ)

theorem geo_surplus_top (hi : H.surplus val y (i, b) = t + 1) (δ : ℝ) :
    H.surplus val (fun l => y l + δ * geoDir i b l) (i, b) = t + 1 - δ := by
  simp only [Hyp.surplus, sp, geoDir] at hi ⊢
  cases b <;> simp [sgn] at hi ⊢ <;> linarith

theorem geo_surplus_opp (δ : ℝ) :
    H.surplus val (fun l => y l + δ * geoDir i b l) (i, !b)
      = H.surplus val y (i, !b) + δ := by
  simp only [Hyp.surplus, sp, geoDir]
  cases b <;> simp [sgn] <;> ring

theorem geo_surplus_true (hij : i ≠ j) (hjt : H.surplus val y (j, true) = t) (δ : ℝ) :
    H.surplus val (fun l => y l + δ * geoDir i b l) (j, true) = t + δ := by
  simp only [Hyp.surplus, sp, geoDir] at hjt ⊢
  simp [sgn, hij.symm] at hjt ⊢
  linarith

theorem geo_surplus_false (hij : i ≠ j) (hjf : H.surplus val y (j, false) = t) (δ : ℝ) :
    H.surplus val (fun l => y l + δ * geoDir i b l) (j, false) = t - δ := by
  simp only [Hyp.surplus, sp, geoDir] at hjf ⊢
  simp [sgn, hij.symm] at hjf ⊢
  linarith

/-- The labels `(¬b, +)` agree with `H` at the points `y + δ (±e_i - e_j)` with `δ > 1/2`. -/
theorem geo_cons_mid (hij : i ≠ j) (hi : H.surplus val y (i, b) = t + 1)
    (hjt : H.surplus val y (j, true) = t) (hjf : H.surplus val y (j, false) = t)
    (mjt : (j, true) ∈ H.S) (δ : ℝ) (hδ : 1 / 2 < δ) :
    H.ConsistentAtPos val (fun l => y l + δ * geoDir i b l)
      (fun l => if l = i then !b else true) := by
  refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
  rintro ⟨l, c⟩ - hne
  refine ⟨(j, true), mjt, ?_⟩
  rw [geo_surplus_true val H y i j b t hij hjt]
  rcases fin_two_eq_or hij l with rfl | rfl
  · have hc : c = b := by
      cases b <;> cases c <;> simp at hne ⊢
    subst hc
    rw [geo_surplus_top val H y l c t hi]
    linarith
  · have hc : c = false := by
      cases c <;> simp [hij.symm] at hne ⊢
    subst hc
    rw [geo_surplus_false val H y i l b t hij hjf]
    linarith

/-- The labels `(b, +)` agree with `H` at the point `y + (1/2) (±e_i - e_j)`. -/
theorem geo_cons_last (hij : i ≠ j) (hjt : H.surplus val y (j, true) = t)
    (hjf : H.surplus val y (j, false) = t) (hlow : H.surplus val y (i, !b) < t)
    (mjt : (j, true) ∈ H.S) (δ : ℝ) (hδ : 0 < δ) :
    H.ConsistentAtPos val (fun l => y l + δ * geoDir i b l)
      (fun l => if l = i then b else true) := by
  refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
  rintro ⟨l, c⟩ - hne
  refine ⟨(j, true), mjt, ?_⟩
  rw [geo_surplus_true val H y i j b t hij hjt]
  rcases fin_two_eq_or hij l with rfl | rfl
  · have hc : c = !b := by
      cases b <;> cases c <;> simp at hne ⊢
    subst hc
    rw [geo_surplus_opp val H y l b]
    linarith
  · have hc : c = false := by
      cases c <;> simp [hij.symm] at hne ⊢
    subst hc
    rw [geo_surplus_false val H y i l b t hij hjf]
    linarith

/-- The labels `(b, -)` agree with `H` at `y`. -/
theorem geo_cons_first (hij : i ≠ j) (hi : H.surplus val y (i, b) = t + 1)
    (hjt : H.surplus val y (j, true) = t) (hlow : H.surplus val y (i, !b) < t)
    (mi : (i, b) ∈ H.S) :
    H.ConsistentAtPos val y (fun l => if l = i then b else false) := by
  refine Hyp.consistentAtPos_of_dominated _ _ _ _ ?_
  rintro ⟨l, c⟩ - hne
  refine ⟨(i, b), mi, ?_⟩
  rw [hi]
  rcases fin_two_eq_or hij l with rfl | rfl
  · have hc : c = !b := by
      cases b <;> cases c <;> simp at hne ⊢
    subst hc
    linarith
  · have hc : c = true := by
      cases c <;> simp [hij.symm] at hne ⊢
    subst hc
    rw [hjt]
    linarith

/-- From the point `y + 2^(k-1) (±e_i - e_j)` the geometric walk with `k` moves left has a
branch that agrees with `H` and ends at `y + (1/2) (±e_i - e_j)` with the label `(b, +)`. -/
theorem geoWalk_reaches (hij : i ≠ j) (hi : H.surplus val y (i, b) = t + 1)
    (hjt : H.surplus val y (j, true) = t) (hjf : H.surplus val y (j, false) = t)
    (hlow : H.surplus val y (i, !b) < t) (mjt : (j, true) ∈ H.S) :
    ∀ k : ℕ, (geoWalk k (fun l => y l + 2 ^ k / 2 * geoDir i b l)).Reaches
      (fun p z => H.ConsistentAtPos val p z)
      (fun l => y l + 2 ^ 0 / 2 * geoDir i b l, fun l => if l = i then b else true) := by
  intro k
  induction k with
  | zero =>
    rw [geoWalk]
    exact .ask (geo_cons_last val H y i j b t hij hjt hjf hlow mjt _ (by norm_num)) (.done _)
  | succ k ih =>
    rw [geoWalk]
    have hδ : (1 / 2 : ℝ) < 2 ^ (k + 1) / 2 := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    refine .ask (geo_cons_mid val H y i j b t hij hi hjt hjf mjt _ hδ) ?_
    have e : (fun l => (y l + 2 ^ (k + 1) / 2 * geoDir i b l)
        + 2 ^ k / 2 * sgn (if l = i then !b else true))
        = (fun l => y l + 2 ^ k / 2 * geoDir i b l) := by
      funext l
      by_cases hl : l = i
      · cases b <;> simp [geoDir, sgn, hl, pow_succ] <;> ring
      · simp [geoDir, sgn, hl, pow_succ]
        ring
    rw [e]
    exact ih

/-- **A branch of the geometric lockstep child that agrees with `H`**, for every `K`. -/
theorem geoChild_reaches (hij : i ≠ j) (hi : H.surplus val y (i, b) = t + 1)
    (hjt : H.surplus val y (j, true) = t) (hjf : H.surplus val y (j, false) = t)
    (hlow : H.surplus val y (i, !b) < t) (mi : (i, b) ∈ H.S) (mjt : (j, true) ∈ H.S)
    (K : ℕ) :
    (geoChild K y).Reaches (fun p z => H.ConsistentAtPos val p z)
      (fun l => y l + 2 ^ 0 / 2 * geoDir i b l, fun l => if l = i then b else true) := by
  unfold geoChild
  rw [geoWalk]
  refine .ask (geo_cons_first val H y i j b t hij hi hjt hlow mi) ?_
  have e : (fun l => y l + 2 ^ K / 2 * sgn (if l = i then b else false))
      = (fun l => y l + 2 ^ K / 2 * geoDir i b l) := by
    funext l
    by_cases hl : l = i
    · simp [geoDir, hl]
    · simp [geoDir, sgn, hl]
  rw [e]
  exact geoWalk_reaches val H y i j b t hij hi hjt hjf hlow mjt K

/-- **Geometric steps do not give rank 2, general valuation.** Two coordinates `i ≠ j`. Let
the surpluses of `H` at `y` be `t + 1` on `(i, b)`, `t > 0` on `(j, +)` and on `(j, -)`, and
less than `t` on `(i, ¬b)`. Then for every `K`, no strategy `C` with the queries of the
geometric lockstep child `geoChild K y` (the same tree once results are forgotten) has the
rank-2 feedback guarantee at `y`. -/
theorem geo_not_rank_two_val (hij : i ≠ j) (ht : 0 < t)
    (hi : H.surplus val y (i, b) = t + 1)
    (hjt : H.surplus val y (j, true) = t) (hjf : H.surplus val y (j, false) = t)
    (hlow : H.surplus val y (i, !b) < t) (mi : (i, b) ∈ H.S) (mjt : (j, true) ∈ H.S)
    (mjf : (j, false) ∈ H.S) (K : ℕ) (C : Strat (Fin 2) ((Fin 2 → ℝ) × (Fin 2 → Bool)))
    (hq : C.map (fun _ => ()) = (geoChild K y).map (fun _ => ())) :
    ¬ FeedbackRank val 2 C y := by
  intro hC
  obtain ⟨xz, hxz⟩ := Strat.exists_reaches_of_map_eq
    (geoChild_reaches val H y i j b t hij hi hjt hjf hlow mi mjt K) C hq
  have habove : ∀ u ∈ H.S, t < H.surplus val y u → u = (i, b) := by
    rintro ⟨l, c⟩ - hu
    rcases fin_two_eq_or hij l with rfl | rfl
    · by_cases hc : c = b
      · rw [hc]
      · have hc' : c = !b := by cases b <;> cases c <;> simp at hc ⊢
        rw [hc'] at hu
        linarith
    · cases c
      · rw [hjf] at hu
        exact absurd hu (lt_irrefl _)
      · rw [hjt] at hu
        exact absurd hu (lt_irrefl _)
  exact FeedbackRank.not_reaches_of_pair val C y hC H j (i, b) mjt mjf (hjt ▸ ht) (hjf ▸ ht)
    (fun u hu h => habove u hu (hjt ▸ h)) (fun u hu h => habove u hu (hjf ▸ h)) xz hxz

end Branch

/-! ### Integer demands -/

theorem intVal_clipFin_of_mem (R : ℕ) (m : ℤ) (h1 : -(R : ℤ) ≤ m) (h2 : m ≤ R) :
    intVal R (clipFin R m) = m := by
  rw [intVal_clipFin]
  have h1' : -(R : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2
  rw [min_eq_left h2', max_eq_left h1']

/-- The hypothesis used at the proposal `n`: demands `n_i + 2` (or `2 - n_i`) on the slot
`(i, b)`, `-R` on `(i, ¬b)`, `n_j + 1` on `(j, +)` and `1 - n_j` on `(j, -)`. -/
def geoHyp (R : ℕ) (n : Fin 2 → ℤ) (i : Fin 2) (b : Bool) : Hyp (Fin 2) (Fin (2 * R + 1)) where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => clipFin R
    (if s.1 = i then (if s.2 = b then (if b then n i + 2 else 2 - n i) else -(R : ℤ))
      else (if s.2 then n s.1 + 1 else 1 - n s.1))

/-- **Geometric steps do not give rank 2, with the coordinates named.** -/
theorem geo_not_rank_two_of (R : ℕ) (hR : 2 ≤ R) (n : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j)
    (hi : |n i| ≤ R) (hj : |n j| < R) (K : ℕ)
    (C : Strat (Fin 2) ((Fin 2 → ℝ) × (Fin 2 → Bool)))
    (hq : C.map (fun _ => ()) = (geoChild K (fun l => (n l : ℝ))).map (fun _ => ())) :
    ¬ FeedbackRank (intVal R) 2 C (fun l => (n l : ℝ)) := by
  obtain ⟨hi1, hi2⟩ := abs_le.1 hi
  obtain ⟨hj1, hj2⟩ := abs_lt.1 hj
  have hR' : (2 : ℤ) ≤ R := by exact_mod_cast hR
  by_cases hs : n i ≤ 0
  · -- the top slot is `(i, +)`
    refine geo_not_rank_two_val (intVal R) (geoHyp R n i true) _ i j true 1 hij one_pos
      ?_ ?_ ?_ ?_ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) K C hq
    · simp only [Hyp.surplus, sp, sgn, geoHyp, ite_true]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      push_cast
      ring
    · simp only [Hyp.surplus, sp, sgn, geoHyp, hij.symm, ite_false, ite_true]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      push_cast
      ring
    · simp only [Hyp.surplus, sp, sgn, geoHyp, hij.symm, ite_false]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      simp
    · simp only [Hyp.surplus, sp, sgn, geoHyp, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [intVal_clipFin_of_mem R _ (by simp) (by omega)]
      have : (n i : ℝ) ≤ 0 := by exact_mod_cast hs
      simp
      have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
  · -- the top slot is `(i, -)`
    have hs' : 1 ≤ n i := by omega
    refine geo_not_rank_two_val (intVal R) (geoHyp R n i false) _ i j false 1 hij one_pos
      ?_ ?_ ?_ ?_ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) K C hq
    · simp only [Hyp.surplus, sp, sgn, geoHyp, ite_true, Bool.false_eq_true, ite_false]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      push_cast
      ring
    · simp only [Hyp.surplus, sp, sgn, geoHyp, hij.symm, ite_false, ite_true]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      push_cast
      ring
    · simp only [Hyp.surplus, sp, sgn, geoHyp, hij.symm, ite_false]
      rw [intVal_clipFin_of_mem R _ (by omega) (by omega)]
      simp
    · simp only [Hyp.surplus, sp, sgn, geoHyp, ite_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ite_false]
      rw [intVal_clipFin_of_mem R _ (by simp) (by omega)]
      have : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hs'
      simp
      have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith

/-- **Steps of geometric sizes in the label directions do not give rank 2.** Integer demands
in `[-R, R]` with `R ≥ 2`, two coordinates. Let the proposal `n` have integer coordinates in
`[-R, R]` and not be a corner of the box (some coordinate has `|n_j| < R`). Then for every
`K`, no strategy with the queries of the geometric lockstep child `geoChild K n` (the same
tree once the results are forgotten; the results may depend on the whole branch) has the
rank-2 feedback guarantee at `n`. -/
theorem geo_not_rank_two (R : ℕ) (hR : 2 ≤ R) (n : Fin 2 → ℤ) (hbox : ∀ l, |n l| ≤ R)
    (hcorner : ∃ j, |n j| < R) (K : ℕ) (C : Strat (Fin 2) ((Fin 2 → ℝ) × (Fin 2 → Bool)))
    (hq : C.map (fun _ => ()) = (geoChild K (fun l => (n l : ℝ))).map (fun _ => ())) :
    ¬ FeedbackRank (intVal R) 2 C (fun l => (n l : ℝ)) := by
  obtain ⟨j, hj⟩ := hcorner
  have hne : ∃ i : Fin 2, i ≠ j := by
    clear hj
    revert j
    decide
  obtain ⟨i, hij⟩ := hne
  exact geo_not_rank_two_of R hR n i j hij (hbox i) hj K C hq

/-- In particular the geometric lockstep child itself has not the rank-2 guarantee, at every
integer proposal of the box other than its four corners, for every `K`. -/
theorem geoChild_not_rank_two (R : ℕ) (hR : 2 ≤ R) (n : Fin 2 → ℤ) (hbox : ∀ l, |n l| ≤ R)
    (hcorner : ∃ j, |n j| < R) (K : ℕ) :
    ¬ FeedbackRank (intVal R) 2 (geoChild K (fun l => (n l : ℝ))) (fun l => (n l : ℝ)) :=
  geo_not_rank_two R hR n hbox hcorner K _ rfl

/-- The same for every output rule computed from the child's final point and label. -/
theorem geoChild_map_not_rank_two (R : ℕ) (hR : 2 ≤ R) (n : Fin 2 → ℤ)
    (hbox : ∀ l, |n l| ≤ R) (hcorner : ∃ j, |n j| < R) (K : ℕ)
    (f : (Fin 2 → ℝ) × (Fin 2 → Bool) → (Fin 2 → ℝ) × (Fin 2 → Bool)) :
    ¬ FeedbackRank (intVal R) 2 ((geoChild K (fun l => (n l : ℝ))).map f)
      (fun l => (n l : ℝ)) := by
  refine geo_not_rank_two R hR n hbox hcorner K _ ?_
  generalize geoChild K (fun l => (n l : ℝ)) = T
  induction T with
  | done a => rfl
  | ask x next ih =>
    simp only [Strat.map, Strat.bind, Strat.ask.injEq, true_and] at ih ⊢
    funext z
    exact ih z

/-- The proposals covered for `R = 2`: all 25 integer points of the box but the 4 corners. -/
theorem geo_proposals_card :
    ((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
      (fun n => |n.1| < 2 ∨ |n.2| < 2)).card = 21 := by
  decide

end SPLP
