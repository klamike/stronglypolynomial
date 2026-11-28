import SPLP.DescentScope

/-!
# The margin descent for the strict convention

`descent_meets_demands` (`SPLP/Descent.lean`) assumes labels consistent with margin `G` at
every step, also at points that already meet the demands; `descent_vacuous_boxH`
(`SPLP/DescentScope.lean`) shows that the hypothesis `0 ≤ x ≤ 1` cannot satisfy this. Here the
labels are constrained only while some demand is unmet (`Hyp.ConsistentAtMarginPos`).

* `descent_meets_demands_pos`: if the labels are consistent with margin `G ≥ 2 e₁` in the
  strict sense during the `n₁` coarse steps and `B₀ ≤ n₁ e₁` bounds the initial surpluses,
  some point among the first `n₁ + 1` meets every demand. Integrality is not needed.
* `descent_pos_later_le_one`: with `e₁ ≥ 1` and strict consistency at every step, from step
  `n₁ + e₁ - 1` on every surplus is at most `1`.
* `descent_pos_no_fixed_step`: no fixed step is guaranteed to meet the demands. With
  `n₁ = e₁ = 1`, `G = 2`, integer data and start at the origin, for every `n` there is a
  one-sided hypothesis (`x ≥ 0` or `x ≥ 1`) and labels consistent in the strict sense at every
  step such that the point at step `n` does not meet the demand. The conclusion of
  `descent_meets_demands` (all demands met from a known step on) is therefore false for the
  strict convention.
* `descent_pos_boxH_witness`: for `Scope.boxH`, where the original theorem is vacuous, the
  assumptions of the restatement can be met at every step.
-/

namespace SPLP

variable {ι V : Type*}

/-! ### Margin descent with the strict convention -/

/-- Consistency with margin `G` in the strict sense: when some surplus is positive, every slot
whose surplus is within `G` of all others carries its own sign as label. At a point that meets
every demand nothing is required. -/
def Hyp.ConsistentAtMarginPos (val : V → ℝ) (H : Hyp ι V) (G : ℝ) (x : ι → ℝ) (z : ι → Bool) :
    Prop :=
  ∀ s ∈ H.S, (∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x s + G) →
    (∃ u ∈ H.S, 0 < H.surplus val x u) → z s.1 = s.2

/-- The convention of `SPLP/Descent.lean` implies the strict one. -/
theorem Hyp.ConsistentAtMargin.pos {val : V → ℝ} {H : Hyp ι V} {G : ℝ} {x : ι → ℝ}
    {z : ι → Bool} (h : H.ConsistentAtMargin val G x z) : H.ConsistentAtMarginPos val G x z :=
  fun s hs hnear ⟨u, hu, hu0⟩ => h s hs hnear ⟨u, hu, hu0.le⟩

/-- Margin zero in the strict sense is `Hyp.ConsistentAtPos`. -/
theorem Hyp.consistentAtMarginPos_zero (val : V → ℝ) (H : Hyp ι V) (x : ι → ℝ) (z : ι → Bool) :
    H.ConsistentAtMarginPos val 0 x z ↔ H.ConsistentAtPos val x z := by
  constructor
  · intro h s hs hmax h0
    exact h s hs (fun u hu => by linarith [hmax u hu]) ⟨s, hs, h0⟩
  · rintro h s hs hmax ⟨u, hu, hu0⟩
    have hm : ∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x s := fun u hu => by
      have := hmax u hu; linarith
    exact h s hs hm (lt_of_lt_of_le hu0 (hm u hu))

/-- One descent step, strict convention: with step `e ≤ G / 2`, if some surplus is positive
then every surplus ends at least `e` below the previous maximum. -/
theorem descent_step_decrease_pos {val : V → ℝ} {H : Hyp ι V} {G e : ℝ} {p : ι → ℝ}
    {z : ι → Bool} (hcons : H.ConsistentAtMarginPos val G p z) (he0 : 0 ≤ e) (heG : 2 * e ≤ G)
    (hpos : ∃ u ∈ H.S, 0 < H.surplus val p u) {B : ℝ}
    (hB : ∀ s ∈ H.S, H.surplus val p s ≤ B) :
    ∀ s ∈ H.S, H.surplus val (descentStep e p z) s ≤ B - e := by
  intro s hs
  by_cases hnear : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s + G
  · rw [surplus_descentStep, ite_eq_left (hcons s hs hnear hpos)]
    linarith [hB s hs]
  · rw [not_forall] at hnear
    obtain ⟨u, hu⟩ := hnear
    rw [Classical.not_imp] at hu
    obtain ⟨huS, hlt⟩ := hu
    rw [not_le] at hlt
    have h1 := surplus_descentStep_le val H he0 p z s
    linarith [hB u huS]

/-- One descent step, strict convention, without assuming an unmet demand: the bound `B`
becomes `max (B - e) e`. -/
theorem descent_step_pos_max {val : V → ℝ} {H : Hyp ι V} {G e : ℝ} {p : ι → ℝ}
    {z : ι → Bool} (hcons : H.ConsistentAtMarginPos val G p z) (he0 : 0 ≤ e) (heG : 2 * e ≤ G)
    {B : ℝ} (hB : ∀ s ∈ H.S, H.surplus val p s ≤ B) :
    ∀ s ∈ H.S, H.surplus val (descentStep e p z) s ≤ max (B - e) e := by
  intro s hs
  by_cases hpos : ∃ u ∈ H.S, 0 < H.surplus val p u
  · exact (descent_step_decrease_pos hcons he0 heG hpos hB s hs).trans (le_max_left _ _)
  · have hneg : H.surplus val p s ≤ 0 := by
      by_contra hcon
      exact hpos ⟨s, hs, not_le.1 hcon⟩
    have h1 := surplus_descentStep_le val H he0 p z s
    exact le_trans (by linarith) (le_max_right _ _)

theorem descentRun_succ (e : ℕ → ℕ) (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (n : ℕ) :
    descentRun e z p₀ (n + 1) = descentStep (e n : ℝ) (descentRun e z p₀ n) (z n) := rfl

/-- **Margin descent, strict convention.** A coarse step `e₁ ≤ G / 2` and `n₁` coarse steps
with `B₀ ≤ n₁ e₁`, where `B₀` bounds every initial surplus. If the labels at the steps
`0, …, n₁ - 1` are consistent with margin `G` in the strict sense, then some point among the
first `n₁ + 1` points of the run meets every demand. No integrality is assumed. -/
theorem descent_meets_demands_pos {val : V → ℝ} {H : Hyp ι V} {G : ℝ} (n₁ e₁ : ℕ)
    (heG : 2 * (e₁ : ℝ) ≤ G) (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hcons : ∀ n, n < n₁ →
      H.ConsistentAtMarginPos val G (descentRun (twoPhase n₁ e₁) z p₀ n) (z n))
    {B₀ : ℝ} (hB₀ : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B₀) (hn₁ : B₀ ≤ n₁ * e₁) :
    ∃ n, n ≤ n₁ ∧ ∀ s ∈ H.S, H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n) s ≤ 0 := by
  have key : ∀ n, n ≤ n₁ →
      (∃ m, m ≤ n ∧ ∀ s ∈ H.S, H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ m) s ≤ 0) ∨
      ∀ s ∈ H.S, H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n) s ≤ B₀ - n * e₁ := by
    intro n
    induction n with
    | zero =>
      intro _
      right
      intro s hs
      have := hB₀ s hs
      show H.surplus val p₀ s ≤ B₀ - ((0 : ℕ) : ℝ) * e₁
      push_cast
      linarith
    | succ n ih =>
      intro hn
      rcases ih (Nat.le_of_succ_le hn) with ⟨m, hm, hmet⟩ | hb
      · exact Or.inl ⟨m, Nat.le_succ_of_le hm, hmet⟩
      · by_cases hpos : ∃ u ∈ H.S, 0 < H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n) u
        · right
          have he : twoPhase n₁ e₁ n = e₁ := by simp [twoPhase, Nat.lt_of_succ_le hn]
          have hstep := descent_step_decrease_pos (hcons n (Nat.lt_of_succ_le hn))
            (Nat.cast_nonneg e₁) heG hpos hb
          intro s hs
          have h1 := hstep s hs
          rw [descentRun_succ, he]
          push_cast
          linarith
        · left
          refine ⟨n, Nat.le_succ n, fun s hs => ?_⟩
          by_contra hcon
          exact hpos ⟨s, hs, not_le.1 hcon⟩
  rcases key n₁ le_rfl with h | h
  · obtain ⟨m, hm, hmet⟩ := h
    exact ⟨m, hm, hmet⟩
  · exact ⟨n₁, le_rfl, fun s hs => (h s hs).trans (by linarith)⟩

/-- **Margin descent, strict convention: later points.** With `1 ≤ e₁ ≤ G / 2`,
`B₀ ≤ n₁ e₁` and labels consistent with margin `G` in the strict sense at every step, from
step `n₁ + e₁ - 1` on every surplus is at most `1`. -/
theorem descent_pos_later_le_one {val : V → ℝ} {H : Hyp ι V} {G : ℝ} (n₁ e₁ : ℕ)
    (he₁ : 1 ≤ e₁) (heG : 2 * (e₁ : ℝ) ≤ G) (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hcons : ∀ n, H.ConsistentAtMarginPos val G (descentRun (twoPhase n₁ e₁) z p₀ n) (z n))
    {B₀ : ℝ} (hB₀ : ∀ s ∈ H.S, H.surplus val p₀ s ≤ B₀) (hn₁ : B₀ ≤ n₁ * e₁) :
    ∀ n, n₁ + (e₁ - 1) ≤ n →
      ∀ s ∈ H.S, H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n) s ≤ 1 := by
  have he1R : (1 : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast he₁
  -- coarse phase
  have phase1 : ∀ n, n ≤ n₁ → ∀ s ∈ H.S,
      H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n) s ≤ max (B₀ - n * e₁) e₁ := by
    intro n
    induction n with
    | zero =>
      intro _ s hs
      refine le_trans ?_ (le_max_left _ _)
      have := hB₀ s hs
      show H.surplus val p₀ s ≤ B₀ - ((0 : ℕ) : ℝ) * e₁
      push_cast
      linarith
    | succ n ih =>
      intro hn s hs
      have he : twoPhase n₁ e₁ n = e₁ := by simp [twoPhase, Nat.lt_of_succ_le hn]
      have h1 := descent_step_pos_max (hcons n) (Nat.cast_nonneg e₁) heG
        (ih (Nat.le_of_succ_le hn)) s hs
      rw [descentRun_succ, he]
      refine h1.trans (max_le ?_ (le_max_right _ _))
      rcases le_total (B₀ - (n : ℝ) * e₁) (e₁ : ℝ) with h | h
      · rw [max_eq_right h]
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left h]
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        push_cast
        ring
  have hstart : ∀ s ∈ H.S,
      H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ n₁) s ≤ (e₁ : ℝ) := by
    intro s hs
    refine (phase1 n₁ le_rfl s hs).trans (max_le ?_ le_rfl)
    linarith
  -- unit phase
  have phase2 : ∀ j : ℕ, ∀ s ∈ H.S,
      H.surplus val (descentRun (twoPhase n₁ e₁) z p₀ (n₁ + j)) s
        ≤ max ((e₁ : ℝ) - j) 1 := by
    intro j
    induction j with
    | zero =>
      intro s hs
      refine (hstart s hs).trans (le_trans (by push_cast; linarith) (le_max_left _ _))
    | succ j ih =>
      intro s hs
      have he : twoPhase n₁ e₁ (n₁ + j) = 1 := by simp [twoPhase]
      have hG1 : 2 * ((1 : ℕ) : ℝ) ≤ G := by push_cast; linarith
      have h1 := descent_step_pos_max (hcons (n₁ + j)) (Nat.cast_nonneg 1) hG1 ih s hs
      rw [← Nat.add_assoc, descentRun_succ, he]
      refine h1.trans (max_le ?_ (by push_cast; exact le_max_right _ _))
      rcases le_total ((e₁ : ℝ) - j) 1 with h | h
      · rw [max_eq_right h]
        exact le_trans (by push_cast; linarith) (le_max_right _ _)
      · rw [max_eq_left h]
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        push_cast
        ring
  intro n hn s hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hn)
  have hj : e₁ - 1 ≤ j := by omega
  have hjR : (e₁ : ℝ) - 1 ≤ (j : ℝ) := by
    have : e₁ ≤ j + 1 := by omega
    have : (e₁ : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast this
    linarith
  exact (phase2 j s hs).trans (max_le (by linarith) le_rfl)

/-! #### No fixed step is guaranteed -/

namespace Scope

/-- One coordinate and the single integer demand `x ≥ a`. -/
def geZ (a : ℤ) : Hyp Unit ℤ where
  S := {((), true)}
  ne := ⟨((), true), by simp⟩
  a := fun _ => a

theorem geZ_surplus (a : ℤ) (x : Unit → ℝ) :
    (geZ a).surplus (fun v : ℤ => (v : ℝ)) x ((), true) = a - x () := by
  simp [Hyp.surplus, sp, sgn, geZ]

theorem unitRun_succ (z : ℕ → Unit → Bool) (p₀ : Unit → ℝ) (n : ℕ) :
    descentRun (twoPhase 1 1) z p₀ (n + 1) ()
      = descentRun (twoPhase 1 1) z p₀ n () + sgn (z n ()) := by
  have he : twoPhase 1 1 n = 1 := by simp [twoPhase]
  rw [descentRun_succ, he]
  simp [descentStep]

/-- The labels `+` at even steps and `-` at odd steps. -/
def altLabels' : ℕ → Unit → Bool := fun n _ => decide (Even n)

theorem unitRun_altLabels (n : ℕ) :
    descentRun (twoPhase 1 1) altLabels (fun _ => (0 : ℝ)) n () = if Even n then 0 else -1 := by
  induction n with
  | zero => simp [descentRun]
  | succ n ih =>
    rw [unitRun_succ, ih]
    by_cases h : Even n
    · have h1 : ¬ Odd n := Nat.not_odd_iff_even.2 h
      have h2 : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.2 h
      simp [altLabels, h, h1, h2, sgn]
    · have h1 : Odd n := Nat.not_even_iff_odd.1 h
      have h2 : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact h
      simp [altLabels, h, h1, h2, sgn]

theorem unitRun_altLabels' (n : ℕ) :
    descentRun (twoPhase 1 1) altLabels' (fun _ => (0 : ℝ)) n () = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [descentRun]
  | succ n ih =>
    rw [unitRun_succ, ih]
    by_cases h : Even n
    · have h2 : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.2 h
      simp [altLabels', h, h2, sgn]
    · have h2 : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact h
      simp [altLabels', h, h2, sgn]

end Scope

open Scope in
/-- **No fixed step of the margin descent is guaranteed under the strict convention.** Take
`n₁ = e₁ = 1`, margin `G = 2`, one coordinate, start at the origin; the initial surplus of
either hypothesis below is an integer at most `B₀ = 1 = n₁ e₁`. For every step `n` there is a
one-sided hypothesis, `x ≥ 0` or `x ≥ 1`, and a label sequence consistent with it with margin
`2` in the strict sense at **every** step, such that the point at step `n` does not meet the
demand. So the conclusion of `descent_meets_demands` fails for the strict convention at every
step. -/
theorem descent_pos_no_fixed_step (n : ℕ) :
    ∃ (a : ℤ) (z : ℕ → Unit → Bool), (a = 0 ∨ a = 1) ∧
      (∀ m, (geZ a).ConsistentAtMarginPos (fun v : ℤ => (v : ℝ)) 2
        (descentRun (twoPhase 1 1) z (fun _ => 0) m) (z m)) ∧
      0 < (geZ a).surplus (fun v : ℤ => (v : ℝ))
        (descentRun (twoPhase 1 1) z (fun _ => 0) n) ((), true) := by
  by_cases hn : Even n
  · -- `x ≥ 1`: the run is `0, 1, 0, 1, …`
    refine ⟨1, altLabels', Or.inr rfl, fun m s hs _ hpos => ?_, ?_⟩
    · have hs' : s = ((), true) := by simpa [geZ] using hs
      subst hs'
      obtain ⟨u, hu, hu0⟩ := hpos
      have hu' : u = ((), true) := by simpa [geZ] using hu
      subst hu'
      rw [geZ_surplus, unitRun_altLabels'] at hu0
      by_cases h : Even m
      · simp [altLabels', h]
      · rw [ite_eq_right h] at hu0
        exact absurd hu0 (by norm_num)
    · rw [geZ_surplus, unitRun_altLabels', ite_eq_left hn]
      norm_num
  · -- `x ≥ 0`: the run is `0, -1, 0, -1, …`
    refine ⟨0, altLabels, Or.inl rfl, fun m s hs _ hpos => ?_, ?_⟩
    · have hs' : s = ((), true) := by simpa [geZ] using hs
      subst hs'
      obtain ⟨u, hu, hu0⟩ := hpos
      have hu' : u = ((), true) := by simpa [geZ] using hu
      subst hu'
      rw [geZ_surplus, unitRun_altLabels] at hu0
      by_cases h : Even m
      · rw [ite_eq_left h] at hu0
        exact absurd hu0 (by norm_num)
      · simp [altLabels, Nat.not_even_iff_odd.1 h]
    · rw [geZ_surplus, unitRun_altLabels, ite_eq_right hn]
      norm_num

/-! #### The strict assumptions can be met for `boxH` -/

namespace Scope

/-- The labels `+` at step `0` and at odd steps, `-` at the other steps. -/
def boxLabels : ℕ → Unit → Bool := fun n _ => decide (n = 0 ∨ Odd n)

theorem unitRun_boxLabels (n : ℕ) :
    descentRun (twoPhase 1 1) boxLabels (fun _ => (-1 : ℝ)) n ()
      = if n = 0 then -1 else if Odd n then 0 else 1 := by
  induction n with
  | zero => simp [descentRun]
  | succ n ih =>
    rw [unitRun_succ, ih]
    by_cases h0 : n = 0
    · subst h0
      simp [boxLabels, sgn]
    · by_cases h : Odd n
      · have h2 : ¬ Odd (n + 1) := by
          rw [Nat.odd_add_one]
          exact not_not.2 h
        simp [boxLabels, h0, h, h2, sgn]
      · have h2 : Odd (n + 1) := by
          rw [Nat.odd_add_one]
          exact h
        simp [boxLabels, h0, h, h2, sgn]

end Scope

open Scope in
/-- **The strict assumptions can be met where the original theorem is vacuous.** For the
hypothesis `0 ≤ x ≤ 1` (`Scope.boxH`), with `n₁ = e₁ = 1`, margin `G = 2` and start at `-1`
(initial surpluses `1` and `-2`, so `B₀ = 1 = n₁ e₁`), the labels `Scope.boxLabels` are
consistent with margin `2` in the strict sense at every step, and the run is
`-1, 0, 1, 0, 1, …`: every point from step `1` on meets both demands. -/
theorem descent_pos_boxH_witness :
    (∀ n, boxH.ConsistentAtMarginPos (fun v : ℤ => (v : ℝ)) 2
      (descentRun (twoPhase 1 1) boxLabels (fun _ => -1) n) (boxLabels n)) ∧
    ∀ n, 1 ≤ n → ∀ s ∈ boxH.S, boxH.surplus (fun v : ℤ => (v : ℝ))
      (descentRun (twoPhase 1 1) boxLabels (fun _ => -1) n) s ≤ 0 := by
  have hmet : ∀ n, 1 ≤ n → ∀ s ∈ boxH.S, boxH.surplus (fun v : ℤ => (v : ℝ))
      (descentRun (twoPhase 1 1) boxLabels (fun _ => -1) n) s ≤ 0 := by
    intro n hn s hs
    have hn0 : n ≠ 0 := by omega
    have hx := unitRun_boxLabels n
    rw [ite_eq_right hn0] at hx
    rcases boxH_mem s hs with rfl | rfl
    · rw [boxH_surplus_true, hx]
      split_ifs <;> norm_num
    · rw [boxH_surplus_false, hx]
      split_ifs <;> norm_num
  refine ⟨fun n s hs hnear hpos => ?_, hmet⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hx : descentRun (twoPhase 1 1) boxLabels (fun _ => (-1 : ℝ)) 0 () = -1 := rfl
    rcases boxH_mem s hs with rfl | rfl
    · simp [boxLabels]
    · have h1 := hnear ((), true) (by simp [boxH])
      rw [boxH_surplus_true, boxH_surplus_false, hx] at h1
      norm_num at h1
  · obtain ⟨u, hu, hu0⟩ := hpos
    exact absurd (hmet n (by omega) u hu) (not_le.2 hu0)

end SPLP
