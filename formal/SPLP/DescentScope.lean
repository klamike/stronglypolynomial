import SPLP.Summary
import SPLP.Strict

/-!
# Scope of the descent theorems, and the lockstep walk for the strict convention

`lockstep_2R` (`SPLP/Summary.lean`) and `descent_meets_demands` (`SPLP/Descent.lean`) assume
labels that are consistent at **every** step of a run that never stops moving, in the
convention that constrains labels also when the maximum surplus is zero. This file records
what that assumption excludes and proves what holds for the lockstep walk when labels are
constrained only while some demand is unmet (`Hyp.ConsistentAtPos`). The margin descent with
the strict convention is in `SPLP/DescentScopeMargin.lean`.

## The original hypotheses cannot be met

* `lockstep_2R_vacuous_of_pin`: for a hypothesis with two demands on one coordinate summing to
  zero, no label sequence satisfies the assumption of `lockstep_2R`.
* `descent_vacuous_boxH`: for the feasible hypothesis `0 ≤ x ≤ 1` on one coordinate
  (`Scope.boxH`), no label sequence satisfies the assumptions of `descent_meets_demands`.

## Lockstep with the strict convention

* `lockstep_2R_pos`: if the labels are consistent in the strict sense at the steps
  `0, …, 2R - 1`, the point reached after exactly `2R` steps meets every demand
  (`lockstep_2R_pos_exists`: so some point among the first `2R + 1` does).
* `lockstep_2R_pos_later`: with strict consistency at every step, every point with an even
  index `n ≥ 2R` meets every demand, and at every point with index `n ≥ 2R` every surplus is at
  most `1/2`.
* `lockstep_pos_later_fails`: this cannot be improved to all later points, also for a
  one-sided hypothesis. For one coordinate and the single demand `x ≥ 0` there are labels,
  consistent in the strict sense at every step, for which no point with an odd index meets the
  demand.
* `lockstep_pos_nonvacuous`: for every hypothesis whose two-sided coordinates have demands
  summing to at most zero (pinned coordinates included; a hypothesis violating the condition
  has no point meeting its demands, `Hyp.not_meets_of_sum_pos` in `SPLP/Scope.lean`) and every
  starting point there are labels consistent in the strict sense at every step.
-/

namespace SPLP

variable {ι V : Type*}

/-! ### The original hypotheses cannot be met -/

theorem halfRun_succ_apply (z : ℕ → ι → Bool) (p₀ : ι → ℝ) (n : ℕ) (i : ι) :
    halfRun z p₀ (n + 1) i = halfRun z p₀ n i + 1 / 2 * sgn (z n i) := rfl

/-- **`lockstep_2R` is vacuous for a pinned coordinate.** If the hypothesis contains both
slots of a coordinate with demands summing to zero, no label sequence is consistent with it at
every step of the half-step run from the origin: `lockstep_2R` would give two consecutive
points both meeting `x i = a`, while `x i` moves by `1/2`. -/
theorem lockstep_2R_vacuous_of_pin (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (i : ι)
    (hp : (i, true) ∈ H.S) (hm : (i, false) ∈ H.S)
    (hpin : intVal R (H.a (i, true)) + intVal R (H.a (i, false)) = 0) (z : ℕ → ι → Bool) :
    ¬ ∀ n, H.ConsistentAt (intVal R) (halfRun z (fun _ => 0) n) (z n) := by
  intro hcons
  have L := lockstep_2R R H z hcons
  have a1 := L (2 * R) le_rfl (i, true) hp
  have a2 := L (2 * R) le_rfl (i, false) hm
  have b1 := L (2 * R + 1) (Nat.le_succ _) (i, true) hp
  have b2 := L (2 * R + 1) (Nat.le_succ _) (i, false) hm
  have hstep := halfRun_succ_apply z (fun _ => (0 : ℝ)) (2 * R) i
  simp only [Hyp.surplus, sp, sgn] at a1 a2 b1 b2
  norm_num at a1 a2 b1 b2
  have hsg : sgn (z (2 * R) i) = 1 ∨ sgn (z (2 * R) i) = -1 := by
    cases z (2 * R) i <;> simp [sgn]
  rcases hsg with h | h <;> rw [h] at hstep <;> linarith

namespace Scope

/-- One coordinate with integer demands `x ≥ 0` and `-x ≥ -1`: the hypothesis `0 ≤ x ≤ 1`. -/
def boxH : Hyp Unit ℤ where
  S := {((), true), ((), false)}
  ne := ⟨((), true), by simp⟩
  a := fun s => if s.2 then 0 else -1

/-- `boxH` is feasible: the point `0` meets both demands. -/
theorem boxH_feasible : ∀ s ∈ boxH.S, ((boxH.a s : ℤ) : ℝ) ≤ sp (fun _ : Unit => (0 : ℝ)) s := by
  intro s hs
  have hs' : s = ((), true) ∨ s = ((), false) := by simpa [boxH] using hs
  rcases hs' with rfl | rfl <;> simp [boxH, sp]

theorem boxH_mem (u : Slot Unit) (hu : u ∈ boxH.S) : u = ((), true) ∨ u = ((), false) := by
  simpa [boxH] using hu

theorem boxH_surplus_true (x : Unit → ℝ) :
    boxH.surplus (fun v : ℤ => (v : ℝ)) x ((), true) = -x () := by
  simp [Hyp.surplus, sp, sgn, boxH]

theorem boxH_surplus_false (x : Unit → ℝ) :
    boxH.surplus (fun v : ℤ => (v : ℝ)) x ((), false) = -1 + x () := by
  simp [Hyp.surplus, sp, sgn, boxH]

end Scope

open Scope in
/-- **`descent_meets_demands` is vacuous for a narrow two-sided coordinate.** For the feasible
hypothesis `0 ≤ x ≤ 1` no label sequence satisfies the assumptions of
`descent_meets_demands`, whatever the integer starting point, the step `e₁ ≥ 1`, the margin
`G ≥ 2 e₁` and the bound `B₀ ≤ n₁ e₁`: at step `n₁ + e₁ - 1` the point is `0` or `1`, both
slots are within `G` of the maximum surplus `0`, and both signs are demanded. -/
theorem descent_vacuous_boxH {G : ℝ} (n₁ e₁ : ℕ) (he₁ : 1 ≤ e₁) (heG : 2 * (e₁ : ℝ) ≤ G)
    (z : ℕ → Unit → Bool) (p₀ : Unit → ℝ) (hint : boxH.IntAt (fun v : ℤ => (v : ℝ)) p₀)
    {B₀ : ℤ} (hB₀ : ∀ s ∈ boxH.S, boxH.surplus (fun v : ℤ => (v : ℝ)) p₀ s ≤ B₀)
    (hn₁ : B₀ ≤ n₁ * e₁) :
    ¬ ∀ n, boxH.ConsistentAtMargin (fun v : ℤ => (v : ℝ)) G
        (descentRun (twoPhase n₁ e₁) z p₀ n) (z n) := by
  intro hcons
  have he1R : (1 : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast he₁
  have hG : ∀ m, 2 * ((twoPhase n₁ e₁ m : ℕ) : ℝ) ≤ G := by
    intro m
    unfold twoPhase
    split_ifs
    · exact heG
    · push_cast
      linarith
  have hT : ((), true) ∈ boxH.S := by simp [boxH]
  have hF : ((), false) ∈ boxH.S := by simp [boxH]
  have hmeet := descent_meets_demands n₁ e₁ he₁ heG z p₀ hcons hint hB₀ hn₁
    (n₁ + (e₁ - 1)) le_rfl
  have hI := (descent_bound (twoPhase n₁ e₁) z p₀ hG hcons hint hB₀ (n₁ + (e₁ - 1))).1
  have hc := hcons (n₁ + (e₁ - 1))
  generalize descentRun (twoPhase n₁ e₁) z p₀ (n₁ + (e₁ - 1)) = x at hmeet hI hc
  generalize z (n₁ + (e₁ - 1)) = w at hc
  have eT := boxH_surplus_true x
  have eF := boxH_surplus_false x
  have s1 := hmeet _ hT
  have s2 := hmeet _ hF
  obtain ⟨k, hk⟩ := hI _ hT
  rw [eT] at s1 hk
  rw [eF] at s2
  -- `x () = -k` with `0 ≤ x () ≤ 1`, so `x () = 0` or `x () = 1`
  have hk1 : -1 ≤ k := by
    have : (-1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk0 : k ≤ 0 := by
    have : (k : ℝ) ≤ 0 := by linarith
    exact_mod_cast this
  have hG2 : (2 : ℝ) ≤ G := by linarith
  -- both slots are within `G` of every surplus
  have nearT : ∀ u ∈ boxH.S, boxH.surplus (fun v : ℤ => (v : ℝ)) x u
      ≤ boxH.surplus (fun v : ℤ => (v : ℝ)) x ((), true) + G := by
    intro u hu
    rcases boxH_mem u hu with rfl | rfl
    · linarith
    · rw [eT, eF]; linarith
  have nearF : ∀ u ∈ boxH.S, boxH.surplus (fun v : ℤ => (v : ℝ)) x u
      ≤ boxH.surplus (fun v : ℤ => (v : ℝ)) x ((), false) + G := by
    intro u hu
    rcases boxH_mem u hu with rfl | rfl
    · rw [eT, eF]; linarith
    · linarith
  -- some surplus is nonnegative
  have hpos : ∃ u ∈ boxH.S, 0 ≤ boxH.surplus (fun v : ℤ => (v : ℝ)) x u := by
    have hk' : k = 0 ∨ k = -1 := by omega
    rcases hk' with rfl | rfl
    · exact ⟨_, hT, by rw [eT, hk]; simp⟩
    · refine ⟨_, hF, ?_⟩
      rw [eF]
      push_cast at hk
      linarith
  have t : w () = true := hc _ hT nearT hpos
  have f : w () = false := hc _ hF nearF hpos
  rw [t] at f
  exact absurd f (by decide)

/-! ### Lockstep with the strict convention -/

/-- The invariant of the lockstep run when labels are constrained only at positive maximum
surplus, at the steps before `n`: doubled surpluses are integers of the parity of `n`, and are
at most `max (B₀ - n) 1`. -/
theorem lockstep_pos_inv {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B₀ : ℕ) (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p₀ s ≤ B₀) :
    ∀ n : ℕ, (∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) →
      (∀ s ∈ H.S, ∃ m : ℤ, 2 * H.surplus val (halfRun z p₀ n) s = m ∧ (2 : ℤ) ∣ m - n) ∧
      ∀ s ∈ H.S, 2 * H.surplus val (halfRun z p₀ n) s ≤ ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨k, hk⟩ := hint s hs
      refine ⟨2 * k, ?_, ?_⟩
      · show 2 * H.surplus val p₀ s = ((2 * k : ℤ) : ℝ)
        rw [hk]; push_cast; ring
      · exact ⟨k, by push_cast; ring⟩
    · have h := hB₀ s hs
      have h2 : ((B₀ : ℤ) : ℝ) ≤ ((max ((B₀ : ℤ) - ((0 : ℕ) : ℤ)) 1 : ℤ) : ℝ) := by
        exact_mod_cast (by push_cast; omega : (B₀ : ℤ) ≤ max ((B₀ : ℤ) - ((0 : ℕ) : ℤ)) 1)
      have h3 : ((B₀ : ℤ) : ℝ) = (B₀ : ℝ) := by norm_cast
      show 2 * H.surplus val p₀ s ≤ _
      linarith
  | succ n ih =>
    intro hcons
    obtain ⟨hlat, hbd⟩ := ih (fun m hm => hcons m (Nat.lt_succ_of_lt hm))
    have hcn := hcons n (Nat.lt_succ_self n)
    have hstep : ∀ s : Slot ι, 2 * H.surplus val (halfRun z p₀ (n + 1)) s
        = 2 * H.surplus val (halfRun z p₀ n) s - (if z n s.1 = s.2 then 1 else -1) := by
      intro s
      show 2 * H.surplus val (descentStep (1 / 2) (halfRun z p₀ n) (z n)) s = _
      rw [surplus_descentStep]
      ring
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨m, hm, hpar⟩ := hlat s hs
      rw [hstep s, hm]
      obtain ⟨c, hc⟩ := hpar
      split_ifs
      · exact ⟨m - 1, by push_cast; ring, ⟨c - 1, by push_cast; linarith⟩⟩
      · exact ⟨m + 1, by push_cast; ring, ⟨c, by push_cast; linarith⟩⟩
    · obtain ⟨m, hm, hpar⟩ := hlat s hs
      have hb := hbd s hs
      rw [hm] at hb
      have hmb : m ≤ max ((B₀ : ℤ) - n) 1 := by exact_mod_cast hb
      rw [hstep s, hm]
      have h1 : (m : ℝ) - (if z n s.1 = s.2 then 1 else -1) ≤ (m : ℝ) + 1 := by
        split_ifs <;> linarith
      by_cases hpos : ∃ u ∈ H.S, 0 < H.surplus val (halfRun z p₀ n) u
      · have key : (m : ℝ) - (if z n s.1 = s.2 then 1 else -1)
            ≤ ((max ((B₀ : ℤ) - n) 1 - 1 : ℤ) : ℝ) := by
          by_cases hmax : ∀ u ∈ H.S, H.surplus val (halfRun z p₀ n) u
              ≤ H.surplus val (halfRun z p₀ n) s
          · obtain ⟨u, hu, hu0⟩ := hpos
            have hz := hcn s hs hmax (lt_of_lt_of_le hu0 (hmax u hu))
            rw [ite_eq_left hz]
            have : ((m - 1 : ℤ) : ℝ) ≤ ((max ((B₀ : ℤ) - n) 1 - 1 : ℤ) : ℝ) := by
              exact_mod_cast sub_le_sub_right hmb 1
            push_cast at this ⊢
            linarith
          · rw [not_forall] at hmax
            obtain ⟨u, hu⟩ := hmax
            rw [Classical.not_imp] at hu
            obtain ⟨huS, hlt⟩ := hu
            rw [not_le] at hlt
            obtain ⟨mu, hmu, hparu⟩ := hlat u huS
            have hbu := hbd u huS
            rw [hmu] at hbu
            have hmub : mu ≤ max ((B₀ : ℤ) - n) 1 := by exact_mod_cast hbu
            have hlt' : (m : ℝ) < mu := by
              have := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
              rw [hm, hmu] at this
              exact this
            have hlt'' : m < mu := by exact_mod_cast hlt'
            have hm2 : m + 2 ≤ mu := by
              obtain ⟨c, hc⟩ := hpar
              obtain ⟨c', hc'⟩ := hparu
              omega
            have h2 : ((m + 1 : ℤ) : ℝ) ≤ ((max ((B₀ : ℤ) - n) 1 - 1 : ℤ) : ℝ) := by
              exact_mod_cast (by omega : m + 1 ≤ max ((B₀ : ℤ) - n) 1 - 1)
            push_cast at h2 ⊢
            linarith
        have hle : ((max ((B₀ : ℤ) - n) 1 - 1 : ℤ) : ℝ)
            ≤ ((max ((B₀ : ℤ) - ((n + 1 : ℕ) : ℤ)) 1 : ℤ) : ℝ) := by
          exact_mod_cast (by push_cast; omega :
            max ((B₀ : ℤ) - n) 1 - 1 ≤ max ((B₀ : ℤ) - ((n + 1 : ℕ) : ℤ)) 1)
        exact key.trans hle
      · have hneg : H.surplus val (halfRun z p₀ n) s ≤ 0 := by
          by_contra hcon
          exact hpos ⟨s, hs, not_le.1 hcon⟩
        have hm0 : (m : ℝ) ≤ 0 := by rw [← hm]; linarith
        have hm0' : m ≤ 0 := by exact_mod_cast hm0
        have h2 : ((m + 1 : ℤ) : ℝ) ≤ ((max ((B₀ : ℤ) - ((n + 1 : ℕ) : ℤ)) 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ max ((B₀ : ℤ) - ((n + 1 : ℕ) : ℤ)) 1)
        push_cast at h2 ⊢
        linarith

/-- **Lockstep with the strict convention: even steps.** Integer initial surpluses, `B₀` a
bound on twice every initial surplus, labels consistent in the strict sense at the steps before
`n`. If `n ≥ B₀` is even, the point at step `n` meets every demand. -/
theorem lockstep_meets_demands_pos {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool) (p₀ : ι → ℝ)
    (hint : H.IntAt val p₀) (B₀ : ℕ) (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p₀ s ≤ B₀)
    (n : ℕ) (hn : B₀ ≤ n) (heven : Even n)
    (hcons : ∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ s ∈ H.S, H.surplus val (halfRun z p₀ n) s ≤ 0 := by
  intro s hs
  obtain ⟨hlat, hbd⟩ := lockstep_pos_inv z p₀ hint B₀ hB₀ n hcons
  obtain ⟨m, hm, hpar⟩ := hlat s hs
  have hb := hbd s hs
  rw [hm] at hb
  have hmb : m ≤ max ((B₀ : ℤ) - n) 1 := by exact_mod_cast hb
  have hm0 : m ≤ 0 := by
    obtain ⟨c, hc⟩ := hpar
    obtain ⟨d, hd⟩ := heven
    have hB : (B₀ : ℤ) ≤ n := by exact_mod_cast hn
    have hnd : (n : ℤ) = d + d := by exact_mod_cast hd
    omega
  have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
  linarith

/-- **Lockstep with the strict convention: every later step.** Under the same assumptions, at
every step `n ≥ B₀` every surplus is at most `1/2`. -/
theorem lockstep_surplus_le_half_pos {val : V → ℝ} {H : Hyp ι V} (z : ℕ → ι → Bool)
    (p₀ : ι → ℝ) (hint : H.IntAt val p₀) (B₀ : ℕ)
    (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val p₀ s ≤ B₀) (n : ℕ) (hn : B₀ ≤ n)
    (hcons : ∀ m, m < n → H.ConsistentAtPos val (halfRun z p₀ m) (z m)) :
    ∀ s ∈ H.S, H.surplus val (halfRun z p₀ n) s ≤ 1 / 2 := by
  intro s hs
  have hb := (lockstep_pos_inv z p₀ hint B₀ hB₀ n hcons).2 s hs
  have h1 : max ((B₀ : ℤ) - n) 1 = 1 := by
    have hB : (B₀ : ℤ) ≤ n := by exact_mod_cast hn
    omega
  rw [h1] at hb
  push_cast at hb
  linarith

theorem intVal_intAt_origin (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) :
    H.IntAt (intVal R) (fun _ => (0 : ℝ)) :=
  H.intAt_of_int (intVal R) _ (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) (fun _ => ⟨0, by simp⟩)

theorem intVal_surplus_origin_le (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) :
    ∀ s ∈ H.S, 2 * H.surplus (intVal R) (fun _ => (0 : ℝ)) s ≤ ((2 * R : ℕ) : ℝ) := by
  intro s _
  have hv : intVal R (H.a s) ≤ (R : ℝ) := by
    have h1 : (((H.a s : Fin (2 * R + 1)) : ℕ) : ℝ) ≤ 2 * R := by
      have h2 : ((H.a s : Fin (2 * R + 1)) : ℕ) ≤ 2 * R := by have := (H.a s).2; omega
      exact_mod_cast h2
    simp only [intVal]
    linarith
  have hs : H.surplus (intVal R) (fun _ => (0 : ℝ)) s = intVal R (H.a s) := by
    simp [Hyp.surplus, sp]
  rw [hs]
  push_cast
  linarith

/-- **The price problem in `2R` queries, strict convention.** Integer demands in `[-R, R]`.
Start at the origin and move every price by `1/2` in the direction of its label. If the labels
at the steps `0, …, 2R - 1` are consistent with `H` in the strict sense (a slot of maximum
surplus carries its own sign whenever that maximum is positive), then the point reached after
exactly `2R` steps meets every demand of `H`. -/
theorem lockstep_2R_pos (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (z : ℕ → ι → Bool)
    (hcons : ∀ n, n < 2 * R →
      H.ConsistentAtPos (intVal R) (halfRun z (fun _ => 0) n) (z n)) :
    ∀ s ∈ H.S, H.surplus (intVal R) (halfRun z (fun _ => 0) (2 * R)) s ≤ 0 :=
  lockstep_meets_demands_pos z (fun _ => 0) (intVal_intAt_origin R H) (2 * R)
    (intVal_surplus_origin_le R H) (2 * R) le_rfl ⟨R, by ring⟩ hcons

/-- Under the assumptions of `lockstep_2R_pos`, some point among the first `2R + 1` points of
the run meets every demand. -/
theorem lockstep_2R_pos_exists (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (z : ℕ → ι → Bool)
    (hcons : ∀ n, n < 2 * R →
      H.ConsistentAtPos (intVal R) (halfRun z (fun _ => 0) n) (z n)) :
    ∃ n, n ≤ 2 * R ∧ ∀ s ∈ H.S, H.surplus (intVal R) (halfRun z (fun _ => 0) n) s ≤ 0 :=
  ⟨2 * R, le_rfl, lockstep_2R_pos R H z hcons⟩

/-- **Later points, strict convention.** With labels consistent in the strict sense at every
step: every point with an even index `n ≥ 2R` meets every demand, and at every point with
index `n ≥ 2R` every surplus is at most `1/2`. -/
theorem lockstep_2R_pos_later (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (z : ℕ → ι → Bool)
    (hcons : ∀ n, H.ConsistentAtPos (intVal R) (halfRun z (fun _ => 0) n) (z n)) :
    ∀ n, 2 * R ≤ n →
      (Even n → ∀ s ∈ H.S, H.surplus (intVal R) (halfRun z (fun _ => 0) n) s ≤ 0) ∧
      ∀ s ∈ H.S, H.surplus (intVal R) (halfRun z (fun _ => 0) n) s ≤ 1 / 2 :=
  fun n hn =>
    ⟨fun heven => lockstep_meets_demands_pos z (fun _ => 0) (intVal_intAt_origin R H) (2 * R)
        (intVal_surplus_origin_le R H) n hn heven (fun m _ => hcons m),
      lockstep_surplus_le_half_pos z (fun _ => 0) (intVal_intAt_origin R H) (2 * R)
        (intVal_surplus_origin_le R H) n hn (fun m _ => hcons m)⟩

namespace Scope

/-- One coordinate and the single demand `x ≥ 0`, with demands read through `intVal R`. -/
def geH (R : ℕ) : Hyp Unit (Fin (2 * R + 1)) where
  S := {((), true)}
  ne := ⟨((), true), by simp⟩
  a := fun _ => ⟨R, by omega⟩

theorem geH_surplus (R : ℕ) (x : Unit → ℝ) :
    (geH R).surplus (intVal R) x ((), true) = -x () := by
  simp [Hyp.surplus, sp, sgn, geH, intVal]

/-- The labels `-` at even steps and `+` at odd steps. -/
def altLabels : ℕ → Unit → Bool := fun n _ => decide (Odd n)

theorem halfRun_altLabels (n : ℕ) :
    halfRun altLabels (fun _ => (0 : ℝ)) n () = if Even n then 0 else -(1 / 2) := by
  induction n with
  | zero => simp [halfRun]
  | succ n ih =>
    rw [halfRun_succ_apply, ih]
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

end Scope

open Scope in
/-- **Later points can fail, also for a one-sided hypothesis.** One coordinate, the single
demand `x ≥ 0` (no coordinate carries both slots). The labels `-, +, -, +, …` are consistent
with it in the strict sense at every step of the half-step run from the origin, and at every
odd step the demand is not met (the price is `-1/2`). So `lockstep_2R_pos_later` cannot be
strengthened to all later points. -/
theorem lockstep_pos_later_fails (R : ℕ) :
    (∀ i, ¬ ((i, true) ∈ (geH R).S ∧ (i, false) ∈ (geH R).S)) ∧
    (∀ n, (geH R).ConsistentAtPos (intVal R) (halfRun altLabels (fun _ => 0) n)
      (altLabels n)) ∧
    ∀ n, Odd n →
      0 < (geH R).surplus (intVal R) (halfRun altLabels (fun _ => 0) n) ((), true) := by
  refine ⟨fun i h => ?_, fun n s hs _ hpos => ?_, fun n hn => ?_⟩
  · have := h.2
    simp [geH] at this
  · have hs' : s = ((), true) := by simpa [geH] using hs
    subst hs'
    rw [geH_surplus, halfRun_altLabels] at hpos
    by_cases h : Even n
    · rw [ite_eq_left h] at hpos
      exact absurd hpos (by norm_num)
    · simp [altLabels, Nat.not_even_iff_odd.1 h]
  · rw [geH_surplus, halfRun_altLabels, ite_eq_right (Nat.not_even_iff_odd.2 hn)]
    norm_num

/-! #### The strict assumption can be met by every feasible hypothesis -/

open Classical in
/-- The truthful rule for the strict convention: label `+` exactly when the `+` slot of the
coordinate belongs to the hypothesis and has maximum, positive surplus. -/
noncomputable def Hyp.truthfulPos (val : V → ℝ) (H : Hyp ι V) (x : ι → ℝ) : ι → Bool :=
  fun i => decide ((i, true) ∈ H.S ∧
    (∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x (i, true)) ∧
    0 < H.surplus val x (i, true))

/-- If the two demands on every two-sided coordinate sum to at most zero (the hypothesis is
feasible; equality, a pinned coordinate, is allowed), the rule `H.truthfulPos` is consistent
with `H` in the strict sense at every point. -/
theorem truthfulPos_consistent (val : V → ℝ) (H : Hyp ι V)
    (hF : ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S →
      val (H.a (i, true)) + val (H.a (i, false)) ≤ 0) (x : ι → ℝ) :
    H.ConsistentAtPos val x (H.truthfulPos val x) := by
  rintro ⟨i, b⟩ hs hmax h0
  cases b with
  | true =>
    simp only [Hyp.truthfulPos, decide_eq_true_eq]
    exact ⟨hs, hmax, h0⟩
  | false =>
    simp only [Hyp.truthfulPos, decide_eq_false_iff_not]
    rintro ⟨hp, -, h0p⟩
    have hsum := hF i hp hs
    simp only [Hyp.surplus, sp, sgn] at h0 h0p
    norm_num at h0 h0p
    linarith

/-- For every rule there is a label sequence that follows the rule along its own half-step
run. -/
theorem exists_halfRun_labels (ρ : (ι → ℝ) → ι → Bool) (p₀ : ι → ℝ) :
    ∃ z : ℕ → ι → Bool, ∀ n, z n = ρ (halfRun z p₀ n) := by
  let x : ℕ → ι → ℝ := fun n => Nat.rec p₀ (fun _ p => descentStep (1 / 2) p (ρ p)) n
  have hx : ∀ n, halfRun (fun n => ρ (x n)) p₀ n = x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show descentStep (1 / 2) (halfRun (fun n => ρ (x n)) p₀ n) (ρ (x n))
        = descentStep (1 / 2) (x n) (ρ (x n))
      rw [ih]
  exact ⟨fun n => ρ (x n), fun n => by rw [hx]⟩

/-- **The strict assumption of the lockstep theorems can be met** by every hypothesis whose
two-sided coordinates have demands summing to at most zero, from every starting point. This
includes the pinned hypotheses excluded by `lockstep_2R_vacuous_of_pin`. -/
theorem lockstep_pos_nonvacuous (val : V → ℝ) (H : Hyp ι V)
    (hF : ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S →
      val (H.a (i, true)) + val (H.a (i, false)) ≤ 0) (p₀ : ι → ℝ) :
    ∃ z : ℕ → ι → Bool, ∀ n, H.ConsistentAtPos val (halfRun z p₀ n) (z n) := by
  obtain ⟨z, hz⟩ := exists_halfRun_labels (fun x => H.truthfulPos val x) p₀
  exact ⟨z, fun n => by rw [hz n]; exact truthfulPos_consistent val H hF _⟩

end SPLP
