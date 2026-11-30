import Mathlib
import SPLP.Summary
import SPLP.Refute
import SPLP.Halving

/-!
# Transcripts with integer prices, and one query that pins a hypothesis

Tools shared by `SPLP/TranscriptCount.lean` (counting the infeasible hypotheses that survive
a transcript) and `SPLP/TranscriptMaxAtom.lean` (deciding whether one survives). Demands are
the integers in `[-R, R]` (`intVal R`), labels are judged with the weak convention
`Hyp.ConsistentAtPos`.

* `Transcript ι`: a finite list of pairs (query point, label vector).
  `Hyp.Survives val H T`: `H` agrees with every answer in `T`.
  `Hyp.survives_iff_consistentAt_of_infeasible`: for an infeasible hypothesis this is the same
  under the preprint's convention `Hyp.ConsistentAt`, so every statement about infeasible
  survivors in the two files named above holds for both conventions.
* `dem R v`: the demand `intVal R v` as an integer; `mkDem R x`: the value with demand `x`.
* `Hyp.Normal v₀ H`: the hypothesis stores the value `v₀` on every slot it does not carry.
  `Hyp` stores a demand for every slot, carried or not, so each hypothesis has many
  representatives in the type; `Hyp.normalize` picks the normal one, with the same slots,
  the same demands on them, the same feasibility and the same agreement
  (`Hyp.normalize_normal`, `Hyp.normalize_feasible_iff`, `Hyp.normalize_consistentAtPos_iff`),
  and it is the only one (`Hyp.normal_ext`).
* `isur`, `surplus_castQ`: at a query with integer prices the surplus is an integer.
  `exists_right_above_wrong_int`, `consistentAtPos_of_above_int`: agreement with an answer
  in terms of integer surpluses.
* `pinI κ R`: on the coordinates `Option κ` (`none` is the anchor), the query with price
  `R - 1` on the anchor and `R + 1` elsewhere, answered `+` everywhere.
  `pinned_iff`: an infeasible hypothesis agrees with it exactly when it is `Pinned`: it
  carries both anchor slots with the demands `x ≥ R` and `x ≤ R - 1` (stored as `R` and
  `1 - R`), and no slot `(w, -)` on another coordinate. `Pinned.infeasible`.
-/

namespace SPLP

open Finset

variable {ι κ V : Type*}

/-- A transcript: a finite list of queries, each with the label vector that was answered. -/
abbrev Transcript (ι : Type*) := List ((ι → ℝ) × (ι → Bool))

/-- The hypothesis agrees with every answer of the transcript (weak convention). -/
def Hyp.Survives (val : V → ℝ) (H : Hyp ι V) (T : Transcript ι) : Prop :=
  ∀ q ∈ T, H.ConsistentAtPos val q.1 q.2

/-- For an infeasible hypothesis the two conventions agree, because its maximum surplus is
positive at every point. -/
theorem Hyp.consistentAt_iff_consistentAtPos_of_infeasible (val : V → ℝ) (H : Hyp ι V)
    (hinf : ¬ H.Feasible val) (x : ι → ℝ) (z : ι → Bool) :
    H.ConsistentAt val x z ↔ H.ConsistentAtPos val x z := by
  refine ⟨Hyp.ConsistentAt.pos, fun h s hs hmax _ => h s hs hmax ?_⟩
  have htop := H.top_pos_of_infeasible val hinf x
  have hle : H.top val x ≤ H.surplus val x s := Hyp.top_le hmax
  linarith

/-- An infeasible hypothesis survives a transcript under the preprint's convention exactly
when it survives it under the weak convention. -/
theorem Hyp.survives_iff_consistentAt_of_infeasible (val : V → ℝ) (H : Hyp ι V)
    (hinf : ¬ H.Feasible val) (T : Transcript ι) :
    (∀ q ∈ T, H.ConsistentAt val q.1 q.2) ↔ H.Survives val T :=
  forall₂_congr fun q _ => H.consistentAt_iff_consistentAtPos_of_infeasible val hinf q.1 q.2

/-! ### Normal representatives -/

/-- The hypothesis stores the value `v₀` on every slot it does not carry. -/
def Hyp.Normal (v₀ : V) (H : Hyp ι V) : Prop := ∀ s, s ∉ H.S → H.a s = v₀

open Classical in
/-- The same slots and the same demands on them, and `v₀` stored elsewhere. -/
noncomputable def Hyp.normalize (v₀ : V) (H : Hyp ι V) : Hyp ι V where
  S := H.S
  ne := H.ne
  a := fun s => if s ∈ H.S then H.a s else v₀

theorem Hyp.normalize_normal (v₀ : V) (H : Hyp ι V) : (H.normalize v₀).Normal v₀ := by
  intro s hs
  have hs' : s ∉ H.S := hs
  simp [Hyp.normalize, hs']

theorem Hyp.normalize_a (v₀ : V) (H : Hyp ι V) {s : Slot ι} (hs : s ∈ H.S) :
    (H.normalize v₀).a s = H.a s := by
  simp [Hyp.normalize, hs]

/-- Two normal hypotheses with the same slots and the same demands on them are equal. -/
theorem Hyp.normal_ext {v₀ : V} {H H' : Hyp ι V} (h : H.Normal v₀) (h' : H'.Normal v₀)
    (hS : H.S = H'.S) (ha : ∀ s ∈ H.S, H.a s = H'.a s) : H = H' := by
  refine Hyp.ext' hS (funext fun s => ?_)
  by_cases hs : s ∈ H.S
  · exact ha s hs
  · rw [h s hs, h' s (hS ▸ hs)]

theorem Hyp.normalize_feasible_iff (val : V → ℝ) (v₀ : V) (H : Hyp ι V) :
    (H.normalize v₀).Feasible val ↔ H.Feasible val := by
  constructor
  · intro h i hp hm
    have := h i hp hm
    rwa [H.normalize_a v₀ hp, H.normalize_a v₀ hm] at this
  · intro h i hp hm
    have hp' : (i, true) ∈ H.S := hp
    have hm' : (i, false) ∈ H.S := hm
    rw [H.normalize_a v₀ hp', H.normalize_a v₀ hm']
    exact h i hp' hm'

theorem Hyp.normalize_consistentAtPos_iff (val : V → ℝ) (v₀ : V) (H : Hyp ι V) (p : ι → ℝ)
    (z : ι → Bool) : (H.normalize v₀).ConsistentAtPos val p z ↔ H.ConsistentAtPos val p z := by
  have hsur : ∀ u ∈ H.S, (H.normalize v₀).surplus val p u = H.surplus val p u := fun u hu => by
    simp only [Hyp.surplus, H.normalize_a v₀ hu]
  constructor
  · intro h s hs hmax hpos
    refine h s hs (fun u hu => ?_) ?_
    · have hu' : u ∈ H.S := hu
      rw [hsur u hu', hsur s hs]
      exact hmax u hu'
    · rw [hsur s hs]
      exact hpos
  · intro h s hs hmax hpos
    have hs' : s ∈ H.S := hs
    refine h s hs' (fun u hu => ?_) ?_
    · have := hmax u hu
      rwa [hsur u hu, hsur s hs'] at this
    · rwa [hsur s hs'] at hpos

/-! ### Integer demands -/

/-- The demand `intVal R v` as an integer. -/
def dem (R : ℕ) (v : Fin (2 * R + 1)) : ℤ := (v : ℕ) - (R : ℤ)

/-- The value whose demand is `x` (for `-R ≤ x ≤ R`). -/
def mkDem (R : ℕ) (x : ℤ) : Fin (2 * R + 1) := ⟨min (x + R).toNat (2 * R), by omega⟩

theorem intVal_eq_dem (R : ℕ) (v : Fin (2 * R + 1)) : intVal R v = ((dem R v : ℤ) : ℝ) := by
  simp [intVal, dem]

theorem dem_ge (R : ℕ) (v : Fin (2 * R + 1)) : -(R : ℤ) ≤ dem R v := by
  simp only [dem]; omega

theorem dem_le (R : ℕ) (v : Fin (2 * R + 1)) : dem R v ≤ R := by
  have := v.2
  simp only [dem]; omega

theorem dem_mkDem (R : ℕ) {x : ℤ} (h1 : -(R : ℤ) ≤ x) (h2 : x ≤ R) : dem R (mkDem R x) = x := by
  simp only [dem, mkDem]; omega

theorem mkDem_dem (R : ℕ) (v : Fin (2 * R + 1)) : mkDem R (dem R v) = v := by
  have := v.2
  apply Fin.ext
  simp only [dem, mkDem]; omega

/-! ### Queries with integer prices -/

/-- A query with integer prices, as a query with real prices. -/
def castQ (q : (ι → ℤ) × (ι → Bool)) : (ι → ℝ) × (ι → Bool) := (fun i => (q.1 i : ℝ), q.2)

/-- The surplus of a slot at integer prices, as an integer. -/
def isur (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (q : ι → ℤ) (s : Slot ι) : ℤ :=
  dem R (H.a s) - (if s.2 then q s.1 else -q s.1)

theorem surplus_castQ (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (q : (ι → ℤ) × (ι → Bool))
    (s : Slot ι) : H.surplus (intVal R) (castQ q).1 s = ((isur R H q.1 s : ℤ) : ℝ) := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [Hyp.surplus, sp, sgn, castQ, isur, intVal_eq_dem]

theorem isur_true (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (q : ι → ℤ) (i : ι) :
    isur R H q (i, true) = dem R (H.a (i, true)) - q i := by
  simp [isur]

theorem isur_false (R : ℕ) (H : Hyp ι (Fin (2 * R + 1))) (q : ι → ℤ) (i : ι) :
    isur R H q (i, false) = dem R (H.a (i, false)) + q i := by
  simp [isur]

/-- Where a hypothesis that agrees with an answer at integer prices has a slot of positive
surplus, some slot with the right label lies strictly above every slot with a wrong label. -/
theorem exists_right_above_wrong_int {R : ℕ} {H : Hyp ι (Fin (2 * R + 1))}
    {q : (ι → ℤ) × (ι → Bool)} (h : H.ConsistentAtPos (intVal R) (castQ q).1 (castQ q).2)
    (hpos : ∃ s ∈ H.S, 0 < isur R H q.1 s) :
    ∃ r ∈ H.S, q.2 r.1 = r.2 ∧ ∀ w ∈ H.S, q.2 w.1 ≠ w.2 → isur R H q.1 w < isur R H q.1 r := by
  obtain ⟨s₀, hs₀, hp⟩ := hpos
  obtain ⟨r, hr, hrz, -, hab⟩ := Hyp.exists_right_above_wrong h
    ⟨s₀, hs₀, by rw [surplus_castQ]; exact_mod_cast hp⟩
  refine ⟨r, hr, hrz, fun w hw hwz => ?_⟩
  have := hab w hw hwz
  rw [surplus_castQ, surplus_castQ] at this
  exact_mod_cast this

/-- A hypothesis agrees with an answer at integer prices if one of its slots lies strictly
above each of its slots with a wrong label. -/
theorem consistentAtPos_of_above_int {R : ℕ} {H : Hyp ι (Fin (2 * R + 1))}
    {q : (ι → ℤ) × (ι → Bool)} {r : Slot ι} (hr : r ∈ H.S)
    (hab : ∀ w ∈ H.S, q.2 w.1 ≠ w.2 → isur R H q.1 w < isur R H q.1 r) :
    H.ConsistentAtPos (intVal R) (castQ q).1 (castQ q).2 := by
  intro s hs hmax _
  by_contra hne
  have h1 := hab s hs hne
  have h2 := hmax r hr
  rw [surplus_castQ, surplus_castQ] at h2
  have h2' : isur R H q.1 r ≤ isur R H q.1 s := by exact_mod_cast h2
  omega

/-! ### The pinning query -/

/-- On the coordinates `Option κ`: price `R - 1` on the anchor `none`, price `R + 1` on every
other coordinate, all labels `+`. -/
def pinI (κ : Type*) (R : ℕ) : (Option κ → ℤ) × (Option κ → Bool) :=
  (fun i => i.elim ((R : ℤ) - 1) (fun _ => (R : ℤ) + 1), fun _ => true)

/-- The hypothesis carries both slots of the anchor, with the demands `x ≥ R` and
`x ≤ R - 1`, and no slot `(w, -)` on any other coordinate. -/
structure Pinned (R : ℕ) (H : Hyp (Option κ) (Fin (2 * R + 1))) : Prop where
  pos : (none, true) ∈ H.S
  neg : (none, false) ∈ H.S
  apos : dem R (H.a (none, true)) = R
  aneg : dem R (H.a (none, false)) = 1 - R
  noNeg : ∀ w, (some w, false) ∉ H.S

/-- A pinned hypothesis is infeasible. -/
theorem Pinned.infeasible {R : ℕ} {H : Hyp (Option κ) (Fin (2 * R + 1))} (h : Pinned R H) :
    ¬ H.Feasible (intVal R) := by
  intro hf
  have := hf none h.pos h.neg
  rw [intVal_eq_dem, intVal_eq_dem, h.apos, h.aneg] at this
  push_cast at this
  linarith

/-- The slots of a pinned hypothesis. -/
theorem Pinned.slot_cases {R : ℕ} {H : Hyp (Option κ) (Fin (2 * R + 1))} (h : Pinned R H)
    {s : Slot (Option κ)} (hs : s ∈ H.S) :
    s = (none, true) ∨ s = (none, false) ∨ ∃ w, s = (some w, true) := by
  obtain ⟨i, b⟩ := s
  cases i with
  | none => cases b <;> simp
  | some w =>
    cases b with
    | true => exact Or.inr (Or.inr ⟨w, rfl⟩)
    | false => exact absurd hs (h.noNeg w)

/-- A pinned hypothesis agrees with the pinning query. -/
theorem Pinned.consistent_pin {R : ℕ} {H : Hyp (Option κ) (Fin (2 * R + 1))} (h : Pinned R H) :
    H.ConsistentAtPos (intVal R) (castQ (pinI κ R)).1 (castQ (pinI κ R)).2 := by
  refine consistentAtPos_of_above_int h.pos (fun w hw hwz => ?_)
  rcases h.slot_cases hw with rfl | rfl | ⟨u, rfl⟩
  · simp [pinI] at hwz
  · rw [isur_true, isur_false, h.apos, h.aneg]
    simp only [pinI, Option.elim_none]
    omega
  · simp [pinI] at hwz

/-- An infeasible hypothesis that agrees with the pinning query is pinned. -/
theorem pinned_of_consistent {R : ℕ} {H : Hyp (Option κ) (Fin (2 * R + 1))}
    (hinf : ¬ H.Feasible (intVal R))
    (hc : H.ConsistentAtPos (intVal R) (castQ (pinI κ R)).1 (castQ (pinI κ R)).2) :
    Pinned R H := by
  obtain ⟨i, hi⟩ := not_forall.1 hinf
  obtain ⟨hip, hi⟩ := Classical.not_imp.1 hi
  obtain ⟨him, hi⟩ := Classical.not_imp.1 hi
  have hsum : 0 < dem R (H.a (i, true)) + dem R (H.a (i, false)) := by
    have := not_le.1 hi
    rw [intVal_eq_dem, intVal_eq_dem] at this
    exact_mod_cast this
  -- a slot of positive surplus
  have hpos : ∃ s ∈ H.S, 0 < isur R H (pinI κ R).1 s := by
    by_cases h1 : 0 < isur R H (pinI κ R).1 (i, true)
    · exact ⟨_, hip, h1⟩
    · refine ⟨_, him, ?_⟩
      rw [isur_true] at h1
      rw [isur_false]
      omega
  obtain ⟨⟨j, b⟩, hr, hrz, hab⟩ := exists_right_above_wrong_int hc hpos
  have hb : b = true := by simpa [pinI] using hrz.symm
  subst hb
  -- the slot on top is the anchor's
  have hno : ∀ w, (some w, false) ∉ H.S := by
    intro w hw
    have h1 := hab _ hw (by simp [pinI])
    have h2 := dem_ge R (H.a (some w, false))
    have h3 := dem_le R (H.a (j, true))
    rw [isur_true, isur_false] at h1
    cases j with
    | none => simp only [pinI, Option.elim_none, Option.elim_some] at h1; omega
    | some u => simp only [pinI, Option.elim_some] at h1; omega
  cases i with
  | some w => exact absurd him (hno w)
  | none =>
    have hj : j = none := by
      cases j with
      | none => rfl
      | some u =>
        have h1 := hab _ him (by simp [pinI])
        have h2 := dem_le R (H.a (some u, true))
        have h3 := dem_ge R (H.a (none, false))
        rw [isur_true, isur_false] at h1
        simp only [pinI, Option.elim_none, Option.elim_some] at h1
        have h4 := dem_le R (H.a (none, true))
        omega
    subst hj
    have h1 := hab _ him (by simp [pinI])
    rw [isur_true, isur_false] at h1
    simp only [pinI, Option.elim_none] at h1
    have h2 := dem_le R (H.a (none, true))
    have h3 := dem_ge R (H.a (none, false))
    exact ⟨hip, him, by omega, by omega, hno⟩

/-- **The pinning query.** An infeasible hypothesis agrees with it exactly when it is pinned;
and every pinned hypothesis is infeasible. -/
theorem pinned_iff {R : ℕ} (H : Hyp (Option κ) (Fin (2 * R + 1))) :
    (¬ H.Feasible (intVal R) ∧
      H.ConsistentAtPos (intVal R) (castQ (pinI κ R)).1 (castQ (pinI κ R)).2) ↔ Pinned R H :=
  ⟨fun h => pinned_of_consistent h.1 h.2, fun h => ⟨h.infeasible, h.consistent_pin⟩⟩

end SPLP
