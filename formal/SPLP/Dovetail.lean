import Mathlib

/-!
# Dovetailing two procedures under a verifier

The trivial hybrid: run two procedures side by side, one step each in turn, submit every
output either of them shows to a verifier, and stop at the first output that passes. This
file states it abstractly; it uses nothing else from the library and nothing about linear
programs.

## The model

* A **procedure** is a sequence of optional outputs indexed by step, `Proc α = ℕ → Option α`:
  `P t = some a` means that `P` shows the output `a` at step `t` (steps are numbered from
  `0`, so "within `T` steps" means at a step `t < T`). A procedure may show no output, one
  output or several.
* A **verifier** is a predicate `ok : α → Prop`. It is an assumption of the model; nothing is
  said about its cost. *Soundness* for a notion `Acc` of acceptable output is
  `∀ a, ok a → Acc a`.
* `P.StopsWithin ok T`: `P` shows an output passing `ok` within `T` steps.
  `P.time ok : ℕ∞` is the least such `T`, and `⊤` if there is none.
* `P.checks n`: the number of outputs `P` shows in its first `n` steps, which is the number
  of verifier calls made when every shown output is submitted.
* `dovetail P₁ P₂`: step `2t` is step `t` of `P₁`, step `2t + 1` is step `t` of `P₂`.

## What is proved

* `Proc.dovetail_left`, `Proc.dovetail_right`: if `P₁` stops within `T` steps the interleaved
  procedure stops within `2T - 1` steps; if `P₂` stops within `T` steps, within `2T` steps.
* `Proc.dovetail_min`: if both stop, within `2 · min T₁ T₂` steps.
* `Proc.time_dovetail_le`: `time (dovetail P₁ P₂) ≤ 2 · min (time P₁) (time P₂)` in `ℕ∞`. If
  at least one of the two ever shows a verified output the right side is finite; neither
  needs to be known in advance, and one of them may run forever.
* `Proc.checks_dovetail`, `Proc.checks_le_one`, `Proc.dovetail_checks_le_two`: in its first
  `2m` steps the interleaved procedure makes as many verifier calls as the two procedures
  make in their first `m` steps; two procedures that each show at most one output cost at
  most two verifier calls.
* `Proc.dovetail_spec`: the statement to cite. If `P₁` or `P₂` stops within `T` steps and the
  verifier is sound for `Acc`, the interleaved procedure shows, at a step `n < 2T`, an output
  `a` with `ok a` and `Acc a`, having made at most `checks P₁ T + checks P₂ T` verifier calls
  up to and including that step.
* `Proc.dovetail_witness`, `Proc.dovetail_right_sharp`: an instance, and one in which the
  interleaved procedure needs exactly `2T` steps.

Nothing is assumed about how a step of one procedure compares in cost with a step of the
other, and nothing is proved about that.
-/

namespace SPLP

open Finset

/-- A procedure seen from outside: at each step it shows an output or nothing. -/
abbrev Proc (α : Type*) := ℕ → Option α

namespace Proc

variable {α : Type*}

/-- `P` shows an output passing the verifier at one of its first `T` steps. -/
def StopsWithin (P : Proc α) (ok : α → Prop) (T : ℕ) : Prop :=
  ∃ t, t < T ∧ ∃ a, P t = some a ∧ ok a

/-- The interleaved procedure: step `2t` is step `t` of `P₁`, step `2t + 1` is step `t` of
`P₂`. -/
def dovetail (P₁ P₂ : Proc α) : Proc α :=
  fun n => if n % 2 = 0 then P₁ (n / 2) else P₂ (n / 2)

/-- The number of outputs shown in the first `n` steps: the number of verifier calls when
every shown output is submitted. -/
def checks (P : Proc α) (n : ℕ) : ℕ := ((range n).filter fun t => (P t).isSome).card

@[simp] theorem dovetail_even (P₁ P₂ : Proc α) (t : ℕ) : dovetail P₁ P₂ (2 * t) = P₁ t := by
  simp [dovetail]

@[simp] theorem dovetail_odd (P₁ P₂ : Proc α) (t : ℕ) :
    dovetail P₁ P₂ (2 * t + 1) = P₂ t := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [dovetail, h1, h2]

theorem StopsWithin.mono {P : Proc α} {ok : α → Prop} {T T' : ℕ} (h : P.StopsWithin ok T)
    (hT : T ≤ T') : P.StopsWithin ok T' := by
  obtain ⟨t, ht, a, ha, hok⟩ := h
  exact ⟨t, lt_of_lt_of_le ht hT, a, ha, hok⟩

/-- If `P₁` stops within `T` steps, the interleaved procedure stops within `2T - 1` steps. -/
theorem dovetail_left {P₁ : Proc α} (P₂ : Proc α) {ok : α → Prop} {T : ℕ}
    (h : P₁.StopsWithin ok T) : (dovetail P₁ P₂).StopsWithin ok (2 * T - 1) := by
  obtain ⟨t, ht, a, ha, hok⟩ := h
  exact ⟨2 * t, by omega, a, by simpa using ha, hok⟩

/-- If `P₂` stops within `T` steps, the interleaved procedure stops within `2T` steps. -/
theorem dovetail_right (P₁ : Proc α) {P₂ : Proc α} {ok : α → Prop} {T : ℕ}
    (h : P₂.StopsWithin ok T) : (dovetail P₁ P₂).StopsWithin ok (2 * T) := by
  obtain ⟨t, ht, a, ha, hok⟩ := h
  exact ⟨2 * t + 1, by omega, a, by simpa using ha, hok⟩

/-- **Dovetailing, both bounds known.** If `P₁` stops within `T₁` steps and `P₂` within `T₂`
steps, the interleaved procedure stops within `2 · min T₁ T₂` steps. -/
theorem dovetail_min {P₁ P₂ : Proc α} {ok : α → Prop} {T₁ T₂ : ℕ}
    (h₁ : P₁.StopsWithin ok T₁) (h₂ : P₂.StopsWithin ok T₂) :
    (dovetail P₁ P₂).StopsWithin ok (2 * min T₁ T₂) := by
  rcases le_total T₁ T₂ with h | h
  · rw [min_eq_left h]
    exact (dovetail_left P₂ h₁).mono (by omega)
  · rw [min_eq_right h]
    exact dovetail_right P₁ h₂

/-! ### The stopping time -/

open Classical in
/-- The least `T` such that `P` shows a verified output within `T` steps; `⊤` if it never
does. -/
noncomputable def time (P : Proc α) (ok : α → Prop) : ℕ∞ :=
  if h : ∃ T, P.StopsWithin ok T then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem time_le_of_stopsWithin {P : Proc α} {ok : α → Prop} {T : ℕ}
    (h : P.StopsWithin ok T) : P.time ok ≤ T := by
  classical
  have hex : ∃ T, P.StopsWithin ok T := ⟨T, h⟩
  simp only [time, hex, ↓reduceDIte]
  exact_mod_cast Nat.find_min' hex h

theorem time_eq_top_or {P : Proc α} {ok : α → Prop} :
    P.time ok = ⊤ ∨ ∃ T : ℕ, P.time ok = T ∧ P.StopsWithin ok T := by
  classical
  by_cases h : ∃ T, P.StopsWithin ok T
  · refine Or.inr ⟨Nat.find h, ?_, Nat.find_spec h⟩
    simp only [time, h, ↓reduceDIte]
  · refine Or.inl ?_
    simp only [time, h, ↓reduceDIte]

/-- `P` stops within `T` steps exactly when its stopping time is at most `T`. -/
theorem time_le_iff {P : Proc α} {ok : α → Prop} {T : ℕ} :
    P.time ok ≤ T ↔ P.StopsWithin ok T := by
  refine ⟨fun h => ?_, time_le_of_stopsWithin⟩
  rcases time_eq_top_or (P := P) (ok := ok) with htop | ⟨T', hT', hs⟩
  · rw [htop] at h
    exact absurd h (by simp)
  · rw [hT'] at h
    exact hs.mono (by exact_mod_cast h)

theorem time_dovetail_le_left (P₁ P₂ : Proc α) (ok : α → Prop) :
    (dovetail P₁ P₂).time ok ≤ 2 * P₁.time ok := by
  rcases time_eq_top_or (P := P₁) (ok := ok) with htop | ⟨T, hT, hs⟩
  · rw [htop, ENat.mul_top (by norm_num)]
    exact le_top
  · rw [hT]
    have := time_le_of_stopsWithin ((dovetail_left P₂ hs).mono (by omega : 2 * T - 1 ≤ 2 * T))
    exact_mod_cast this

theorem time_dovetail_le_right (P₁ P₂ : Proc α) (ok : α → Prop) :
    (dovetail P₁ P₂).time ok ≤ 2 * P₂.time ok := by
  rcases time_eq_top_or (P := P₂) (ok := ok) with htop | ⟨T, hT, hs⟩
  · rw [htop, ENat.mul_top (by norm_num)]
    exact le_top
  · rw [hT]
    have := time_le_of_stopsWithin (dovetail_right P₁ hs)
    exact_mod_cast this

/-- **Dovetailing.** The interleaved procedure shows a verified output within twice the
smaller of the two stopping times. The right side is finite as soon as one of the two
procedures ever shows a verified output. -/
theorem time_dovetail_le (P₁ P₂ : Proc α) (ok : α → Prop) :
    (dovetail P₁ P₂).time ok ≤ 2 * min (P₁.time ok) (P₂.time ok) := by
  rcases le_total (P₁.time ok) (P₂.time ok) with h | h
  · rw [min_eq_left h]
    exact time_dovetail_le_left P₁ P₂ ok
  · rw [min_eq_right h]
    exact time_dovetail_le_right P₁ P₂ ok

/-! ### Verifier calls -/

theorem checks_succ (P : Proc α) (n : ℕ) :
    P.checks (n + 1) = P.checks n + if (P n).isSome then 1 else 0 := by
  unfold checks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem checks_mono (P : Proc α) {m n : ℕ} (h : m ≤ n) : P.checks m ≤ P.checks n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem checks_le (P : Proc α) (n : ℕ) : P.checks n ≤ n := by
  simpa [checks] using Finset.card_filter_le (range n) (fun t => (P t).isSome)

/-- In its first `2m` steps the interleaved procedure shows as many outputs as the two
procedures show in their first `m` steps. -/
theorem checks_dovetail (P₁ P₂ : Proc α) (m : ℕ) :
    (dovetail P₁ P₂).checks (2 * m) = P₁.checks m + P₂.checks m := by
  induction m with
  | zero => simp [checks]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, checks_succ, checks_succ, ih, checks_succ,
      checks_succ, dovetail_even, dovetail_odd]
    ring

/-- A procedure that shows an output at one step at most costs at most one verifier call. -/
theorem checks_le_one {P : Proc α}
    (h : ∀ t t', (P t).isSome → (P t').isSome → t = t') (n : ℕ) : P.checks n ≤ 1 := by
  unfold checks
  rw [Finset.card_le_one]
  intro t ht t' ht'
  exact h t t' (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 ht').2

/-- Two procedures that each show an output at one step at most: the interleaved procedure
makes at most two verifier calls, however long it runs. -/
theorem dovetail_checks_le_two {P₁ P₂ : Proc α}
    (h₁ : ∀ t t', (P₁ t).isSome → (P₁ t').isSome → t = t')
    (h₂ : ∀ t t', (P₂ t).isSome → (P₂ t').isSome → t = t') (n : ℕ) :
    (dovetail P₁ P₂).checks n ≤ 2 := by
  have h := checks_mono (dovetail P₁ P₂) (by omega : n ≤ 2 * n)
  rw [checks_dovetail] at h
  have := checks_le_one h₁ n
  have := checks_le_one h₂ n
  omega

/-- **Dovetailing: the statement to cite.** Let `P₁` or `P₂` show an output passing the
verifier within `T` steps, and let the verifier be sound for `Acc`. Then the interleaved
procedure shows at some step `n < 2T` an output `a` with `ok a` and `Acc a`, and up to and
including that step it has made at most `checks P₁ T + checks P₂ T` verifier calls. -/
theorem dovetail_spec {P₁ P₂ : Proc α} {ok Acc : α → Prop} (hsound : ∀ a, ok a → Acc a)
    {T : ℕ} (h : P₁.StopsWithin ok T ∨ P₂.StopsWithin ok T) :
    ∃ n, n < 2 * T ∧ ∃ a, dovetail P₁ P₂ n = some a ∧ ok a ∧ Acc a ∧
      (dovetail P₁ P₂).checks (n + 1) ≤ P₁.checks T + P₂.checks T := by
  have hs : (dovetail P₁ P₂).StopsWithin ok (2 * T) := by
    rcases h with h | h
    · exact (dovetail_left P₂ h).mono (by omega)
    · exact dovetail_right P₁ h
  obtain ⟨n, hn, a, ha, hok⟩ := hs
  refine ⟨n, hn, a, ha, hok, hsound a hok, ?_⟩
  rw [← checks_dovetail]
  exact checks_mono _ (by omega)

/-! ### Witnesses -/

/-- The procedure that shows `a` at step `t₀` and nothing at any other step. -/
def single (t₀ : ℕ) (a : α) : Proc α := fun t => if t = t₀ then some a else none

/-- The procedure that never shows an output. -/
def silent : Proc α := fun _ => none

theorem single_stopsWithin (t₀ : ℕ) (a : α) {ok : α → Prop} (h : ok a) :
    (single t₀ a).StopsWithin ok (t₀ + 1) :=
  ⟨t₀, by omega, a, by simp [single], h⟩

/-- **An instance.** A procedure that never shows an output, dovetailed with one that shows a
verified output at its step `t₀`: the hypotheses of `dovetail_spec` hold with `T = t₀ + 1`,
the first has stopping time `⊤`, and the interleaved procedure has a finite stopping time,
at most `2 (t₀ + 1)`. -/
theorem dovetail_witness (t₀ : ℕ) :
    (silent : Proc ℕ).time (fun a => a = 7) = ⊤ ∧
    (single t₀ 7).StopsWithin (fun a => a = 7) (t₀ + 1) ∧
    (dovetail silent (single t₀ 7)).time (fun a => a = 7) ≤ ((2 * (t₀ + 1) : ℕ) : ℕ∞) := by
  refine ⟨?_, single_stopsWithin t₀ 7 rfl, ?_⟩
  · rcases time_eq_top_or (P := (silent : Proc ℕ)) (ok := fun a => a = 7) with h | ⟨T, -, hs⟩
    · exact h
    · obtain ⟨t, -, a, ha, -⟩ := hs
      simp [silent] at ha
  · exact time_le_of_stopsWithin (dovetail_right _ (single_stopsWithin t₀ 7 rfl))

/-- **The factor two is attained.** In the instance of `dovetail_witness` the interleaved
procedure does not stop within `2 (t₀ + 1) - 1` steps: it needs exactly `2T` steps with
`T = t₀ + 1`. -/
theorem dovetail_right_sharp (t₀ : ℕ) :
    ¬ (dovetail (silent : Proc ℕ) (single t₀ 7)).StopsWithin (fun a => a = 7)
      (2 * (t₀ + 1) - 1) := by
  rintro ⟨n, hn, a, ha, -⟩
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [dovetail_even] at ha
    simp [silent] at ha
  · rw [dovetail_odd] at ha
    have : t ≠ t₀ := by omega
    simp [single, this] at ha

end Proc

end SPLP
