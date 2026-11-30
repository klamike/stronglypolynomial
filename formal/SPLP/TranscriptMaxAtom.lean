import Mathlib
import SPLP.Halving
import SPLP.TranscriptPin

/-!
# Deciding whether an infeasible hypothesis survives a transcript decides max-atom systems

A max-atom constraint on integer variables indexed by `V` is `x_a ≤ max (x_b, x_c) + k`
(`MaxAtom`, `MaxAtom.Holds`); a system is a finite list of them, and `MaxAtomSolvable R sys`
says that it has a solution with all values in `[-R, R]`.

For a system `sys`, a list `vs` containing every variable and a range `R ≥ 1`,
`maxAtomTranscript R vs sys` is a transcript of `1 + 2 · vs.length + sys.length` queries on
the coordinates `Option (V × Bool)`: an anchor `none` and two coordinates `(v, false)`,
`(v, true)` for every variable. All prices are integers; they lie between `-(2R + 1)` and
`R + 1` except on one coordinate of each constraint query, where the price is `k - 2R`. The
queries:

* `pinI _ R` (see `SPLP/TranscriptPin.lean`);
* for every variable `v`, `atomI R (v, false) (v, true) (v, true) 0` and
  `atomI R (v, true) (v, false) (v, false) 0`, which force both copies of `v` to carry the
  slot `+` with the same demand;
* for every constraint `t`, `atomI R (t.a, false) (t.b, true) (t.c, true) t.k`.

Here `atomI R a b c k` has price `0` on the anchor, price `-(2R + 1)` on `b` and `c` with
label `+`, price `k - 2R` on `a`, price `0` on the other coordinates, and label `-` on
everything except `b` and `c`. `consistent_atomI_iff`: a pinned hypothesis agrees with it
exactly when it carries `(j, +)` for `j = b` or `j = c` and, if it carries `(a, +)`, the
demand there is at most the demand on `(j, +)` plus `k`.

`maxAtom_survivor_iff` (headline): some infeasible hypothesis with integer demands in
`[-R, R]` agrees with every answer of the transcript (weak convention) if and only if the
system has a solution in `[-R, R]`. `maxAtomSolvable_example`, `not_maxAtomSolvable_example`:
both cases occur.

The max-atom problem (does a system have a solution in the integers, the `k` given in
binary) is polynomially equivalent to deciding the winner of a mean-payoff game, a problem
in NP ∩ coNP for which no polynomial algorithm is known (Möhring, Skutella and Stork 2004;
Bezem, Nieuwenhuis and Rodríguez-Carbonell 2008; Atserias and Maneva 2011). These are facts
recalled from the literature: they are not formalized here, the references were not
checked, and no complexity class is defined in this library. The theorem is the equivalence
only. `SPLP/MaxAtomBound.lean` removes the range: for `R ≥ |V| · max |k|` the system has a
solution in `[-R, R]` as soon as it has one in the integers. The theorem concerns
transcripts given from outside, with prices outside the box `[-R, R]`; nothing is shown
about transcripts that a search produces itself.

By `Hyp.survives_iff_consistentAt_of_infeasible` the same holds with the preprint's
convention for labels. The equivalence was checked by enumeration of all hypotheses for
random systems on up to 3 variables before it was formalized (`notes/fd/check_fd.py`).
-/

namespace SPLP

open Finset

variable {κ V : Type*}

/-! ### Max-atom systems -/

/-- The constraint `x_a ≤ max (x_b, x_c) + k`. -/
structure MaxAtom (V : Type*) where
  a : V
  b : V
  c : V
  k : ℤ

/-- The assignment `x` satisfies the constraint. -/
def MaxAtom.Holds (x : V → ℤ) (t : MaxAtom V) : Prop := x t.a ≤ max (x t.b) (x t.c) + t.k

/-- The system has a solution with all values in `[-R, R]`. -/
def MaxAtomSolvable (R : ℕ) (sys : List (MaxAtom V)) : Prop :=
  ∃ x : V → ℤ, (∀ v, -(R : ℤ) ≤ x v ∧ x v ≤ R) ∧ ∀ t ∈ sys, t.Holds x

/-- A solvable system: `x_0 ≤ max (x_1, x_1) - 1`, in any range `R ≥ 1`. -/
theorem maxAtomSolvable_example (R : ℕ) (hR : 1 ≤ R) :
    MaxAtomSolvable R [(⟨false, true, true, -1⟩ : MaxAtom Bool)] := by
  refine ⟨fun v => if v then 1 else 0, fun v => ?_, ?_⟩
  · cases v <;> simp; omega
  · simp [MaxAtom.Holds]

/-- A system without solution in any range: `x_v ≤ max (x_v, x_v) - 1`. -/
theorem not_maxAtomSolvable_example (R : ℕ) (v : V) :
    ¬ MaxAtomSolvable R [(⟨v, v, v, -1⟩ : MaxAtom V)] := by
  rintro ⟨x, -, h⟩
  have := h _ (List.mem_singleton.2 rfl)
  simp only [MaxAtom.Holds, max_self] at this
  omega

/-! ### One query per constraint -/

/-- Price `0` on the anchor; `-(2R + 1)` on `b` and `c`, with label `+`; `k - 2R` on `a`;
`0` on the other coordinates; label `-` on everything except `b` and `c`. -/
def atomI [DecidableEq κ] (R : ℕ) (a b c : κ) (k : ℤ) : (Option κ → ℤ) × (Option κ → Bool) :=
  (fun i => i.elim 0 (fun w => if w = b ∨ w = c then -(2 * (R : ℤ) + 1) else
      if w = a then k - 2 * (R : ℤ) else 0),
   fun i => i.elim false (fun w => decide (w = b ∨ w = c)))

/-- **What one constraint query says.** `R ≥ 1`, `a` different from `b` and `c`. A pinned
hypothesis agrees with `atomI R a b c k` exactly when it carries `(j, +)` for `j = b` or
`j = c` and, if it carries `(a, +)`, the demand there is at most the demand on `(j, +)` plus
`k`. -/
theorem consistent_atomI_iff [DecidableEq κ] {R : ℕ} (hR : 1 ≤ R)
    {H : Hyp (Option κ) (Fin (2 * R + 1))} (hp : Pinned R H) {a b c : κ} (hab : a ≠ b)
    (hac : a ≠ c) (k : ℤ) :
    H.ConsistentAtPos (intVal R) (castQ (atomI R a b c k)).1 (castQ (atomI R a b c k)).2 ↔
      ∃ j, (j = b ∨ j = c) ∧ (some j, true) ∈ H.S ∧
        ((some a, true) ∈ H.S →
          dem R (H.a (some a, true)) ≤ dem R (H.a (some j, true)) + k) := by
  have hna : ¬ (a = b ∨ a = c) := by
    rintro (h | h)
    · exact hab h
    · exact hac h
  constructor
  · intro hc
    have hpos : ∃ s ∈ H.S, 0 < isur R H (atomI R a b c k).1 s := by
      refine ⟨_, hp.pos, ?_⟩
      rw [isur_true, hp.apos]
      simp only [atomI, Option.elim_none]
      omega
    obtain ⟨r, hr, hrz, habove⟩ := exists_right_above_wrong_int hc hpos
    have h1 := habove _ hp.pos (by simp [atomI])
    rcases hp.slot_cases hr with rfl | rfl | ⟨w, rfl⟩
    · simp [atomI] at hrz
    · rw [isur_true, isur_false, hp.apos, hp.aneg] at h1
      simp only [atomI, Option.elim_none] at h1
      omega
    · have hw : w = b ∨ w = c := by simpa [atomI] using hrz
      refine ⟨w, hw, hr, fun ha => ?_⟩
      have h2 := habove _ ha (by simp [atomI, hna])
      rw [isur_true, isur_true] at h2
      simp only [atomI, Option.elim_some, hw, hna, ↓reduceIte] at h2
      omega
  · rintro ⟨j, hj, hjS, hle⟩
    have hdj := dem_ge R (H.a (some j, true))
    refine consistentAtPos_of_above_int hjS (fun w hw hwz => ?_)
    rcases hp.slot_cases hw with rfl | rfl | ⟨u, rfl⟩
    · rw [isur_true, isur_true, hp.apos]
      simp only [atomI, Option.elim_none, Option.elim_some, hj, ↓reduceIte]
      omega
    · simp [atomI] at hwz
    · have hu : ¬ (u = b ∨ u = c) := by simpa [atomI] using hwz
      have hdu := dem_le R (H.a (some u, true))
      rw [isur_true, isur_true]
      by_cases hua : u = a
      · subst hua
        have := hle hw
        simp only [atomI, Option.elim_some, hj, hu, ↓reduceIte]
        omega
      · simp only [atomI, Option.elim_some, hj, hu, hua, ↓reduceIte]
        omega

/-! ### The transcript of a system -/

/-- The transcript of a max-atom system: the pinning query, two queries for every variable
in `vs`, one query for every constraint. -/
def maxAtomTranscript [DecidableEq V] (R : ℕ) (vs : List V) (sys : List (MaxAtom V)) :
    Transcript (Option (V × Bool)) :=
  castQ (pinI (V × Bool) R) ::
    (vs.map (fun v => castQ (atomI R (v, false) (v, true) (v, true) 0)) ++
      (vs.map (fun v => castQ (atomI R (v, true) (v, false) (v, false) 0)) ++
        sys.map (fun t => castQ (atomI R (t.a, false) (t.b, true) (t.c, true) t.k))))

theorem maxAtomTranscript_length [DecidableEq V] (R : ℕ) (vs : List V)
    (sys : List (MaxAtom V)) :
    (maxAtomTranscript R vs sys).length = 1 + 2 * vs.length + sys.length := by
  simp [maxAtomTranscript]
  omega

/-- The hypothesis of an assignment: `x ≥ R`, `x ≤ R - 1` on the anchor and the demand
`x_v` on `((v, c), +)` for both copies `c` of every variable. -/
def assignHyp [Fintype V] [DecidableEq V] (R : ℕ) (x : V → ℤ) :
    Hyp (Option (V × Bool)) (Fin (2 * R + 1)) where
  S := insert (none, true) (insert (none, false) (univ.image fun w : V × Bool => (some w, true)))
  ne := ⟨(none, true), by simp⟩
  a := fun s => match s with
    | (none, true) => mkDem R R
    | (none, false) => mkDem R (1 - R)
    | (some w, _) => mkDem R (x w.1)

theorem assignHyp_pinned [Fintype V] [DecidableEq V] (R : ℕ) (hR : 1 ≤ R) (x : V → ℤ) :
    Pinned R (assignHyp R x) where
  pos := by simp [assignHyp]
  neg := by simp [assignHyp]
  apos := by
    have : (assignHyp R x).a (none, true) = mkDem R R := rfl
    rw [this, dem_mkDem] <;> omega
  aneg := by
    have : (assignHyp R x).a (none, false) = mkDem R (1 - R) := rfl
    rw [this, dem_mkDem] <;> omega
  noNeg := by
    intro w hw
    simp [assignHyp] at hw

theorem some_mem_assignHyp [Fintype V] [DecidableEq V] (R : ℕ) (x : V → ℤ) (w : V × Bool) :
    (some w, true) ∈ (assignHyp R x).S := by
  simp [assignHyp]

theorem dem_assignHyp [Fintype V] [DecidableEq V] (R : ℕ) (x : V → ℤ)
    (hx : ∀ v, -(R : ℤ) ≤ x v ∧ x v ≤ R) (w : V × Bool) :
    dem R ((assignHyp R x).a (some w, true)) = x w.1 := by
  have : (assignHyp R x).a (some w, true) = mkDem R (x w.1) := rfl
  rw [this, dem_mkDem R (hx w.1).1 (hx w.1).2]

/-- **An infeasible hypothesis survives the transcript exactly when the system is solvable.**
`R ≥ 1`, `sys` a list of max-atom constraints on the variables `V`, `vs` a list containing
every variable. There is an infeasible hypothesis with integer demands in `[-R, R]` on the
coordinates `Option (V × Bool)` that agrees with every answer of `maxAtomTranscript R vs sys`
(weak convention) if and only if `sys` has a solution with all values in `[-R, R]`. -/
theorem maxAtom_survivor_iff [Fintype V] [DecidableEq V] {R : ℕ} (hR : 1 ≤ R) (vs : List V)
    (hvs : ∀ v, v ∈ vs) (sys : List (MaxAtom V)) :
    (∃ H : Hyp (Option (V × Bool)) (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
        H.Survives (intVal R) (maxAtomTranscript R vs sys)) ↔ MaxAtomSolvable R sys := by
  constructor
  · rintro ⟨H, hinf, hs⟩
    have hp : Pinned R H := pinned_of_consistent hinf (hs _ (by simp [maxAtomTranscript]))
    -- both copies of every variable are present, with the same demand
    have hcopy : ∀ v : V, (some (v, true), true) ∈ H.S ∧ (some (v, false), true) ∈ H.S ∧
        dem R (H.a (some (v, false), true)) = dem R (H.a (some (v, true), true)) := by
      intro v
      have h1 := hs (castQ (atomI R (v, false) (v, true) (v, true) 0)) (by
        simp only [maxAtomTranscript, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨v, hvs v, rfl⟩))
      have h2 := hs (castQ (atomI R (v, true) (v, false) (v, false) 0)) (by
        simp only [maxAtomTranscript, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr (Or.inl ⟨v, hvs v, rfl⟩)))
      obtain ⟨j, hj, hjS, hle⟩ :=
        (consistent_atomI_iff hR hp (by simp) (by simp) 0).1 h1
      obtain ⟨j', hj', hjS', hle'⟩ :=
        (consistent_atomI_iff hR hp (by simp) (by simp) 0).1 h2
      have ej : j = (v, true) := hj.elim id id
      have ej' : j' = (v, false) := hj'.elim id id
      subst ej
      subst ej'
      have := hle hjS'
      have := hle' hjS
      exact ⟨hjS, hjS', by omega⟩
    refine ⟨fun v => dem R (H.a (some (v, true), true)), fun v => ⟨dem_ge R _, dem_le R _⟩, ?_⟩
    intro t ht
    have h1 := hs (castQ (atomI R (t.a, false) (t.b, true) (t.c, true) t.k)) (by
      simp only [maxAtomTranscript, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))
    obtain ⟨j, hj, -, hle⟩ := (consistent_atomI_iff hR hp (by simp) (by simp) t.k).1 h1
    have h2 := hle (hcopy t.a).2.1
    rw [(hcopy t.a).2.2] at h2
    simp only [MaxAtom.Holds]
    rcases hj with rfl | rfl
    · have := le_max_left (dem R (H.a (some (t.b, true), true)))
        (dem R (H.a (some (t.c, true), true)))
      omega
    · have := le_max_right (dem R (H.a (some (t.b, true), true)))
        (dem R (H.a (some (t.c, true), true)))
      omega
  · rintro ⟨x, hx, hsys⟩
    have hp := assignHyp_pinned R hR x
    refine ⟨assignHyp R x, hp.infeasible, ?_⟩
    intro q hq
    simp only [maxAtomTranscript, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hp.consistent_pin
    · refine (consistent_atomI_iff hR hp (by simp) (by simp) 0).2
        ⟨(v, true), Or.inl rfl, some_mem_assignHyp R x _, fun _ => ?_⟩
      rw [dem_assignHyp R x hx, dem_assignHyp R x hx]
      simp
    · refine (consistent_atomI_iff hR hp (by simp) (by simp) 0).2
        ⟨(v, false), Or.inl rfl, some_mem_assignHyp R x _, fun _ => ?_⟩
      rw [dem_assignHyp R x hx, dem_assignHyp R x hx]
      simp
    · have h := hsys t ht
      simp only [MaxAtom.Holds] at h
      have h' : x t.a - t.k ≤ x t.b ∨ x t.a - t.k ≤ x t.c := by
        rcases le_total (x t.b) (x t.c) with hbc | hbc
        · rw [max_eq_right hbc] at h
          exact Or.inr (by omega)
        · rw [max_eq_left hbc] at h
          exact Or.inl (by omega)
      rcases h' with h' | h'
      · refine (consistent_atomI_iff hR hp (by simp) (by simp) t.k).2
          ⟨(t.b, true), Or.inl rfl, some_mem_assignHyp R x _, fun _ => ?_⟩
        rw [dem_assignHyp R x hx, dem_assignHyp R x hx]
        simp only
        omega
      · refine (consistent_atomI_iff hR hp (by simp) (by simp) t.k).2
          ⟨(t.c, true), Or.inr rfl, some_mem_assignHyp R x _, fun _ => ?_⟩
        rw [dem_assignHyp R x hx, dem_assignHyp R x hx]
        simp only
        omega

/-- `maxAtom_survivor_iff` with the variables listed by an enumeration of `V`. -/
theorem maxAtom_survivor_iff_univ [Fintype V] [DecidableEq V] {R : ℕ} (hR : 1 ≤ R)
    (sys : List (MaxAtom V)) :
    (∃ H : Hyp (Option (V × Bool)) (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
        H.Survives (intVal R) (maxAtomTranscript R (univ : Finset V).toList sys)) ↔
      MaxAtomSolvable R sys :=
  maxAtom_survivor_iff hR _ (fun v => by simp) sys

end SPLP
