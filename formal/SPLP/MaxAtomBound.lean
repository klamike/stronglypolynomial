import Mathlib
import SPLP.TranscriptMaxAtom

/-!
# Max-atom systems: a solvable system has a solution in a bounded range

`SPLP/TranscriptMaxAtom.lean` relates the survival of an infeasible hypothesis to the
solvability of a max-atom system in a range `[-R, R]`. The max-atom problem asks for a
solution in the integers, without a range. This file proves a bound that connects the two,
so that it need not be recalled from the literature.

* `maxAtom_solvable_iff_bounded`: if `|k| ≤ K` for every constraint and `|V| · K ≤ R`, the
  system has an integer solution if and only if it has one with all values in `[-R, R]`.
  Proof: given a solution `x`, replace the value `s` by the number of integers below `s`
  that lie in some interval `[x_v, x_v + K)` (`squeeze`). This keeps the order, shortens no
  difference below `min (difference, K)` and lengthens none, and its values lie in
  `[0, |V| · K]`.
* `maxAtom_survivor_iff_solvable` (headline): under the same bound and `R ≥ 1`, some
  infeasible hypothesis with integer demands in `[-R, R]` agrees with every answer of
  `maxAtomTranscript R vs sys` if and only if the system has an integer solution.

The transcript has `2|V| + 1` coordinates and `1 + 2|V| + |sys|` queries, and its prices are
integers of absolute value at most `2R + 1 + K`; with `R = max (1, |V| · K)` their binary
length is polynomial in that of the system. That remark, and the equivalence of the
max-atom problem with mean-payoff games, are not formalized.
-/

namespace SPLP

open Finset

variable {V : Type*}

/-- The integers that lie in an interval `[x_v, x_v + K)`. -/
def nearSet [Fintype V] (x : V → ℤ) (K : ℕ) : Finset ℤ :=
  univ.biUnion fun v => Finset.Ico (x v) (x v + K)

/-- The number of integers below `s` that lie in some interval `[x_v, x_v + K)`. -/
def squeeze [Fintype V] (x : V → ℤ) (K : ℕ) (s : ℤ) : ℤ :=
  (((nearSet x K).filter (· < s)).card : ℤ)

theorem squeeze_nonneg [Fintype V] (x : V → ℤ) (K : ℕ) (s : ℤ) : 0 ≤ squeeze x K s :=
  Int.natCast_nonneg _

theorem squeeze_le [Fintype V] (x : V → ℤ) (K : ℕ) (s : ℤ) :
    squeeze x K s ≤ (Fintype.card V * K : ℕ) := by
  have h1 : ((nearSet x K).filter (· < s)).card ≤ (nearSet x K).card := card_filter_le _ _
  have h2 : (nearSet x K).card ≤ ∑ v : V, (Finset.Ico (x v) (x v + K)).card :=
    card_biUnion_le
  have h3 : ∑ v : V, (Finset.Ico (x v) (x v + K)).card = Fintype.card V * K := by
    simp [Int.card_Ico]
  simp only [squeeze]
  exact_mod_cast (h1.trans h2).trans h3.le

/-- The difference of two values of `squeeze` counts the integers in between. -/
theorem squeeze_sub [Fintype V] (x : V → ℤ) (K : ℕ) {t s : ℤ} (hts : t ≤ s) :
    squeeze x K s - squeeze x K t = (((nearSet x K).filter (fun j => t ≤ j ∧ j < s)).card : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := (nearSet x K).filter (· < s))
    (fun j => j < t)
  have e1 : ((nearSet x K).filter (· < s)).filter (fun j => j < t)
      = (nearSet x K).filter (· < t) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have e2 : ((nearSet x K).filter (· < s)).filter (fun j => ¬ j < t)
      = (nearSet x K).filter (fun j => t ≤ j ∧ j < s) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, by omega⟩
  rw [e1, e2] at h
  simp only [squeeze]
  omega

/-- `squeeze` lengthens no difference. -/
theorem squeeze_sub_le [Fintype V] (x : V → ℤ) (K : ℕ) {t s : ℤ} (hts : t ≤ s) :
    squeeze x K s - squeeze x K t ≤ s - t := by
  rw [squeeze_sub x K hts]
  have hsub : (nearSet x K).filter (fun j => t ≤ j ∧ j < s) ⊆ Finset.Ico t s := by
    intro j hj
    rw [mem_filter] at hj
    exact Finset.mem_Ico.2 hj.2
  have := card_le_card hsub
  rw [Int.card_Ico] at this
  omega

/-- Above a value `x_u`, `squeeze` shortens no difference below `min (difference, K)`. -/
theorem le_squeeze_sub [Fintype V] (x : V → ℤ) (K : ℕ) (u : V) {s : ℤ} (hus : x u ≤ s) :
    min (s - x u) K ≤ squeeze x K s - squeeze x K (x u) := by
  rw [squeeze_sub x K hus]
  have hsub : Finset.Ico (x u) (min s (x u + K)) ⊆
      (nearSet x K).filter (fun j => x u ≤ j ∧ j < s) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [mem_filter]
    refine ⟨?_, hj.1, by omega⟩
    simp only [nearSet, mem_biUnion, mem_univ, true_and]
    exact ⟨u, Finset.mem_Ico.2 ⟨hj.1, by omega⟩⟩
  have := card_le_card hsub
  rw [Int.card_Ico] at this
  omega

/-- If `x` satisfies a constraint with `|k| ≤ K`, so does `squeeze x K ∘ x`. -/
theorem MaxAtom.holds_squeeze [Fintype V] (x : V → ℤ) (K : ℕ) (t : MaxAtom V)
    (hk : |t.k| ≤ K) (h : t.Holds x) : t.Holds (fun v => squeeze x K (x v)) := by
  simp only [MaxAtom.Holds] at h ⊢
  have hk' := abs_le.1 hk
  -- `m` is the larger of `b`, `c`
  obtain ⟨m, hm, hmax⟩ : ∃ m, (m = t.b ∨ m = t.c) ∧ max (x t.b) (x t.c) = x m := by
    rcases le_total (x t.b) (x t.c) with hbc | hbc
    · exact ⟨t.c, Or.inr rfl, max_eq_right hbc⟩
    · exact ⟨t.b, Or.inl rfl, max_eq_left hbc⟩
  rw [hmax] at h
  have hle : squeeze x K (x m) ≤ max (squeeze x K (x t.b)) (squeeze x K (x t.c)) := by
    rcases hm with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  rcases le_total (x t.a) (x m) with ham | hma
  · have := le_squeeze_sub x K t.a ham
    have hmin : -t.k ≤ min (x m - x t.a) K := le_min (by omega) (by omega)
    omega
  · have := squeeze_sub_le x K hma
    omega

/-- **A solvable max-atom system has a solution in a bounded range.** If `|k| ≤ K` for every
constraint and `|V| · K ≤ R`, the system has an integer solution if and only if it has one
with all values in `[-R, R]`. -/
theorem maxAtom_solvable_iff_bounded [Fintype V] (sys : List (MaxAtom V)) (K : ℕ)
    (hK : ∀ t ∈ sys, |t.k| ≤ K) (R : ℕ) (hR : Fintype.card V * K ≤ R) :
    (∃ x : V → ℤ, ∀ t ∈ sys, t.Holds x) ↔ MaxAtomSolvable R sys := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => squeeze x K (x v), fun v => ?_, fun t ht => ?_⟩
    · have h1 := squeeze_nonneg x K (x v)
      have h2 := squeeze_le x K (x v)
      have h3 : ((Fintype.card V * K : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
      show -(R : ℤ) ≤ squeeze x K (x v) ∧ squeeze x K (x v) ≤ (R : ℤ)
      constructor <;> omega
    · exact t.holds_squeeze x K (hK t ht) (hx t ht)
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩

/-- **An infeasible hypothesis survives the transcript exactly when the max-atom system has
an integer solution.** `sys` a list of constraints `x_a ≤ max (x_b, x_c) + k` on the
variables `V` with `|k| ≤ K`, `vs` a list containing every variable, `R ≥ 1` and
`|V| · K ≤ R`. There is an infeasible hypothesis with integer demands in `[-R, R]` on the
coordinates `Option (V × Bool)` that agrees with every answer of `maxAtomTranscript R vs sys`
(weak convention) if and only if the system has a solution in the integers. -/
theorem maxAtom_survivor_iff_solvable [Fintype V] [DecidableEq V] {R : ℕ} (hR : 1 ≤ R)
    (vs : List V) (hvs : ∀ v, v ∈ vs) (sys : List (MaxAtom V)) (K : ℕ)
    (hK : ∀ t ∈ sys, |t.k| ≤ K) (hRK : Fintype.card V * K ≤ R) :
    (∃ H : Hyp (Option (V × Bool)) (Fin (2 * R + 1)), ¬ H.Feasible (intVal R) ∧
        H.Survives (intVal R) (maxAtomTranscript R vs sys)) ↔
      ∃ x : V → ℤ, ∀ t ∈ sys, t.Holds x :=
  (maxAtom_survivor_iff hR vs hvs sys).trans (maxAtom_solvable_iff_bounded sys K hK R hRK).symm

end SPLP
