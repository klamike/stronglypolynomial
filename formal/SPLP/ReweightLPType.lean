import Mathlib
import SPLP.Reweight
import SPLP.ReweightConst

/-!
# Why the doubled set hits the optimal basis: LP-type problems

`SPLP/Reweight.lean` assumes that every doubled set contains an element of a fixed set `B`.
This file derives that hypothesis from the two axioms of an LP-type problem. Linear
programming itself is not formalized.

An `LPType H Λ` is a function `f` from finite sets of constraints to a partially ordered set
with

* monotonicity: `F ⊆ G → f F ≤ f G`;
* locality: if `F ⊆ G`, `f F = f G` and `f G < f (insert h G)`, then `f F < f (insert h F)`.

A constraint `h` *violates* `R` if `f R < f (insert h R)`.

**What is proved.**

* `LPType.f_union_eq_of_no_violator`: if no element of `G` violates `R`, then
  `f (R ∪ G) = f R`.
* `LPType.exists_basis_violator`: if `f B = f univ` (`B` determines the optimum; it need not
  be unique or minimal) and `f R ≠ f univ` (the optimum of the sample `R` is not the global
  optimum), then some element of `B` violates `R`.
* `LPType.violators_inter_nonempty`: the same for the finite set of violators.
* `lptype_rounds`: the bound of `reweight_rounds` for a run in which round `t` doubles the
  violators of a sample `R t`. Hypotheses: every one of the first `T` rounds is light, and
  its sample does not already attain the global optimum. `lptype_rounds_clarkson` is the
  same with Clarkson's `ρ = 2/(9d−1)` and the constant `2.13`.
* `maxProblem`, `lptype_witness`: an LP-type problem (the maximum of a set of indices) and a
  run of two rounds on 12 constraints in which all hypotheses of `lptype_rounds` hold.

**Assumed, not proved:** lightness. In Clarkson's algorithm it holds for a random sample
with probability at least `1/2`; that sampling lemma is outside this library. How the
samples `R t` are chosen plays no role here.
-/

namespace SPLP.Reweight

open Finset Real

/-- An LP-type problem: a monotone, local function on finite sets of constraints. -/
structure LPType (H : Type*) [DecidableEq H] (Λ : Type*) [PartialOrder Λ] where
  /-- The optimal value of the constraints in a set. -/
  f : Finset H → Λ
  mono : ∀ F G : Finset H, F ⊆ G → f F ≤ f G
  locality : ∀ (F G : Finset H) (h : H), F ⊆ G → f F = f G → f G < f (insert h G) →
    f F < f (insert h F)

namespace LPType

variable {H : Type*} [DecidableEq H] {Λ : Type*} [PartialOrder Λ] (P : LPType H Λ)

/-- `h` violates `R`: adding `h` to `R` increases the value. -/
def Violates (R : Finset H) (h : H) : Prop := P.f R < P.f (insert h R)

/-- If no element of `G` violates `R`, adding all of `G` to `R` does not change the value. -/
theorem f_union_eq_of_no_violator (R G : Finset H) (hG : ∀ h ∈ G, ¬ P.Violates R h) :
    P.f (R ∪ G) = P.f R := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert h G _ ih =>
    have ih := ih fun x hx => hG x (mem_insert_of_mem hx)
    rw [union_insert]
    by_contra hne
    have hle : P.f (R ∪ G) ≤ P.f (insert h (R ∪ G)) := P.mono _ _ (subset_insert _ _)
    have hlt : P.f (R ∪ G) < P.f (insert h (R ∪ G)) :=
      lt_of_le_of_ne hle (by rw [ih]; exact Ne.symm hne)
    exact hG h (mem_insert_self _ _) (P.locality R (R ∪ G) h subset_union_left ih.symm hlt)

variable [Fintype H]

/-- **Hitting.** If `B` attains the global value and the sample `R` does not, then some
element of `B` violates `R`. -/
theorem exists_basis_violator (B R : Finset H) (hB : P.f B = P.f univ)
    (hR : P.f R ≠ P.f univ) : ∃ b ∈ B, P.Violates R b := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have h1 := P.f_union_eq_of_no_violator R B hno
  have h2 : P.f univ ≤ P.f R := by
    rw [← hB, ← h1]; exact P.mono _ _ subset_union_right
  exact hR (le_antisymm (P.mono _ _ (subset_univ R)) h2)

/-- A sample that has a violator does not attain the global value. -/
theorem ne_of_violates {R : Finset H} {h : H} (hv : P.Violates R h) : P.f R ≠ P.f univ := by
  intro e
  have h1 := P.mono (insert h R) univ (subset_univ _)
  rw [← e] at h1
  exact lt_irrefl _ (lt_of_lt_of_le hv h1)

variable [DecidableLT Λ]

/-- The set of constraints that violate `R`. -/
def violators (R : Finset H) : Finset H := univ.filter fun h => P.f R < P.f (insert h R)

theorem mem_violators {R : Finset H} {h : H} : h ∈ P.violators R ↔ P.Violates R h := by
  simp [violators, Violates]

/-- If `B` attains the global value and the sample `R` does not, the set of violators of `R`
contains an element of `B`. -/
theorem violators_inter_nonempty (B R : Finset H) (hB : P.f B = P.f univ)
    (hR : P.f R ≠ P.f univ) : (P.violators R ∩ B).Nonempty := by
  obtain ⟨b, hb, hv⟩ := P.exists_basis_violator B R hB hR
  exact ⟨b, mem_inter.mpr ⟨P.mem_violators.mpr hv, hb⟩⟩

end LPType

variable {H : Type*} [Fintype H] [DecidableEq H] {Λ : Type*} [PartialOrder Λ] [DecidableLT Λ]

/-- **Reweighting for an LP-type problem.** `B` attains the global value; round `t` doubles
the weights of the violators of a sample `R t`. If in each of the first `T` rounds the
violators carry at most `ρ` times the current total weight and the sample does not attain the
global value, then `T·(log 2 − d·log(1+ρ)) ≤ ∑_{h ∈ B} log(W₀/(d·w₀ h))` with `d = |B|`. -/
theorem lptype_rounds (P : LPType H Λ) (B : Finset H) (hB : P.f B = P.f univ) {w₀ : H → ℝ}
    (hw : ∀ h, 0 < w₀ h) (R : ℕ → Finset H) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ P.violators (R t), weights w₀ (fun t => P.violators (R t)) t h
      ≤ ρ * ∑ h, weights w₀ (fun t => P.violators (R t)) t h)
    (hR : ∀ t < T, P.f (R t) ≠ P.f univ) :
    (T : ℝ) * (log 2 - B.card * log (1 + ρ))
      ≤ ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) :=
  reweight_rounds hw (fun t => P.violators (R t)) B hρ T light
    fun t ht => P.violators_inter_nonempty B (R t) hB (hR t ht)

/-- **Reweighting for an LP-type problem, Clarkson's `ρ = 2/(9d−1)`**: at most
`2.13 · ∑_{h ∈ B} log(W₀/(d·w₀ h))` rounds that are light and whose sample does not attain
the global value. -/
theorem lptype_rounds_clarkson (P : LPType H Λ) (B : Finset H) (hB : P.f B = P.f univ)
    {w₀ : H → ℝ} (hw : ∀ h, 0 < w₀ h) (R : ℕ → Finset H) (T : ℕ)
    (light : ∀ t < T, ∑ h ∈ P.violators (R t), weights w₀ (fun t => P.violators (R t)) t h
      ≤ 2 / (9 * B.card - 1) * ∑ h, weights w₀ (fun t => P.violators (R t)) t h)
    (hR : ∀ t < T, P.f (R t) ≠ P.f univ) :
    (T : ℝ) ≤ 2.13 * ∑ h ∈ B, log ((∑ h, w₀ h) / (B.card * w₀ h)) :=
  reweight_rounds_clarkson hw (fun t => P.violators (R t)) B T light
    fun t ht => P.violators_inter_nonempty B (R t) hB (hR t ht)

/-! ### A witness -/

/-- The LP-type problem on `Fin n` whose value is the largest index in the set (0 for the
empty set). Every nonempty set has a basis of size 1. -/
def maxProblem (n : ℕ) : LPType (Fin n) ℕ where
  f G := G.sup fun i => (i : ℕ)
  mono _ _ h := sup_mono h
  locality F G h _ e hlt := by
    rw [sup_insert] at hlt ⊢
    rw [e]; exact hlt

/-- The hypotheses of `lptype_rounds` hold in a concrete case: the problem `maxProblem 12`,
`B = {11}`, weights 1, `ρ = 1/3`, samples `{9}` (violators `{10, 11}`) and then `{10}`
(violators `{11}`). -/
theorem lptype_witness :
    ∃ (B : Finset (Fin 12)) (R : ℕ → Finset (Fin 12)),
      (maxProblem 12).f B = (maxProblem 12).f univ ∧ B.card = 1 ∧
      (∀ t < 2, (maxProblem 12).f (R t) ≠ (maxProblem 12).f univ) ∧
      (∀ t < 2, ∑ h ∈ (maxProblem 12).violators (R t),
          weights (fun _ => (1 : ℝ)) (fun t => (maxProblem 12).violators (R t)) t h
        ≤ (1 / 3 : ℝ) * ∑ h, weights (fun _ => (1 : ℝ))
            (fun t => (maxProblem 12).violators (R t)) t h) := by
  refine ⟨{11}, fun t => if t = 0 then {9} else {10}, by decide, by decide, ?_, ?_⟩
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> decide
  · have hV : (fun t : ℕ => (maxProblem 12).violators (if t = 0 then {9} else {10}))
        = fun t => if t = 0 then {10, 11} else {11} := by
      funext t
      split_ifs <;> decide
    have hV0 : (maxProblem 12).violators {9} = {10, 11} := by decide
    have hV1 : (maxProblem 12).violators {10} = {11} := by decide
    simp only [hV]
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp [weights, hV0]; norm_num
    · have e : (∑ h, weights (fun _ : Fin 12 => (1 : ℝ))
          (fun t => if t = 0 then {10, 11} else {11}) 1 h) = 14 := by
        change total (double _ _) = 14
        rw [total_double]; simp [weights, total]; norm_num
      rw [e]
      simp [weights, double, hV1]; norm_num

end SPLP.Reweight
