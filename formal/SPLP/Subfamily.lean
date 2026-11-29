import Mathlib
import SPLP.HalvingRobust
import SPLP.HybridSearch

/-!
# Which subfamilies of hypotheses suffice

A search has to refute every infeasible hypothesis (`Strat.exists_of_refuter`). Refuting a
subfamily is enough when every infeasible hypothesis lies above a member of it in the
following order. Labels are judged with the weak convention `Hyp.ConsistentAtPos`.

* `Hyp.Below val H' H`: `H'` agrees with every answer that `H` agrees with.
  `refutes_of_below`: a tree that refutes a family `P` refutes every hypothesis that lies
  above a member of `P`.
* `Hyp.below_of_shift`: lowering all demands of a hypothesis by one constant `c ≥ 0` gives a
  hypothesis below it. `Hyp.shift_consistentAtPos_iff`: for two infeasible hypotheses that
  differ by a constant, agreement is the same.
* `exists_small_gap_below`: with integer demands, below every infeasible hypothesis there is
  an infeasible one on the same slots in which every coordinate has `l + b ≤ 2` (the demands
  `x ≥ l`, `x ≤ -b` contradict each other by at most 2). So only these need refuting.
* `full_support_of_consistent`: small supports do **not** suffice. For at least three
  coordinates and any `L > 0`, there are `2N` queries with all coordinates in `[-3L, 3L]`
  and answers such that every infeasible hypothesis that agrees with all of them carries all
  `2N` slots. `fullPin_consistent`, `fullPin_infeasible`: for `L = 1` such a hypothesis
  exists (demands `x_i ≥ 1` and `x_i ≤ 0` on every coordinate), so the statement is not empty.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### The order -/

/-- `H'` agrees with every answer that `H` agrees with. -/
def Hyp.Below (val : V → ℝ) (H' H : Hyp ι V) : Prop :=
  ∀ p z, H.ConsistentAtPos val p z → H'.ConsistentAtPos val p z

/-- **Refuting a subfamily.** If every infeasible hypothesis lies above a member of `P`, a
tree on whose every branch each member of `P` disagrees with some answer has the same
property for every infeasible hypothesis. -/
theorem refutes_of_below {α : Type*} (val : V → ℝ) (P : Hyp ι V → Prop) (K : Strat ι α)
    (hdom : ∀ H : Hyp ι V, ¬ H.Feasible val → ∃ H', P H' ∧ H'.Below val H)
    (hK : ∀ H', P H' → ∀ a, ¬ K.Reaches (fun p z => H'.ConsistentAtPos val p z) a) :
    ∀ H : Hyp ι V, ¬ H.Feasible val →
      ∀ a, ¬ K.Reaches (fun p z => H.ConsistentAtPos val p z) a := by
  intro H hH a hr
  obtain ⟨H', hP, hbelow⟩ := hdom H hH
  exact hK H' hP a (hr.mono hbelow)

/-! ### Shifts -/

/-- Lowering all demands by a constant `c ≥ 0` gives a hypothesis below the given one. -/
theorem Hyp.below_of_shift (val : V → ℝ) (H H' : Hyp ι V) (hS : H'.S = H.S) (c : ℝ)
    (hc : 0 ≤ c) (ha : ∀ s ∈ H.S, val (H'.a s) = val (H.a s) - c) : H'.Below val H := by
  intro p z h s hs hmax hpos
  rw [hS] at hs
  have hsur : ∀ u ∈ H.S, H'.surplus val p u = H.surplus val p u - c := fun u hu => by
    simp only [Hyp.surplus, ha u hu]; ring
  refine h s hs (fun u hu => ?_) ?_
  · have := hmax u (hS ▸ hu)
    rw [hsur u hu, hsur s hs] at this
    linarith
  · rw [hsur s hs] at hpos
    linarith

/-- For two infeasible hypotheses on the same slots whose demands differ by a constant,
agreement with an answer is the same. -/
theorem Hyp.shift_consistentAtPos_iff (val : V → ℝ) (H H' : Hyp ι V) (hS : H'.S = H.S)
    (c : ℝ) (ha : ∀ s ∈ H.S, val (H'.a s) = val (H.a s) - c) (hinf : ¬ H.Feasible val)
    (hinf' : ¬ H'.Feasible val) (p : ι → ℝ) (z : ι → Bool) :
    H'.ConsistentAtPos val p z ↔ H.ConsistentAtPos val p z := by
  have hsur : ∀ u ∈ H.S, H'.surplus val p u = H.surplus val p u - c := fun u hu => by
    simp only [Hyp.surplus, ha u hu]; ring
  constructor
  · intro h s hs hmax _
    have hs' : s ∈ H'.S := hS ▸ hs
    have hmax' : ∀ u ∈ H'.S, H'.surplus val p u ≤ H'.surplus val p s := by
      intro u hu
      rw [hS] at hu
      rw [hsur u hu, hsur s hs]
      linarith [hmax u hu]
    refine h s hs' hmax' ?_
    exact lt_of_lt_of_le (H'.top_pos_of_infeasible val hinf' p) (Hyp.top_le hmax')
  · intro h s hs hmax _
    rw [hS] at hs
    have hmax' : ∀ u ∈ H.S, H.surplus val p u ≤ H.surplus val p s := by
      intro u hu
      have := hmax u (hS ▸ hu)
      rw [hsur u hu, hsur s hs] at this
      linarith
    refine h s hs hmax' ?_
    exact lt_of_lt_of_le (H.top_pos_of_infeasible val hinf p) (Hyp.top_le hmax')

/-- **Only small contradictions need refuting.** With integer demands, below every infeasible
hypothesis there is an infeasible hypothesis on the same slots, with demands not larger, in
which the two demands of every coordinate sum to at most 2. -/
theorem exists_small_gap_below [DecidableEq ι] (H : Hyp ι ℤ)
    (hinf : ¬ H.Feasible (fun n : ℤ => (n : ℝ))) :
    ∃ H' : Hyp ι ℤ, ¬ H'.Feasible (fun n : ℤ => (n : ℝ)) ∧ H'.S = H.S ∧
      (∀ s, H'.a s ≤ H.a s) ∧
      (∀ i, (i, true) ∈ H'.S → (i, false) ∈ H'.S → H'.a (i, true) + H'.a (i, false) ≤ 2) ∧
      H'.Below (fun n : ℤ => (n : ℝ)) H := by
  classical
  let C : Finset ι := (H.S.image Prod.fst).filter (fun i => (i, true) ∈ H.S ∧ (i, false) ∈ H.S)
  let g : ι → ℤ := fun i => H.a (i, true) + H.a (i, false)
  have hmemC : ∀ i, (i, true) ∈ H.S → (i, false) ∈ H.S → i ∈ C := fun i hp hm =>
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(i, true), hp, rfl⟩, hp, hm⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hinf
  obtain ⟨hp₀, hi₀⟩ := Classical.not_imp.1 hi₀
  obtain ⟨hm₀, hgt₀⟩ := Classical.not_imp.1 hi₀
  have hg₀ : 0 < g i₀ := by
    have := not_le.1 hgt₀
    have h' : ((0 : ℤ) : ℝ) < ((H.a (i₀, true) + H.a (i₀, false) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  have hCne : C.Nonempty := ⟨i₀, hmemC i₀ hp₀ hm₀⟩
  obtain ⟨i₁, hi₁C, hi₁max⟩ := C.exists_max_image g hCne
  have hG : 0 < g i₁ := lt_of_lt_of_le hg₀ (hi₁max i₀ (hmemC i₀ hp₀ hm₀))
  set c : ℤ := (g i₁ - 1) / 2 with hc
  have hc0 : 0 ≤ c := by omega
  have hi₁ := (Finset.mem_filter.1 hi₁C).2
  refine ⟨⟨H.S, H.ne, fun s => H.a s - c⟩, ?_, rfl, fun s => by simp only; omega, ?_, ?_⟩
  · intro hfeas
    have h := hfeas i₁ hi₁.1 hi₁.2
    simp only at h
    have h'' : H.a (i₁, true) - c + (H.a (i₁, false) - c) ≤ 0 := by exact_mod_cast h
    have : g i₁ = H.a (i₁, true) + H.a (i₁, false) := rfl
    omega
  · intro i hp hm
    simp only at hp hm ⊢
    have h := hi₁max i (hmemC i hp hm)
    have : g i = H.a (i, true) + H.a (i, false) := rfl
    omega
  · refine Hyp.below_of_shift _ H _ rfl (c : ℝ) (by exact_mod_cast hc0) (fun s _ => ?_)
    push_cast
    ring

/-! ### Small supports do not suffice -/

/-- The query `farQuery L b j`: the price `sgn b * L` on every coordinate except `j`, and
`-3 * sgn b * L` on `j`. It is asked with the label `b` on every coordinate. -/
def farQuery [DecidableEq ι] (L : ℝ) (b : Bool) (j : ι) : ι → ℝ :=
  fun i => sgn b * (if i = j then -3 * L else L)

theorem surplus_farQuery [DecidableEq ι] (val : V → ℝ) (H : Hyp ι V) (L : ℝ) (b : Bool)
    (j i : ι) (c : Bool) :
    H.surplus val (farQuery L b j) (i, c)
      = val (H.a (i, c)) - (if c = b then 1 else -1) * (if i = j then -3 * L else L) := by
  simp only [Hyp.surplus, sp, farQuery]
  rw [← mul_assoc, sgn_mul_sgn_ite]

theorem exists_third [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι) (j k : ι) :
    ∃ j', j' ≠ j ∧ j' ≠ k := by
  by_contra hcon
  have hsub : (Finset.univ : Finset ι) ⊆ {j, k} := by
    intro x _
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hcon ⟨x, hx.1, hx.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ({j, k} : Finset ι).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ] at h1
  omega

/-- **Small supports do not suffice.** At least three coordinates, `L > 0`. An infeasible
hypothesis that agrees with the label `b` on all coordinates at `farQuery L b j`, for both
signs `b` and every coordinate `j` (these are `2N` queries with prices in `[-3L, 3L]`),
carries every slot. -/
theorem full_support_of_consistent [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι)
    (val : V → ℝ) (L : ℝ) (hL : 0 < L) (H : Hyp ι V) (hinf : ¬ H.Feasible val)
    (hc : ∀ b j, H.ConsistentAtPos val (farQuery L b j) (fun _ => b)) :
    ∀ s : Slot ι, s ∈ H.S := by
  have habove : ∀ b j, ∃ r ∈ H.S, r.2 = b ∧
      ∀ w ∈ H.S, w.2 ≠ b → H.surplus val (farQuery L b j) w
        < H.surplus val (farQuery L b j) r := by
    intro b j
    have hpos := H.top_pos_of_infeasible val hinf (farQuery L b j)
    obtain ⟨t, ht, htop⟩ := Finset.exists_mem_eq_sup' H.ne
      (fun s => H.surplus val (farQuery L b j) s)
    have htop' : H.top val (farQuery L b j) = H.surplus val (farQuery L b j) t := htop
    obtain ⟨r, hr, hrz, -, hrab⟩ :=
      Hyp.exists_right_above_wrong (hc b j) ⟨t, ht, by linarith⟩
    exact ⟨r, hr, hrz.symm, fun w hw hwb => hrab w hw (fun h => hwb h.symm)⟩
  rintro ⟨j, b⟩
  by_contra hjb
  obtain ⟨⟨k, b'⟩, hr, hb', hrab⟩ := habove b j
  simp only at hb'
  subst hb'
  have hkj : k ≠ j := fun h => hjb (h ▸ hr)
  obtain ⟨j', hj'j, hj'k⟩ := exists_third hcard j k
  obtain ⟨⟨i, c⟩, hi, hcb, hiab⟩ := habove (!b') j'
  simp only at hcb
  subst hcb
  have h1 := hiab (k, b') hr (by simp)
  have h2 := hrab (i, !b') hi (by simp)
  rw [surplus_farQuery, surplus_farQuery] at h1 h2
  have hkj' : k ≠ j' := fun h => hj'k h.symm
  simp only [hkj, hkj', ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.eq_not_self] at h1 h2
  by_cases hij' : i = j'
  · subst hij'
    simp only [hj'j, ↓reduceIte] at h1 h2
    linarith
  · by_cases hij : i = j
    · subst hij
      simp only [hij', ↓reduceIte] at h1 h2
      linarith
    · simp only [hij, hij', ↓reduceIte] at h1 h2
      linarith

/-- The hypothesis with the demands `x_i ≥ 1` and `x_i ≤ 0` on every coordinate. -/
def fullPin (ι : Type*) [Fintype ι] [Nonempty ι] : Hyp ι Bool where
  S := Finset.univ
  ne := Finset.univ_nonempty
  a := fun s => s.2

theorem fullPin_infeasible [Fintype ι] [Nonempty ι] : ¬ (fullPin ι).Feasible pinVal := by
  intro h
  have := h (Classical.arbitrary ι) (Finset.mem_univ _) (Finset.mem_univ _)
  simp [fullPin, pinVal] at this
  linarith

/-- `fullPin` agrees with all the answers of `full_support_of_consistent` for `L = 1`. -/
theorem fullPin_consistent [Fintype ι] [Nonempty ι] [DecidableEq ι] (b : Bool) (j : ι) :
    (fullPin ι).ConsistentAtPos pinVal (farQuery 1 b j) (fun _ => b) := by
  rintro ⟨i, c⟩ - hmax -
  by_contra hcb
  have hcb' : c ≠ b := fun h => hcb h.symm
  have h := hmax (j, b) (Finset.mem_univ _)
  rw [surplus_farQuery, surplus_farQuery] at h
  simp only [hcb', ↓reduceIte] at h
  have hv1 : 0 ≤ pinVal ((fullPin ι).a (j, b)) := by
    cases b <;> simp [fullPin, pinVal]
  have hv2 : pinVal ((fullPin ι).a (i, c)) ≤ 1 := by
    cases c <;> simp [fullPin, pinVal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at h; linarith
  · simp only [hij, ↓reduceIte] at h; linarith

end SPLP
