import Mathlib
import SPLP.TupleCount

/-!
# One step of a market of pairs, charged by the labels at the query, that makes no progress

The library's market with experts on `k = 2` slots and threshold `0` (`Expert ι V 2 0`), two
coordinates, integer demands in `[-8, 8]`. The update multiplies the weight of an expert by
`1 + η · gain`, the gain being computed from the labels returned at the query itself.

* `gain_pair_none`: the gain of the expert with the true demands of `H` on the slots `s, u`
  and threshold `0`, when `s` has positive surplus: `1` if the larger of the two slots (both,
  on a tie) carries its own sign in the feedback, `-1` otherwise.
* `stallHyp j`, `j : Bool × Bool`: four hypotheses with all four slots and demands in
  `1, …, 8` (`stallDem`). `stallW`: the weight of an expert is the number of these four
  hypotheses whose demands it guesses; 64 experts have weight `1`, all others `0`
  (`sum_stallW`, `stallW_trueExp`).
* `stall_min`: the origin minimizes the market potential `Phi` of these weights, so it is a
  legal proposal of the market.
* `stall_total`: the answer "all labels `+`" at the origin leaves the total weight unchanged
  after the update, for every `η`.
* `stall_attached`: it leaves the weight of the 16 experts aligned with `stallHyp (false,
  false)` unchanged as well, although that hypothesis is infeasible and agrees with the answer
  (`stallHyp_infeasible`, `stallHyp_consistent`).
* `pair_market_stall`: the five facts together. `pair_market_rho_theta`: so at this state the
  share of a consistent infeasible hypothesis does not grow: properties (i) and (ii) of
  `WeightScheme` for this update force `ρ ≥ 1` and `θ ≥ 1`. The weights are `16` of `64`
  (`stall_attached_card`).
This is one state and one answer. It is not a statement about a run of the market from its
initial state, and nothing here shows that a run stalls.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SPLP

open Finset

/-! ### The gain of a pair -/

section PairGain

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable {val : V → ℝ} {H : Hyp ι V} {l : ℕ} {hist : ℕ → ι → ℝ}

open Classical in
/-- **The gain of a pair.** The expert with the true demands of `H` on the slots `s`, `u` and
threshold `0`, at a point where `s` has positive surplus, under the feedback `v`: its gain is
`1` if every slot of larger surplus among the two carries its own sign in `v`, and `-1`
otherwise. -/
theorem gain_pair_none (D : ℕ) (s u : Slot ι) (y : ι → ℝ) (v : ι → Bool)
    (hs : 0 < H.surplus val y s) :
    gain val l hist y v (trueExp (D := D) H ![s, u] none)
      = if (H.surplus val y u ≤ H.surplus val y s → v s.1 = s.2) ∧
          (H.surplus val y s ≤ H.surplus val y u → v u.1 = u.2) then 1 else -1 := by
  have hpos : ∃ q, 0 < H.surplus val y ((![s, u] : Fin 2 → Slot ι) q) := ⟨0, hs⟩
  have hiff : ChargedRight val H y v (Finset.univ.image (![s, u] : Fin 2 → Slot ι))
      ↔ (H.surplus val y u ≤ H.surplus val y s → v s.1 = s.2) ∧
        (H.surplus val y s ≤ H.surplus val y u → v u.1 = u.2) := by
    have ms : s ∈ Finset.univ.image (![s, u] : Fin 2 → Slot ι) :=
      Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    have mu : u ∈ Finset.univ.image (![s, u] : Fin 2 → Slot ι) :=
      Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    have hmem : ∀ t ∈ Finset.univ.image (![s, u] : Fin 2 → Slot ι), t = s ∨ t = u := by
      intro t ht
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
      fin_cases q
      · exact Or.inl rfl
      · exact Or.inr rfl
    constructor
    · intro h
      refine ⟨fun hle => h s ms (fun t ht => ?_), fun hle => h u mu (fun t ht => ?_)⟩
      · rcases hmem t ht with rfl | rfl
        · exact le_rfl
        · exact hle
      · rcases hmem t ht with rfl | rfl
        · exact hle
        · exact le_rfl
    · rintro ⟨h1, h2⟩ t ht hmax
      rcases hmem t ht with rfl | rfl
      · exact h1 (hmax u mu)
      · exact h2 (hmax s ms)
  split_ifs with h
  · exact (gain_trueExp_none_iff _ y v hpos).2 (hiff.2 h)
  · exact gain_trueExp_none_eq_neg_one _ y v hpos (fun hc => h (hiff.1 hc))

/-- The best utility of the pair expert is at least the surplus of either slot. -/
theorem surplus_le_best_pair (D : ℕ) (s u : Slot ι) (y : ι → ℝ) (q : Fin 2) :
    H.surplus val y ((![s, u] : Fin 2 → Slot ι) q)
      ≤ best (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H ![s, u] none) y := by
  have hthr := thr_trueExp_none (D := D) val H l hist (![s, u] : Fin 2 → Slot ι)
  have := util_le_best (bidOf val l hist) (dirOf val l hist) (trueExp (D := D) H ![s, u] none)
    (some q) y
  rwa [util_trueExp_of_thr _ hthr, sub_zero] at this

end PairGain

/-- A sum over pairs given as functions on `Fin 2` is a double sum. -/
theorem sum_fin_two_arrow {α : Type*} [Fintype α] [DecidableEq α] (G : (Fin 2 → α) → ℝ) :
    ∑ tup : Fin 2 → α, G tup = ∑ s : α, ∑ u : α, G ![s, u] := by
  rw [← Fintype.sum_prod_type' (f := fun s u => G ![s, u])]
  exact ((finTwoArrowEquiv α).symm.sum_comp G).symm

/-! ### The four hypotheses and the weights -/

/-- The demands of the four hypotheses. By decreasing demand, the slots are
`(0,+), (1,-), (0,-), (1,+)` with demands `8, 6, 4, 2` for `(false, false)`;
`(0,+), (1,+), (0,-), (1,-)` with `7, 5, 3, 1` for `(false, true)`;
`(0,-), (1,-), (0,+), (1,+)` with `8, 5, 3, 1` for `(true, false)`;
`(0,-), (1,+), (0,+), (1,-)` with `7, 6, 4, 2` for `(true, true)`. -/
def stallDem : Bool × Bool → Slot (Fin 2) → ℤ
  | (false, false), (i, c) => if i = 0 then (if c then 8 else 4) else (if c then 2 else 6)
  | (false, true), (i, c) => if i = 0 then (if c then 7 else 3) else (if c then 5 else 1)
  | (true, false), (i, c) => if i = 0 then (if c then 3 else 8) else (if c then 1 else 5)
  | (true, true), (i, c) => if i = 0 then (if c then 4 else 7) else (if c then 6 else 2)

theorem stallDem_range : ∀ (j : Bool × Bool) (s : Slot (Fin 2)),
    1 ≤ stallDem j s ∧ stallDem j s ≤ 8 := by
  decide

/-- Two of the four hypotheses have different demands on every slot. -/
theorem stallDem_injective : ∀ (s : Slot (Fin 2)) (j j' : Bool × Bool),
    stallDem j s = stallDem j' s → j = j' := by
  decide

/-- The four hypotheses: all four slots, demands `stallDem j`, read in `[-8, 8]`. -/
def stallHyp (j : Bool × Bool) : Hyp (Fin 2) (Fin (2 * 8 + 1)) where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => clipFin 8 (stallDem j s)

theorem intVal_stallHyp (j : Bool × Bool) (s : Slot (Fin 2)) :
    intVal 8 ((stallHyp j).a s) = (stallDem j s : ℝ) := by
  obtain ⟨h1, h2⟩ := stallDem_range j s
  show intVal 8 (clipFin 8 (stallDem j s)) = _
  rw [intVal_clipFin]
  have h1' : -((8 : ℕ) : ℝ) ≤ (stallDem j s : ℝ) := by
    have : (-8 : ℤ) ≤ stallDem j s := by omega
    exact_mod_cast this
  have h2' : (stallDem j s : ℝ) ≤ ((8 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [min_eq_left h2', max_eq_left h1']

theorem stallHyp_surplus (j : Bool × Bool) (y : Fin 2 → ℝ) (s : Slot (Fin 2)) :
    (stallHyp j).surplus (intVal 8) y s = (stallDem j s : ℝ) - sp y s := by
  simp only [Hyp.surplus, intVal_stallHyp]

theorem stallHyp_surplus_zero (j : Bool × Bool) (s : Slot (Fin 2)) :
    (stallHyp j).surplus (intVal 8) (fun _ => (0 : ℝ)) s = (stallDem j s : ℝ) := by
  rw [stallHyp_surplus]
  simp [sp]

/-- The weights: the number of the four hypotheses whose demands the expert guesses on its
two slots. -/
def stallW (e : Expert (Fin 2) (Fin (2 * 8 + 1)) 2 0) : ℝ :=
  ∑ j : Bool × Bool, if e.2.1 = (fun q => (stallHyp j).a (e.1 q)) then 1 else 0

theorem stallW_nonneg (e : Expert (Fin 2) (Fin (2 * 8 + 1)) 2 0) : 0 ≤ stallW e :=
  Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

/-- **Sums against the weights.** A weighted sum over all experts is the sum over the four
hypotheses and the 16 pairs of slots of the expert with the true demands on that pair. -/
theorem sum_stallW (F : Expert (Fin 2) (Fin (2 * 8 + 1)) 2 0 → ℝ) :
    ∑ e, stallW e * F e
      = ∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
          F (trueExp (stallHyp j) ![s, u] none) := by
  unfold stallW
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← sum_fin_two_arrow (fun tup => F (trueExp (stallHyp j) tup none))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun tup _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun q => (stallHyp j).a (tup q))]
  · simp only [ite_true]
    rw [Fintype.sum_option]
    simp [trueExp]
  · intro dem _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An expert aligned with one of the four hypotheses has weight `1`. -/
theorem stallW_trueExp (j : Bool × Bool) (tup : Fin 2 → Slot (Fin 2)) :
    stallW (trueExp (stallHyp j) tup none) = 1 := by
  unfold stallW
  rw [Finset.sum_eq_single j]
  · simp [trueExp]
  · intro j' _ hne
    rw [if_neg]
    intro h
    have h0 := congrFun h 0
    simp only [trueExp] at h0
    have h1 : (stallDem j (tup 0) : ℝ) = (stallDem j' (tup 0) : ℝ) := by
      rw [← intVal_stallHyp, ← intVal_stallHyp, h0]
    exact hne (stallDem_injective (tup 0) j j' (by exact_mod_cast h1)).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The gains and the best utilities at the origin -/

/-- The sign of the gain of the pair `s, u` under the answer "all labels `+`", for demands
`d`: `1` if the larger of the two slots (both, on a tie) is a `+` slot. -/
def pairSign (d : Slot (Fin 2) → ℤ) (s u : Slot (Fin 2)) : ℤ :=
  if (d u ≤ d s → s.2 = true) ∧ (d s ≤ d u → u.2 = true) then 1 else -1

/-- The larger of two slots (the first on a tie). -/
def bestSlot (d : Slot (Fin 2) → ℤ) (s u : Slot (Fin 2)) : Slot (Fin 2) :=
  if d u ≤ d s then s else u

/-- The coefficient of `y i` in the signed price of the slot `t`. -/
def dirCoef (t : Slot (Fin 2)) (i : Fin 2) : ℤ :=
  if t.1 = i then (if t.2 then 1 else -1) else 0

theorem sp_eq_dirCoef (y : Fin 2 → ℝ) (t : Slot (Fin 2)) :
    sp y t = (dirCoef t 0 : ℝ) * y 0 + (dirCoef t 1 : ℝ) * y 1 := by
  obtain ⟨i, c⟩ := t
  fin_cases i <;> cases c <;> simp [sp, sgn, dirCoef]

variable (l : ℕ) (hist : ℕ → Fin 2 → ℝ)

theorem stall_gain (j : Bool × Bool) (s u : Slot (Fin 2)) :
    gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true)
      (trueExp (D := 0) (stallHyp j) ![s, u] none) = (pairSign (stallDem j) s u : ℝ) := by
  have hs : 0 < (stallHyp j).surplus (intVal 8) (fun _ => (0 : ℝ)) s := by
    rw [stallHyp_surplus_zero]
    exact_mod_cast (by have := (stallDem_range j s).1; omega : (0 : ℤ) < stallDem j s)
  rw [gain_pair_none 0 s u _ _ hs]
  simp only [stallHyp_surplus_zero, Int.cast_le, pairSign]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨fun h => (h1.1 h).symm, fun h => (h1.2 h).symm⟩ h2
  · exact absurd ⟨fun h => (h2.1 h).symm, fun h => (h2.2 h).symm⟩ h1
  · simp

theorem stall_best_ge (j : Bool × Bool) (s u : Slot (Fin 2)) (y : Fin 2 → ℝ) :
    (stallDem j (bestSlot (stallDem j) s u) : ℝ) - sp y (bestSlot (stallDem j) s u)
      ≤ best (bidOf (intVal 8) l hist) (dirOf (intVal 8) l hist)
          (trueExp (D := 0) (stallHyp j) ![s, u] none) y := by
  rw [← stallHyp_surplus]
  unfold bestSlot
  split_ifs with h
  · exact surplus_le_best_pair (H := stallHyp j) 0 s u y 0
  · exact surplus_le_best_pair (H := stallHyp j) 0 s u y 1

theorem stall_best_zero (j : Bool × Bool) (s u : Slot (Fin 2)) :
    best (bidOf (intVal 8) l hist) (dirOf (intVal 8) l hist)
        (trueExp (D := 0) (stallHyp j) ![s, u] none) (fun _ => (0 : ℝ))
      = (stallDem j (bestSlot (stallDem j) s u) : ℝ) := by
  have hpos : ∀ t, (0 : ℝ) ≤ (stallDem j t : ℝ) := fun t => by
    exact_mod_cast (by have := (stallDem_range j t).1; omega : (0 : ℤ) ≤ stallDem j t)
  unfold bestSlot
  split_ifs with h
  · rw [← stallHyp_surplus_zero j s]
    rw [← util_trueExp_none_eq_best (D := 0) (l := l) (hist := hist) (H := stallHyp j)
      (![s, u] : Fin 2 → Slot (Fin 2)) (fun _ => (0 : ℝ)) 0 ?_ ?_]
    · have hthr := thr_trueExp_none (D := 0) (intVal 8) (stallHyp j) l hist
        (![s, u] : Fin 2 → Slot (Fin 2))
      rw [util_trueExp_of_thr _ hthr, sub_zero]
      rfl
    · intro q'
      fin_cases q'
      · exact le_rfl
      · simp only [stallHyp_surplus_zero]
        exact_mod_cast h
    · simp only [stallHyp_surplus_zero]
      exact hpos _
  · have h' : stallDem j s ≤ stallDem j u := by omega
    rw [← stallHyp_surplus_zero j u]
    rw [← util_trueExp_none_eq_best (D := 0) (l := l) (hist := hist) (H := stallHyp j)
      (![s, u] : Fin 2 → Slot (Fin 2)) (fun _ => (0 : ℝ)) 1 ?_ ?_]
    · have hthr := thr_trueExp_none (D := 0) (intVal 8) (stallHyp j) l hist
        (![s, u] : Fin 2 → Slot (Fin 2))
      rw [util_trueExp_of_thr _ hthr, sub_zero]
      rfl
    · intro q'
      fin_cases q'
      · simp only [stallHyp_surplus_zero]
        exact_mod_cast h'
      · exact le_rfl
    · simp only [stallHyp_surplus_zero]
      exact hpos _

/-! ### The three sums -/

theorem pairSign_sum_all :
    ∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2), pairSign (stallDem j) s u = 0 := by
  decide

theorem pairSign_sum_one :
    ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2), pairSign (stallDem (false, false)) s u = 0 := by
  decide

theorem dirCoef_sum_all : ∀ i : Fin 2,
    ∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
      dirCoef (bestSlot (stallDem j) s u) i = 0 := by
  decide

/-! ### The statements -/

/-- **The total weight is unchanged** by the answer "all labels `+`" at the origin. -/
theorem stall_total (η : ℝ) :
    ∑ e, stallW e * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true) e)
      = ∑ e, stallW e := by
  have h1 := sum_stallW (fun e =>
    1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true) e)
  have h2 := sum_stallW (fun _ => (1 : ℝ))
  simp only [mul_one] at h2
  rw [h1, h2]
  simp only [stall_gain]
  have h3 : (∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
      (pairSign (stallDem j) s u : ℝ)) = 0 := by
    exact_mod_cast pairSign_sum_all
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, mul_zero, add_zero]

/-- **The weight aligned with `stallHyp (false, false)` is unchanged** by that answer. -/
theorem stall_attached (η : ℝ) :
    ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none)
        * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true)
            (trueExp (D := 0) (stallHyp (false, false)) tup none))
      = ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none) := by
  simp only [stallW_trueExp, one_mul]
  rw [sum_fin_two_arrow, sum_fin_two_arrow]
  simp only [stall_gain]
  have h3 : (∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
      (pairSign (stallDem (false, false)) s u : ℝ)) = 0 := by
    exact_mod_cast pairSign_sum_one
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, mul_zero, add_zero]

/-- The aligned weight is `16`, a quarter of the total weight `64`. -/
theorem stall_attached_card :
    ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none) = 16 ∧
      ∑ e, stallW e = 64 := by
  constructor
  · simp only [stallW_trueExp]
    simp
  · have h2 := sum_stallW (fun _ => (1 : ℝ))
    simp only [mul_one] at h2
    rw [h2]
    simp
    norm_num

/-- **The origin minimizes the market potential** of the weights `stallW`. -/
theorem stall_min (y : Fin 2 → ℝ) :
    Phi (intVal 8) l hist stallW (fun _ => (0 : ℝ)) ≤ Phi (intVal 8) l hist stallW y := by
  unfold Phi potential
  rw [sum_stallW (fun e => best (bidOf (intVal 8) l hist) (dirOf (intVal 8) l hist) e
      (fun _ => (0 : ℝ))),
    sum_stallW (fun e => best (bidOf (intVal 8) l hist) (dirOf (intVal 8) l hist) e y)]
  simp only [stall_best_zero]
  have hsp : (∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
      sp y (bestSlot (stallDem j) s u)) = 0 := by
    simp only [sp_eq_dirCoef, Finset.sum_add_distrib, ← Finset.sum_mul]
    have e0 : (∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
        (dirCoef (bestSlot (stallDem j) s u) 0 : ℝ)) = 0 := by
      exact_mod_cast dirCoef_sum_all 0
    have e1 : (∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
        (dirCoef (bestSlot (stallDem j) s u) 1 : ℝ)) = 0 := by
      exact_mod_cast dirCoef_sum_all 1
    rw [e0, e1]
    ring
  have hge : (∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
      ((stallDem j (bestSlot (stallDem j) s u) : ℝ) - sp y (bestSlot (stallDem j) s u)))
      ≤ ∑ j : Bool × Bool, ∑ s : Slot (Fin 2), ∑ u : Slot (Fin 2),
        best (bidOf (intVal 8) l hist) (dirOf (intVal 8) l hist)
          (trueExp (D := 0) (stallHyp j) ![s, u] none) y :=
    Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun s _ => Finset.sum_le_sum
      (fun u _ => stall_best_ge l hist j s u y)))
  simp only [Finset.sum_sub_distrib] at hge
  rw [hsp, sub_zero] at hge
  exact hge

/-- `stallHyp (false, false)` is infeasible. -/
theorem stallHyp_infeasible : ¬ (stallHyp (false, false)).Feasible (intVal 8) := by
  intro h
  have h0 := h 0 (Finset.mem_univ _) (Finset.mem_univ _)
  rw [intVal_stallHyp, intVal_stallHyp] at h0
  simp [stallDem] at h0
  linarith

/-- `stallHyp (false, false)` agrees with the answer "all labels `+`" at the origin. -/
theorem stallHyp_consistent :
    (stallHyp (false, false)).ConsistentAtPos (intVal 8) (fun _ => (0 : ℝ))
      (fun _ => true) := by
  rintro ⟨i, c⟩ - hmax -
  by_contra hne
  have h1 := hmax (0, true) (Finset.mem_univ _)
  rw [stallHyp_surplus_zero, stallHyp_surplus_zero] at h1
  have hc : c = false := by
    cases c
    · rfl
    · exact absurd rfl hne
  subst hc
  have : stallDem (false, false) (i, false) < stallDem (false, false) (0, true) := by
    fin_cases i <;> decide
  have h2 : (stallDem (false, false) (i, false) : ℝ) < (stallDem (false, false) (0, true) : ℝ) := by
    exact_mod_cast this
  linarith

/-- **One step of the market of pairs that makes no progress.** Two coordinates, integer
demands in `[-8, 8]`, experts on two slots with threshold `0`, weights `stallW` (weight `1` on
the 64 experts aligned with four hypotheses). The origin minimizes the market potential. The
hypothesis `stallHyp (false, false)` is infeasible and agrees with the answer "all labels `+`"
at the origin. After the update `w ↦ w (1 + η · gain)` with the labels as feedback, the total
weight is the same and the weight of the experts aligned with that hypothesis is the same, for
every `η`: its share stays `16 / 64`. -/
theorem pair_market_stall (η : ℝ) :
    (∀ y, Phi (intVal 8) l hist stallW (fun _ => (0 : ℝ)) ≤ Phi (intVal 8) l hist stallW y) ∧
    ¬ (stallHyp (false, false)).Feasible (intVal 8) ∧
    (stallHyp (false, false)).ConsistentAtPos (intVal 8) (fun _ => (0 : ℝ)) (fun _ => true) ∧
    (∑ e, stallW e * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true) e)
      = ∑ e, stallW e) ∧
    (∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none)
        * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true)
            (trueExp (D := 0) (stallHyp (false, false)) tup none))
      = ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none)) :=
  ⟨stall_min l hist, stallHyp_infeasible, stallHyp_consistent, stall_total l hist η,
    stall_attached l hist η⟩

/-- **Properties (i) and (ii) of `WeightScheme` at this state force `ρ ≥ 1` and `θ ≥ 1`.** If
the update of the market of pairs at the weights `stallW`, proposal `0` and answer "all labels
`+`" multiplies the total weight by at most `ρ`, and the weight aligned with the infeasible
hypothesis `stallHyp (false, false)`, which agrees with the answer, shrinks by at most the
factor `θ`, then `1 ≤ ρ` and `1 ≤ θ`. -/
theorem pair_market_rho_theta (η ρ θ : ℝ)
    (hi : ∑ e, stallW e * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true) e)
      ≤ ρ * ∑ e, stallW e)
    (hii : ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none)
      ≤ θ * ∑ tup : Fin 2 → Slot (Fin 2), stallW (trueExp (stallHyp (false, false)) tup none)
        * (1 + η * gain (intVal 8) l hist (fun _ => (0 : ℝ)) (fun _ => true)
            (trueExp (D := 0) (stallHyp (false, false)) tup none))) :
    1 ≤ ρ ∧ 1 ≤ θ := by
  rw [stall_total] at hi
  rw [stall_attached] at hii
  obtain ⟨h16, h64⟩ := stall_attached_card
  rw [h64] at hi
  rw [h16] at hii
  constructor <;> linarith

end SPLP
