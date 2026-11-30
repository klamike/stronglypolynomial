import Mathlib
import SPLP.NestedChain

/-!
# One chain over a strong two-coordinate tree

`Nested.chain` lifts `TwoDim.fastRefuter k` on a pair of coordinates through the other
coordinates and refutes the hypotheses that are infeasible in the pair; `Nested.refuter` needs
`⌈N/2⌉` such chains. Here the two-coordinate tree is made *strong*, and one chain is enough.

* `TwoDim.cons_shift`: adding the same `c ≥ 0` to all demands keeps agreement at a point where
  some slot has positive surplus. The four recorded statements `SideLo`, `SideHi`, `DiffLo`,
  `DiffHi` of `SPLP/TwoDimGap.lean` contain only differences of demands, so they do not change
  (`TwoDim.sideLo_shift` and its companions).
* `TwoDim.fast_pos_no_reach`: hence `TwoDim.fast_no_reach` holds for **every** full integer
  hypothesis `d`, feasible or not, when the branch is required to have a slot of positive
  surplus at every query: shift `d` until it is infeasible.
* `TwoDim.init_or_corner`: for demands at most `R ≤ 2 ^ k` the invariant of `fast` holds at the
  start, or one of the four corners `(± 2 ^ k, ± 2 ^ k)` meets every demand of `d`.
* `TwoDim.cornerFast k`: ask the four corners, then run `fastRefuter k`; `2k + 7` queries.
  `TwoDim.cornerFast_no_reach`: for every full integer hypothesis with demands at most
  `R ≤ 2 ^ k`, feasible or not, no branch agrees with it at every query and has a slot of
  positive surplus at every query.
* `Nested.singleChain i0 i1 k`: `cornerFast k` on the coordinates `i0`, `i1`, lifted through
  all other coordinates. `Nested.singleChain_no_reach`: the same statement on `N` coordinates;
  `Nested.singleChain_refutes`: every infeasible hypothesis is refuted.
  `(2k + 7) ∏ i < N - 2, (k + i + 4)` queries.
* `nested_chain_strategy`, `nested_chain_strategy_intVal`: the resulting decision tree for
  `N = n + 2` coordinates with at most `(2k + 7)(k + 4)(k + 5) ⋯ (k + N + 1)` queries. For
  `N = 3` this is `(2k + 7)(k + 4)` (`three_dim_chain_strategy_intVal`), against
  `2 (2k + 3)(k + 4)` of `three_dim_nested_strategy`.
-/

namespace SPLP

open Finset

namespace TwoDim

/-! ### Shifting all demands -/

/-- Adding `c ≥ 0` to all demands keeps agreement at a point with a slot of positive surplus. -/
theorem cons_shift (d : Slot (Fin 2) → ℤ) (c : ℤ) (hc : 0 ≤ c) {p : Fin 2 → ℝ}
    {z : Fin 2 → Bool} (h : Cons d p z)
    (hpos : ∃ s : Slot (Fin 2), 0 < (full d).surplus icast p s) :
    Cons (fun s => d s + c) p z := by
  have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have key : ∀ s : Slot (Fin 2),
      (full (fun s => d s + c)).surplus icast p s = (full d).surplus icast p s + c := by
    rintro ⟨i, b⟩
    rw [surplus_full, surplus_full]
    push_cast
    ring
  obtain ⟨s0, hs0⟩ := hpos
  intro s _ hmax _
  refine h s (Finset.mem_univ _) (fun u _ => ?_) ?_
  · have := hmax u (Finset.mem_univ _)
    rw [key, key] at this
    linarith
  · have := hmax s0 (Finset.mem_univ _)
    rw [key, key] at this
    linarith

theorem sideLo_shift (d : Slot (Fin 2) → ℤ) (c s δ : ℤ) :
    SideLo (fun s => d s + c) s δ ↔ SideLo d s δ := by
  unfold SideLo
  simp only [add_sub_add_right_eq_sub]

theorem sideHi_shift (d : Slot (Fin 2) → ℤ) (c s δ : ℤ) :
    SideHi (fun s => d s + c) s δ ↔ SideHi d s δ := by
  unfold SideHi
  simp only [add_sub_add_right_eq_sub]

theorem diffLo_shift (d : Slot (Fin 2) → ℤ) (c t σ : ℤ) :
    DiffLo (fun s => d s + c) t σ ↔ DiffLo d t σ := by
  unfold DiffLo
  simp only [add_sub_add_right_eq_sub]

theorem diffHi_shift (d : Slot (Fin 2) → ℤ) (c t σ : ℤ) :
    DiffHi (fun s => d s + c) t σ ↔ DiffHi d t σ := by
  unfold DiffHi
  simp only [add_sub_add_right_eq_sub]

/-- **The invariant refutes, for every hypothesis.** If the four recorded answers hold for a
full integer hypothesis `d` (feasible or not), with `Corners` and `Last`, then no branch of
`fast` agrees with `d` at every query and has a slot of positive surplus at every query. -/
theorem fast_pos_no_reach (d : Slot (Fin 2) → ℤ) (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ) (a : Unit)
    (h1 : SideLo d lu δ₁) (h2 : SideHi d (lu + 2 ^ nu) δ₂) (h3 : DiffLo d lv σ₁)
    (h4 : DiffHi d (lv + 2 ^ nv) σ₂)
    (hc : Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂)
    (hl : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂) :
    ¬ (fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).Reaches
      (fun p z => Cons d p z ∧ ∃ s : Slot (Fin 2), 0 < (full d).surplus icast p s) a := by
  intro h
  have hc0 : 0 ≤ max 0 (1 - (d (0, true) + d (0, false))) := le_max_left _ _
  have hinf : 0 < (d (0, true) + max 0 (1 - (d (0, true) + d (0, false))))
      + (d (0, false) + max 0 (1 - (d (0, true) + d (0, false)))) := by omega
  exact fast_no_reach (fun s => d s + max 0 (1 - (d (0, true) + d (0, false)))) (Or.inl hinf)
    _ nu nv lu lv δ₁ δ₂ σ₁ σ₂ a rfl ((sideLo_shift d _ _ _).2 h1) ((sideHi_shift d _ _ _).2 h2)
    ((diffLo_shift d _ _ _).2 h3) ((diffHi_shift d _ _ _).2 h4) hc hl
    (h.mono fun p z hz => cons_shift d _ hc0 hz.1 hz.2)

/-! ### The start: the invariant or a feasible corner -/

/-- The corner `(± 2 ^ k, ± 2 ^ k)` of the square of demands. -/
noncomputable def corner (k : ℕ) (e0 e1 : Bool) : Fin 2 → ℝ :=
  pt (if e0 then 2 ^ k else -2 ^ k) (if e1 then 2 ^ k else -2 ^ k)

/-- **The invariant holds at the start, or a corner is feasible.** Integer demands at most
`R ≤ 2 ^ k` on all four slots, feasible or not. -/
theorem init_or_corner (R k : ℕ) (hR : R ≤ 2 ^ k) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ R) :
    (SideLo d (-2 ^ (k + 1)) 0 ∧ SideHi d (-2 ^ (k + 1) + 2 ^ (k + 2)) 0 ∧
      DiffLo d (-2 ^ (k + 1)) 0 ∧ DiffHi d (-2 ^ (k + 1) + 2 ^ (k + 2)) 0) ∨
    ∃ e0 e1 : Bool, ∀ s : Slot (Fin 2), (full d).surplus icast (corner k e0 e1) s ≤ 0 := by
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp1 : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hp2 : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  have d1 := hd (0, true)
  have d2 := hd (0, false)
  have d3 := hd (1, true)
  have d4 := hd (1, false)
  have r1 : (d (0, true) : ℝ) ≤ 2 ^ k := by exact_mod_cast d1.trans hR'
  have r2 : (d (0, false) : ℝ) ≤ 2 ^ k := by exact_mod_cast d2.trans hR'
  have r3 : (d (1, true) : ℝ) ≤ 2 ^ k := by exact_mod_cast d3.trans hR'
  have r4 : (d (1, false) : ℝ) ≤ 2 ^ k := by exact_mod_cast d4.trans hR'
  -- a corner is feasible when two suitable demands are at most `-2 ^ k`
  have feas : ∀ e0 e1 : Bool,
      ((if e0 then d (0, false) else d (0, true)) ≤ -2 ^ k) →
      ((if e1 then d (1, false) else d (1, true)) ≤ -2 ^ k) →
      ∀ s : Slot (Fin 2), (full d).surplus icast (corner k e0 e1) s ≤ 0 := by
    intro e0 e1 h0 h1
    have h0R : ((if e0 then d (0, false) else d (0, true) : ℤ) : ℝ) ≤ -2 ^ k := by
      exact_mod_cast h0
    have h1R : ((if e1 then d (1, false) else d (1, true) : ℤ) : ℝ) ≤ -2 ^ k := by
      exact_mod_cast h1
    rintro ⟨i, b⟩
    rw [surplus_full]
    rcases fin2_cases i with rfl | rfl <;> cases b <;> cases e0 <;> cases e1 <;>
      simp only [corner, pt_zero, pt_one, Bool.false_eq_true, ↓reduceIte] at h0R h1R ⊢ <;>
      linarith
  by_cases c1 : d (0, false) ≤ -2 ^ k ∧ d (1, false) ≤ -2 ^ k
  · exact Or.inr ⟨true, true, feas true true c1.1 c1.2⟩
  by_cases c2 : d (0, true) ≤ -2 ^ k ∧ d (1, true) ≤ -2 ^ k
  · exact Or.inr ⟨false, false, feas false false c2.1 c2.2⟩
  by_cases c3 : d (0, false) ≤ -2 ^ k ∧ d (1, true) ≤ -2 ^ k
  · exact Or.inr ⟨true, false, feas true false c3.1 c3.2⟩
  by_cases c4 : d (0, true) ≤ -2 ^ k ∧ d (1, false) ≤ -2 ^ k
  · exact Or.inr ⟨false, true, feas false true c4.1 c4.2⟩
  refine Or.inl ⟨?_, ?_, ?_, ?_⟩
  · unfold SideLo
    omega
  · unfold SideHi
    omega
  · unfold DiffLo
    omega
  · unfold DiffHi
    omega

/-! ### The strong tree on two coordinates -/

/-- Ask the four corners `(± 2 ^ k, ± 2 ^ k)`, then run `fastRefuter k`. -/
noncomputable def cornerFast (k : ℕ) : Strat (Fin 2) Unit :=
  .ask (corner k true true) fun _ => .ask (corner k false false) fun _ =>
    .ask (corner k true false) fun _ => .ask (corner k false true) fun _ => fastRefuter k

theorem cornerFast_height (k : ℕ) : (cornerFast k).height ≤ 2 * k + 7 := by
  unfold cornerFast
  have h := fastRefuter_height k
  refine (Strat.height_ask_le (m := 2 * k + 6) fun _ => ?_)
  refine (Strat.height_ask_le (m := 2 * k + 5) fun _ => ?_)
  refine (Strat.height_ask_le (m := 2 * k + 4) fun _ => ?_)
  exact (Strat.height_ask_le (m := 2 * k + 3) fun _ => h)

theorem corner_half (k : ℕ) (e0 e1 : Bool) : ThreeDim.HalfPt (corner k e0 e1) := by
  refine ⟨if e0 then 2 ^ (k + 1) else -2 ^ (k + 1), if e1 then 2 ^ (k + 1) else -2 ^ (k + 1),
    ?_, ?_⟩
  · cases e0 <;> simp [corner] <;> ring
  · cases e1 <;> simp [corner] <;> ring

theorem cornerFast_half (k : ℕ) : (cornerFast k).Forall ThreeDim.HalfPt (fun _ => True) :=
  .ask (corner_half k _ _) fun _ => .ask (corner_half k _ _) fun _ =>
    .ask (corner_half k _ _) fun _ => .ask (corner_half k _ _) fun _ =>
      ThreeDim.fastRefuter_half k

/-- **The strong tree on two coordinates.** For every full integer hypothesis with demands at
most `R ≤ 2 ^ k`, feasible or not: no branch of `cornerFast k` agrees with the hypothesis at
every query and has a slot of positive surplus at every query. -/
theorem cornerFast_no_reach (R k : ℕ) (hR : R ≤ 2 ^ k) (d : Slot (Fin 2) → ℤ)
    (hd : ∀ s, d s ≤ R) (a : Unit) :
    ¬ (cornerFast k).Reaches
      (fun p z => Cons d p z ∧ ∃ s : Slot (Fin 2), 0 < (full d).surplus icast p s) a := by
  intro h
  unfold cornerFast at h
  cases h with
  | ask q1 r1 =>
  cases r1 with
  | ask q2 r2 =>
  cases r2 with
  | ask q3 r3 =>
  cases r3 with
  | ask q4 r4 =>
  rcases init_or_corner R k hR d hd with ⟨i1, i2, i3, i4⟩ | ⟨e0, e1, hfeas⟩
  · have hp1 : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hp2 : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have hpos : (0 : ℤ) < 2 ^ k := by positivity
    unfold fastRefuter at r4
    refine fast_pos_no_reach d _ _ _ _ _ _ _ _ a i1 i2 i3 i4 ?_
      (Or.inl ⟨k + 1, rfl, Or.inl (by ring)⟩) r4
    unfold Corners
    omega
  · have hpos : ∃ s : Slot (Fin 2), 0 < (full d).surplus icast (corner k e0 e1) s := by
      cases e0 <;> cases e1
      · exact q2.2
      · exact q4.2
      · exact q3.2
      · exact q1.2
    obtain ⟨s, hs⟩ := hpos
    exact absurd (hfeas s) (not_le.2 hs)

end TwoDim

namespace Nested

variable {ι : Type*} [DecidableEq ι]

/-- The surpluses of the restricted hypothesis on two coordinates are those of `D` at
`pairPt`. -/
theorem sur_pair {i0 i1 : ι} (h01 : i0 ≠ i1) (D : Slot ι → ℤ) (x : Fin 2 → ℝ) (n : Fin 2)
    (b : Bool) :
    (TwoDim.full (pairRes i0 i1 D)).surplus TwoDim.icast x (n, b)
      = sur D (pairPt i0 i1 x) (if n = 0 then i0 else i1, b) := by
  rw [TwoDim.surplus_full]
  rcases TwoDim.fin2_cases n with rfl | rfl
  · simp [sur, pairRes, pairPt]
  · simp [sur, pairRes, pairPt, h01.symm]

theorem pairEmb_reaches_pos {i0 i1 : ι} (h01 : i0 ≠ i1) (D : Slot ι → ℤ) :
    ∀ (T : Strat (Fin 2) Unit) (a : Unit),
      (pairEmb i0 i1 T).Reaches (Ok {i0, i1} D True 0) a →
        T.Reaches (fun p z => TwoDim.Cons (pairRes i0 i1 D) p z ∧
          ∃ s : Slot (Fin 2), 0 < (TwoDim.full (pairRes i0 i1 D)).surplus TwoDim.icast p s) a := by
  intro T
  induction T with
  | done u =>
    intro a h
    cases h
    exact .done _
  | ask x next ih =>
    intro a h
    rw [pairEmb] at h
    cases h with
    | ask hok rest =>
      refine .ask ⟨cons_pair h01 D x _ hok.1, ?_⟩ (ih _ a rest)
      obtain ⟨i, hi, b, hb⟩ := hok.2 trivial
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨(0, b), by rw [sur_pair h01]; simpa using hb⟩
      · obtain rfl := Finset.mem_singleton.1 hi
        exact ⟨(1, b), by rw [sur_pair h01]; simpa using hb⟩

/-- The tree `TwoDim.cornerFast k` on the coordinates `i0`, `i1`, lifted through all other
coordinates. -/
noncomputable def singleChain [Fintype ι] (i0 i1 : ι) (k : ℕ) : Strat ι Unit :=
  liftList k (pairEmb i0 i1 (TwoDim.cornerFast k)) 1
    ((Finset.univ.erase i0).erase i1).toList

theorem singleChain_height [Fintype ι] {i0 i1 : ι} (h01 : i0 ≠ i1) (k : ℕ) :
    (singleChain i0 i1 k).height
      ≤ (2 * k + 7) * ∏ i ∈ Finset.range (Fintype.card ι - 2), (k + i + 4) := by
  have hlen : ((Finset.univ.erase i0).erase i1).toList.length = Fintype.card ι - 2 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [h01.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have h := liftList_height k ((Finset.univ.erase i0).erase i1).toList
    (pairEmb i0 i1 (TwoDim.cornerFast k)) 1
  rw [hlen] at h
  have he : ∀ i, k + 1 + i + 3 = k + i + 4 := fun i => by omega
  simp_rw [he] at h
  exact h.trans (Nat.mul_le_mul_right _
    ((pairEmb_height i0 i1 _).trans (TwoDim.cornerFast_height k)))

/-- **One chain, every hypothesis.** For every full integer hypothesis with demands at most
`R ≤ 2 ^ k` on a finite set of coordinates, feasible or not: no branch of `singleChain i0 i1 k`
agrees with the hypothesis at every query and has a slot of positive surplus at every
query. -/
theorem singleChain_no_reach [Fintype ι] {i0 i1 : ι} (h01 : i0 ≠ i1) (R k : ℕ)
    (hR : R ≤ 2 ^ k) (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R) (a : Unit) :
    ¬ (singleChain i0 i1 k).Reaches (Ok Finset.univ D True 0) a := by
  intro h
  have hset : ({i0, i1} : Finset ι) ∪ ((Finset.univ.erase i0).erase i1).toList.toFinset
      = Finset.univ := by
    ext m
    simp only [Finset.toList_toFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    tauto
  rw [← hset] at h
  have h2 := liftList_reaches R k hR D hD True le_rfl _ {i0, i1} 1 _ (Finset.nodup_toList _)
    (fun j hj hjA => by
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hj
      rcases Finset.mem_insert.1 hjA with rfl | hjA
      · exact hj.2.1 rfl
      · exact hj.1 (Finset.mem_singleton.1 hjA))
    (pairEmb_grid h01 _ (TwoDim.cornerFast_half k)) a h
  exact TwoDim.cornerFast_no_reach R k hR (pairRes i0 i1 D) (fun s => hD _) a
    (pairEmb_reaches_pos h01 D _ a h2)

/-- **One chain refutes every infeasible hypothesis.** -/
theorem singleChain_refutes [Fintype ι] [Nonempty ι] {i0 i1 : ι} (h01 : i0 ≠ i1) (R k : ℕ)
    (hR : R ≤ 2 ^ k) (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R)
    (hinf : ∃ i, 0 < D (i, true) + D (i, false)) (a : Unit) :
    ¬ (singleChain i0 i1 k).Reaches (Full.Cons D) a := fun h =>
  singleChain_no_reach h01 R k hR D hD a
    (h.mono fun p z hc => ⟨(consOn_univ D p z).2 hc, fun _ => above_of_infeasible D hinf p⟩)

end Nested

open Nested in
/-- **`N = n + 2` coordinates, one chain, `(2k + 7)(k + 4)(k + 5) ⋯ (k + N + 1)` queries.**
Integer demands of absolute value at most `R ≤ 2 ^ k` on `n + 2` coordinates. There is a
decision tree that asks at most `(2k + 7) ∏ i < n, (k + i + 4)` label vectors on every branch
and whose result meets every demand of every hypothesis that agrees with all answers on the
branch (weak convention). The tree is `Nested.singleChain 0 1 k` with results attached to its
leaves; its queries are given by an explicit recursion, its results by
`Strat.exists_of_refuter` (not constructively). -/
theorem nested_chain_strategy {V : Type*} (n R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ m : ℤ, val v = m) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (2 * k + 7) * ∏ i ∈ Finset.range n, (k + i + 4) ∧
      ∀ H : Hyp (Fin (n + 2)) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨S, hS, hcorr⟩ := Full.strategy_of_refuter R val hint hrange (singleChain 0 1 k)
    (fun d hd hinf a => singleChain_refutes h01 R k hR d hd hinf a)
  refine ⟨S, ?_, hcorr⟩
  have h := singleChain_height h01 k
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at h
  exact hS ▸ h

/-- `nested_chain_strategy` for the demand values `-R, …, R` of the library. -/
theorem nested_chain_strategy_intVal (n R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin (n + 2)) (Fin (n + 2) → ℝ),
      S.height ≤ (2 * k + 7) * ∏ i ∈ Finset.range n, (k + i + 4) ∧
      ∀ H : Hyp (Fin (n + 2)) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine nested_chain_strategy n R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

/-- **Three coordinates, `(2k + 7)(k + 4)` queries**: `nested_chain_strategy_intVal` for
`N = 3`. `three_dim_nested_strategy_intVal` has `2 (2k + 3)(k + 4)`. -/
theorem three_dim_chain_strategy_intVal (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 3) (Fin 3 → ℝ), S.height ≤ (2 * k + 7) * (k + 4) ∧
      ∀ H : Hyp (Fin 3) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have h := nested_chain_strategy_intVal 1 R k hR
  simpa using h

end SPLP
