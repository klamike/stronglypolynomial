import Mathlib
import SPLP.NestedLift
import SPLP.ThreeDimNested
import SPLP.Amortized

/-!
# Nested strategies for any number of coordinates

The lift of `SPLP/NestedLift.lean`, applied once for every coordinate.

* `Nested.liftList k T g js`: lift `T` through the coordinates of the list `js`, one after the
  other; the grid `1 / 2 ^ g` of `T` is refined by a factor two at every lift.
  `Nested.liftList_reaches` and `Nested.liftList_height`: a branch of the result gives a branch
  of `T`, and the number of queries is multiplied by `∏ i < js.length, (k + g + i + 3)`.
* `Nested.strongTree k js`: the lift of the tree with one query through all coordinates.
  `Nested.strongTree_no_reach`: for every full integer hypothesis with demands at most
  `R ≤ 2 ^ k`, **feasible or not**, no branch agrees with the hypothesis at every query and has
  a slot of positive surplus at every query. So on every branch that agrees with a feasible
  hypothesis some query is a point that meets all its demands, and an infeasible hypothesis
  disagrees with every branch (`Nested.strongTree_refutes`). `∏ i < N, (k + i + 3)` queries.
* `Nested.pairEmb i0 i1 T`: a tree on two coordinates as a tree on `ι`, reading the labels of
  `i0`, `i1`. `Nested.chain i0 i1 k`: the tree `TwoDim.fastRefuter k` on the coordinates
  `i0`, `i1`, lifted through all other coordinates. `Nested.chain_no_reach`: it disagrees with
  every hypothesis that is infeasible in `i0` or in `i1`.
  `(2k + 3) ∏ i < N - 2, (k + i + 4)` queries.
* `Nested.seqAll`: trees run one after the other.

The strategies and their counts are in `SPLP/NestedStrategy.lean`.
-/

namespace SPLP

open Finset

namespace Nested

variable {ι : Type*} [DecidableEq ι]

/-! ### Lifting through a list of coordinates -/

/-- Lift `T` through the coordinates of `js`, the first one first. The queries of `T` are on
the grid `1 / 2 ^ g`. -/
noncomputable def liftList (k : ℕ) : Strat ι Unit → ℕ → List ι → Strat ι Unit
  | T, _, [] => T
  | T, g, j :: js => liftList k (liftAt j g k T) (g + 1) js

theorem liftList_height [Fintype ι] (k : ℕ) :
    ∀ (js : List ι) (T : Strat ι Unit) (g : ℕ),
      (liftList k T g js).height ≤ T.height * ∏ i ∈ Finset.range js.length, (k + g + i + 3)
  | [], T, g => by simp [liftList]
  | j :: js, T, g => by
    rw [liftList]
    refine (liftList_height k js _ (g + 1)).trans ?_
    rw [List.length_cons, Finset.prod_range_succ']
    have he : ∀ i, k + (g + 1) + i + 3 = k + g + (i + 1) + 3 := fun i => by omega
    simp_rw [he]
    calc (liftAt j g k T).height * ∏ i ∈ Finset.range js.length, (k + g + (i + 1) + 3)
        ≤ T.height * (k + g + 3) * ∏ i ∈ Finset.range js.length, (k + g + (i + 1) + 3) :=
          Nat.mul_le_mul_right _ (lift_height j g k T)
      _ = T.height * ((∏ i ∈ Finset.range js.length, (k + g + (i + 1) + 3)) * (k + g + 0 + 3)) := by
          ring

/-- **A branch of the iterated lift gives a branch of the lifted tree.** -/
theorem liftList_reaches (R k : ℕ) (hR : R ≤ 2 ^ k) (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R)
    (pos : Prop) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ (js : List ι) (A : Finset ι) (g : ℕ) (T : Strat ι Unit), js.Nodup → (∀ j ∈ js, j ∉ A) →
      T.Forall (OnGrid A g) (fun _ => True) →
      ∀ a, (liftList k T g js).Reaches (Ok (A ∪ js.toFinset) D pos θ) a →
        T.Reaches (Ok A D pos θ) a
  | [], A, g, T, _, _, _, a, h => by simpa [liftList] using h
  | j :: js, A, g, T, hnd, hdisj, hF, a, h => by
    rw [liftList] at h
    have hj : j ∉ A := hdisj j List.mem_cons_self
    obtain ⟨hjs, hnd'⟩ := List.nodup_cons.1 hnd
    have hset : insert j A ∪ js.toFinset = A ∪ (j :: js).toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    rw [← hset] at h
    have h' := liftList_reaches R k hR D hD pos hθ js (insert j A) (g + 1) (liftAt j g k T) hnd'
      (fun m hm hmA => by
        rcases Finset.mem_insert.1 hmA with rfl | hmA
        · exact hjs hm
        · exact hdisj m (List.mem_cons_of_mem _ hm) hmA)
      (lift_grid j g k T hF) a h
    exact lift_reaches hj R k hR D (fun e => hD _) pos hθ g T hF a h'

/-! ### One chain through all coordinates, from the tree with one query -/

/-- The tree with one query, lifted through the coordinates of `js`. -/
noncomputable def strongTree (k : ℕ) (js : List ι) : Strat ι Unit :=
  liftList k (.ask (fun _ => 0) (fun _ => .done ())) 0 js

theorem strongTree_height [Fintype ι] (k : ℕ) (js : List ι) :
    (strongTree k js).height ≤ ∏ i ∈ Finset.range js.length, (k + i + 3) := by
  have h := liftList_height k js (.ask (fun _ => 0) (fun _ => .done ()) : Strat ι Unit) 0
  have h0 : (Finset.univ.sup fun _ : ι → Bool => (0 : ℕ)) = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
  simpa [strongTree, Strat.height, h0] using h

/-- **The single chain finds a feasible point or is refuted.** For every full integer
hypothesis with demands at most `R ≤ 2 ^ k`, feasible or not, no branch of `strongTree k js`
agrees with the hypothesis on the coordinates of `js` at every query and has, at every query,
a slot of positive surplus among these coordinates. -/
theorem strongTree_no_reach (R k : ℕ) (hR : R ≤ 2 ^ k) (js : List ι) (hnd : js.Nodup)
    (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R) (a : Unit) :
    ¬ (strongTree k js).Reaches (Ok js.toFinset D True 0) a := by
  intro h
  have h' : (strongTree k js).Reaches (Ok (∅ ∪ js.toFinset) D True 0) a := by
    rwa [Finset.empty_union]
  have h0 := liftList_reaches R k hR D hD True le_rfl js ∅ 0 _ hnd (fun _ _ => by simp)
    (.ask (fun i hi => absurd hi (Finset.notMem_empty i)) (fun _ => .done trivial)) a h'
  cases h0 with
  | ask hok _ =>
    obtain ⟨i, hi, -⟩ := hok.2 trivial
    exact absurd hi (Finset.notMem_empty i)

omit [DecidableEq ι] in
/-- An infeasible full hypothesis has a slot of positive surplus at every point. -/
theorem above_of_infeasible [Fintype ι] (D : Slot ι → ℤ)
    (hinf : ∃ i, 0 < D (i, true) + D (i, false)) (p : ι → ℝ) : Above Finset.univ D 0 p := by
  obtain ⟨i, h⟩ := hinf
  have h' : (0 : ℝ) < D (i, true) + D (i, false) := by exact_mod_cast h
  by_cases hc : (0 : ℝ) < D (i, true) - p i
  · exact ⟨i, Finset.mem_univ _, true, by simpa [sur] using hc⟩
  · refine ⟨i, Finset.mem_univ _, false, ?_⟩
    simp only [sur, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **The single chain refutes every infeasible hypothesis.** -/
theorem strongTree_refutes [Fintype ι] [Nonempty ι] (R k : ℕ) (hR : R ≤ 2 ^ k)
    (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R) (hinf : ∃ i, 0 < D (i, true) + D (i, false))
    (a : Unit) : ¬ (strongTree k (Finset.univ : Finset ι).toList).Reaches (Full.Cons D) a := by
  intro h
  refine strongTree_no_reach R k hR (Finset.univ : Finset ι).toList (Finset.nodup_toList _) D hD a ?_
  rw [Finset.toList_toFinset]
  exact h.mono fun p z hc => ⟨(consOn_univ D p z).2 hc, fun _ => above_of_infeasible D hinf p⟩

/-! ### A tree on two coordinates as a tree on `ι` -/

/-- The point with coordinates `x 0` at `i0`, `x 1` at `i1` and `0` elsewhere. -/
noncomputable def pairPt (i0 i1 : ι) (x : Fin 2 → ℝ) : ι → ℝ :=
  fun m => if m = i0 then x 0 else if m = i1 then x 1 else 0

/-- A tree on two coordinates, asked at `pairPt` and reading the labels of `i0`, `i1`. -/
noncomputable def pairEmb (i0 i1 : ι) : Strat (Fin 2) Unit → Strat ι Unit
  | .done u => .done u
  | .ask x next => .ask (pairPt i0 i1 x) (fun z => pairEmb i0 i1 (next ![z i0, z i1]))

/-- The demands of the coordinates `i0`, `i1`, as a hypothesis on two coordinates. -/
def pairRes (i0 i1 : ι) (D : Slot ι → ℤ) : Slot (Fin 2) → ℤ :=
  fun s => D (if s.1 = 0 then i0 else i1, s.2)

theorem pairEmb_height [Fintype ι] (i0 i1 : ι) :
    ∀ T : Strat (Fin 2) Unit, (pairEmb i0 i1 T).height ≤ T.height := by
  intro T
  induction T with
  | done a => simp [pairEmb, Strat.height]
  | ask x next ih =>
    rw [pairEmb]
    refine (Strat.height_ask_le (m := Finset.univ.sup fun z => (next z).height) fun z => ?_).trans
      (by simp [Strat.height])
    exact (ih _).trans
      (Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _))

theorem pairEmb_grid {i0 i1 : ι} (h01 : i0 ≠ i1) :
    ∀ T : Strat (Fin 2) Unit, T.Forall ThreeDim.HalfPt (fun _ => True) →
      (pairEmb i0 i1 T).Forall (OnGrid {i0, i1} 1) (fun _ => True) := by
  intro T
  induction T with
  | done a => intro _; exact .done trivial
  | ask x next ih =>
    intro hF
    rw [Strat.forall_ask_iff] at hF
    obtain ⟨⟨X0, X1, hX0, hX1⟩, hFn⟩ := hF
    rw [pairEmb]
    refine .ask (fun i hi => ?_) (fun z => ih _ (hFn _))
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨X0, by simpa [pairPt] using hX0⟩
    · obtain rfl := Finset.mem_singleton.1 hi
      exact ⟨X1, by simpa [pairPt, h01.symm] using hX1⟩

/-- Agreement on the coordinates `i0`, `i1` at `pairPt` is agreement of the restricted
hypothesis on two coordinates. -/
theorem cons_pair {i0 i1 : ι} (h01 : i0 ≠ i1) (D : Slot ι → ℤ) (x : Fin 2 → ℝ) (z : ι → Bool)
    (h : ConsOn {i0, i1} D (pairPt i0 i1 x) z) :
    TwoDim.Cons (pairRes i0 i1 D) x ![z i0, z i1] := by
  have key : ∀ (n : Fin 2) (b : Bool),
      (TwoDim.full (pairRes i0 i1 D)).surplus TwoDim.icast x (n, b)
        = sur D (pairPt i0 i1 x) (if n = 0 then i0 else i1, b) := by
    intro n b
    rw [TwoDim.surplus_full]
    rcases TwoDim.fin2_cases n with rfl | rfl
    · simp [sur, pairRes, pairPt]
    · simp [sur, pairRes, pairPt, h01.symm]
  rintro ⟨n, b⟩ _ hmax hpos
  rw [key] at hpos
  have hz : z (if n = 0 then i0 else i1) = b := by
    refine h _ (by split_ifs <;> simp) b (fun m hm c => ?_) hpos
    rcases Finset.mem_insert.1 hm with rfl | hm
    · have := hmax (0, c) (Finset.mem_univ _)
      rwa [key, key] at this
    · obtain rfl := Finset.mem_singleton.1 hm
      have := hmax (1, c) (Finset.mem_univ _)
      rwa [key, key] at this
  rcases TwoDim.fin2_cases n with rfl | rfl
  · simpa using hz
  · simpa using hz

theorem pairEmb_reaches {i0 i1 : ι} (h01 : i0 ≠ i1) (D : Slot ι → ℤ) (pos : Prop) (θ : ℝ) :
    ∀ (T : Strat (Fin 2) Unit) (a : Unit),
      (pairEmb i0 i1 T).Reaches (Ok {i0, i1} D pos θ) a →
        T.Reaches (TwoDim.Cons (pairRes i0 i1 D)) a := by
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
    | ask hok rest => exact .ask (cons_pair h01 D x _ hok.1) (ih _ a rest)

/-! ### The chain over a pair of coordinates -/

/-- The tree `TwoDim.fastRefuter k` on the coordinates `i0`, `i1`, lifted through all other
coordinates. -/
noncomputable def chain [Fintype ι] (i0 i1 : ι) (k : ℕ) : Strat ι Unit :=
  liftList k (pairEmb i0 i1 (TwoDim.fastRefuter k)) 1
    ((Finset.univ.erase i0).erase i1).toList

theorem chain_height [Fintype ι] {i0 i1 : ι} (h01 : i0 ≠ i1) (k : ℕ) :
    (chain i0 i1 k).height
      ≤ (2 * k + 3) * ∏ i ∈ Finset.range (Fintype.card ι - 2), (k + i + 4) := by
  have hlen : ((Finset.univ.erase i0).erase i1).toList.length = Fintype.card ι - 2 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [h01.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have h := liftList_height k ((Finset.univ.erase i0).erase i1).toList
    (pairEmb i0 i1 (TwoDim.fastRefuter k)) 1
  rw [hlen] at h
  have he : ∀ i, k + 1 + i + 3 = k + i + 4 := fun i => by omega
  simp_rw [he] at h
  exact h.trans (Nat.mul_le_mul_right _
    ((pairEmb_height i0 i1 _).trans (TwoDim.fastRefuter_height k)))

/-- **The chain over `i0`, `i1` refutes every hypothesis that is infeasible in one of these
two coordinates.** -/
theorem chain_no_reach [Fintype ι] {i0 i1 : ι} (h01 : i0 ≠ i1) (R k : ℕ) (hR : R ≤ 2 ^ k)
    (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R)
    (hinf : 0 < D (i0, true) + D (i0, false) ∨ 0 < D (i1, true) + D (i1, false)) (a : Unit) :
    ¬ (chain i0 i1 k).Reaches (ConsOn Finset.univ D) a := by
  intro h
  have hset : ({i0, i1} : Finset ι) ∪ ((Finset.univ.erase i0).erase i1).toList.toFinset
      = Finset.univ := by
    ext m
    simp only [Finset.toList_toFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    tauto
  have h1 : (chain i0 i1 k).Reaches
      (Ok (({i0, i1} : Finset ι) ∪ ((Finset.univ.erase i0).erase i1).toList.toFinset)
        D False 0) a := by
    rw [hset]
    exact h.mono fun p z hc => ⟨hc, fun hf => hf.elim⟩
  have h2 := liftList_reaches R k hR D hD False le_rfl _ {i0, i1} 1 _ (Finset.nodup_toList _)
    (fun j hj hjA => by
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hj
      rcases Finset.mem_insert.1 hjA with rfl | hjA
      · exact hj.2.1 rfl
      · exact hj.1 (Finset.mem_singleton.1 hjA))
    (pairEmb_grid h01 _ (ThreeDim.fastRefuter_half k)) a h1
  have h3 := pairEmb_reaches h01 D False 0 _ a h2
  refine TwoDim.fastRefuter_no_reach R k hR (pairRes i0 i1 D) (fun s => hD _) ?_ a h3
  simpa [pairRes] using hinf

/-! ### Trees one after the other -/

/-- Run the trees of the list one after the other. -/
def seqAll : List (Strat ι Unit) → Strat ι Unit
  | [] => .done ()
  | T :: Ts => T.bind (fun _ => seqAll Ts)

omit [DecidableEq ι] in
theorem seqAll_reaches {ok : (ι → ℝ) → (ι → Bool) → Prop} :
    ∀ (Ts : List (Strat ι Unit)) (a : Unit), (seqAll Ts).Reaches ok a →
      ∀ T ∈ Ts, T.Reaches ok ()
  | [], _, _, T, hT => absurd hT List.not_mem_nil
  | T' :: Ts, a, h, T, hT => by
    rw [seqAll, Strat.reaches_bind_iff] at h
    obtain ⟨u, h1, h2⟩ := h
    rcases List.mem_cons.1 hT with rfl | hT
    · exact h1
    · exact seqAll_reaches Ts a h2 T hT

theorem seqAll_height [Fintype ι] (m : ℕ) :
    ∀ Ts : List (Strat ι Unit), (∀ T ∈ Ts, T.height ≤ m) → (seqAll Ts).height ≤ Ts.length * m
  | [], _ => by simp [seqAll, Strat.height]
  | T :: Ts, h => by
    rw [seqAll, List.length_cons]
    refine (Strat.height_bind_le T _ (Ts.length * m) (fun _ =>
      seqAll_height m Ts (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')))).trans ?_
    have := h T List.mem_cons_self
    rw [Nat.succ_mul]
    omega

end Nested

end SPLP
