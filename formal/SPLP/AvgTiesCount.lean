import Mathlib
import SPLP.AvgTies

/-!
# Instances fixed in advance, all trees: the count

The proof of `DimLogLower.sum_hitCount_tieAns_le` (see `SPLP/AvgTies.lean` for the
definitions): for distinct points `pts c`, any tree `S`, an affine subspace `F` of dimension
at most `d` and a finite set `T` of indices with `pts c ∈ F`,

`∑ c ∈ T, hitCount (tieAns (pts c)) (pts c) S h ≤ (2 ^ h - 1) (1 + 2 N² h) ^ d (2 ^ N) ^ h`.

At a node with query `x` the indices of `T` are split three ways.

* The point equal to `x` (at most one): all `(2 ^ N) ^ (h + 1)` coin sequences count.
* The generic points (`TieGeneric F x`): their answers, after a bijection of the coins that
  depends on the point, are the answers of one fixed generic point, except that one entry of
  the coin is cleared (`tieAns_eq_freeAns`, `freeAns_generic`). Clearing an entry costs a
  factor `2` (`sum_update_false_le`). So this part is at most `2 · 2 ^ N` times the bound for
  the children.
* The other points lie on one of the `2 N²` tie hyperplanes of `x` that do not contain `F`.
  The points on one such hyperplane are counted by the statement itself, for the same tree
  and a subspace of smaller dimension (`finrank_inf_tie_lt`).

`tieBound_step_zero` and `tieBound_step_succ` are the arithmetic of this recursion.
-/

namespace SPLP

open Finset

variable {ι α κ : Type*}

namespace Strat

open Classical in
/-- The root is not the hidden point: split off the first coin. -/
theorem hitCount_ask_sum {C : Type*} [Fintype C] (ans : (ι → ℝ) → C → (ι → Bool))
    (m x : ι → ℝ) (next : (ι → Bool) → Strat ι α) (h : ℕ) (hx : x ≠ m) :
    hitCount ans m (.ask x next) (h + 1) = ∑ w : C, hitCount ans m (next (ans x w)) h := by
  have h1 : hitCount ans m (.ask x next) (h + 1) =
      (univ.filter fun ω : Fin (h + 1) → C =>
        Hits ans m (next (ans x (ω 0))) h (Fin.tail ω)).card := by
    unfold hitCount
    congr 1
    refine Finset.filter_congr fun ω _ => ?_
    rw [hits_ask_succ]
    exact or_iff_right hx
  rw [h1, card_filter_cons h (fun w ω => Hits ans m (next (ans x w)) h ω)]
  rfl

end Strat

namespace DimLogLower

/-- Clearing one entry of the coin at most doubles a sum over all coins. -/
theorem sum_update_false_le [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℕ) (ρ : ι) :
    ∑ w : ι → Bool, g (Function.update w ρ false) ≤ 2 * ∑ w : ι → Bool, g w := by
  have hflip : ∑ w : ι → Bool, g (Function.update w ρ (!w ρ)) = ∑ w : ι → Bool, g w := by
    refine Fintype.sum_equiv
      (Function.Involutive.toPerm (fun w : ι → Bool => Function.update w ρ (!w ρ)) ?_) _ _
      (fun w => rfl)
    intro w
    simp
  calc ∑ w : ι → Bool, g (Function.update w ρ false)
      ≤ ∑ w : ι → Bool, (g w + g (Function.update w ρ (!w ρ))) := by
        refine Finset.sum_le_sum fun w _ => ?_
        cases hw : w ρ
        · have : Function.update w ρ false = w := by
            rw [← hw]
            exact Function.update_eq_self ρ w
          rw [this]
          exact Nat.le_add_right _ _
        · exact Nat.le_add_left _ _
    _ = 2 * ∑ w : ι → Bool, g w := by rw [Finset.sum_add_distrib, hflip]; ring

/-- Sums over the free answers of two generic centres of `F` agree. -/
theorem sum_freeAns_generic [Fintype ι] [DecidableEq ι] {F : AffineSubspace ℝ (ι → ℝ)}
    {x m m' : ι → ℝ} (hg : TieGeneric F x m) (hg' : TieGeneric F x m') (hm : m ∈ F)
    (hm' : m' ∈ F) (g : (ι → Bool) → ℕ) :
    ∑ w : ι → Bool, g (freeAns m x w) = ∑ y : ι → Bool, g (freeAns m' x y) := by
  refine Fintype.sum_equiv
    (Function.Involutive.toPerm
      (fun (w : ι → Bool) i => xor (xor (w i) (decide (x i < m i))) (decide (x i < m' i))) ?_)
    _ _ (fun w => ?_)
  · intro w
    funext i
    beta_reduce
    generalize decide (x i < m i) = a
    generalize decide (x i < m' i) = b
    generalize w i = c
    revert a b c
    decide
  · rw [freeAns_generic hg hg' hm hm' w]
    rfl

/-- The bound of `sum_hitCount_tieAns_le`. -/
def tieBound (N h d : ℕ) : ℕ := (2 ^ h - 1) * (1 + 2 * N ^ 2 * h) ^ d * (2 ^ N) ^ h

theorem tieBound_arith (q Q A b K d : ℕ) (hb : 1 ≤ b) :
    q * Q + 2 * q * (A * b ^ (d + 1) * Q) + K * ((2 * A + 1) * (b + K) ^ d * (q * Q))
      ≤ (2 * A + 1) * (b + K) ^ (d + 1) * (q * Q) := by
  have hp : b ^ d ≤ (b + K) ^ d := Nat.pow_le_pow_left (Nat.le_add_right b K) d
  have h1 : 1 ≤ b ^ d * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have key : 1 + 2 * A * b ^ (d + 1) + K * (2 * A + 1) * (b + K) ^ d
      ≤ (2 * A + 1) * (b + K) ^ (d + 1) := by
    have h2 : b ^ d * b ≤ (b + K) ^ d * b := Nat.mul_le_mul_right b hp
    calc 1 + 2 * A * b ^ (d + 1) + K * (2 * A + 1) * (b + K) ^ d
        ≤ (b + K) ^ d * b + 2 * A * ((b + K) ^ d * b) + K * (2 * A + 1) * (b + K) ^ d := by
          have h3 : 2 * A * b ^ (d + 1) ≤ 2 * A * ((b + K) ^ d * b) := by
            rw [pow_succ]
            exact Nat.mul_le_mul_left _ h2
          have h4 : 1 ≤ (b + K) ^ d * b := h1.trans h2
          omega
      _ = (2 * A + 1) * (b + K) ^ (d + 1) := by ring
  calc q * Q + 2 * q * (A * b ^ (d + 1) * Q) + K * ((2 * A + 1) * (b + K) ^ d * (q * Q))
      = (1 + 2 * A * b ^ (d + 1) + K * (2 * A + 1) * (b + K) ^ d) * (q * Q) := by ring
    _ ≤ (2 * A + 1) * (b + K) ^ (d + 1) * (q * Q) := Nat.mul_le_mul_right _ key

theorem two_pow_succ_sub_one (h : ℕ) : 2 ^ (h + 1) - 1 = 2 * (2 ^ h - 1) + 1 := by
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  omega

theorem tieBound_step_zero (N h : ℕ) :
    (2 ^ N) ^ (h + 1) + 2 * 2 ^ N * tieBound N h 0 + 2 * N ^ 2 * 0 ≤ tieBound N (h + 1) 0 := by
  unfold tieBound
  rw [two_pow_succ_sub_one, pow_succ' (2 ^ N) h]
  simp only [pow_zero, mul_one, mul_zero, add_zero]
  exact le_of_eq (by ring)

theorem tieBound_step_succ (N h d : ℕ) :
    (2 ^ N) ^ (h + 1) + 2 * 2 ^ N * tieBound N h (d + 1) + 2 * N ^ 2 * tieBound N (h + 1) d
      ≤ tieBound N (h + 1) (d + 1) := by
  unfold tieBound
  have e2 : 1 + 2 * N ^ 2 * (h + 1) = (1 + 2 * N ^ 2 * h) + 2 * N ^ 2 := by ring
  rw [two_pow_succ_sub_one, pow_succ' (2 ^ N) h, e2]
  exact tieBound_arith (2 ^ N) ((2 ^ N) ^ h) (2 ^ h - 1) (1 + 2 * N ^ 2 * h) (2 * N ^ 2) d
    (Nat.le_add_right _ _)

theorem tieBound_mono_d (N h : ℕ) {d d' : ℕ} (hd : d ≤ d') :
    tieBound N h d ≤ tieBound N h d' := by
  unfold tieBound
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.le_add_right _ _) hd))

section Step

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Classical in
/-- One node of the recursion: `B` bounds the children on subsets of `T`, `Bng` bounds the
points of `T` on any one tie hyperplane that does not contain `F`. -/
theorem step_bound (pts : κ → ι → ℝ) (hinj : Function.Injective pts) (x : ι → ℝ)
    (next : (ι → Bool) → Strat ι α) (h : ℕ) (F : AffineSubspace ℝ (ι → ℝ)) (T : Finset κ)
    (hT : ∀ c ∈ T, pts c ∈ F) (B Bng : ℕ)
    (hgen : ∀ z, ∀ T' : Finset κ, T' ⊆ T →
      ∑ c ∈ T', Strat.hitCount (tieAns (pts c)) (pts c) (next z) h ≤ B)
    (hng : ∀ i j s, ¬ F ≤ tie x i j s →
      ∑ c ∈ T.filter (fun c => pts c ∈ tie x i j s),
        Strat.hitCount (tieAns (pts c)) (pts c) (.ask x next) (h + 1) ≤ Bng) :
    ∑ c ∈ T, Strat.hitCount (tieAns (pts c)) (pts c) (.ask x next) (h + 1)
      ≤ (2 ^ Fintype.card ι) ^ (h + 1) + 2 * 2 ^ Fintype.card ι * B
        + 2 * Fintype.card ι ^ 2 * Bng := by
  set f : κ → ℕ :=
    fun c => Strat.hitCount (tieAns (pts c)) (pts c) (.ask x next) (h + 1) with hf
  have hsplit : ∑ c ∈ T, f c = ∑ c ∈ T.filter (fun c => TieGeneric F x (pts c)), f c
      + ∑ c ∈ T.filter (fun c => ¬ TieGeneric F x (pts c)), f c :=
    (Finset.sum_filter_add_sum_filter_not T _ f).symm
  -- the points that are not generic
  have hNG : ∑ c ∈ T.filter (fun c => ¬ TieGeneric F x (pts c)), f c
      ≤ 2 * Fintype.card ι ^ 2 * Bng := by
    have h1 : ∀ c ∈ T.filter (fun c => ¬ TieGeneric F x (pts c)),
        f c ≤ ∑ t : ι × ι × Bool,
          if pts c ∈ tie x t.1 t.2.1 t.2.2 ∧ ¬ F ≤ tie x t.1 t.2.1 t.2.2 then f c else 0 := by
      intro c hc
      have hng' := (Finset.mem_filter.1 hc).2
      simp only [TieGeneric, not_forall] at hng'
      obtain ⟨i, j, s, hmem, hnot⟩ := hng'
      have := Finset.single_le_sum
        (f := fun t : ι × ι × Bool =>
          if pts c ∈ tie x t.1 t.2.1 t.2.2 ∧ ¬ F ≤ tie x t.1 t.2.1 t.2.2 then f c else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j, s))
      simpa [hmem, hnot] using this
    calc ∑ c ∈ T.filter (fun c => ¬ TieGeneric F x (pts c)), f c
        ≤ ∑ c ∈ T.filter (fun c => ¬ TieGeneric F x (pts c)), ∑ t : ι × ι × Bool,
            (if pts c ∈ tie x t.1 t.2.1 t.2.2 ∧ ¬ F ≤ tie x t.1 t.2.1 t.2.2 then f c else 0) :=
          Finset.sum_le_sum h1
      _ ≤ ∑ c ∈ T, ∑ t : ι × ι × Bool,
            (if pts c ∈ tie x t.1 t.2.1 t.2.2 ∧ ¬ F ≤ tie x t.1 t.2.1 t.2.2 then f c else 0) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ t : ι × ι × Bool, ∑ c ∈ T,
            (if pts c ∈ tie x t.1 t.2.1 t.2.2 ∧ ¬ F ≤ tie x t.1 t.2.1 t.2.2 then f c else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _t : ι × ι × Bool, Bng := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases hF : F ≤ tie x t.1 t.2.1 t.2.2
          · simp [hF]
          · have := hng t.1 t.2.1 t.2.2 hF
            rw [Finset.sum_filter] at this
            simpa [hF] using this
      _ = 2 * Fintype.card ι ^ 2 * Bng := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_bool, smul_eq_mul]
          ring
  -- the generic points
  have hGen : ∑ c ∈ T.filter (fun c => TieGeneric F x (pts c)), f c
      ≤ (2 ^ Fintype.card ι) ^ (h + 1) + 2 * 2 ^ Fintype.card ι * B := by
    set Tg := T.filter (fun c => TieGeneric F x (pts c)) with hTg
    have hs2 : ∑ c ∈ Tg, f c = ∑ c ∈ Tg.filter (fun c => pts c = x), f c
        + ∑ c ∈ Tg.filter (fun c => ¬ pts c = x), f c :=
      (Finset.sum_filter_add_sum_filter_not Tg _ f).symm
    have hroot : ∑ c ∈ Tg.filter (fun c => pts c = x), f c
        ≤ (2 ^ Fintype.card ι) ^ (h + 1) := by
      have hc1 : (Tg.filter fun c => pts c = x).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb =>
          hinj (by rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2])
      have hle : ∀ c ∈ Tg.filter (fun c => pts c = x), f c ≤ (2 ^ Fintype.card ι) ^ (h + 1) := by
        intro c _
        have := Strat.hitCount_ask_le (tieAns (pts c)) (pts c) x next h
        rwa [Fintype.card_fun, Fintype.card_bool] at this
      calc ∑ c ∈ Tg.filter (fun c => pts c = x), f c
          ≤ (Tg.filter fun c => pts c = x).card • (2 ^ Fintype.card ι) ^ (h + 1) :=
            Finset.sum_le_card_nsmul _ _ _ hle
        _ ≤ 1 * (2 ^ Fintype.card ι) ^ (h + 1) := by
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right _ hc1
        _ = (2 ^ Fintype.card ι) ^ (h + 1) := one_mul _
    have hrest : ∑ c ∈ Tg.filter (fun c => ¬ pts c = x), f c
        ≤ 2 * 2 ^ Fintype.card ι * B := by
      set G := Tg.filter (fun c => ¬ pts c = x) with hG
      rcases G.eq_empty_or_nonempty with he | ⟨c₀, hc₀⟩
      · rw [he]
        simp
      · have hGsub : G ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hGgen : ∀ c ∈ G, TieGeneric F x (pts c) := fun c hc =>
          (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
        have hGne : ∀ c ∈ G, pts c ≠ x := fun c hc => (Finset.mem_filter.1 hc).2
        have hpt : ∀ c ∈ G, f c ≤ 2 * ∑ y : ι → Bool,
            Strat.hitCount (tieAns (pts c)) (pts c) (next (freeAns (pts c₀) x y)) h := by
          intro c hc
          obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => |pts c i - x i|)
          have hmax : IsMax (pts c) x i₀ := hi₀
          calc f c
              = ∑ w : ι → Bool,
                  Strat.hitCount (tieAns (pts c)) (pts c) (next (tieAns (pts c) x w)) h :=
                Strat.hitCount_ask_sum _ _ _ _ _ (Ne.symm (hGne c hc))
            _ = ∑ w : ι → Bool, Strat.hitCount (tieAns (pts c)) (pts c)
                  (next (freeAns (pts c) x
                    (Function.update w (repOf (SameDist (pts c) x) i₀) false))) h := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [tieAns_eq_freeAns (pts c) x w i₀ hmax]
            _ ≤ 2 * ∑ w : ι → Bool,
                  Strat.hitCount (tieAns (pts c)) (pts c) (next (freeAns (pts c) x w)) h :=
                sum_update_false_le
                  (fun w => Strat.hitCount (tieAns (pts c)) (pts c)
                    (next (freeAns (pts c) x w)) h) _
            _ = 2 * ∑ y : ι → Bool,
                  Strat.hitCount (tieAns (pts c)) (pts c) (next (freeAns (pts c₀) x y)) h := by
                rw [sum_freeAns_generic (hGgen c hc) (hGgen c₀ hc₀) (hT c (hGsub hc))
                  (hT c₀ (hGsub hc₀))
                  (fun z => Strat.hitCount (tieAns (pts c)) (pts c) (next z) h)]
        calc ∑ c ∈ G, f c
            ≤ ∑ c ∈ G, 2 * ∑ y : ι → Bool,
                Strat.hitCount (tieAns (pts c)) (pts c) (next (freeAns (pts c₀) x y)) h :=
              Finset.sum_le_sum hpt
          _ = 2 * ∑ y : ι → Bool, ∑ c ∈ G,
                Strat.hitCount (tieAns (pts c)) (pts c) (next (freeAns (pts c₀) x y)) h := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ 2 * ∑ _y : ι → Bool, B :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun y _ => hgen _ G hGsub)
          _ = 2 * 2 ^ Fintype.card ι * B := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                smul_eq_mul]
              ring
    rw [hs2]
    exact Nat.add_le_add hroot hrest
  rw [hsplit]
  omega

/-- **The count for all trees.** Distinct points `pts c`, the answers `tieAns`. For every
tree `S`, every affine subspace `F` of dimension at most `d` and every finite set `T` of
indices with `pts c ∈ F`, the number of pairs (an index `c ∈ T`, a sequence of `h` coins) for
which one of the first `h` queries of `S` is `pts c` is at most
`(2 ^ h - 1) (1 + 2 N² h) ^ d (2 ^ N) ^ h`. -/
theorem sum_hitCount_tieAns_le (pts : κ → ι → ℝ) (hinj : Function.Injective pts)
    (S : Strat ι α) :
    ∀ (h d : ℕ) (F : AffineSubspace ℝ (ι → ℝ)), Module.finrank ℝ F.direction ≤ d →
      ∀ T : Finset κ, (∀ c ∈ T, pts c ∈ F) →
      ∑ c ∈ T, Strat.hitCount (tieAns (pts c)) (pts c) S h
        ≤ tieBound (Fintype.card ι) h d := by
  classical
  induction S with
  | done a =>
    intro h d F _ T _
    simp [Strat.hitCount_done]
  | ask x next ih =>
    intro h
    cases h with
    | zero =>
      intro d F _ T _
      simp [Strat.hitCount_ask_zero]
    | succ h =>
      intro d
      induction d with
      | zero =>
        intro F hF T hT
        refine le_trans (step_bound pts hinj x next h F T hT (tieBound (Fintype.card ι) h 0) 0
          (fun z T' hT' => ih z h 0 F hF T' fun c hc => hT c (hT' hc)) ?_)
          (tieBound_step_zero _ _)
        intro i j s hnot
        have hempty : T.filter (fun c => pts c ∈ tie x i j s) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun c hc hct => ?_
          have := finrank_inf_tie_lt F x i j s hnot (pts c) (hT c hc) hct
          omega
        rw [hempty]
        simp
      | succ d ihd =>
        intro F hF T hT
        refine le_trans (step_bound pts hinj x next h F T hT
          (tieBound (Fintype.card ι) h (d + 1)) (tieBound (Fintype.card ι) (h + 1) d)
          (fun z T' hT' => ih z h (d + 1) F hF T' fun c hc => hT c (hT' hc)) ?_)
          (tieBound_step_succ _ _ _)
        intro i j s hnot
        rcases (T.filter (fun c => pts c ∈ tie x i j s)).eq_empty_or_nonempty with he | ⟨c, hc⟩
        · rw [he]
          simp
        · have hc' := Finset.mem_filter.1 hc
          have hlt := finrank_inf_tie_lt F x i j s hnot (pts c) (hT c hc'.1) hc'.2
          refine ihd (F ⊓ tie x i j s) (by omega) _ fun c' hc' => ?_
          have h' := Finset.mem_filter.1 hc'
          exact (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hT c' h'.1, h'.2⟩

end Step

end DimLogLower

end SPLP
