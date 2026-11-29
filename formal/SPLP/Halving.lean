import Mathlib
import SPLP.Refute
import SPLP.Descent
import SPLP.Summary

/-!
# Flat halving: `log₂ (number of hypotheses) + 1` queries on any number of coordinates

No recursion and no experts, but a query point that depends on all hypotheses still in play,
so nothing is claimed about the cost of computing it. Labels are judged with the weak
convention `Hyp.ConsistentAtPos`.

`Hyp.top val H p` is the maximum surplus of `H` at `p`. For a finite set `A` of infeasible
hypotheses let `p` minimize the sum of their maximum surpluses over all points.

* `halving`: whatever label vector is returned at `p`, at most half of the members of `A`
  agree with it. Reason: a small step from `p` along the labels lowers the maximum surplus of
  a member that agrees by the step, and raises that of any member by at most the step.
* `exists_min_top`: such a minimizer exists when the demand values are bounded above.
* `halving_strategy`: for finitely many coordinates and demand values bounded above there is
  a decision tree of height at most `log₂ (number of hypotheses) + 1` whose result meets
  every demand of every hypothesis that agrees with all answers on the branch.
* `halving_strategy_intVal`: for integer demands in `[-R, R]` with `R ≤ 2 ^ k` on `N`
  coordinates the height is at most `2N(k + 3) + 1`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

/-- The maximum surplus of a hypothesis at a point. -/
noncomputable def Hyp.top (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) : ℝ :=
  H.S.sup' H.ne (fun s => H.surplus val p s)

theorem Hyp.surplus_le_top (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) {s : Slot ι}
    (hs : s ∈ H.S) : H.surplus val p s ≤ H.top val p :=
  Finset.le_sup' (fun s => H.surplus val p s) hs

theorem Hyp.top_le {val : V → ℝ} {H : Hyp ι V} {p : ι → ℝ} {c : ℝ}
    (h : ∀ s ∈ H.S, H.surplus val p s ≤ c) : H.top val p ≤ c :=
  Finset.sup'_le _ _ h

theorem Hyp.surplus_true (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (i : ι) :
    H.surplus val p (i, true) = val (H.a (i, true)) - p i := by
  simp [Hyp.surplus, sp, sgn]

theorem Hyp.surplus_false (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (i : ι) :
    H.surplus val p (i, false) = val (H.a (i, false)) + p i := by
  simp [Hyp.surplus, sp, sgn]

/-- An infeasible hypothesis has positive maximum surplus at every point. -/
theorem Hyp.top_pos_of_infeasible (val : V → ℝ) (H : Hyp ι V) (h : ¬ H.Feasible val)
    (p : ι → ℝ) : 0 < H.top val p := by
  obtain ⟨i, h⟩ := not_forall.1 h
  obtain ⟨hp, h⟩ := Classical.not_imp.1 h
  obtain ⟨hm, hlt⟩ := Classical.not_imp.1 h
  have hlt := not_le.1 hlt
  have h1 := H.surplus_le_top val p hp
  have h2 := H.surplus_le_top val p hm
  rw [Hyp.surplus_true] at h1
  rw [Hyp.surplus_false] at h2
  linarith

/-- A step of size `ε` raises the maximum surplus by at most `ε`. -/
theorem Hyp.top_step_le (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (z : ι → Bool) {ε : ℝ}
    (hε : 0 ≤ ε) : H.top val (descentStep ε p z) ≤ H.top val p + ε :=
  Hyp.top_le fun s hs =>
    (surplus_descentStep_le val H hε p z s).trans (by linarith [H.surplus_le_top val p hs])

/-- If `H` agrees with the label `z` at `p` and has positive maximum surplus there, every
sufficiently small step along the labels lowers its maximum surplus by the step. -/
theorem Hyp.exists_step_decrease (val : V → ℝ) (H : Hyp ι V) (p : ι → ℝ) (z : ι → Bool)
    (hpos : 0 < H.top val p) (hc : H.ConsistentAtPos val p z) :
    ∃ e > 0, ∀ ε, 0 ≤ ε → ε ≤ e → H.top val (descentStep ε p z) ≤ H.top val p - ε := by
  classical
  by_cases hW : (H.S.filter (fun s => z s.1 ≠ s.2)).Nonempty
  · obtain ⟨w, hw, hwmax⟩ :=
      Finset.exists_max_image _ (fun s => H.surplus val p s) hW
    obtain ⟨s₀, hs₀, hs₀top⟩ := Finset.exists_mem_eq_sup' H.ne (fun s => H.surplus val p s)
    have hpos' : ∃ s ∈ H.S, 0 < H.surplus val p s := ⟨s₀, hs₀, by
      have : H.top val p = H.surplus val p s₀ := hs₀top
      linarith⟩
    obtain ⟨s, hs, -, -, habove⟩ := Hyp.exists_right_above_wrong hc hpos'
    have hlt : H.surplus val p w < H.top val p :=
      (habove w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2).trans_le
        (H.surplus_le_top val p hs)
    refine ⟨(H.top val p - H.surplus val p w) / 2, by linarith, fun ε hε0 hε => ?_⟩
    refine Hyp.top_le fun u hu => ?_
    rw [surplus_descentStep]
    split_ifs with hu'
    · linarith [H.surplus_le_top val p hu]
    · have := hwmax u (Finset.mem_filter.2 ⟨hu, hu'⟩)
      linarith
  · refine ⟨1, one_pos, fun ε hε0 _ => Hyp.top_le fun u hu => ?_⟩
    have hu' : z u.1 = u.2 := by
      by_contra h
      exact hW ⟨u, Finset.mem_filter.2 ⟨hu, h⟩⟩
    rw [surplus_descentStep]
    simp only [hu', ↓reduceIte]
    linarith [H.surplus_le_top val p hu]

open Classical in
/-- **Halving.** Let `p` minimize the sum of the maximum surpluses of a finite set `A` of
infeasible hypotheses. Whatever label vector `z` is returned at `p`, at most half of the
members of `A` agree with it. -/
theorem halving (val : V → ℝ) (A : Finset (Hyp ι V)) (hinf : ∀ H ∈ A, ¬ H.Feasible val)
    (p : ι → ℝ) (hmin : ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q) (z : ι → Bool) :
    2 * (A.filter (fun H => H.ConsistentAtPos val p z)).card ≤ A.card := by
  have key : ∀ H ∈ A, ∃ e > 0, ∀ ε, 0 ≤ ε → ε ≤ e → H.ConsistentAtPos val p z →
      H.top val (descentStep ε p z) ≤ H.top val p - ε := by
    intro H hH
    by_cases hc : H.ConsistentAtPos val p z
    · obtain ⟨e, he0, he⟩ :=
        H.exists_step_decrease val p z (H.top_pos_of_infeasible val (hinf H hH) p) hc
      exact ⟨e, he0, fun ε h1 h2 _ => he ε h1 h2⟩
    · exact ⟨1, one_pos, fun _ _ _ h => absurd h hc⟩
  choose! e he0 he using key
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε > 0, ∀ H ∈ A, ε ≤ e H := by
    by_cases hA : A.Nonempty
    · obtain ⟨H₀, hH₀, hm⟩ := A.exists_min_image e hA
      exact ⟨e H₀, he0 H₀ hH₀, hm⟩
    · exact ⟨1, one_pos, fun H hH => absurd ⟨H, hH⟩ hA⟩
  have hterm : ∀ H ∈ A, H.top val (descentStep ε p z)
      ≤ H.top val p + (if H.ConsistentAtPos val p z then -ε else ε) := by
    intro H hH
    split_ifs with hc
    · linarith [he H hH ε hε0.le (hεle H hH) hc]
    · exact H.top_step_le val p z hε0.le
  have h2 := (hmin (descentStep ε p z)).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h2
  have hcard := Finset.card_filter_add_card_filter_not (s := A)
    (fun H => H.ConsistentAtPos val p z)
  have hcard' : ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      + ((A.filter (fun H => ¬ H.ConsistentAtPos val p z)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hcard
  simp only [nsmul_eq_mul] at h2
  have h3 : ((A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ)
      ≤ ((A.filter (fun H => ¬ H.ConsistentAtPos val p z)).card : ℝ) := by
    by_contra hcon
    have hcon := not_le.1 hcon
    nlinarith
  have h4 : (2 * (A.filter (fun H => H.ConsistentAtPos val p z)).card : ℝ) ≤ (A.card : ℝ) := by
    linarith
  exact_mod_cast h4

/-! ### A minimizer exists -/

theorem Hyp.top_continuous (val : V → ℝ) (H : Hyp ι V) :
    Continuous fun p : ι → ℝ => H.top val p := by
  unfold Hyp.top
  refine Continuous.finset_sup'_apply H.ne (fun s _ => ?_)
  unfold Hyp.surplus sp
  exact continuous_const.sub (continuous_const.mul (continuous_apply _))

/-- Clamping a point to the cube of radius `B` does not raise the maximum surplus of an
infeasible hypothesis with demand values at most `B`. -/
theorem Hyp.top_clamp_le (val : V → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B)
    (H : Hyp ι V) (hinf : ¬ H.Feasible val) (q : ι → ℝ) :
    H.top val (fun i => max (-B) (min (q i) B)) ≤ H.top val q := by
  have hpos := H.top_pos_of_infeasible val hinf q
  refine Hyp.top_le ?_
  rintro ⟨i, b⟩ hs
  have hle := H.surplus_le_top val q hs
  have hv := hB (H.a (i, b))
  have hcases : max (-B) (min (q i) B) = q i ∨ (B < q i ∧ max (-B) (min (q i) B) = B) ∨
      (q i < -B ∧ max (-B) (min (q i) B) = -B) := by
    rcases le_total (q i) B with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total (-B) (q i) with h2 | h2
      · exact Or.inl (max_eq_right h2)
      · rcases h2.lt_or_eq with h3 | h3
        · exact Or.inr (Or.inr ⟨h3, max_eq_left h2⟩)
        · exact Or.inl (by rw [h3]; exact max_self _)
    · rw [min_eq_right h1]
      rcases h1.lt_or_eq with h3 | h3
      · exact Or.inr (Or.inl ⟨h3, max_eq_right (by linarith)⟩)
      · exact Or.inl (by rw [← h3]; exact max_eq_right (by linarith))
  cases b
  · rw [Hyp.surplus_false] at hle ⊢
    rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]; exact hle
    · rw [h2]; linarith
    · rw [h2]; linarith
  · rw [Hyp.surplus_true] at hle ⊢
    rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]; exact hle
    · rw [h2]; linarith
    · rw [h2]; linarith

/-- The sum of the maximum surpluses of finitely many infeasible hypotheses with demand
values bounded above attains its minimum over all points. -/
theorem exists_min_top [Fintype ι] (val : V → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B)
    (A : Finset (Hyp ι V)) (hinf : ∀ H ∈ A, ¬ H.Feasible val) :
    ∃ p : ι → ℝ, ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q := by
  have hcont : Continuous fun q : ι → ℝ => ∑ H ∈ A, H.top val q :=
    continuous_finsetSum _ (fun H _ => H.top_continuous val)
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn
    ⟨fun _ => 0, fun i _ => ⟨by linarith, hB0⟩⟩ hcont.continuousOn
  refine ⟨p, fun q => ?_⟩
  have hc : (fun i => max (-B) (min (q i) B)) ∈ Set.univ.pi fun _ : ι => Set.Icc (-B) B :=
    fun i _ => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  exact (isMinOn_iff.1 hp _ hc).trans
    (Finset.sum_le_sum fun H hH => H.top_clamp_le val B hB0 hB (hinf H hH) q)

/-! ### The tree -/

open Classical in
/-- The halving tree: ask at the point `c A` chosen for the current set `A`, keep the members
that agree with the answer, `n` times. -/
noncomputable def halve (val : V → ℝ) (c : Finset (Hyp ι V) → ι → ℝ) :
    ℕ → Finset (Hyp ι V) → Strat ι Unit
  | 0, _ => .done ()
  | n + 1, A => .ask (c A)
      (fun z => halve val c n (A.filter (fun H => H.ConsistentAtPos val (c A) z)))

theorem halve_height [Fintype ι] [DecidableEq ι] (val : V → ℝ)
    (c : Finset (Hyp ι V) → ι → ℝ) : ∀ n A, (halve val c n A).height ≤ n := by
  intro n
  induction n with
  | zero => intro A; simp [halve, Strat.height]
  | succ n ih =>
    intro A
    rw [halve]
    simp only [Strat.height]
    exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih _)

open Classical in
/-- If the chosen points are minimizers, no member of a set of fewer than `2 ^ n` infeasible
hypotheses agrees with a whole branch of the halving tree of depth `n`. -/
theorem halve_no_reach (val : V → ℝ) (c : Finset (Hyp ι V) → ι → ℝ)
    (hc : ∀ A : Finset (Hyp ι V), (∀ H ∈ A, ¬ H.Feasible val) →
      ∀ q, ∑ H ∈ A, H.top val (c A) ≤ ∑ H ∈ A, H.top val q) :
    ∀ n (A : Finset (Hyp ι V)), (∀ H ∈ A, ¬ H.Feasible val) → A.card < 2 ^ n →
      ∀ H ∈ A, ∀ a, ¬ (halve val c n A).Reaches (fun p z => H.ConsistentAtPos val p z) a := by
  intro n
  induction n with
  | zero =>
    intro A _ hcard H hH
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hcard
    rw [hcard] at hH
    exact absurd hH (Finset.notMem_empty _)
  | succ n ih =>
    intro A hinf hcard H hH a h
    rw [halve] at h
    cases h with
    | @ask x next z a hok rest =>
      have hhalf := halving val A hinf (c A) (hc A hinf) z
      refine ih (A.filter (fun H => H.ConsistentAtPos val (c A) z))
        (fun H' hH' => hinf H' (Finset.mem_filter.1 hH').1) ?_ H
        (Finset.mem_filter.2 ⟨hH, hok⟩) a rest
      rw [pow_succ] at hcard
      omega

/-! ### Finitely many hypotheses -/

theorem Hyp.ext' {H H' : Hyp ι V} (hS : H.S = H'.S) (ha : H.a = H'.a) : H = H' := by
  cases H
  cases H'
  simp only at hS ha
  subst hS
  subst ha
  rfl

noncomputable instance Hyp.fintype [Fintype ι] [DecidableEq ι] [Fintype V] :
    Fintype (Hyp ι V) :=
  Fintype.ofInjective (fun H : Hyp ι V => (H.S, H.a)) (by
    intro H H' h
    have h1 : H.S = H'.S := congrArg Prod.fst h
    have h2 : H.a = H'.a := congrArg Prod.snd h
    exact Hyp.ext' h1 h2)

theorem Hyp.card_le [Fintype ι] [DecidableEq ι] [Fintype V] :
    Fintype.card (Hyp ι V)
      ≤ 2 ^ (2 * Fintype.card ι) * Fintype.card V ^ (2 * Fintype.card ι) := by
  have h := Fintype.card_le_of_injective (fun H : Hyp ι V => (H.S, H.a)) (by
    intro H H' h
    exact Hyp.ext' (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_bool] at h
  rw [mul_comm 2 (Fintype.card ι)]
  exact h

/-- **Flat halving.** Finitely many coordinates and demand values, the values bounded above.
There is a decision tree of height at most `log₂ (number of hypotheses) + 1` whose result
meets every demand of every hypothesis that agrees with all answers on the branch (weak
convention). The query points minimize a sum over all hypotheses still in play. -/
theorem halving_strategy [Fintype ι] [DecidableEq ι] [Fintype V] (val : V → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ v, val v ≤ B) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ Nat.log 2 (Fintype.card (Hyp ι V)) + 1 ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  classical
  let c : Finset (Hyp ι V) → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ => ∀ q, ∑ H ∈ A, H.top val p ≤ ∑ H ∈ A, H.top val q
  have hc : ∀ A : Finset (Hyp ι V), (∀ H ∈ A, ¬ H.Feasible val) →
      ∀ q, ∑ H ∈ A, H.top val (c A) ≤ ∑ H ∈ A, H.top val q :=
    fun A hA => Classical.epsilon_spec (exists_min_top val B hB0 hB A hA)
  set n := Nat.log 2 (Fintype.card (Hyp ι V)) + 1 with hn
  let A₀ : Finset (Hyp ι V) := Finset.univ.filter (fun H => ¬ H.Feasible val)
  have hcard : A₀.card < 2 ^ n :=
    lt_of_le_of_lt (Finset.card_le_univ _) (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨S, hS, hcorr⟩ := Strat.exists_of_refuter val B hB (halve val c n A₀)
    (fun H hH a => halve_no_reach val c hc n A₀
      (fun H' hH' => (Finset.mem_filter.1 hH').2) hcard H
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩) a)
  exact ⟨S, hS ▸ halve_height val c n A₀, hcorr⟩

/-- **`2N(k + 3) + 1` queries on `N` coordinates** for integer demands in `[-R, R]`,
`R ≤ 2 ^ k`: the bound of `halving_strategy` for the demand values of the library. -/
theorem halving_strategy_intVal [Fintype ι] [DecidableEq ι] (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ 2 * Fintype.card ι * (k + 3) + 1 ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  obtain ⟨S, hS, hcorr⟩ := halving_strategy (ι := ι) (intVal R) R (Nat.cast_nonneg R) hB
  refine ⟨S, hS.trans ?_, hcorr⟩
  have hcard := Hyp.card_le (ι := ι) (V := Fin (2 * R + 1))
  rw [Fintype.card_fin] at hcard
  have h1 : 2 * R + 1 ≤ 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have h2 : Fintype.card (Hyp ι (Fin (2 * R + 1)))
      ≤ 2 ^ (2 * Fintype.card ι * (k + 3)) := by
    refine hcard.trans ?_
    calc 2 ^ (2 * Fintype.card ι) * (2 * R + 1) ^ (2 * Fintype.card ι)
        ≤ 2 ^ (2 * Fintype.card ι) * (2 ^ (k + 2)) ^ (2 * Fintype.card ι) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 2 ^ (2 * Fintype.card ι * (k + 3)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have h3 := Nat.log_mono_right (b := 2) h2
  rw [Nat.log_pow (by norm_num)] at h3
  omega

end SPLP
