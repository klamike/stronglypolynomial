import Mathlib
import SPLP.Halving
import SPLP.Subfamily

/-!
# Halving over the hypotheses normalized by a shift: `(2N - 1)(k + 2) + log₂ N + 2` queries

`halving_strategy_intVal` counts all hypotheses, about `(2R + 2) ^ (2N)` of them, and gets
`2N(k + 3) + 1` queries. Lowering all demands of a hypothesis by one constant gives a
hypothesis that agrees with every answer the first one agrees with (`Hyp.below_of_shift`), so
it is enough to refute one hypothesis in every class of shifts. Such a class has a member in
which one chosen contradicting coordinate has its two demands summing to `1` or `2`; that
member is described by `2N - 1` demands. Labels are judged with the weak convention
`Hyp.ConsistentAtPos`.

* `Hyp.consistentAtPos_of_shift_val`: the shift statement for two different demand types.
* `strategy_of_cover`: if every infeasible hypothesis agrees only with answers that some
  member of a finite set `A` of infeasible hypotheses (possibly over another demand type)
  agrees with, there is a strategy of height at most `log₂ |A| + 1`.
* `normDecode`: the normalized hypotheses, indexed by a coordinate `i`, one bit and `2N - 1`
  demands in `{-2R, …, R}` (the value `-2R` marks an absent slot); `card_normCode` counts the
  index set: `N * (2 * (3R + 1) ^ (2N - 1))`. `exists_normCode`: every infeasible hypothesis
  with integer demands in `[-R, R]` is a shift of a normalized one.
* `normalized_halving_strategy`: height at most
  `log₂ (N * (2 * (3R + 1) ^ (2N - 1))) + 1` for integer demands in `[-R, R]`.
* `normalized_halving_strategy_intVal`: for `R ≤ 2 ^ k` the height is at most
  `(2N - 1)(k + 2) + log₂ N + 2`.
-/

namespace SPLP

open Finset

variable {ι V V' : Type*}

/-- Lowering all demands by a constant `c ≥ 0`, with the lowered demands read through another
valuation: the lowered hypothesis agrees with every answer the given one agrees with. -/
theorem Hyp.consistentAtPos_of_shift_val (val : V → ℝ) (val' : V' → ℝ) (H : Hyp ι V)
    (H' : Hyp ι V') (hS : H'.S = H.S) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ s ∈ H.S, val' (H'.a s) = val (H.a s) - c) (p : ι → ℝ) (z : ι → Bool)
    (h : H.ConsistentAtPos val p z) : H'.ConsistentAtPos val' p z := by
  intro s hs hmax hpos
  rw [hS] at hs
  have hsur : ∀ u ∈ H.S, H'.surplus val' p u = H.surplus val p u - c := fun u hu => by
    simp only [Hyp.surplus, ha u hu]; ring
  refine h s hs (fun u hu => ?_) ?_
  · have := hmax u (hS ▸ hu)
    rw [hsur u hu, hsur s hs] at this
    linarith
  · rw [hsur s hs] at hpos
    linarith

/-- **Halving over a covering family.** Let `A` be a finite set of infeasible hypotheses over
a demand type `V'` with values bounded above, such that every infeasible hypothesis over `V`
agrees only with answers that some member of `A` agrees with. Then there is a decision tree
of height at most `log₂ |A| + 1` whose result meets every demand of every hypothesis over `V`
that agrees with all answers on the branch (weak convention). -/
theorem strategy_of_cover [Fintype ι] [DecidableEq ι] (val : V → ℝ) (B : ℝ)
    (hB : ∀ v, val v ≤ B) (val' : V' → ℝ) (B' : ℝ) (hB'0 : 0 ≤ B') (hB' : ∀ v, val' v ≤ B')
    (A : Finset (Hyp ι V')) (hA : ∀ H' ∈ A, ¬ H'.Feasible val')
    (hcov : ∀ H : Hyp ι V, ¬ H.Feasible val →
      ∃ H' ∈ A, ∀ p z, H.ConsistentAtPos val p z → H'.ConsistentAtPos val' p z) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ Nat.log 2 A.card + 1 ∧
      ∀ H : Hyp ι V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  classical
  let c : Finset (Hyp ι V') → ι → ℝ := fun A =>
    Classical.epsilon fun p : ι → ℝ => ∀ q, ∑ H ∈ A, H.top val' p ≤ ∑ H ∈ A, H.top val' q
  have hc : ∀ A : Finset (Hyp ι V'), (∀ H ∈ A, ¬ H.Feasible val') →
      ∀ q, ∑ H ∈ A, H.top val' (c A) ≤ ∑ H ∈ A, H.top val' q :=
    fun A hA => Classical.epsilon_spec (exists_min_top val' B' hB'0 hB' A hA)
  have hcard : A.card < 2 ^ (Nat.log 2 A.card + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨S, hS, hcorr⟩ := Strat.exists_of_refuter val B hB
    (halve val' c (Nat.log 2 A.card + 1) A)
    (fun H hH a hr => by
      obtain ⟨H', hH', hbelow⟩ := hcov H hH
      exact halve_no_reach val' c hc _ A hA hcard H' hH' a (hr.mono hbelow))
  exact ⟨S, hS ▸ halve_height val' c _ A, hcorr⟩

/-! ### The normalized hypotheses -/

/-- The integers `-2R, …, R` as a finite type with its valuation. -/
def lowVal (R : ℕ) : Fin (3 * R + 1) → ℝ := fun v => (v : ℝ) - 2 * R

theorem lowVal_le (R : ℕ) (v : Fin (3 * R + 1)) : lowVal R v ≤ (R : ℝ) := by
  have h : (v : ℕ) ≤ 3 * R := Nat.lt_succ_iff.1 v.2
  have h1 : ((v : ℕ) : ℝ) ≤ 3 * R := by exact_mod_cast h
  simp only [lowVal]
  linarith

/-- The index set of the normalized hypotheses: a coordinate `i`, one bit, and a value in
`{0, …, 3R}` for every slot other than `(i, -)`. -/
abbrev NormCode (ι : Type*) (R : ℕ) : Type _ :=
  Σ i : ι, Bool × ({s : Slot ι // ¬ s = (i, false)} → Fin (3 * R + 1))

open Classical in
/-- The normalized hypothesis of a code `(i, g, f)`. The slots are `(i, +)`, `(i, -)` and
the slots with `f ≠ 0`; the demand of a slot other than `(i, -)` is `f`, and the demand of
`(i, -)` is chosen so that the two demands of `i` sum to `1` (`g = false`) or `2`
(`g = true`). -/
noncomputable def normDecode [Fintype ι] (R : ℕ) (x : NormCode ι R) :
    Hyp ι (Fin (3 * R + 1)) where
  S := insert (x.1, true) (insert (x.1, false)
    (Finset.univ.filter fun s => ∃ h : ¬ s = (x.1, false), (x.2.2 ⟨s, h⟩ : ℕ) ≠ 0))
  ne := ⟨_, Finset.mem_insert_self _ _⟩
  a := fun s =>
    if h : s = (x.1, false) then
      ⟨min (4 * R + (if x.2.1 then 2 else 1)
        - (x.2.2 ⟨(x.1, true), by simp⟩ : ℕ)) (3 * R), by omega⟩
    else x.2.2 ⟨s, h⟩

/-- The number of codes. -/
theorem card_normCode [Fintype ι] [DecidableEq ι] (R : ℕ) :
    Fintype.card (NormCode ι R)
      = Fintype.card ι * (2 * (3 * R + 1) ^ (2 * Fintype.card ι - 1)) := by
  have hsub : ∀ i : ι, Fintype.card {s : Slot ι // ¬ s = (i, false)}
      = 2 * Fintype.card ι - 1 := by
    intro i
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
      Fintype.card_bool, mul_comm]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, hsub]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Every infeasible hypothesis is a shift of a normalized one.** For an infeasible
hypothesis `H` with integer demands in `[-R, R]` there are a code `x` and a constant `c ≥ 0`
such that the normalized hypothesis of `x` is infeasible, has the slots of `H` and, on them,
the demands of `H` lowered by `c`. -/
theorem exists_normCode [Fintype ι] [DecidableEq ι] (R : ℕ) (H : Hyp ι (Fin (2 * R + 1)))
    (hinf : ¬ H.Feasible (intVal R)) :
    ∃ (x : NormCode ι R) (c : ℕ), ¬ (normDecode R x).Feasible (lowVal R) ∧
      (normDecode R x).S = H.S ∧
      ∀ s ∈ H.S, lowVal R ((normDecode R x).a s) = intVal R (H.a s) - c := by
  classical
  obtain ⟨i, hi⟩ := not_forall.1 hinf
  obtain ⟨hp, hi⟩ := Classical.not_imp.1 hi
  obtain ⟨hm, hgt⟩ := Classical.not_imp.1 hi
  have hgt := not_le.1 hgt
  -- the two demands of `i` as natural numbers in `0 .. 2R`
  have hlR : (H.a (i, true) : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (H.a (i, true)).2
  have hbR : (H.a (i, false) : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (H.a (i, false)).2
  have hsum : 2 * R < (H.a (i, true) : ℕ) + (H.a (i, false) : ℕ) := by
    simp only [intVal] at hgt
    have h' : ((2 * R : ℕ) : ℝ) < (((H.a (i, true) : ℕ) + (H.a (i, false) : ℕ) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  set l : ℕ := (H.a (i, true) : ℕ) with hl
  set b : ℕ := (H.a (i, false) : ℕ) with hb
  set c : ℕ := (l + b - 2 * R - 1) / 2 with hc
  have hcR : c + 1 ≤ R := by omega
  have hrange : ∀ s : Slot ι, (H.a s : ℕ) + R - c < 3 * R + 1 := by
    intro s
    have : (H.a s : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (H.a s).2
    omega
  let f : {s : Slot ι // ¬ s = (i, false)} → Fin (3 * R + 1) := fun s =>
    if s.1 ∈ H.S then ⟨(H.a s.1 : ℕ) + R - c, hrange s.1⟩ else ⟨0, by omega⟩
  let g : Bool := decide ((l + b) % 2 = 0)
  have hS : (normDecode R ⟨i, g, f⟩).S = H.S := by
    ext s
    simp only [normDecode, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨h, hne⟩)
      · exact hp
      · exact hm
      · by_contra hs
        apply hne
        simp only [f, hs, ↓reduceIte]
    · intro hs
      by_cases h : s = (i, false)
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨h, ?_⟩)
        simp only [f, hs, ↓reduceIte]
        have : (H.a s : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (H.a s).2
        omega
  have ha : ∀ s ∈ H.S,
      lowVal R ((normDecode R ⟨i, g, f⟩).a s) = intVal R (H.a s) - c := by
    intro s hs
    have hkey : ((normDecode R ⟨i, g, f⟩).a s : ℕ) = (H.a s : ℕ) + R - c := by
      by_cases h : s = (i, false)
      · subst h
        simp only [normDecode, ↓reduceDIte, f, hp, ↓reduceIte, g]
        by_cases hpar : (l + b) % 2 = 0
        · simp only [hpar, decide_true, ↓reduceIte]
          omega
        · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
      · simp only [normDecode, h, ↓reduceDIte, f, hs, ↓reduceIte]
    have hle : c ≤ (H.a s : ℕ) + R := by omega
    simp only [lowVal, intVal, hkey]
    rw [Nat.cast_sub hle]
    push_cast
    ring
  refine ⟨⟨i, g, f⟩, c, fun hfeas => ?_, hS, ha⟩
  have h := hfeas i (hS ▸ hp) (hS ▸ hm)
  rw [ha _ hp, ha _ hm] at h
  simp only [intVal] at h
  have h2 : (((l + b : ℕ) : ℝ)) ≤ ((2 * R + 2 * c : ℕ) : ℝ) := by
    push_cast
    linarith
  have h3 : l + b ≤ 2 * R + 2 * c := by exact_mod_cast h2
  omega

/-- The normalized hypotheses that are infeasible. -/
noncomputable def normFamily (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℕ) :
    Finset (Hyp ι (Fin (3 * R + 1))) :=
  open Classical in
  (Finset.univ.image (normDecode (ι := ι) R)).filter (fun H => ¬ H.Feasible (lowVal R))

theorem card_normFamily_le [Fintype ι] [DecidableEq ι] (R : ℕ) :
    (normFamily ι R).card
      ≤ Fintype.card ι * (2 * (3 * R + 1) ^ (2 * Fintype.card ι - 1)) := by
  classical
  rw [← card_normCode (ι := ι) R]
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- **Halving over the normalized hypotheses.** Integer demands in `[-R, R]` on `N`
coordinates: there is a decision tree of height at most
`log₂ (N * (2 * (3R + 1) ^ (2N - 1))) + 1` whose result meets every demand of every
hypothesis that agrees with all answers on the branch (weak convention). -/
theorem normalized_halving_strategy [Fintype ι] [DecidableEq ι] (R : ℕ) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ Nat.log 2
        (Fintype.card ι * (2 * (3 * R + 1) ^ (2 * Fintype.card ι - 1))) + 1 ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  classical
  have hB : ∀ v : Fin (2 * R + 1), intVal R v ≤ (R : ℝ) := by
    intro v
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    have h1 : (v : ℝ) ≤ 2 * R := by exact_mod_cast this
    simp only [intVal]
    linarith
  obtain ⟨S, hS, hcorr⟩ := strategy_of_cover (ι := ι) (intVal R) R hB (lowVal R) R
    (Nat.cast_nonneg R) (lowVal_le R) (normFamily ι R)
    (fun H' hH' => (Finset.mem_filter.1 hH').2)
    (fun H hH => by
      obtain ⟨x, c, hinf, hSx, ha⟩ := exists_normCode R H hH
      refine ⟨normDecode R x, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hinf⟩, fun p z h => ?_⟩
      exact Hyp.consistentAtPos_of_shift_val (intVal R) (lowVal R) H (normDecode R x) hSx c
        (Nat.cast_nonneg c) ha p z h)
  exact ⟨S, hS.trans (Nat.succ_le_succ (Nat.log_mono_right (card_normFamily_le R))), hcorr⟩

/-- **`(2N - 1)(k + 2) + log₂ N + 2` queries on `N` coordinates** for integer demands in
`[-R, R]`, `R ≤ 2 ^ k` (weak convention). `Nat.log 2 N` is `log₂ N` rounded down. The
leading term is `(2N - 1) k`, against `2N k` in `halving_strategy_intVal`. -/
theorem normalized_halving_strategy_intVal [Fintype ι] [DecidableEq ι] (R k : ℕ)
    (hR : R ≤ 2 ^ k) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ (2 * Fintype.card ι - 1) * (k + 2) + Nat.log 2 (Fintype.card ι) + 2 ∧
      ∀ H : Hyp ι (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hcorr⟩ := normalized_halving_strategy (ι := ι) R
  refine ⟨S, hS.trans ?_, hcorr⟩
  set N := Fintype.card ι with hN
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]
    simp
  · have h1 : 3 * R + 1 ≤ 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : N * (2 * (3 * R + 1) ^ (2 * N - 1))
        < 2 ^ ((2 * N - 1) * (k + 2) + Nat.log 2 N + 2) := by
      calc N * (2 * (3 * R + 1) ^ (2 * N - 1))
          ≤ N * (2 * (2 ^ (k + 2)) ^ (2 * N - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
        _ < 2 ^ (Nat.log 2 N + 1) * (2 * (2 ^ (k + 2)) ^ (2 * N - 1)) :=
            Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ ((2 * N - 1) * (k + 2) + Nat.log 2 N + 2) := by
            rw [← pow_mul, ← pow_succ', ← pow_add]
            congr 1
            ring
    have h4 : N * (2 * (3 * R + 1) ^ (2 * N - 1)) ≠ 0 := by positivity
    have h5 := Nat.log_lt_of_lt_pow h4 h3
    omega

end SPLP
