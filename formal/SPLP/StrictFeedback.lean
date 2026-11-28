import Mathlib
import SPLP.StrictMain

/-!
# Weak consistency: the lemma that needs the zero case, and a counting lemma

`Hyp.ConsistentAtPos` constrains a label only where the maximum surplus is positive.

* `feedback_correct_pos`, `feedback_correct_zero_strict`, `feedback_correct_pos_fails`: the
  lemma `feedback_correct` survives the weak assumption for a positive threshold, and for the
  threshold `0` on slots of positive surplus at the proposal; it fails for the threshold `0`
  on a slot of surplus exactly `0`.
* `market_gain_le`: at a minimizer of the market potential the weighted gains sum to at most
  `0` for every feedback.
* `count_lemma`: a two-state multiplicative process spends fewer than half of its steps in
  the state that requires `2 M ≤ P`. It is the counting step of the counterexample in
  `SPLP/StrictFail.lean`.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### The lemma that uses the zero case -/

section Feedback

variable {ι V : Type*}

/-- `feedback_correct` for a positive threshold needs only weak consistency. -/
theorem feedback_correct_pos (val : V → ℝ) (H : Hyp ι V) (y x : ι → ℝ) (z : ι → Bool) (t' : ℝ)
    (ht' : 0 < t') (hsucc : ∀ s ∈ H.S, H.surplus val x s ≤ t')
    (hcons : H.ConsistentAtPos val x z) :
    ∀ s ∈ H.S, t' ≤ H.surplus val y s → feedback y x z s.1 = s.2 := by
  rintro ⟨i, h⟩ hs hy
  have hx := hsucc _ hs
  have htie : x i = y i → z i = h := by
    intro hxy
    have heq : H.surplus val x (i, h) = t' := by
      apply le_antisymm hx
      have : H.surplus val x (i, h) = H.surplus val y (i, h) := by
        simp [Hyp.surplus, sp, hxy]
      rw [this]; exact hy
    exact hcons (i, h) hs (fun u hu => by rw [heq]; exact hsucc u hu) (by rw [heq]; exact ht')
  have hsp : sp y (i, h) ≤ sp x (i, h) := by
    simp only [Hyp.surplus] at hx hy
    linarith
  cases h with
  | true =>
    have hle : y i ≤ x i := by simpa [sp, sgn] using hsp
    simp only [feedback]
    by_cases h1 : y i < x i
    · simp [h1]
    · have hxy : x i = y i := le_antisymm (not_lt.1 h1) hle
      simp [hxy, htie hxy]
  | false =>
    have hle : x i ≤ y i := by simpa [sp, sgn] using hsp
    simp only [feedback]
    by_cases h1 : x i < y i
    · simp [h1, not_lt.2 hle]
    · have hxy : x i = y i := le_antisymm hle (not_lt.1 h1)
      simp [hxy, htie hxy]

/-- At the threshold `0` no label is needed for the slots of positive surplus at the proposal:
if the child's prices meet every demand, the feedback is correct on them. -/
theorem feedback_correct_zero_strict (val : V → ℝ) (H : Hyp ι V) (y x : ι → ℝ) (z : ι → Bool)
    (hsucc : ∀ s ∈ H.S, H.surplus val x s ≤ 0) :
    ∀ s ∈ H.S, 0 < H.surplus val y s → feedback y x z s.1 = s.2 := by
  rintro ⟨i, h⟩ hs hy
  have hx := hsucc _ hs
  have hsp : sp y (i, h) < sp x (i, h) := by
    simp only [Hyp.surplus] at hx hy
    linarith
  cases h with
  | true =>
    have hlt : y i < x i := by simpa [sp, sgn] using hsp
    simp [feedback, hlt]
  | false =>
    have hlt : x i < y i := by simpa [sp, sgn] using hsp
    simp [feedback, hlt, not_lt.2 hlt.le]

/-- **The invariant fails under weak consistency.** With the threshold `0`, a child that
meets every demand and a label that is weakly consistent at the child's prices, the feedback
can be wrong on a slot of surplus `0` at the proposal. (One coordinate, one slot `+` with
demand `0`, proposal and child's prices `0`, label `false`.) -/
theorem feedback_correct_pos_fails :
    ∃ (H : Hyp Unit Unit) (y x : Unit → ℝ) (z : Unit → Bool),
      (∀ s ∈ H.S, H.surplus (fun _ => (0 : ℝ)) x s ≤ 0) ∧
      H.ConsistentAtPos (fun _ => (0 : ℝ)) x z ∧
      ∃ s ∈ H.S, 0 ≤ H.surplus (fun _ => (0 : ℝ)) y s ∧ feedback y x z s.1 ≠ s.2 := by
  refine ⟨⟨{((), true)}, ⟨_, Finset.mem_singleton_self _⟩, fun _ => ()⟩, fun _ => 0,
    fun _ => 0, fun _ => false, ?_, ?_, ((), true), Finset.mem_singleton_self _, ?_, ?_⟩
  · intro s _
    simp [Hyp.surplus, sp]
  · intro s _ _ hpos
    simp [Hyp.surplus, sp] at hpos
  · simp [Hyp.surplus, sp]
  · simp [feedback]

end Feedback

/-! ### Small general facts -/

theorem sgn_true : sgn true = 1 := by simp [sgn]

theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

theorem feedback_self {ι : Type*} (y : ι → ℝ) (z : ι → Bool) : feedback y y z = z := by
  funext i
  simp [feedback]

theorem best_le_of_forall {ι E O : Type*} [Fintype ι] [Fintype O] [Nonempty O]
    (b : E → O → ℝ) (u : E → O → ι → ℝ) (e : E) (y : ι → ℝ) (a : ℝ)
    (h : ∀ o, util b u e o y ≤ a) : best b u e y ≤ a :=
  Finset.sup'_le _ _ (fun o _ => h o)

/-- At a minimizer of the market potential the wealth-weighted gains sum to at most `0`,
whatever the feedback. -/
theorem market_gain_le {ι V : Type*} {k D : ℕ} [Fintype ι] [DecidableEq ι] [Fintype V]
    (val : V → ℝ) (l : ℕ) (hist : ℕ → ι → ℝ) (w : Expert ι V k D → ℝ) (hw : ∀ e, 0 ≤ w e)
    (y : ι → ℝ) (hmin : ∀ y', Phi val l hist w y ≤ Phi val l hist w y') (v : ι → Bool) :
    ∑ e, w e * gain val l hist y v e ≤ 0 :=
  market_no_profit (bidOf val l hist) (dirOf val l hist) w hw y hmin (vreal v)
    (fun e => gain val l hist y v e) (fun e o ho => minPay_le _ _ e y (vreal v) o ho)

theorem sum_three_le {E : Type*} [Fintype E] [DecidableEq E] (f : E → ℝ) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ e, e ≠ a → e ≠ b → e ≠ c → 0 ≤ f e) : f a + f b + f c ≤ ∑ e, f e := by
  have h1 : ∑ e ∈ ({a, b, c} : Finset E), f e ≤ ∑ e, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact h e he.1 he.2.1 he.2.2)
  have h2 : ∑ e ∈ ({a, b, c} : Finset E), f e = f a + f b + f c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    ring
  linarith

/-- A median of a family with one entry is that entry. -/
theorem isMedian_fin_one {f : Fin 1 → ℝ} {x : ℝ} (h : IsMedian f x) : x = f 0 := by
  have h1 : f 0 ≤ x := by
    by_contra hc
    have he : (univ.filter (fun j : Fin 1 => f j ≤ x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      rwa [Subsingleton.elim j 0]
    have := h.1
    rw [he] at this
    simp at this
  have h2 : x ≤ f 0 := by
    by_contra hc
    have he : (univ.filter (fun j : Fin 1 => x ≤ f j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      rwa [Subsingleton.elim j 0]
    have := h.2
    rw [he] at this
    simp at this
  exact le_antisymm h2 h1

/-- A valid record at the last level is a leaf: it returns its input wealth and a median of
the path. -/
theorem valid_at_depth {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {k D : ℕ}
    (A : Alg V) (c : Exec ι (Expert ι V k D)) (hist : ℕ → ι → ℝ)
    (wIn : Expert ι V k D → ℝ) (hv : c.Valid A D hist wIn) :
    c.wOut = wIn ∧ ∀ i, IsMedian (fun j : Fin D => hist j i) (c.x i) := by
  cases c with
  | leaf x wOut => exact ⟨hv.2.1, hv.2.2⟩
  | node T y z child w x => exact absurd hv.1 (lt_irrefl _)

/-! ### Counting the probes of a two-state multiplicative process -/

/-- Two positive sequences start equal. At a step of kind `B` (allowed only when
`2 M ≤ P`) `P` is multiplied by about `d` and `M` by about `u`; at any other step `P` is
multiplied by about `u` and `M` by about `d`, where `d ≤ u` and "about" is a relative error
`e1 ≤ 1`. If the errors are small over `T` steps, fewer than half of the steps are of kind
`B`. -/
theorem count_lemma (T : ℕ) (hT : 0 < T) (P M : ℕ → ℝ) (B : ℕ → Prop) [DecidablePred B]
    (u d e1 : ℝ) (hd : 0 < d) (hdu : d ≤ u) (he : 0 < e1)
    (h1 : d ≤ e1 * u) (h2 : u < 2 * d * e1 ^ (T + 1))
    (h0 : P 0 = M 0) (hP : ∀ n ≤ T, 0 < P n) (hM : ∀ n ≤ T, 0 < M n)
    (hA : ∀ n < T, ¬ B n → P (n + 1) ≤ u * P n ∧ e1 * (u * P n) ≤ P (n + 1) ∧
      M (n + 1) ≤ d * M n ∧ e1 * (d * M n) ≤ M (n + 1))
    (hB : ∀ n < T, B n → 2 * M n ≤ P n ∧ P (n + 1) ≤ d * P n ∧
      e1 * (d * P n) ≤ P (n + 1) ∧ M (n + 1) ≤ u * M n ∧ e1 * (u * M n) ≤ M (n + 1)) :
    2 * ((range T).filter B).card < T := by
  have hu : 0 < u := lt_of_lt_of_le hd hdu
  have hcard : ∀ n, ((range (n + 1)).filter B).card
      = ((range n).filter B).card + (if B n then 1 else 0) := by
    intro n
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have key : ∀ n, n ≤ T → ∃ a b : ℕ, a + b = n ∧ b = ((range n).filter B).card ∧
      P n * (d ^ a * u ^ b * e1 ^ n) ≤ M n * (u ^ a * d ^ b) ∧
      (0 < b → 2 * e1 * d * M n ≤ u * P n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, 0, rfl, by simp, by simp [h0], fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      intro hn
      have hn' : n < T := hn
      obtain ⟨a, b, hab, hb, hJ1, hJ3⟩ := ih hn'.le
      have hPn := hP n hn'.le
      have hMn := hM n hn'.le
      by_cases hBn : B n
      · obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hB n hn' hBn
        refine ⟨a, b + 1, by omega, by rw [hcard]; simp only [hBn, ↓reduceIte]; rw [← hb], ?_, fun _ => ?_⟩
        · calc P (n + 1) * (d ^ a * u ^ (b + 1) * e1 ^ (n + 1))
              ≤ (d * P n) * (d ^ a * u ^ (b + 1) * e1 ^ (n + 1)) :=
                mul_le_mul_of_nonneg_right hB2 (by positivity)
            _ = (P n * (d ^ a * u ^ b * e1 ^ n)) * (d * u * e1) := by ring
            _ ≤ (M n * (u ^ a * d ^ b)) * (d * u * e1) :=
                mul_le_mul_of_nonneg_right hJ1 (by positivity)
            _ = (e1 * (u * M n)) * (u ^ a * d ^ (b + 1)) := by ring
            _ ≤ M (n + 1) * (u ^ a * d ^ (b + 1)) :=
                mul_le_mul_of_nonneg_right hB5 (by positivity)
        · calc 2 * e1 * d * M (n + 1) ≤ 2 * e1 * d * (u * M n) :=
                mul_le_mul_of_nonneg_left hB4 (by positivity)
            _ = u * (e1 * (d * (2 * M n))) := by ring
            _ ≤ u * (e1 * (d * P n)) := by
                apply mul_le_mul_of_nonneg_left _ hu.le
                apply mul_le_mul_of_nonneg_left _ he.le
                exact mul_le_mul_of_nonneg_left hB1 hd.le
            _ ≤ u * P (n + 1) := mul_le_mul_of_nonneg_left hB3 hu.le
      · obtain ⟨hA1, hA2, hA3, hA4⟩ := hA n hn' hBn
        refine ⟨a + 1, b, by omega, by rw [hcard]; simp only [hBn, ↓reduceIte, add_zero]; exact hb, ?_,
          fun hb0 => ?_⟩
        · calc P (n + 1) * (d ^ (a + 1) * u ^ b * e1 ^ (n + 1))
              ≤ (u * P n) * (d ^ (a + 1) * u ^ b * e1 ^ (n + 1)) :=
                mul_le_mul_of_nonneg_right hA1 (by positivity)
            _ = (P n * (d ^ a * u ^ b * e1 ^ n)) * (d * u * e1) := by ring
            _ ≤ (M n * (u ^ a * d ^ b)) * (d * u * e1) :=
                mul_le_mul_of_nonneg_right hJ1 (by positivity)
            _ = (e1 * (d * M n)) * (u ^ (a + 1) * d ^ b) := by ring
            _ ≤ M (n + 1) * (u ^ (a + 1) * d ^ b) :=
                mul_le_mul_of_nonneg_right hA4 (by positivity)
        · have h3 := hJ3 hb0
          calc 2 * e1 * d * M (n + 1) ≤ 2 * e1 * d * (d * M n) :=
                mul_le_mul_of_nonneg_left hA3 (by positivity)
            _ = d * (2 * e1 * d * M n) := by ring
            _ ≤ d * (u * P n) := mul_le_mul_of_nonneg_left h3 hd.le
            _ ≤ (e1 * u) * (u * P n) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = u * (e1 * (u * P n)) := by ring
            _ ≤ u * P (n + 1) := mul_le_mul_of_nonneg_left hA2 hu.le
  obtain ⟨a, b, hab, hb, hJ1, hJ3⟩ := key T le_rfl
  rw [← hb]
  by_contra hcon
  rw [not_lt] at hcon
  have hb0 : 0 < b := by omega
  have hab' : a ≤ b := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab'
  have h3 := hJ3 hb0
  have hPT := hP T le_rfl
  have hMT := hM T le_rfl
  have hdj : d ^ j ≤ u ^ j := pow_le_pow_left₀ hd.le hdu j
  have hZpos : 0 < M T * (d ^ a * u ^ a) * u ^ j := by positivity
  have hfin : (2 * d * e1 ^ (T + 1)) * (M T * (d ^ a * u ^ a) * u ^ j)
      ≤ u * (M T * (d ^ a * u ^ a) * u ^ j) := by
    calc (2 * d * e1 ^ (T + 1)) * (M T * (d ^ a * u ^ a) * u ^ j)
        = (2 * e1 * d * M T) * (d ^ a * u ^ (a + j) * e1 ^ T) := by ring
      _ ≤ (u * P T) * (d ^ a * u ^ (a + j) * e1 ^ T) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = u * (P T * (d ^ a * u ^ (a + j) * e1 ^ T)) := by ring
      _ ≤ u * (M T * (u ^ a * d ^ (a + j))) := mul_le_mul_of_nonneg_left hJ1 hu.le
      _ = u * (M T * (d ^ a * u ^ a) * d ^ j) := by ring
      _ ≤ u * (M T * (d ^ a * u ^ a) * u ^ j) := by
          apply mul_le_mul_of_nonneg_left _ hu.le
          exact mul_le_mul_of_nonneg_left hdj (by positivity)
  have := le_of_mul_le_mul_right hfin hZpos
  linarith

end SPLP
