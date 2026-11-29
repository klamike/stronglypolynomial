import Mathlib
import SPLP.TwoDim

/-!
# Two coordinates: every strategy needs `2k - 1` queries for demands in `[-2^k, 2^k]`

The companion of `two_dim_strategy`. The adversary uses only the hypotheses that pin both
coordinates to an integer point `m` (demands `x i ≥ m i` and `x i ≤ m i`). Such a hypothesis
agrees with equal labels at `p` when `m 0 + m 1` lies on the side of `p 0 + p 1` that the
labels name, and with different labels when `m 0 - m 1` lies on the named side of
`p 0 - p 1` (`pin_consistent`). The adversary keeps a rectangle in the coordinates sum and
difference; a query cuts at most one of its sides, and the adversary chooses which side and
keeps the longer part. After `i + j` queries a rectangle of side lengths `3·2^i`, `3·2^j` still
has sides of length `3`, hence two integer points, and no point meets the demands of both.

* `TwoDimLower.adversary`: the branch kept by the adversary.
* `two_dim_lower`: for every decision tree of height at most `2k - 2` there are a hypothesis
  with integer demands of absolute value at most `2 ^ k` and a branch that agrees with it (weak
  convention) whose result misses one of its demands.
* `two_dim_lower_intVal`: the same for the demand values `-R, …, R` with `R = 2 ^ k`.
-/

namespace SPLP

open Finset

namespace Strat

variable {ι α : Type*}

theorem Reaches.weaken {ok ok' : (ι → ℝ) → (ι → Bool) → Prop} {S : Strat ι α} {a : α}
    (h : ∀ p z, ok p z → ok' p z) (hr : S.Reaches ok a) : S.Reaches ok' a := by
  induction hr with
  | done a => exact .done a
  | ask hok _ ih => exact .ask (h _ _ hok) ih

theorem height_next_lt [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (next : (ι → Bool) → Strat ι α)
    (z : ι → Bool) : (next z).height + 1 ≤ (Strat.ask x next).height := by
  simp only [height]
  exact Nat.succ_le_succ (Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z))

end Strat

namespace TwoDimLower

open TwoDim

variable {V : Type*}

/-- `H` pins both coordinates to the integer point `m`: all four slots, with demands `m i` on
`(i, +)` and `-m i` on `(i, -)`. -/
def IsPin (val : V → ℝ) (H : Hyp (Fin 2) V) (m : Fin 2 → ℤ) : Prop :=
  H.S = Finset.univ ∧ ∀ i b, val (H.a (i, b)) = if b then (m i : ℝ) else -(m i : ℝ)

theorem IsPin.surplus {val : V → ℝ} {H : Hyp (Fin 2) V} {m : Fin 2 → ℤ} (h : IsPin val H m)
    (p : Fin 2 → ℝ) (i : Fin 2) (b : Bool) :
    H.surplus val p (i, b) = if b then (m i : ℝ) - p i else p i - m i := by
  cases b <;> simp [Hyp.surplus, h.2, sp, sgn]
  ring

/-- A pinned point agrees with equal labels when its sum lies on the named side of the sum of
the query point, and with different labels when its difference lies on the named side. -/
theorem IsPin.consistent {val : V → ℝ} {H : Hyp (Fin 2) V} {m : Fin 2 → ℤ} (h : IsPin val H m)
    {p : Fin 2 → ℝ} {z : Fin 2 → Bool}
    (hz : (z 0 = true ∧ z 1 = true ∧ p 0 + p 1 < m 0 + m 1) ∨
      (z 0 = false ∧ z 1 = false ∧ (m 0 + m 1 : ℝ) < p 0 + p 1) ∨
      (z 0 = true ∧ z 1 = false ∧ p 0 - p 1 < m 0 - m 1) ∨
      (z 0 = false ∧ z 1 = true ∧ (m 0 - m 1 : ℝ) < p 0 - p 1)) :
    H.ConsistentAtPos val p z := by
  rintro ⟨i, b⟩ - hmax hpos
  have hall : ∀ u, H.surplus val p u ≤ H.surplus val p (i, b) :=
    fun u => hmax u (by rw [h.1]; exact Finset.mem_univ _)
  have m00 := hall (0, true)
  have m01 := hall (0, false)
  have m10 := hall (1, true)
  have m11 := hall (1, false)
  rw [h.surplus] at hpos m00 m01 m10 m11
  rw [h.surplus] at m00 m01 m10 m11
  simp only [Bool.false_eq_true, ↓reduceIte] at m00 m01 m10 m11
  rcases hz with ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩ <;>
    rcases fin2_cases i with rfl | rfl <;> cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpos m00 m01 m10 m11 <;>
    first
      | exact h0
      | exact h1
      | (exfalso; linarith)

/-- An integer point whose sum and difference lie in the open rectangle `(a, b) × (c, d)`. -/
def InRect (a b c d : ℝ) (m : Fin 2 → ℤ) : Prop :=
  a < m 0 + m 1 ∧ (m 0 + m 1 : ℝ) < b ∧ c < m 0 - m 1 ∧ (m 0 - m 1 : ℝ) < d

/-- The label constraint of all pinned points of a rectangle. -/
def RectOk (val : V → ℝ) (a b c d : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 → Bool) : Prop :=
  ∀ (m : Fin 2 → ℤ) (H : Hyp (Fin 2) V), InRect a b c d m → IsPin val H m →
    H.ConsistentAtPos val p z

/-- The labels `(z₀, z₁)`. -/
def lab (z₀ z₁ : Bool) : Fin 2 → Bool := ![z₀, z₁]

@[simp] theorem lab_zero (z₀ z₁ : Bool) : lab z₀ z₁ 0 = z₀ := rfl
@[simp] theorem lab_one (z₀ z₁ : Bool) : lab z₀ z₁ 1 = z₁ := rfl

/-- **The adversary.** A tree of height at most `i + j` and a rectangle of side lengths at
least `3·2^i` and `3·2^j`: some branch agrees with every pinned point of a subrectangle whose
sides still have length at least `3`. -/
theorem adversary {α : Type*} (val : V → ℝ) (S : Strat (Fin 2) α) :
    ∀ (i j : ℕ) (a b c d : ℝ), S.height ≤ i + j → 2 ^ i * 3 ≤ b - a → 2 ^ j * 3 ≤ d - c →
      ∃ x a' b' c' d', a ≤ a' ∧ b' ≤ b ∧ c ≤ c' ∧ d' ≤ d ∧ 3 ≤ b' - a' ∧ 3 ≤ d' - c' ∧
        S.Reaches (RectOk val a' b' c' d') x := by
  induction S with
  | done x =>
    intro i j a b c d _ hu hv
    have hi : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact ⟨x, a, b, c, d, le_rfl, le_rfl, le_rfl, le_rfl, by nlinarith, by nlinarith, .done x⟩
  | ask p next ih =>
    intro i j a b c d hh hu hv
    -- continue below the answer `z` in the rectangle `(a₁, b₁) × (c₁, d₁)` with sizes `i₁, j₁`
    have step : ∀ (z : Fin 2 → Bool) (i₁ j₁ : ℕ) (a₁ b₁ c₁ d₁ : ℝ),
        (next z).height ≤ i₁ + j₁ → 2 ^ i₁ * 3 ≤ b₁ - a₁ → 2 ^ j₁ * 3 ≤ d₁ - c₁ →
        a ≤ a₁ → b₁ ≤ b → c ≤ c₁ → d₁ ≤ d →
        ((z 0 = true ∧ z 1 = true ∧ p 0 + p 1 ≤ a₁) ∨
          (z 0 = false ∧ z 1 = false ∧ b₁ ≤ p 0 + p 1) ∨
          (z 0 = true ∧ z 1 = false ∧ p 0 - p 1 ≤ c₁) ∨
          (z 0 = false ∧ z 1 = true ∧ d₁ ≤ p 0 - p 1)) →
        ∃ x a' b' c' d', a ≤ a' ∧ b' ≤ b ∧ c ≤ c' ∧ d' ≤ d ∧ 3 ≤ b' - a' ∧ 3 ≤ d' - c' ∧
          (Strat.ask p next).Reaches (RectOk val a' b' c' d') x := by
      intro z i₁ j₁ a₁ b₁ c₁ d₁ hh₁ hu₁ hv₁ ha hb hc hd hz
      obtain ⟨x, a', b', c', d', ha', hb', hc', hd', hw, hw', hr⟩ :=
        ih z i₁ j₁ a₁ b₁ c₁ d₁ hh₁ hu₁ hv₁
      refine ⟨x, a', b', c', d', ha.trans ha', hb'.trans hb, hc.trans hc', hd'.trans hd, hw,
        hw', .ask ?_ hr⟩
      intro m H hm hpin
      obtain ⟨m1, m2, m3, m4⟩ := hm
      refine hpin.consistent ?_
      rcases hz with ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩ | ⟨h0, h1, hlt⟩
      · exact Or.inl ⟨h0, h1, by linarith⟩
      · exact Or.inr (Or.inl ⟨h0, h1, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, by linarith⟩))
    have hnext : ∀ z, (next z).height + 1 ≤ i + j :=
      fun z => (Strat.height_next_lt p next z).trans hh
    by_cases h1 : p 0 + p 1 ≤ a
    · exact step (lab true true) i j a b c d (by have := hnext (lab true true); omega) hu hv
        le_rfl le_rfl le_rfl le_rfl (Or.inl ⟨rfl, rfl, h1⟩)
    by_cases h2 : b ≤ p 0 + p 1
    · exact step (lab false false) i j a b c d (by have := hnext (lab false false); omega) hu hv
        le_rfl le_rfl le_rfl le_rfl (Or.inr (Or.inl ⟨rfl, rfl, h2⟩))
    by_cases h3 : p 0 - p 1 ≤ c
    · exact step (lab true false) i j a b c d (by have := hnext (lab true false); omega) hu hv
        le_rfl le_rfl le_rfl le_rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h3⟩)))
    by_cases h4 : d ≤ p 0 - p 1
    · exact step (lab false true) i j a b c d (by have := hnext (lab false true); omega) hu hv
        le_rfl le_rfl le_rfl le_rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h4⟩)))
    have h1' := not_le.1 h1
    have h2' := not_le.1 h2
    have h3' := not_le.1 h3
    have h4' := not_le.1 h4
    cases i with
    | zero =>
      cases j with
      | zero => have := hnext (lab true true); omega
      | succ j =>
        have hpow : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
        rw [hpow] at hv
        by_cases hside : d - (p 0 - p 1) ≤ (p 0 - p 1) - c
        · -- keep the lower part of the difference
          exact step (lab false true) 0 j a b c (p 0 - p 1)
            (by have := hnext (lab false true); omega) hu (by linarith)
            le_rfl le_rfl le_rfl h4'.le (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)))
        · exact step (lab true false) 0 j a b (p 0 - p 1) d
            (by have := hnext (lab true false); omega) hu (by linarith)
            le_rfl le_rfl h3'.le le_rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, le_rfl⟩)))
    | succ i =>
      have hpow : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
      rw [hpow] at hu
      by_cases hside : b - (p 0 + p 1) ≤ (p 0 + p 1) - a
      · exact step (lab false false) i j a (p 0 + p 1) c d
          (by have := hnext (lab false false); omega) (by linarith) hv
          le_rfl h2'.le le_rfl le_rfl (Or.inr (Or.inl ⟨rfl, rfl, le_rfl⟩))
      · exact step (lab true true) i j (p 0 + p 1) b c d
          (by have := hnext (lab true true); omega) (by linarith) hv
          h1'.le le_rfl le_rfl le_rfl (Or.inl ⟨rfl, rfl, le_rfl⟩)

/-- A point other than `m` misses a demand of a hypothesis pinned to `m`. -/
theorem IsPin.misses {val : V → ℝ} {H : Hyp (Fin 2) V} {m : Fin 2 → ℤ} (h : IsPin val H m)
    {x : Fin 2 → ℝ} (hx : ¬ (x 0 = m 0 ∧ x 1 = m 1)) :
    ¬ ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  intro hall
  apply hx
  have key : ∀ i, x i = m i := by
    intro i
    have h1 := hall (i, true) (by rw [h.1]; exact Finset.mem_univ _)
    have h2 := hall (i, false) (by rw [h.1]; exact Finset.mem_univ _)
    rw [h.2] at h1 h2
    simp only [sp, sgn, Bool.false_eq_true, ↓reduceIte] at h1 h2
    linarith
  exact ⟨key 0, key 1⟩

/-- The integer point `(m₀, m₁)`. -/
def ipt (m₀ m₁ : ℤ) : Fin 2 → ℤ := ![m₀, m₁]

@[simp] theorem ipt_zero (m₀ m₁ : ℤ) : ipt m₀ m₁ 0 = m₀ := rfl
@[simp] theorem ipt_one (m₀ m₁ : ℤ) : ipt m₀ m₁ 1 = m₁ := rfl

/-- A rectangle with sides of length at least `3` contains an integer point (sum and
difference inside) other than any given point. -/
theorem exists_inRect_ne (a b c d : ℝ) (hu : 3 ≤ b - a) (hv : 3 ≤ d - c) (x : Fin 2 → ℝ) :
    ∃ m : Fin 2 → ℤ, InRect a b c d m ∧ ¬ (x 0 = m 0 ∧ x 1 = m 1) := by
  set u₀ : ℤ := ⌊a⌋ + 1 with hu₀
  set v₀ : ℤ := ⌊c⌋ + 1 with hv₀
  have ha1 : a < u₀ := by rw [hu₀]; push_cast; exact Int.lt_floor_add_one a
  have ha2 : (u₀ : ℝ) ≤ a + 1 := by rw [hu₀]; push_cast; linarith [Int.floor_le a]
  have hc1 : c < v₀ := by rw [hv₀]; push_cast; exact Int.lt_floor_add_one c
  have hc2 : (v₀ : ℝ) ≤ c + 1 := by rw [hv₀]; push_cast; linarith [Int.floor_le c]
  -- a first integer point: difference `v₀`, sum `u₀` or `u₀ + 1`
  set m₁ : ℤ := (u₀ - v₀ + 1) / 2 with hm₁
  have hsum : m₁ + v₀ + m₁ = u₀ ∨ m₁ + v₀ + m₁ = u₀ + 1 := by omega
  have in1 : InRect a b c d (ipt (m₁ + v₀) m₁) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ipt_zero, ipt_one]
    · rcases hsum with h | h
      · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ := by exact_mod_cast h
        linarith
      · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ + 1 := by exact_mod_cast h
        linarith
    · rcases hsum with h | h
      · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ := by exact_mod_cast h
        linarith
      · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ + 1 := by exact_mod_cast h
        linarith
    · push_cast; linarith
    · push_cast; linarith
  by_cases hx : x 0 = (m₁ + v₀ : ℤ) ∧ x 1 = m₁
  swap
  · exact ⟨_, in1, hx⟩
  -- a second integer point: difference `v₀ + 1`, the other sum
  rcases hsum with h | h
  · refine ⟨ipt (m₁ + v₀ + 1) m₁, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [ipt_zero, ipt_one]
    · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ := by exact_mod_cast h
      push_cast at this ⊢; linarith
    · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ := by exact_mod_cast h
      push_cast at this ⊢; linarith
    · push_cast; linarith
    · push_cast; linarith
    · rintro ⟨h0, -⟩
      rw [hx.1] at h0
      have : (m₁ + v₀ : ℤ) = m₁ + v₀ + 1 := by exact_mod_cast h0
      omega
  · refine ⟨ipt (m₁ + v₀) (m₁ - 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [ipt_zero, ipt_one]
    · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ + 1 := by exact_mod_cast h
      push_cast at this ⊢; linarith
    · have : ((m₁ + v₀ : ℤ) : ℝ) + m₁ = u₀ + 1 := by exact_mod_cast h
      push_cast at this ⊢; linarith
    · push_cast; linarith
    · push_cast; linarith
    · rintro ⟨-, h1⟩
      rw [hx.2] at h1
      have : m₁ = m₁ - 1 := by exact_mod_cast h1
      omega

end TwoDimLower

open TwoDimLower in
/-- **Two coordinates need `2k - 1` queries.** Let every integer of absolute value at most
`2 ^ k` be a demand value. For every decision tree of height at most `2k - 2` there are a
hypothesis on two coordinates, with demands among the integers of absolute value at most
`2 ^ k`, and a branch all of whose answers agree with it (weak convention), such that the
result of the branch misses one of its demands. -/
theorem two_dim_lower {V : Type*} (k : ℕ) (val : V → ℝ)
    (hsurj : ∀ n : ℤ, |n| ≤ 2 ^ k → ∃ v, val v = n)
    (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height + 2 ≤ 2 * k) :
    ∃ (H : Hyp (Fin 2) V) (x : Fin 2 → ℝ),
      (∀ s ∈ H.S, ∃ n : ℤ, |n| ≤ 2 ^ k ∧ val (H.a s) = n) ∧
      S.Reaches (fun p z => H.ConsistentAtPos val p z) x ∧
      ¬ ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨x, a', b', c', d', ha, hb, hc, hd, hu, hv, hr⟩ :=
    adversary val S k k (-2 ^ (k + 1)) (2 ^ (k + 1)) (-2 ^ (k + 1)) (2 ^ (k + 1))
      (by omega) (by rw [hpow]; linarith) (by rw [hpow]; linarith)
  obtain ⟨m, hm, hne⟩ := exists_inRect_ne a' b' c' d' hu hv x
  obtain ⟨m1, m2, m3, m4⟩ := hm
  -- the point lies in the square of radius `2 ^ (k + 1)`
  have hbound : ∀ i, |m i| ≤ 2 ^ (k + 1) := by
    have e1 : ((m 0 + m 1 : ℤ) : ℝ) < ((2 ^ (k + 1) : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((-2 ^ (k + 1) : ℤ) : ℝ) < ((m 0 + m 1 : ℤ) : ℝ) := by push_cast; linarith
    have e3 : ((m 0 - m 1 : ℤ) : ℝ) < ((2 ^ (k + 1) : ℤ) : ℝ) := by push_cast; linarith
    have e4 : ((-2 ^ (k + 1) : ℤ) : ℝ) < ((m 0 - m 1 : ℤ) : ℝ) := by push_cast; linarith
    have e1' : m 0 + m 1 < 2 ^ (k + 1) := by exact_mod_cast e1
    have e2' : -2 ^ (k + 1) < m 0 + m 1 := by exact_mod_cast e2
    have e3' : m 0 - m 1 < 2 ^ (k + 1) := by exact_mod_cast e3
    have e4' : -2 ^ (k + 1) < m 0 - m 1 := by exact_mod_cast e4
    intro i
    rw [abs_le]
    rcases TwoDim.fin2_cases i with rfl | rfl <;> constructor <;> omega
  have hbound' : ∀ (i : Fin 2) (b : Bool), |if b then m i else -m i| ≤ 2 ^ (k + 1) := by
    intro i b
    cases b
    · simpa using hbound i
    · simpa using hbound i
  choose f hf using fun (s : Slot (Fin 2)) => hsurj _ (hbound' s.1 s.2)
  let H : Hyp (Fin 2) V := ⟨Finset.univ, Finset.univ_nonempty, f⟩
  have hpin : IsPin val H m := by
    refine ⟨rfl, fun i b => ?_⟩
    show val (f (i, b)) = _
    rw [hf (i, b)]
    cases b <;> simp
  refine ⟨H, x, fun s _ => ⟨_, hbound' s.1 s.2, hf s⟩, ?_, hpin.misses hne⟩
  exact Strat.Reaches.weaken (fun p z h => h m H ⟨m1, m2, m3, m4⟩ hpin) hr

/-- `two_dim_lower` for the demand values `-R, …, R` of the library with `R = 2 ^ k`: no
decision tree of height at most `2k - 2` solves the price problem on two coordinates, while
`two_dim_strategy_intVal` gives one of height at most `4k + 7`. -/
theorem two_dim_lower_intVal (k : ℕ) (S : Strat (Fin 2) (Fin 2 → ℝ))
    (hS : S.height + 2 ≤ 2 * k) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s := by
  have hsurj : ∀ n : ℤ, |n| ≤ 2 ^ k → ∃ v : Fin (2 * 2 ^ k + 1), intVal (2 ^ k) v = n := by
    intro n hn
    rw [abs_le] at hn
    have h0 : 0 ≤ n + 2 ^ k := by omega
    refine ⟨⟨(n + 2 ^ k).toNat, ?_⟩, ?_⟩
    · have : ((n + 2 ^ k).toNat : ℤ) < ((2 * 2 ^ k + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; push_cast; omega
      exact_mod_cast this
    · have e : (((n + 2 ^ k).toNat : ℤ) : ℝ) = ((n + 2 ^ k : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h0]
      simp only [intVal]
      push_cast at e ⊢
      linarith
  obtain ⟨H, x, -, h1, h2⟩ := two_dim_lower k (intVal (2 ^ k)) hsurj S hS
  exact ⟨H, x, h1, h2⟩

end SPLP
