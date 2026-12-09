import Mathlib
import SPLP.TwoDimTriangle

/-!
# Two coordinates: the number of queries for every range

Two coordinates, integer demands in `[-R, R]`. A strategy is a decision tree that asks label
vectors and returns a point; it is correct when its result meets every demand of every
hypothesis that agrees with all answers on its branch (`Hyp.ConsistentAtPos`: a label is
constrained only at a slot of maximum surplus, and only when that maximum is positive; the
statements marked `_nonneg` use the preprint's convention `Hyp.ConsistentAt`).

Upper bounds (from `TwoDim.ref_odd`, `TwoDim.ref_even` of `SPLP/TwoDimTriangle.lean`):

* `two_dim_upper_odd`: if `2R < ⌊(7·2^i + 5)/3⌋`, some strategy of height at most `2i + 3` is
  correct;
* `two_dim_upper_even`: if `2R < ⌊(5·2^(i+1) + 5)/3⌋`, some strategy of height at most
  `2i + 4` is correct.

With the lower bounds `two_dim_lower_even`, `two_dim_lower_odd` of
`SPLP/TwoDimUniform.lean`:

* `two_dim_exact_odd`: if `⌊(5·2^i + 5)/3⌋ ≤ 2R < ⌊(7·2^i + 5)/3⌋`, the number of queries is
  exactly `2i + 3`;
* `two_dim_exact_even`: if `⌊(7·2^i + 5)/3⌋ ≤ 2R < ⌊(5·2^(i+1) + 5)/3⌋`, exactly `2i + 4`;
* `two_dim_exact`: **for every `R ≥ 2` the number of queries is exactly `twoDimQueries R`**,
  where `twoDimQueries R = 2i + 3` or `2i + 4` with `i` the number of binary digits of
  `⌊(3R - 2)/5⌋`, according to whether `2R < ⌊(7·2^i + 5)/3⌋` or not
  (`two_dim_window`: `i` is the index of the window that contains `2R`);
* `twoDimQueries_values`: the values for `R = 2, …, 20` and for the ranges that the earlier
  theorems left open, `R = 19, 27, 37, 53, 73, 74, 75, 105, 106, 107`
  (`11, 12, 13, 14, 15, 15, 15, 16, 16, 16`); `two_dim_exact_nineteen`,
  `two_dim_exact_twenty_seven`: the first two of them, written out.

`TwoDim.state_witness`: the classes of hypotheses in the statements of
`SPLP/TwoDimCorner.lean` are not empty.
-/

namespace SPLP

open TwoDim TwoDimSplit

/-- From a refuting tree for the demands at most `R` to a strategy for the values `-R, …, R`
(weak convention). -/
theorem two_dim_strategy_of_ref (R b : ℕ) (h : Ref (R : ℤ) b (fun _ => True)) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ b ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨T, hT, hr⟩ := h
  obtain ⟨S, hS, hc⟩ := two_dim_strategy_of_refuter R T
    (fun d hd hinf a => hr d ⟨hinf, hd⟩ trivial a)
    (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) (by
      intro v
      have h1 : (v : ℝ) ≤ 2 * R := by
        have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
        exact_mod_cast this
      have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
      rw [intVal, abs_le]
      constructor <;> linarith)
  exact ⟨S, hS.trans hT, hc⟩

/-- **Two coordinates: `2i + 3` queries when `2R < ⌊(7·2^i + 5)/3⌋`.** Integer demands in
`[-R, R]`. Some decision tree of height at most `2i + 3` returns a point that meets every demand
of every hypothesis that agrees with all answers on its branch. The condition reads
`R ≤ 1, 2, 5, 9, 19, 37, 75, …` for `i = 0, 1, 2, …`. -/
theorem two_dim_upper_odd (i R : ℕ) (hR : 2 * R < (7 * 2 ^ i + 5) / 3) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_strategy_of_ref R (2 * i + 3) (ref_odd i ?_)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ i := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ i = (P : ℤ) := by rw [hP]; push_cast; rfl
  have e1 : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
  rw [← hP] at hR
  simp only [TB, kap]
  omega

/-- **Two coordinates: `2i + 4` queries when `2R < ⌊(5·2^(i+1) + 5)/3⌋`.** The condition reads
`R ≤ 2, 3, 7, 13, 27, 53, 107, …` for `i = 0, 1, 2, …`. -/
theorem two_dim_upper_even (i R : ℕ) (hR : 2 * R < (5 * 2 ^ (i + 1) + 5) / 3) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 4 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_strategy_of_ref R (2 * i + 4) (ref_even i ?_)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ i := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ i = (P : ℤ) := by rw [hP]; push_cast; rfl
  have e1 : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
  have e1' : 2 ^ (i + 1) = 2 * P := by rw [hP]; ring
  have hj := jac_three i
  have ej : jac (i + 1) = 2 ^ i - jac i := jac_succ i
  rw [e1'] at hR
  simp only [TA, kap]
  omega

/-- `two_dim_upper_odd` under the preprint's convention (labels constrained also at maximum
surplus zero): that convention is stronger, so fewer branches qualify. -/
theorem two_dim_upper_odd_nonneg (i R : ℕ) (hR : 2 * R < (7 * 2 ^ i + 5) / 3) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_upper_odd i R hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

/-- `two_dim_upper_even` under the preprint's convention. -/
theorem two_dim_upper_even_nonneg (i R : ℕ) (hR : 2 * R < (5 * 2 ^ (i + 1) + 5) / 3) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 4 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_upper_even i R hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

/-- **Two coordinates, `⌊(5·2^i + 5)/3⌋ ≤ 2R < ⌊(7·2^i + 5)/3⌋`: exactly `2i + 3` queries**
(weak convention). Some decision tree of height at most `2i + 3` returns a point that meets
every demand of every hypothesis that agrees with all answers on its branch, and for every
decision tree of height at most `2i + 2` some hypothesis agrees with all answers of a branch
whose result misses one of its demands. The range of `R` is `4, 5`; `8, 9`; `14, …, 19`;
`28, …, 37`; `54, …, 75` for `i = 2, …, 6` (it is empty for `i = 0, 1`). -/
theorem two_dim_exact_odd (i R : ℕ) (h1 : (5 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (h2 : 2 * R < (7 * 2 ^ i + 5) / 3) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_upper_odd i R h2, fun S hS => two_dim_lower_even i R h1 S hS⟩

/-- `two_dim_exact_odd` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_odd_nonneg (i R : ℕ) (h1 : (5 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (h2 : 2 * R < (7 * 2 ^ i + 5) / 3) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_upper_odd_nonneg i R h2, fun S hS => two_dim_lower_even_nonneg i R h1 S hS⟩

/-- **Two coordinates, `⌊(7·2^i + 5)/3⌋ ≤ 2R < ⌊(5·2^(i+1) + 5)/3⌋`: exactly `2i + 4` queries**
(weak convention). The range of `R` is `2`; `3`; `6, 7`; `10, …, 13`; `20, …, 27`;
`38, …, 53`; `76, …, 107` for `i = 0, …, 6`. -/
theorem two_dim_exact_even (i R : ℕ) (h1 : (7 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (h2 : 2 * R < (5 * 2 ^ (i + 1) + 5) / 3) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 4 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_upper_even i R h2, fun S hS => two_dim_lower_odd i R h1 S hS⟩

/-- `two_dim_exact_even` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_even_nonneg (i R : ℕ) (h1 : (7 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (h2 : 2 * R < (5 * 2 ^ (i + 1) + 5) / 3) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 4 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * i + 3 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_upper_even_nonneg i R h2, fun S hS => two_dim_lower_odd_nonneg i R h1 S hS⟩

/-- **Two coordinates, `R = 19`: exactly `11` queries** (weak convention; the theorems of
`SPLP/TwoDimUniform.lean` and `SPLP/TwoDimScaledNine.lean` left `11` or `12`). -/
theorem two_dim_exact_nineteen :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 11 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 19 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 19) p z) x →
        ∀ s ∈ H.S, intVal 19 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 10 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 19 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 19) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 19 (H.a s) ≤ sp x s :=
  two_dim_exact_odd 4 19 (by norm_num) (by norm_num)

/-- **Two coordinates, `R = 27`: exactly `12` queries** (weak convention). -/
theorem two_dim_exact_twenty_seven :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 12 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 27 + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 27) p z) x →
        ∀ s ∈ H.S, intVal 27 (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 11 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 27 + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal 27) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal 27 (H.a s) ≤ sp x s :=
  two_dim_exact_even 4 27 (by norm_num) (by norm_num)

/-! ### One formula -/

/-- The number of queries for two coordinates and integer demands in `[-R, R]`, `R ≥ 2`
(`two_dim_exact`): with `i` the number of binary digits of `⌊(3R - 2)/5⌋`, it is `2i + 3` when
`2R < ⌊(7·2^i + 5)/3⌋` and `2i + 4` otherwise. -/
def twoDimQueries (R : ℕ) : ℕ :=
  if 2 * R < (7 * 2 ^ Nat.size ((3 * R - 2) / 5) + 5) / 3 then
    2 * Nat.size ((3 * R - 2) / 5) + 3
  else 2 * Nat.size ((3 * R - 2) / 5) + 4

/-- **The window of `2R`.** For `R ≥ 2` and `i` the number of binary digits of `⌊(3R - 2)/5⌋`:
`⌊(5·2^i + 5)/3⌋ ≤ 2R < ⌊(5·2^(i+1) + 5)/3⌋`. -/
theorem two_dim_window (R : ℕ) (hR : 2 ≤ R) :
    (5 * 2 ^ Nat.size ((3 * R - 2) / 5) + 5) / 3 ≤ 2 * R ∧
      2 * R < (5 * 2 ^ (Nat.size ((3 * R - 2) / 5) + 1) + 5) / 3 := by
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.size ((3 * R - 2) / 5) := ⟨_, rfl⟩
  rw [← hi]
  have hlt : (3 * R - 2) / 5 < 2 ^ i := by rw [hi]; exact Nat.lt_size_self _
  have e1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  refine ⟨?_, by omega⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · rw [h0]
    norm_num
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hle : 2 ^ k ≤ (3 * R - 2) / 5 := Nat.lt_size.1 (by omega)
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- **Two coordinates: the number of queries for every range** (weak convention). For integer
demands in `[-R, R]`, `R ≥ 2`: some decision tree of height at most `twoDimQueries R` returns a
point that meets every demand of every hypothesis that agrees with all answers on its branch,
and for every decision tree of smaller height some hypothesis agrees with all answers of a
branch whose result misses one of its demands. -/
theorem two_dim_exact (R : ℕ) (hR : 2 ≤ R) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ twoDimQueries R ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height < twoDimQueries R →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨h1, h2⟩ := two_dim_window R hR
  unfold twoDimQueries
  split_ifs with hc
  · obtain ⟨hu, hl⟩ := two_dim_exact_odd _ R h1 hc
    exact ⟨hu, fun S hS => hl S (by omega)⟩
  · obtain ⟨hu, hl⟩ := two_dim_exact_even _ R (by omega) h2
    exact ⟨hu, fun S hS => hl S (by omega)⟩

/-- `two_dim_exact` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_nonneg (R : ℕ) (hR : 2 ≤ R) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ twoDimQueries R ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height < twoDimQueries R →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨h1, h2⟩ := two_dim_window R hR
  unfold twoDimQueries
  split_ifs with hc
  · obtain ⟨hu, hl⟩ := two_dim_exact_odd_nonneg _ R h1 hc
    exact ⟨hu, fun S hS => hl S (by omega)⟩
  · obtain ⟨hu, hl⟩ := two_dim_exact_even_nonneg _ R (by omega) h2
    exact ⟨hu, fun S hS => hl S (by omega)⟩

/-- The values of `twoDimQueries` for `R = 2, …, 20`, and for the ranges
`R = 27, 37, 53, 73, 74, 75, 105, 106, 107`. -/
theorem twoDimQueries_values :
    (List.range 19).map (fun n => twoDimQueries (n + 2)) =
        [4, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12] ∧
      [27, 37, 53, 73, 74, 75, 105, 106, 107].map twoDimQueries =
        [12, 13, 14, 15, 15, 15, 16, 16, 16] := by
  decide

namespace TwoDim

/-- The hypothesis `x₀ ≥ 2`, `x₀ ≤ 0`, `x₁ ≥ 1`, `x₁ ≤ -1`. -/
def cornerWitness : Slot (Fin 2) → ℤ :=
  fun s => if s = (0, true) then 2 else if s = (0, false) then 0 else 1

/-- **The classes of hypotheses of `SPLP/TwoDimCorner.lean` are not empty.** The hypothesis
`cornerWitness` is infeasible, its demands are at most `2`, and it satisfies the facts `L 0 0`,
`Rt 3 0`, `D 0 1` of the base frame (`SideLo`, `SideHi`, `DiffLo`); the parameters
`s₁ = d₁ = δ₁ = δ₂ = 0`, `σ₁ = 1` satisfy the conditions of `TriOK 2 3 (TB 1)` and of
`BoxOK 2 4 (2^3 + kap 2) (wid 2) (2^3)`. -/
theorem state_witness :
    (Rng 2 cornerWitness ∧ SideLo cornerWitness 0 0 ∧ SideHi cornerWitness 3 0 ∧
      DiffLo cornerWitness 0 1) ∧
    (2 * 2 - 1 - 0 - 0 ≤ TB 1 ∧ ((0 : ℤ) < 0 ∨ (0 : ℤ) < 1) ∧ (0 : ℤ) ≤ 0 + TB 1 - 1 ∧
      (1 : ℤ) ≤ 0 + TB 1 - 1) ∧
    (2 * 2 - 1 - 0 - 0 ≤ 2 ^ 3 + kap 2 ∧ ((0 : ℤ) < 0 ∨ (1 : ℤ) < 0 + wid 2) ∧
      (0 : ℤ) ≤ 0 + (2 ^ 3 + kap 2) - 1 ∧ (0 : ℤ) ≤ 0 + 2 ^ 3 - 1) := by
  refine ⟨⟨⟨Or.inl (by decide), fun s => ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold cornerWitness
    split_ifs <;> norm_num
  · unfold SideLo
    decide
  · unfold SideHi
    decide
  · unfold DiffLo
    decide
  · simp only [TB, kap]
    norm_num
  · have ej : jac 2 = 1 := rfl
    simp only [kap, wid, ej]
    norm_num

/-- The facts of the base frame are `SideLo`, `SideHi`, `DiffLo`, `DiffHi`. -/
theorem base_facts (R : ℤ) (d : Slot (Fin 2) → ℤ) (s δ : ℤ) :
    ((Frame.base R).L s δ d ↔ SideLo d s δ) ∧ ((Frame.base R).Rt s δ d ↔ SideHi d s δ) ∧
      ((Frame.base R).D s δ d ↔ DiffLo d s δ) ∧ ((Frame.base R).U s δ d ↔ DiffHi d s δ) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end TwoDim

end SPLP
