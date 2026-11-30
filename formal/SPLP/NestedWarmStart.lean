import Mathlib
import SPLP.NestedLift

/-!
# The bracket of the inner bisection cannot be carried to the next outer query

In the nested lift (`SPLP/NestedLift.lean`) the bisection of the coordinate `j` at an outer
query `x` ends with a bracket `(a, a + 1)` that satisfies `Nested.PL` at `a` and `Nested.PH`
at `a + 1`, and the outer query is asked at the even end `t*`. A warm start would keep the
bracket for the next outer query `x'`. This file gives an explicit hypothesis on three
coordinates for which that fails by the largest amount the geometry allows.

The hypothesis `Nested.wsD`: coordinates `0`, `1` are pinned to `0` (demands `x ≥ 0`, `x ≤ 0`)
and coordinate `2` is infeasible (`x₂ ≥ 1`, `x₂ ≤ 0`). Outer queries `x = (n, 0)` and
`x' = (m, 0)` with `1 ≤ m < n`, grid `1/2` (`g = 1`), inner points `c / 4`.

`Nested.warm_start_fails`:
0. the hypothesis is infeasible and its demands are at most `1`;
1. every answer with labels `(-, -, +)` at `(x, c / 4)`, `c < 4 n`, agrees with the hypothesis:
   the bisection at `x` can be driven to its upper end;
2. the bracket `(4 n - 1, 4 n)` is certified at `x` (`PL` at `4 n - 1`, `PH` at `4 n`);
3. at `x'` the statement `PL` holds for no `c > 4 m - 1`: every certified bracket at `x'` lies
   at least `4 (n - m)` grid steps below the old one, which is `4` times the distance from `x`
   to `x'`, the whole amount by which a Lipschitz argument widens the old bracket;
4. the labels at the old end are wrong at `x'`: the answer `(+, +, -)` at `(x', t*)`, with
   `t* = tstar (4 n - 1)`, agrees with the hypothesis but not with its restriction to the
   coordinates `0`, `1` at `x'`.

So a strategy that asks the next outer query at the old `t*` is unsound, and a sound one has
to search an interval of length `4 (n - m)` again. That the search then costs about
`log₂ (4 (n - m))` queries is not part of the statement.
-/

namespace SPLP

open Finset

namespace Nested

/-- Coordinates `0`, `1` pinned to `0`; coordinate `2` with the demands `x₂ ≥ 1`, `x₂ ≤ 0`. -/
def wsD : Slot (Fin 3) → ℤ := fun s => if s.1 = 2 then (if s.2 then 1 else 0) else 0

/-- The outer point `(n, 0)`; its third coordinate is replaced by `Nested.line`. -/
def wsPt (n : ℤ) : Fin 3 → ℝ := fun i => if i = 0 then (n : ℝ) else 0

theorem ws_sur (p : Fin 3 → ℝ) :
    sur wsD p (0, true) = -p 0 ∧ sur wsD p (0, false) = p 0 ∧
    sur wsD p (1, true) = -p 1 ∧ sur wsD p (1, false) = p 1 ∧
    sur wsD p (2, true) = 1 - p 2 ∧ sur wsD p (2, false) = p 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sur, wsD]

theorem ws_line (n c : ℤ) :
    line (wsPt n) 2 1 c 0 = n ∧ line (wsPt n) 2 1 c 1 = 0 ∧ line (wsPt n) 2 1 c 2 = (c : ℝ) / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [line, wsPt, Function.update]
  · simp [line, wsPt, Function.update]
  · simp only [line, Function.update_self]
    norm_num

/-- **The certified bracket cannot be reused.** See the module docstring. -/
theorem warm_start_fails (n m : ℤ) (hm : 1 ≤ m) (hmn : m < n) :
    (0 < wsD (2, true) + wsD (2, false) ∧ ∀ s, wsD s ≤ 1) ∧
    (∀ c : ℤ, c < 4 * n →
      ConsOn Finset.univ wsD (line (wsPt n) 2 1 c) (fun i => decide (i = 2))) ∧
    (PL {0, 1} 2 wsD (wsPt n) 1 (4 * n - 1) ∧ PH {0, 1} 2 wsD (wsPt n) 1 (4 * n)) ∧
    (∀ c : ℤ, PL {0, 1} 2 wsD (wsPt m) 1 c → c ≤ 4 * m - 1) ∧
    (ConsOn Finset.univ wsD (line (wsPt m) 2 1 (tstar (4 * n - 1))) (fun i => decide (i ≠ 2)) ∧
      ¬ ConsOn {0, 1} wsD (wsPt m) (fun i => decide (i ≠ 2))) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) < n := by exact_mod_cast hmn
  have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hmn
  refine ⟨⟨by decide, by decide⟩, fun c hc => ?_, ⟨?_, ?_⟩, fun c hc => ?_, ?_, ?_⟩
  · -- the labels `(-, -, +)` agree on the whole line below `c = 4 n`
    have hcR : (c : ℝ) < 4 * n := by exact_mod_cast hc
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := ws_sur (line (wsPt n) 2 1 c)
    obtain ⟨p0, p1, p2⟩ := ws_line n c
    intro i _ b hmax hpos
    have h02 := hmax 0 (Finset.mem_univ _) false
    fin_cases i <;> cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpos h02 ⊢
    · rw [s2] at hpos; simp
    · rw [s1, p0] at hpos; linarith
    · rw [s4, p1] at hpos; exact absurd hpos (lt_irrefl _)
    · rw [s3, p1] at hpos; norm_num at hpos
    · rw [s2, s6, p0, p2] at h02; linarith
    · simp
  · -- `PL` at `4 n - 1`
    refine Or.inr (Or.inl ⟨0, by simp, false, ?_⟩)
    rw [(ws_sur (wsPt n)).2.1]
    simp only [wsD, wsPt]
    push_cast
    norm_num
  · -- `PH` at `4 n`
    refine Or.inl ?_
    simp only [wsD]
    norm_num
    omega
  · -- at `x'` the statement `PL` fails above `4 m - 1`
    obtain ⟨s1, s2, s3, s4, -, -⟩ := ws_sur (wsPt m)
    have q0 : wsPt m 0 = m := by simp [wsPt]
    have q1 : wsPt m 1 = 0 := by simp [wsPt]
    rcases hc with h | ⟨i, hi, b, h⟩ | h
    · simp only [wsD] at h
      norm_num at h
      omega
    · have hle : sur wsD (wsPt m) (i, b) ≤ m := by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · cases b
          · rw [s2, q0]
          · rw [s1, q0]; linarith
        · obtain rfl := Finset.mem_singleton.1 hi
          cases b
          · rw [s4, q1]; linarith
          · rw [s3, q1]; linarith
      simp only [wsD] at h
      have h' : (c : ℝ) < 4 * m := by
        norm_num at h
        linarith
      have : c < 4 * m := by exact_mod_cast h'
      omega
    · simp only [wsD] at h
      norm_num at h
      omega
  · -- the answer `(+, +, -)` at the old end agrees with the hypothesis
    have ht : tstar (4 * n - 1) = 4 * n := by
      unfold tstar
      split_ifs with h <;> omega
    rw [ht]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := ws_sur (line (wsPt m) 2 1 (4 * n))
    obtain ⟨p0, p1, p2⟩ := ws_line m (4 * n)
    have p2' : line (wsPt m) 2 1 (4 * n) 2 = n := by rw [p2]; push_cast; ring
    intro i _ b hmax hpos
    have h22 := hmax 2 (Finset.mem_univ _) false
    fin_cases i <;> cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpos h22 ⊢
    · rw [s2, s6, p0, p2'] at h22; linarith
    · rw [s1, p0] at hpos; linarith
    · rw [s4, p1] at hpos; exact absurd hpos (lt_irrefl _)
    · rw [s3, p1] at hpos; norm_num at hpos
    · simp
    · rw [s5, p2'] at hpos; linarith
  · -- but not with its restriction to the coordinates `0`, `1` at `x'`
    obtain ⟨s1, s2, s3, s4, -, -⟩ := ws_sur (wsPt m)
    have q0 : wsPt m 0 = m := by simp [wsPt]
    have q1 : wsPt m 1 = 0 := by simp [wsPt]
    intro h
    have := h 0 (by simp) false (fun i hi c => ?_) (by rw [s2, q0]; linarith)
    · simp at this
    · rw [s2, q0]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · cases c
        · rw [s2, q0]
        · rw [s1, q0]; linarith
      · obtain rfl := Finset.mem_singleton.1 hi
        cases c
        · rw [s4, q1]; linarith
        · rw [s3, q1]; linarith

end Nested

end SPLP
