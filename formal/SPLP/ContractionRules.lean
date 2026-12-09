import Mathlib
import SPLP.ContractionRealize

/-!
# Two label rules for a hidden centre, as sign oracles of maps

The lower bounds of the price search use an adversary that is right only in the coordinates
farthest from a hidden centre `c`. Two natural maps with fixed point `c` are examined here.

* **Every coordinate moves towards `c`**: `towards lam c x = x + lam (c - x)`.
  `towards_lipschitz`, `towards_fixed`: for `0 ≤ lam ≤ 1` it is `(1 - lam)`-Lipschitz in the
  max norm with fixed point `c`. `truthful_of_signLabel`: for `lam > 0` its sign labels are
  right in **every** coordinate with `p i ≠ c i` (`Truthful c p z`). For this label rule the
  coordinates can be bisected simultaneously: `bisect`, `truthful_bisection`: for every
  number of coordinates there is a tree of height at most `n` that returns a point with
  `|x i - c i| ≤ 2 ^ k / 2 ^ n` for every `c` with `|c i| ≤ 2 ^ k`. So the family of maps
  `towards lam c` does not carry a lower bound that grows with the number of coordinates,
  and with `n = k + 3` it is solved to `1/8` on two coordinates, where by
  `two_dim_contraction_fails` (`SPLP/ContractionLower.lean`) every tree of height at most
  `2k + 1` misses the fixed point of some contraction by `1/4` (`k ≥ 2`).
* **Only the farthest coordinates move**: `not_lipschitz_of_fixes_nonfarthest`. On at least
  two coordinates, a map that leaves unchanged every coordinate that is not farthest from `c`
  (`f x i = x i` whenever `|x i - c i| < dist x c`) is not `(1 - γ)`-Lipschitz in the max
  norm for any `γ > 0`: two points that differ in one such coordinate keep their distance.
  So the pinned label rule with the other signs given by "does not move" is not the sign
  oracle of a contraction.

What an adversary may do between these two extremes is `signData_iff_exists_lipschitz`.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Every coordinate moves towards the centre -/

/-- The map `x ↦ x + lam (c - x)`. -/
def towards (lam : ℝ) (c x : ι → ℝ) : ι → ℝ := fun i => x i + lam * (c i - x i)

omit [Fintype ι] in
theorem towards_fixed (lam : ℝ) (c : ι → ℝ) : towards lam c c = c := by
  funext i
  simp [towards]

/-- For `0 ≤ lam ≤ 1` the map `towards lam c` is `(1 - lam)`-Lipschitz in the max norm. -/
theorem towards_lipschitz {lam : ℝ} (h1 : lam ≤ 1) (c x y : ι → ℝ) :
    dist (towards lam c x) (towards lam c y) ≤ (1 - lam) * dist x y := by
  have hc : (0 : ℝ) ≤ 1 - lam := by linarith
  rw [dist_pi_le_iff (mul_nonneg hc dist_nonneg)]
  intro i
  have h : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have e : towards lam c x i - towards lam c y i = (1 - lam) * (x i - y i) := by
    simp only [towards]
    ring
  rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

/-- The answer `z` at `p` is right in every coordinate in which `p` differs from `c`. -/
def Truthful (c p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, (p i < c i → z i = true) ∧ (c i < p i → z i = false)

omit [Fintype ι] in
/-- For `lam > 0`, the sign labels of `towards lam c` (threshold `0`) are right in every
coordinate. -/
theorem truthful_of_signLabel {lam : ℝ} (hl : 0 < lam) {c p : ι → ℝ} {z : ι → Bool}
    (h : SignLabel (towards lam c) 0 p z) : Truthful c p z := by
  intro i
  constructor
  · intro hi
    refine (h i).1 ?_
    simp only [towards]
    nlinarith
  · intro hi
    refine (h i).2 ?_
    simp only [towards]
    nlinarith

/-- Simultaneous bisection: ask at `p`, move every coordinate by `w / 2` in the direction of
its label, halve `w`. -/
noncomputable def bisect : ℕ → (ι → ℝ) → ℝ → Strat ι (ι → ℝ)
  | 0, p, _ => .done p
  | n + 1, p, w =>
    .ask p (fun z => bisect n (fun i => p i + (if z i = true then w / 2 else -(w / 2))) (w / 2))

theorem bisect_height [DecidableEq ι] (n : ℕ) : ∀ (p : ι → ℝ) (w : ℝ),
    (bisect n p w).height ≤ n := by
  induction n with
  | zero => intro p w; simp [bisect, Strat.height]
  | succ n ih =>
    intro p w
    simp only [bisect, Strat.height]
    exact Nat.succ_le_succ (Finset.sup_le (fun z _ => ih _ _))

omit [Fintype ι] in
theorem bisect_spec (c : ι → ℝ) (n : ℕ) : ∀ (p : ι → ℝ) (w : ℝ),
    (∀ i, |c i - p i| ≤ w) → ∀ x, (bisect n p w).Reaches (fun q z => Truthful c q z) x →
      ∀ i, |c i - x i| ≤ w / 2 ^ n := by
  induction n with
  | zero =>
    intro p w hp x hx
    simp only [bisect] at hx
    cases hx
    simpa using hp
  | succ n ih =>
    intro p w hp x hx
    simp only [bisect] at hx
    cases hx with
    | @ask _ _ z _ hok rest =>
      have hstep : ∀ i, |c i - (p i + (if z i = true then w / 2 else -(w / 2)))| ≤ w / 2 := by
        intro i
        have h1 := abs_le.1 (hp i)
        rw [abs_le]
        by_cases hz : z i = true
        · have hge : p i ≤ c i := by
            by_contra hcon
            have := (hok i).2 (not_le.1 hcon)
            rw [hz] at this
            exact Bool.noConfusion this
          rw [hz]
          simp only [ite_true]
          constructor <;> linarith [h1.1, h1.2]
        · have hle : c i ≤ p i := by
            by_contra hcon
            exact hz ((hok i).1 (not_le.1 hcon))
          have hzf : z i = false := by simpa using hz
          rw [hzf]
          simp only [Bool.false_eq_true, ite_false]
          constructor <;> linarith [h1.1, h1.2]
      have h := ih _ _ hstep x rest
      intro i
      have e : w / 2 / 2 ^ n = w / 2 ^ (n + 1) := by
        rw [pow_succ]
        field_simp
      rw [← e]
      exact h i

/-- **The label rule that is right in every coordinate is bisected in all coordinates at
once.** For every `k` and `n` there is a tree of height at most `n` such that for every
`lam > 0` and every `c` with `|c i| ≤ 2 ^ k`: the result `x` of a branch on which every
answer is a vector of sign labels of the map `x ↦ x + lam (c - x)` (threshold `0`; this map
is `(1 - lam)`-Lipschitz in the max norm with fixed point `c`, `towards_lipschitz`) has
`|x i - c i| ≤ 2 ^ k / 2 ^ n` in every coordinate. The number of coordinates does not
enter. -/
theorem truthful_bisection [DecidableEq ι] (k n : ℕ) :
    ∃ S : Strat ι (ι → ℝ), S.height ≤ n ∧ ∀ (lam : ℝ), 0 < lam → ∀ c : ι → ℝ,
      (∀ i, |c i| ≤ 2 ^ k) →
      ∀ x, S.Reaches (fun p z => SignLabel (towards lam c) 0 p z) x →
        ∀ i, |x i - c i| ≤ 2 ^ k / 2 ^ n := by
  refine ⟨bisect n (fun _ => 0) (2 ^ k), bisect_height n _ _, fun lam hl c hc x hx i => ?_⟩
  have h := bisect_spec c n (fun _ => 0) (2 ^ k) (fun i => by simpa using hc i) x
    (hx.mono (fun p z hz => truthful_of_signLabel hl hz)) i
  rwa [abs_sub_comm] at h

/-! ### Only the farthest coordinates move -/

/-- **A map that moves only the coordinates farthest from `c` is not a contraction.** Let
`i ≠ j` be two coordinates and `f` a map with `f x i = x i` whenever `|x i - c i| < dist x c`.
Then for no `γ > 0` is `f` `(1 - γ)`-Lipschitz in the max norm. -/
theorem not_lipschitz_of_fixes_nonfarthest {i j : ι} (hij : i ≠ j) (c : ι → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : ∀ x, |x i - c i| < dist x c → f x i = x i) {γ : ℝ}
    (hγ : 0 < γ) : ¬ ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y := by
  classical
  intro hlip
  set x : ι → ℝ := Function.update c j (c j + 2) with hx
  set y : ι → ℝ := Function.update x i (c i + 1) with hy
  have hxi : x i = c i := by rw [hx, Function.update_of_ne hij]
  have hxj : x j = c j + 2 := by rw [hx, Function.update_self]
  have hyi : y i = c i + 1 := by rw [hy, Function.update_self]
  have hyj : y j = c j + 2 := by rw [hy, Function.update_of_ne hij.symm, hxj]
  have dx : 2 ≤ dist x c := by
    have h := dist_le_pi_dist x c j
    rw [Real.dist_eq, hxj] at h
    have e : |c j + 2 - c j| = 2 := by rw [show c j + 2 - c j = (2 : ℝ) by ring]; norm_num
    linarith
  have dy : 2 ≤ dist y c := by
    have h := dist_le_pi_dist y c j
    rw [Real.dist_eq, hyj] at h
    have e : |c j + 2 - c j| = 2 := by rw [show c j + 2 - c j = (2 : ℝ) by ring]; norm_num
    linarith
  have fx : f x i = c i := by
    rw [hf x (by rw [hxi, sub_self, abs_zero]; linarith), hxi]
  have fy : f y i = c i + 1 := by
    have e : |c i + 1 - c i| = 1 := by
      rw [show c i + 1 - c i = (1 : ℝ) by ring]
      norm_num
    rw [hf y (by rw [hyi, e]; linarith), hyi]
  have dxy : dist x y ≤ 1 := by
    rw [dist_pi_le_iff (by norm_num)]
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Real.dist_eq, hxi, hyi]
      simp
    · rw [hy, Function.update_of_ne hl]
      simp
  have dfx : 1 ≤ dist (f x) (f y) := by
    have h := dist_le_pi_dist (f x) (f y) i
    rw [Real.dist_eq, fx, fy] at h
    have e : |c i - (c i + 1)| = 1 := by
      rw [show c i - (c i + 1) = (-1 : ℝ) by ring]
      norm_num
    linarith
  have h := hlip x y
  have hd0 : (0 : ℝ) ≤ dist x y := dist_nonneg
  nlinarith [mul_nonneg hγ.le hd0]

end SPLP
