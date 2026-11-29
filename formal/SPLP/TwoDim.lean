import Mathlib
import SPLP.TwoDimLabels

/-!
# Two coordinates: an explicit strategy with `4k + 7` queries for demands in `[-2^k, 2^k]`

No experts and no market. Labels are judged with the weak convention `Hyp.ConsistentAtPos`.
The strategy consists of three bisections on integers.

1. A bisection in the rotated coordinates `x₀ + x₁` and `x₀ - x₁`. The answer chooses which of
   the two intervals is halved: equal labels halve the interval of the sum, different labels
   that of the difference. It stops when one interval has length one.
2. Along the antidiagonal (or diagonal) so found, a bisection that reads the label of
   coordinate 1, then one that reads the label of coordinate 0.

By `Strat.exists_of_refuter` it suffices that every infeasible hypothesis disagrees with some
answer on every branch. For an infeasible hypothesis with demands `l₀, l₁` (lower) and `b₀, b₁`
(upper, negated), phase 1 traps the two integers `l₀ - b₁`, `l₁ - b₀` (or `l₀ - l₁`,
`b₁ - b₀`) on opposite sides of a gap of length one; on the line through that gap one
coordinate strictly dominates the other, so its label is forced and phase 2 is the
one-dimensional bisection on `l - b` of the dominating coordinate.

Main statements: `TwoDim.refuter_no_reach`, `TwoDim.refuter_height`, `two_dim_strategy`,
`two_dim_strategy_intVal`.
-/

namespace SPLP

open Finset

namespace TwoDim

/-! ### The three bisections -/

/-- One-dimensional bisection of the integer interval `(lo, lo + 2 ^ n)`: ask at `q c` for
the midpoint `c` and keep the upper half when the label of coordinate `j` is `+`. When the
interval has length one, continue with `cont`. -/
def bis1 (q : ℤ → Fin 2 → ℝ) (j : Fin 2) (cont : Strat (Fin 2) Unit) :
    ℕ → ℤ → Strat (Fin 2) Unit
  | 0, _ => cont
  | n + 1, lo => .ask (q (lo + 2 ^ n))
      (fun z => if z j then bis1 q j cont n (lo + 2 ^ n) else bis1 q j cont n lo)

theorem bis1_height (q : ℤ → Fin 2 → ℝ) (j : Fin 2) (cont : Strat (Fin 2) Unit) :
    ∀ n lo, (bis1 q j cont n lo).height ≤ n + cont.height := by
  intro n
  induction n with
  | zero => intro lo; simp [bis1]
  | succ n ih =>
    intro lo
    rw [bis1]
    refine (Strat.height_ask_le (m := n + cont.height) fun z => ?_).trans (by omega)
    split_ifs
    · exact ih _
    · exact ih _

/-- A branch through the bisection continues into `cont`. -/
theorem bis1_reach_cont {ok : (Fin 2 → ℝ) → (Fin 2 → Bool) → Prop} (q : ℤ → Fin 2 → ℝ)
    (j : Fin 2) (cont : Strat (Fin 2) Unit) :
    ∀ n lo a, (bis1 q j cont n lo).Reaches ok a → cont.Reaches ok a := by
  intro n
  induction n with
  | zero => intro lo a h; simpa [bis1] using h
  | succ n ih =>
    intro lo a h
    rw [bis1] at h
    cases h with
    | ask hok rest =>
      beta_reduce at rest
      split_ifs at rest
      · exact ih _ _ rest
      · exact ih _ _ rest

/-- If every answer on the bisection compares the midpoint with a fixed integer `t` inside
the interval, no branch gets through. -/
theorem bis1_no_reach {ok : (Fin 2 → ℝ) → (Fin 2 → Bool) → Prop} (q : ℤ → Fin 2 → ℝ)
    (j : Fin 2) (cont : Strat (Fin 2) Unit) (t : ℤ)
    (hstep : ∀ c z, ok (q c) z → (c < t ∧ z j = true) ∨ (t < c ∧ z j = false)) :
    ∀ n lo a, lo < t → t < lo + 2 ^ n → ¬ (bis1 q j cont n lo).Reaches ok a := by
  intro n
  induction n with
  | zero =>
    intro lo a h1 h2
    simp only [pow_zero] at h2
    omega
  | succ n ih =>
    intro lo a h1 h2 h
    rw [bis1] at h
    have hp : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases h with
    | ask hok rest =>
      rcases hstep _ _ hok with ⟨hc, hz⟩ | ⟨hc, hz⟩
      · simp only [hz, ↓reduceIte] at rest
        exact ih _ _ hc (by omega) rest
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at rest
        exact ih _ _ h1 hc rest

/-- Bisection in the rotated coordinates. The intervals `(lu, lu + 2 ^ nu)` for the sum and
`(lv, lv + 2 ^ nv)` for the difference are cut at their midpoints `σ`, `δ` by one query at the
point with `p 0 + p 1 = σ`, `p 0 - p 1 = δ`: equal labels halve the first interval, different
labels the second. When one interval has length one, continue with `cU` or `cV`. -/
noncomputable def bis2 (cU cV : ℤ → Strat (Fin 2) Unit) : ℕ → ℕ → ℤ → ℤ → Strat (Fin 2) Unit
  | 0, _, lu, _ => cU lu
  | _ + 1, 0, _, lv => cV lv
  | nu + 1, nv + 1, lu, lv =>
    .ask (pt ((((lu + 2 ^ nu : ℤ) : ℝ) + ((lv + 2 ^ nv : ℤ) : ℝ)) / 2)
        ((((lu + 2 ^ nu : ℤ) : ℝ) - ((lv + 2 ^ nv : ℤ) : ℝ)) / 2))
      (fun z =>
        if z 0 = z 1 then
          (if z 0 then bis2 cU cV nu (nv + 1) (lu + 2 ^ nu) lv
            else bis2 cU cV nu (nv + 1) lu lv)
        else
          (if z 0 then bis2 cU cV (nu + 1) nv lu (lv + 2 ^ nv)
            else bis2 cU cV (nu + 1) nv lu lv))
termination_by nu nv => nu + nv

theorem bis2_height (cU cV : ℤ → Strat (Fin 2) Unit) (h : ℕ) (hU : ∀ a, (cU a).height ≤ h)
    (hV : ∀ a, (cV a).height ≤ h) :
    ∀ m nu nv lu lv, nu + nv = m → (bis2 cU cV nu nv lu lv).height ≤ m - 1 + h := by
  intro m
  induction m with
  | zero =>
    intro nu nv lu lv hm
    obtain rfl : nu = 0 := by omega
    rw [bis2]
    exact (hU _).trans (by omega)
  | succ m ih =>
    intro nu nv lu lv hm
    cases nu with
    | zero => rw [bis2]; exact (hU _).trans (by omega)
    | succ nu =>
      cases nv with
      | zero => rw [bis2]; exact (hV _).trans (by omega)
      | succ nv =>
        rw [bis2]
        refine (Strat.height_ask_le (m := m - 1 + h) fun z => ?_).trans (by omega)
        split_ifs
        · exact ih _ _ _ _ (by omega)
        · exact ih _ _ _ _ (by omega)
        · exact ih _ _ _ _ (by omega)
        · exact ih _ _ _ _ (by omega)

/-- The two integers `l₀ - b₁`, `l₁ - b₀` are not both outside `(lo, lo + 2 ^ n)` on the same
side. -/
def Iu (d : Slot (Fin 2) → ℤ) (lo : ℤ) (n : ℕ) : Prop :=
  (lo < d (0, true) - d (1, false) ∨ lo < d (1, true) - d (0, false)) ∧
    (d (0, true) - d (1, false) < lo + 2 ^ n ∨ d (1, true) - d (0, false) < lo + 2 ^ n)

/-- The same for `l₀ - l₁`, `b₁ - b₀`. -/
def Iv (d : Slot (Fin 2) → ℤ) (lo : ℤ) (n : ℕ) : Prop :=
  (lo < d (0, true) - d (1, true) ∨ lo < d (1, false) - d (0, false)) ∧
    (d (0, true) - d (1, true) < lo + 2 ^ n ∨ d (1, false) - d (0, false) < lo + 2 ^ n)

/-- **Phase 1.** A branch of the rotated bisection that agrees with an infeasible full
hypothesis ends with one of the two pairs of integers trapped around a gap of length one. -/
theorem bis2_reach (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (cU cV : ℤ → Strat (Fin 2) Unit) :
    ∀ m nu nv lu lv a, nu + nv = m → Iu d lu nu → Iv d lv nv →
      (bis2 cU cV nu nv lu lv).Reaches (Cons d) a →
      (∃ lu', Iu d lu' 0 ∧ (cU lu').Reaches (Cons d) a) ∨
        (∃ lv', Iv d lv' 0 ∧ (cV lv').Reaches (Cons d) a) := by
  intro m
  induction m with
  | zero =>
    intro nu nv lu lv a hm hu hv h
    obtain rfl : nu = 0 := by omega
    rw [bis2] at h
    exact Or.inl ⟨lu, hu, h⟩
  | succ m ih =>
    intro nu nv lu lv a hm hu hv h
    cases nu with
    | zero => rw [bis2] at h; exact Or.inl ⟨lu, hu, h⟩
    | succ nu =>
      cases nv with
      | zero => rw [bis2] at h; exact Or.inr ⟨lv, hv, h⟩
      | succ nv =>
        rw [bis2] at h
        have hpu : (2 : ℤ) ^ (nu + 1) = 2 ^ nu + 2 ^ nu := by ring
        have hpv : (2 : ℤ) ^ (nv + 1) = 2 ^ nv + 2 ^ nv := by ring
        cases h with
        | @ask x next z a hok rest =>
          have key := rot_step d hinf (lu + 2 ^ nu) (lv + 2 ^ nv)
            (by simp only [pt_zero, pt_one]; ring) (by simp only [pt_zero, pt_one]; ring) hok
          obtain ⟨k1, k2, k3, k4⟩ := key
          unfold Iu at hu
          unfold Iv at hv
          cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp only [hz0, hz1] at rest
          · -- labels `-`, `-`
            refine ih _ _ _ _ _ (by omega) ?_ (by unfold Iv; exact hv) rest
            unfold Iu
            exact ⟨hu.1, k2 hz0 hz1⟩
          · -- labels `-`, `+`
            refine ih _ _ _ _ _ (by omega) (by unfold Iu; exact hu) ?_ rest
            unfold Iv
            exact ⟨hv.1, k4 hz0 hz1⟩
          · -- labels `+`, `-`
            refine ih _ _ _ _ _ (by omega) (by unfold Iu; exact hu) ?_ rest
            unfold Iv
            refine ⟨k3 hz0 hz1, ?_⟩
            have := hv.2
            omega
          · -- labels `+`, `+`
            refine ih _ _ _ _ _ (by omega) ?_ (by unfold Iv; exact hv) rest
            unfold Iu
            refine ⟨k1 hz0 hz1, ?_⟩
            have := hu.2
            omega

/-! ### The strategy -/

/-- Points of the antidiagonal `p 0 + p 1 = a + 1/2` at height `c / 2`. -/
noncomputable def qUa (a c : ℤ) : Fin 2 → ℝ := pt (a + 1 / 2 - c / 2) (c / 2)

/-- Points of the antidiagonal `p 0 + p 1 = a + 1/2` at abscissa `c / 2`. -/
noncomputable def qUb (a c : ℤ) : Fin 2 → ℝ := pt (c / 2) (a + 1 / 2 - c / 2)

/-- Points of the diagonal `p 0 - p 1 = a + 1/2` at height `c / 2`. -/
noncomputable def qVa (a c : ℤ) : Fin 2 → ℝ := pt (a + 1 / 2 + c / 2) (c / 2)

/-- Points of the diagonal `p 0 - p 1 = a + 1/2` at abscissa `c / 2`. -/
noncomputable def qVb (a c : ℤ) : Fin 2 → ℝ := pt (c / 2) (c / 2 - a - 1 / 2)

/-- Phase 2: a bisection reading the label of coordinate 1 at the points `qa c`, then one
reading the label of coordinate 0 at the points `qb c`, each on `(-2^(k+1), 2^(k+1))`. -/
noncomputable def phase2 (qa qb : ℤ → Fin 2 → ℝ) (k : ℕ) : Strat (Fin 2) Unit :=
  bis1 qa 1 (bis1 qb 0 (.done ()) (k + 2) (-2 ^ (k + 1))) (k + 2) (-2 ^ (k + 1))

/-- The refuting tree for demands at most `2 ^ k`. -/
noncomputable def refuter (k : ℕ) : Strat (Fin 2) Unit :=
  bis2 (fun a => phase2 (qUa a) (qUb a) k) (fun a => phase2 (qVa a) (qVb a) k)
    (k + 2) (k + 2) (-2 ^ (k + 1)) (-2 ^ (k + 1))

theorem phase2_height (qa qb : ℤ → Fin 2 → ℝ) (k : ℕ) :
    (phase2 qa qb k).height ≤ 2 * k + 4 := by
  unfold phase2
  refine (bis1_height _ _ _ _ _).trans ?_
  have := bis1_height qb 0 (.done ()) (k + 2) (-2 ^ (k + 1))
  simp only [Strat.height] at this
  omega

/-- The refuting tree asks at most `4k + 7` queries on every branch. -/
theorem refuter_height (k : ℕ) : (refuter k).height ≤ 4 * k + 7 := by
  unfold refuter
  refine (bis2_height _ _ (2 * k + 4) (fun a => phase2_height _ _ k)
    (fun a => phase2_height _ _ k) (2 * k + 4) _ _ _ _ (by omega)).trans (by omega)

/-- Phase 2 lets no branch through if the answers at `qa` compare with an integer `t₁` through
the label of coordinate 1, or the answers at `qb` compare with `t₀` through the label of
coordinate 0, the integer lying in `(-2^(k+1), 2^(k+1))`. -/
theorem phase2_no_reach {ok : (Fin 2 → ℝ) → (Fin 2 → Bool) → Prop} (qa qb : ℤ → Fin 2 → ℝ)
    (k : ℕ) (t : ℤ) (ht1 : -2 ^ (k + 1) < t) (ht2 : t < 2 ^ (k + 1))
    (h : (∀ c z, ok (qa c) z → (c < t ∧ z 1 = true) ∨ (t < c ∧ z 1 = false)) ∨
      (∀ c z, ok (qb c) z → (c < t ∧ z 0 = true) ∨ (t < c ∧ z 0 = false))) (a : Unit) :
    ¬ (phase2 qa qb k).Reaches ok a := by
  have hp : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  intro hr
  unfold phase2 at hr
  rcases h with h | h
  · exact bis1_no_reach qa 1 _ t h _ _ a ht1 (by omega) hr
  · exact bis1_no_reach qb 0 _ t h _ _ a ht1 (by omega) (bis1_reach_cont _ _ _ _ _ _ hr)

/-- **Every infeasible full hypothesis is refuted on every branch.** Integer demands at most
`R ≤ 2 ^ k` on all four slots, two of them contradicting each other on some coordinate: no
branch of `refuter k` agrees with the hypothesis at every query. -/
theorem refuter_no_reach (R k : ℕ) (hR : R ≤ 2 ^ k) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ R)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (refuter k).Reaches (Cons d) a := by
  intro hr
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp1 : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hp2 : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  have d1 := hd (0, true)
  have d2 := hd (0, false)
  have d3 := hd (1, true)
  have d4 := hd (1, false)
  have hu : Iu d (-2 ^ (k + 1)) (k + 2) := by
    unfold Iu
    constructor <;> omega
  have hv : Iv d (-2 ^ (k + 1)) (k + 2) := by
    unfold Iv
    constructor <;> omega
  unfold refuter at hr
  rcases bis2_reach d hinf _ _ _ _ _ _ _ a rfl hu hv hr with ⟨a', hI, h2⟩ | ⟨a', hI, h2⟩
  · unfold Iu at hI
    simp only [pow_zero] at hI
    have hcase : (d (0, true) - d (1, false) ≤ a' ∧ a' + 1 ≤ d (1, true) - d (0, false)) ∨
        (d (1, true) - d (0, false) ≤ a' ∧ a' + 1 ≤ d (0, true) - d (1, false)) := by omega
    rcases hcase with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · have hA' : ((d (0, true) - d (1, false) : ℤ) : ℝ) ≤ a' := by exact_mod_cast hA
      have hB' : ((a' + 1 : ℤ) : ℝ) ≤ ((d (1, true) - d (0, false) : ℤ) : ℝ) := by
        exact_mod_cast hB
      push_cast at hA' hB'
      refine phase2_no_reach _ _ k (d (1, true) - d (1, false)) (by omega) (by omega)
        (Or.inl fun c z hc => ?_) a h2
      refine coord1_step d c (by simp [qUa]) (Or.inr ?_) (Or.inl ?_) (by omega) hc
      · simp only [qUa, pt_zero, pt_one]; linarith
      · simp only [qUa, pt_zero, pt_one]; linarith
    · have hB' : ((d (1, true) - d (0, false) : ℤ) : ℝ) ≤ a' := by exact_mod_cast hB
      have hA' : ((a' + 1 : ℤ) : ℝ) ≤ ((d (0, true) - d (1, false) : ℤ) : ℝ) := by
        exact_mod_cast hA
      push_cast at hA' hB'
      refine phase2_no_reach _ _ k (d (0, true) - d (0, false)) (by omega) (by omega)
        (Or.inr fun c z hc => ?_) a h2
      refine coord0_step d c (by simp [qUb]) (Or.inr ?_) (Or.inl ?_) (by omega) hc
      · simp only [qUb, pt_zero, pt_one]; linarith
      · simp only [qUb, pt_zero, pt_one]; linarith
  · unfold Iv at hI
    simp only [pow_zero] at hI
    have hcase : (d (0, true) - d (1, true) ≤ a' ∧ a' + 1 ≤ d (1, false) - d (0, false)) ∨
        (d (1, false) - d (0, false) ≤ a' ∧ a' + 1 ≤ d (0, true) - d (1, true)) := by omega
    rcases hcase with ⟨hC, hD⟩ | ⟨hD, hC⟩
    · have hC' : ((d (0, true) - d (1, true) : ℤ) : ℝ) ≤ a' := by exact_mod_cast hC
      have hD' : ((a' + 1 : ℤ) : ℝ) ≤ ((d (1, false) - d (0, false) : ℤ) : ℝ) := by
        exact_mod_cast hD
      push_cast at hC' hD'
      refine phase2_no_reach _ _ k (d (1, true) - d (1, false)) (by omega) (by omega)
        (Or.inl fun c z hc => ?_) a h2
      refine coord1_step d c (by simp [qVa]) (Or.inl ?_) (Or.inr ?_) (by omega) hc
      · simp only [qVa, pt_zero, pt_one]; linarith
      · simp only [qVa, pt_zero, pt_one]; linarith
    · have hD' : ((d (1, false) - d (0, false) : ℤ) : ℝ) ≤ a' := by exact_mod_cast hD
      have hC' : ((a' + 1 : ℤ) : ℝ) ≤ ((d (0, true) - d (1, true) : ℤ) : ℝ) := by
        exact_mod_cast hC
      push_cast at hC' hD'
      refine phase2_no_reach _ _ k (d (0, true) - d (0, false)) (by omega) (by omega)
        (Or.inr fun c z hc => ?_) a h2
      refine coord0_step d c (by simp [qVb]) (Or.inl ?_) (Or.inr ?_) (by omega) hc
      · simp only [qVb, pt_zero, pt_one]; linarith
      · simp only [qVb, pt_zero, pt_one]; linarith


/-! ### From arbitrary hypotheses to full integer hypotheses -/

open Classical in
/-- Fill the missing slots of a hypothesis with the demand `-M` and read the demands as
integers. -/
noncomputable def fill {V : Type*} (val : V → ℝ) (H : Hyp (Fin 2) V) (M : ℤ) :
    Slot (Fin 2) → ℤ :=
  fun s => if s ∈ H.S then ⌊val (H.a s)⌋ else -M

theorem fill_mem {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n)
    (H : Hyp (Fin 2) V) (M : ℤ) {s : Slot (Fin 2)} (hs : s ∈ H.S) :
    (fill val H M s : ℝ) = val (H.a s) := by
  obtain ⟨n, hn⟩ := hint (H.a s)
  simp [fill, hs, hn]

theorem abs_sp_le {p : Fin 2 → ℝ} {Q : ℝ} (hp : ∀ i, |p i| ≤ Q) (s : Slot (Fin 2)) :
    |sp p s| ≤ Q := by
  obtain ⟨i, b⟩ := s
  cases b <;> simpa [sp, sgn] using hp i

/-- If `-M` lies below every demand by more than twice the size of the query point, the
filled hypothesis agrees with every label the original one agrees with. -/
theorem fill_cons {V : Type*} (val : V → ℝ) (hint : ∀ v, ∃ n : ℤ, val v = n) (R : ℝ)
    (hlow : ∀ v, -R ≤ val v) (H : Hyp (Fin 2) V) (M : ℤ) {p : Fin 2 → ℝ} {z : Fin 2 → Bool}
    {Q : ℝ} (hp : ∀ i, |p i| ≤ Q) (hM : R + 2 * Q < M) (h : H.ConsistentAtPos val p z) :
    Cons (fill val H M) p z := by
  intro s _ hmax hpos
  have hsur : ∀ u ∈ H.S, (full (fill val H M)).surplus icast p u = H.surplus val p u := by
    intro u hu
    simp only [Hyp.surplus, full, icast, fill_mem val hint H M hu]
  by_cases hs : s ∈ H.S
  · refine h s hs (fun u hu => ?_) ?_
    · rw [← hsur u hu, ← hsur s hs]
      exact hmax u (Finset.mem_univ _)
    · rw [← hsur s hs]
      exact hpos
  · exfalso
    obtain ⟨s', hs'⟩ := H.ne
    have h1 := hmax s' (Finset.mem_univ _)
    rw [hsur s' hs'] at h1
    have h2 : (full (fill val H M)).surplus icast p s = -(M : ℝ) - sp p s := by
      simp [Hyp.surplus, full, icast, fill, hs]
    rw [h2] at h1
    have h3 := abs_le.1 (abs_sp_le hp s)
    have h4 := abs_le.1 (abs_sp_le hp s')
    have h5 := hlow (H.a s')
    simp only [Hyp.surplus] at h1
    linarith

end TwoDim

open TwoDim in
/-- **Two coordinates in `4k + 7` queries.** Integer demands of absolute value at most
`R ≤ 2 ^ k` on two coordinates. There is a decision tree that asks at most `4k + 7` label
vectors on every branch and whose result meets every demand of every hypothesis that agrees
with all answers on the branch, where a label is constrained only at a slot of maximum
surplus and only when that maximum is positive. -/
theorem two_dim_strategy {V : Type*} (R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ n : ℤ, val v = n) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 7 ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  have hK : ∀ H : Hyp (Fin 2) V, ¬ H.Feasible val →
      ∀ a, ¬ (refuter k).Reaches (fun p z => H.ConsistentAtPos val p z) a := by
    intro H hH a hreach
    obtain ⟨Q, hQ0, hQ⟩ := Strat.exists_query_bound (refuter k)
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (R : ℝ) + 2 * Q < M :=
      ⟨⌈(R : ℝ) + 2 * Q⌉ + 1, by push_cast; linarith [Int.le_ceil ((R : ℝ) + 2 * Q)]⟩
    have hM0 : (0 : ℤ) < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    refine refuter_no_reach R k hR (fill val H M) ?_ ?_ a
      (Strat.Reaches.mono_of_forall hQ
        (fun p z hp hc => fill_cons val hint R (fun v => (abs_le.1 (hrange v)).1) H M hp hM hc)
        hreach)
    · intro s
      by_cases hs : s ∈ H.S
      · have h1 := fill_mem val hint H M hs
        have h2 := (abs_le.1 (hrange (H.a s))).2
        have : (fill val H M s : ℝ) ≤ (R : ℤ) := by rw [h1]; simpa using h2
        exact_mod_cast this
      · have : fill val H M s = -M := by simp [fill, hs]
        omega
    · unfold Hyp.Feasible at hH
      obtain ⟨i, hH⟩ := not_forall.1 hH
      obtain ⟨hp, hH⟩ := Classical.not_imp.1 hH
      obtain ⟨hm, hlt⟩ := Classical.not_imp.1 hH
      have hlt := not_le.1 hlt
      rw [← fill_mem val hint H M hp, ← fill_mem val hint H M hm] at hlt
      have hlt' : 0 < fill val H M (i, true) + fill val H M (i, false) := by exact_mod_cast hlt
      rcases fin2_cases i with rfl | rfl
      · exact Or.inl hlt'
      · exact Or.inr hlt'
  obtain ⟨S, hS, hcorr⟩ := Strat.exists_of_refuter val R
    (fun v => (le_abs_self _).trans (hrange v)) (refuter k) hK
  exact ⟨S, hS ▸ refuter_height k, hcorr⟩

/-- `two_dim_strategy` for the demand values `-R, …, R` of the library. -/
theorem two_dim_strategy_intVal (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_strategy R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

/-- The same strategy under the preprint's convention (labels constrained also at maximum
surplus zero): that convention is stronger, so fewer branches qualify. -/
theorem two_dim_strategy_intVal_nonneg (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 4 * k + 7 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_strategy_intVal R k hR
  refine ⟨S, hS, fun H x hx => h H x ?_⟩
  obtain ⟨Q, -, hQ⟩ := Strat.exists_query_bound S
  exact Strat.Reaches.mono_of_forall hQ (fun p z _ hc => hc.pos) hx


end SPLP
