import Mathlib
import SPLP.TwoDimGap
import SPLP.TwoDimStrong
import SPLP.PlanarLog

/-!
# Two coordinates: an explicit strategy with `2k + 3` queries for demands in `[-2^k, 2^k]`

`SPLP/TwoDim.lean` refutes every infeasible hypothesis on two coordinates with `4k + 7`
queries: a bisection in the rotated coordinates `x₀ + x₁`, `x₀ - x₁`, then two bisections of
full length along the unit gap so found. `SPLP/NormalizedHalving.lean` has `3k + 9` by halving
over a covering family. Here the first phase is the same bisection and the second phase is a
single bisection, whose length is one less than the logarithm of the side of the rectangle
that phase 1 did not shrink. The two phases together ask at most `2k + 3` queries. The lower
bound of `SPLP/PlanarLog.lean` is `2k + 1` for `R = 2^k`, `k ≥ 1`; `two_dim_window_pow_two`
states the two bounds together.

Notation: `l₀ = d (0, +)`, `b₀ = d (0, -)`, `l₁ = d (1, +)`, `b₁ = d (1, -)`.

What makes one bisection enough is `TwoDim.rot_step_strong`: an answer does not only compare
the query with an end of the hypothesis, it also says on which side of the query point the
hypothesis lies. The strategy remembers, for each side of its rectangle
`(lu, lu + 2^nu) × (lv, lv + 2^nv)` of sums and differences, the other coordinate of the query
that produced that side (`δ₁, δ₂` for the two sides in the sum, `σ₁, σ₂` for the two sides in
the difference). The invariant consists of

* the four recorded answers `SideLo`, `SideHi`, `DiffLo`, `DiffHi`;
* `Corners`: of two adjacent sides, the later one was produced strictly inside the earlier;
* `Last`: the last query was asked at the centre of the current rectangle.

When the interval of the sum has length one (`TwoDim.gapS_first`, `TwoDim.gapS_second`), the
two recorded answers at its ends leave one of two cases, decided by `δ₁ ≤ δ₂`: either
`l₁ - b₀ ≤ lu < l₀ - b₁` and `l₀ - b₀` lies in an open interval of length `2^(nv-1)`, or the
mirror image with `l₁ - b₁`. In the first case coordinate 0 dominates along the antidiagonal
through the gap and its label bisects on `l₀ - b₀`; in the second coordinate 1 does. The case
of the difference is symmetric (`TwoDim.gapD_first`, `TwoDim.gapD_second`).

Main statements: `TwoDim.fast_no_reach`, `TwoDim.fast_height`, `TwoDim.fast_init`,
`TwoDim.fastRefuter_no_reach`, `TwoDim.fastRefuter_height`, `two_dim_fast_strategy`,
`two_dim_fast_strategy_intVal`, `two_dim_fast_strategy_intVal_nonneg`,
`two_dim_window_pow_two`.
-/

namespace SPLP

open Finset

namespace TwoDim

/-! ### The strategy -/

/-- The strategy. The state is the rectangle `(lu, lu + 2 ^ nu) × (lv, lv + 2 ^ nv)` of sums
and differences and, for each of its four sides, the other coordinate of the query that
produced it. While both intervals are longer than one, ask at the centre: equal labels halve
the interval of the sum, different labels that of the difference. When the interval of the sum
has length one, run a single bisection of length `nv - 1` along the gap, on the label of
coordinate 0 or of coordinate 1 according to the recorded coordinates; when the interval of
the difference has length one, the same with length `nu - 1`. -/
noncomputable def fast : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Strat (Fin 2) Unit
  | 0, nv, lu, lv, δ₁, δ₂, _, _ =>
    if δ₁ ≤ δ₂ then bis1 (qUb lu) 0 (.done ()) (nv - 1) (lu + max δ₁ (lv + 1))
    else bis1 (qUa lu) 1 (.done ()) (nv - 1) (lu - min δ₁ (lv + 2 ^ nv - 1))
  | nu + 1, 0, lu, lv, _, _, σ₁, σ₂ =>
    if σ₁ ≤ σ₂ then bis1 (qVb lv) 0 (.done ()) nu (max σ₁ (lu + 1) + lv)
    else bis1 (qVa lv) 1 (.done ()) nu (max σ₂ (lu + 1) - (lv + 1))
  | nu + 1, nv + 1, lu, lv, δ₁, δ₂, σ₁, σ₂ =>
    .ask (pt ((((lu + 2 ^ nu : ℤ) : ℝ) + ((lv + 2 ^ nv : ℤ) : ℝ)) / 2)
        ((((lu + 2 ^ nu : ℤ) : ℝ) - ((lv + 2 ^ nv : ℤ) : ℝ)) / 2))
      (fun z =>
        if z 0 = z 1 then
          (if z 0 then fast nu (nv + 1) (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₂ σ₁ σ₂
            else fast nu (nv + 1) lu lv δ₁ (lv + 2 ^ nv) σ₁ σ₂)
        else
          (if z 0 then fast (nu + 1) nv lu (lv + 2 ^ nv) δ₁ δ₂ (lu + 2 ^ nu) σ₂
            else fast (nu + 1) nv lu lv δ₁ δ₂ σ₁ (lu + 2 ^ nu)))
termination_by nu nv => nu + nv

theorem bis1_done_height (q : ℤ → Fin 2 → ℝ) (j : Fin 2) (n : ℕ) (lo : ℤ) :
    (bis1 q j (.done ()) n lo).height ≤ n := by
  have := bis1_height q j (.done ()) n lo
  simpa [Strat.height] using this

/-- The strategy asks at most `nu + nv - 1` queries on every branch. -/
theorem fast_height :
    ∀ m nu nv lu lv δ₁ δ₂ σ₁ σ₂, nu + nv = m →
      (fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).height ≤ nu + nv - 1 := by
  intro m
  induction m with
  | zero =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ hm
    obtain rfl : nu = 0 := by omega
    rw [fast]
    split_ifs
    · exact (bis1_done_height _ _ _ _).trans (by omega)
    · exact (bis1_done_height _ _ _ _).trans (by omega)
  | succ m ih =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ hm
    cases nu with
    | zero =>
      rw [fast]
      split_ifs
      · exact (bis1_done_height _ _ _ _).trans (by omega)
      · exact (bis1_done_height _ _ _ _).trans (by omega)
    | succ nu =>
      cases nv with
      | zero =>
        rw [fast]
        split_ifs
        · exact (bis1_done_height _ _ _ _).trans (by omega)
        · exact (bis1_done_height _ _ _ _).trans (by omega)
      | succ nv =>
        rw [fast]
        refine (Strat.height_ask_le (m := nu + nv) fun z => ?_).trans (by omega)
        split_ifs
        · exact (ih _ _ _ _ _ _ _ _ (by omega)).trans (by omega)
        · exact (ih _ _ _ _ _ _ _ _ (by omega)).trans (by omega)
        · exact (ih _ _ _ _ _ _ _ _ (by omega)).trans (by omega)
        · exact (ih _ _ _ _ _ _ _ _ (by omega)).trans (by omega)

/-! ### No branch agrees with an infeasible hypothesis -/

/-- **The invariant refutes.** If the four recorded answers hold for an infeasible full
hypothesis `d` with integer demands, the sides are ordered as in `Corners` and the last query
was asked at the centre (`Last`), then no branch of `fast` agrees with `d` at every query. -/
theorem fast_no_reach (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) :
    ∀ m nu nv lu lv δ₁ δ₂ σ₁ σ₂ a, nu + nv = m →
      SideLo d lu δ₁ → SideHi d (lu + 2 ^ nu) δ₂ → DiffLo d lv σ₁ → DiffHi d (lv + 2 ^ nv) σ₂ →
      Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂ → Last nu nv lu lv δ₁ δ₂ σ₁ σ₂ →
      ¬ (fast nu nv lu lv δ₁ δ₂ σ₁ σ₂).Reaches (Cons d) a := by
  -- the two base cases
  have baseS : ∀ nv lu lv δ₁ δ₂ σ₁ σ₂ a,
      SideLo d lu δ₁ → SideHi d (lu + 2 ^ 0) δ₂ → DiffLo d lv σ₁ → DiffHi d (lv + 2 ^ nv) σ₂ →
      Corners lu (lu + 2 ^ 0) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂ → Last 0 nv lu lv δ₁ δ₂ σ₁ σ₂ →
      ¬ (fast 0 nv lu lv δ₁ δ₂ σ₁ σ₂).Reaches (Cons d) a := by
    intro nv lu lv δ₁ δ₂ σ₁ σ₂ a h1 h2 h3 h4 hc hl h
    simp only [pow_zero] at h2 hc
    obtain ⟨n, rfl, hl'⟩ : ∃ n, nv = n + 1 ∧ (δ₁ = lv + 2 ^ n ∨ δ₂ = lv + 2 ^ n) := by
      rcases hl with hl | ⟨n, hn, -⟩
      · exact hl
      · omega
    have hv0 : (0 : ℤ) < 2 ^ n := by positivity
    have hpv : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [fast] at h
    simp only [Nat.add_sub_cancel] at h
    split_ifs at h with hle
    · obtain ⟨hB, hA, hlo, hhi⟩ := gapS_first d lu lv (lv + 2 ^ (n + 1)) (lv + 2 ^ n) (2 ^ n)
        δ₁ δ₂ σ₁ σ₂ (by omega) (by omega) h1 h2 h3 h4 hc hl' hle
      exact gapS_first_no_reach d lu _ _ hB hA (by omega) hlo hhi a h
    · obtain ⟨hA, hB, hlo, hhi⟩ := gapS_second d lu lv (lv + 2 ^ (n + 1)) (lv + 2 ^ n) (2 ^ n)
        δ₁ δ₂ σ₁ σ₂ (by omega) (by omega) h1 h2 h3 h4 hc hl' (by omega)
      exact gapS_second_no_reach d lu _ _ hA hB (by omega) hlo hhi a h
  have baseD : ∀ nu lu lv δ₁ δ₂ σ₁ σ₂ a,
      SideLo d lu δ₁ → SideHi d (lu + 2 ^ (nu + 1)) δ₂ → DiffLo d lv σ₁ →
      DiffHi d (lv + 2 ^ 0) σ₂ →
      Corners lu (lu + 2 ^ (nu + 1)) lv (lv + 2 ^ 0) δ₁ δ₂ σ₁ σ₂ →
      Last (nu + 1) 0 lu lv δ₁ δ₂ σ₁ σ₂ →
      ¬ (fast (nu + 1) 0 lu lv δ₁ δ₂ σ₁ σ₂).Reaches (Cons d) a := by
    intro nu lu lv δ₁ δ₂ σ₁ σ₂ a h1 h2 h3 h4 hc hl h
    simp only [pow_zero] at h4 hc
    have hl' : σ₁ = lu + 2 ^ nu ∨ σ₂ = lu + 2 ^ nu := by
      rcases hl with ⟨n, hn, -⟩ | ⟨n, hn, hl⟩
      · omega
      · obtain rfl : n = nu := by omega
        exact hl
    have hu0 : (0 : ℤ) < 2 ^ nu := by positivity
    have hpu : (2 : ℤ) ^ (nu + 1) = 2 ^ nu + 2 ^ nu := by ring
    rw [fast] at h
    split_ifs at h with hle
    · obtain ⟨hD, hC, hlo, hhi⟩ := gapD_first d lv lu (lu + 2 ^ (nu + 1)) (lu + 2 ^ nu) (2 ^ nu)
        δ₁ δ₂ σ₁ σ₂ (by omega) (by omega) h1 h2 h3 h4 hc hl' hle
      exact gapD_first_no_reach d lv _ _ hD hC (by omega) hlo hhi a h
    · obtain ⟨hC, hD, hlo, hhi⟩ := gapD_second d lv lu (lu + 2 ^ (nu + 1)) (lu + 2 ^ nu) (2 ^ nu)
        δ₁ δ₂ σ₁ σ₂ (by omega) (by omega) h1 h2 h3 h4 hc hl' (by omega)
      exact gapD_second_no_reach d lv _ _ hC hD (by omega) hlo hhi a h
  intro m
  induction m with
  | zero =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ a hm h1 h2 h3 h4 hc hl
    obtain rfl : nu = 0 := by omega
    exact baseS _ _ _ _ _ _ _ a h1 h2 h3 h4 hc hl
  | succ m ih =>
    intro nu nv lu lv δ₁ δ₂ σ₁ σ₂ a hm h1 h2 h3 h4 hc hl
    cases nu with
    | zero => exact baseS _ _ _ _ _ _ _ a h1 h2 h3 h4 hc hl
    | succ nu =>
      cases nv with
      | zero => exact baseD _ _ _ _ _ _ _ a h1 h2 h3 h4 hc hl
      | succ nv =>
        intro h
        rw [fast] at h
        have hpu : (2 : ℤ) ^ (nu + 1) = 2 ^ nu + 2 ^ nu := by ring
        have hpv : (2 : ℤ) ^ (nv + 1) = 2 ^ nv + 2 ^ nv := by ring
        have hu0 : (0 : ℤ) < 2 ^ nu := by positivity
        have hv0 : (0 : ℤ) < 2 ^ nv := by positivity
        cases h with
        | @ask x next z a hok rest =>
          have key := rot_step_strong d hinf (lu + 2 ^ nu) (lv + 2 ^ nv)
            (by simp only [pt_zero, pt_one]; ring) (by simp only [pt_zero, pt_one]; ring) hok
          obtain ⟨k1, k2, k3, k4⟩ := key
          unfold Corners at hc
          cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp only [hz0, hz1] at rest
          · -- labels `-`, `-`: the upper side of the sum moves to the centre
            refine ih nu (nv + 1) lu lv δ₁ (lv + 2 ^ nv) σ₁ σ₂ a (by omega) h1 (k2 hz0 hz1) h3 h4
              ?_ (Or.inl ⟨nv, rfl, Or.inr rfl⟩) rest
            unfold Corners
            omega
          · -- labels `-`, `+`: the upper side of the difference moves to the centre
            refine ih (nu + 1) nv lu lv δ₁ δ₂ σ₁ (lu + 2 ^ nu) a (by omega) h1 h2 h3 (k4 hz0 hz1)
              ?_ (Or.inr ⟨nu, rfl, Or.inr rfl⟩) rest
            unfold Corners
            omega
          · -- labels `+`, `-`: the lower side of the difference moves to the centre
            refine ih (nu + 1) nv lu (lv + 2 ^ nv) δ₁ δ₂ (lu + 2 ^ nu) σ₂ a (by omega) h1 h2
              (k3 hz0 hz1) ?_ ?_ (Or.inr ⟨nu, rfl, Or.inl rfl⟩) rest
            · rw [add_assoc, ← hpv]; exact h4
            · unfold Corners
              omega
          · -- labels `+`, `+`: the lower side of the sum moves to the centre
            refine ih nu (nv + 1) (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₂ σ₁ σ₂ a (by omega)
              (k1 hz0 hz1) ?_ h3 h4 ?_ (Or.inl ⟨nv, rfl, Or.inl rfl⟩) rest
            · rw [add_assoc, ← hpu]; exact h2
            · unfold Corners
              omega

/-! ### The refuting tree -/

/-- The refuting tree for demands at most `2 ^ k`: start from the rectangle
`(-2^(k+1), 2^(k+1))²` of sums and differences, all four sides recorded at the origin. -/
noncomputable def fastRefuter (k : ℕ) : Strat (Fin 2) Unit :=
  fast (k + 2) (k + 2) (-2 ^ (k + 1)) (-2 ^ (k + 1)) 0 0 0 0

/-- The refuting tree asks at most `2k + 3` queries on every branch. -/
theorem fastRefuter_height (k : ℕ) : (fastRefuter k).height ≤ 2 * k + 3 := by
  unfold fastRefuter
  exact (fast_height _ _ _ _ _ _ _ _ _ rfl).trans (by omega)

/-- **The invariant holds at the start.** For every infeasible full hypothesis with integer
demands at most `R ≤ 2 ^ k`, the four recorded answers, `Corners` and `Last` hold for the
rectangle `(-2^(k+1), 2^(k+1))²` with all sides recorded at the origin. In particular the
invariant of `fast_no_reach` is satisfiable. -/
theorem fast_init (R k : ℕ) (hR : R ≤ 2 ^ k) (d : Slot (Fin 2) → ℤ) (hd : ∀ s, d s ≤ R)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) :
    SideLo d (-2 ^ (k + 1)) 0 ∧ SideHi d (-2 ^ (k + 1) + 2 ^ (k + 2)) 0 ∧
      DiffLo d (-2 ^ (k + 1)) 0 ∧ DiffHi d (-2 ^ (k + 1) + 2 ^ (k + 2)) 0 ∧
      Corners (-2 ^ (k + 1)) (-2 ^ (k + 1) + 2 ^ (k + 2)) (-2 ^ (k + 1))
        (-2 ^ (k + 1) + 2 ^ (k + 2)) 0 0 0 0 ∧
      Last (k + 2) (k + 2) (-2 ^ (k + 1)) (-2 ^ (k + 1)) 0 0 0 0 := by
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp1 : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hp2 : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  have d1 := hd (0, true)
  have d2 := hd (0, false)
  have d3 := hd (1, true)
  have d4 := hd (1, false)
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ⟨k + 1, rfl, Or.inl (by ring)⟩⟩
  · unfold SideLo
    omega
  · unfold SideHi
    omega
  · unfold DiffLo
    omega
  · unfold DiffHi
    omega
  · unfold Corners
    omega

/-- **Every infeasible full hypothesis is refuted on every branch.** Integer demands at most
`R ≤ 2 ^ k` on all four slots, two of them contradicting each other on some coordinate: no
branch of `fastRefuter k` agrees with the hypothesis at every query. -/
theorem fastRefuter_no_reach (R k : ℕ) (hR : R ≤ 2 ^ k) (d : Slot (Fin 2) → ℤ)
    (hd : ∀ s, d s ≤ R)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) (a : Unit) :
    ¬ (fastRefuter k).Reaches (Cons d) a := by
  obtain ⟨h1, h2, h3, h4, hc, hl⟩ := fast_init R k hR d hd hinf
  unfold fastRefuter
  exact fast_no_reach d hinf _ _ _ _ _ _ _ _ _ a rfl h1 h2 h3 h4 hc hl

end TwoDim

open TwoDim in
/-- **Two coordinates in `2k + 3` queries.** Integer demands of absolute value at most
`R ≤ 2 ^ k` on two coordinates. There is a decision tree that asks at most `2k + 3` label
vectors on every branch and whose result meets every demand of every hypothesis that agrees
with all answers on the branch, where a label is constrained only at a slot of maximum
surplus and only when that maximum is positive. -/
theorem two_dim_fast_strategy {V : Type*} (R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ n : ℤ, val v = n) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  have hK : ∀ H : Hyp (Fin 2) V, ¬ H.Feasible val →
      ∀ a, ¬ (fastRefuter k).Reaches (fun p z => H.ConsistentAtPos val p z) a := by
    intro H hH a hreach
    obtain ⟨Q, hQ0, hQ⟩ := Strat.exists_query_bound (fastRefuter k)
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (R : ℝ) + 2 * Q < M :=
      ⟨⌈(R : ℝ) + 2 * Q⌉ + 1, by push_cast; linarith [Int.le_ceil ((R : ℝ) + 2 * Q)]⟩
    have hM0 : (0 : ℤ) < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    refine fastRefuter_no_reach R k hR (fill val H M) ?_ ?_ a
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
    (fun v => (le_abs_self _).trans (hrange v)) (fastRefuter k) hK
  exact ⟨S, hS ▸ fastRefuter_height k, hcorr⟩

/-- `two_dim_fast_strategy` for the demand values `-R, …, R` of the library: for `R ≤ 2 ^ k`
there is a decision tree of height at most `2k + 3` whose result meets every demand of every
hypothesis on two coordinates that agrees with all answers on its branch. -/
theorem two_dim_fast_strategy_intVal (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine two_dim_fast_strategy R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

/-- The same strategy under the preprint's convention (labels constrained also at maximum
surplus zero): that convention is stronger, so fewer branches qualify. -/
theorem two_dim_fast_strategy_intVal_nonneg (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_fast_strategy_intVal R k hR
  refine ⟨S, hS, fun H x hx => h H x ?_⟩
  obtain ⟨Q, -, hQ⟩ := Strat.exists_query_bound S
  exact Strat.Reaches.mono_of_forall hQ (fun p z _ hc => hc.pos) hx

/-- **Two coordinates, range a power of two: between `2k + 1` and `2k + 3` queries.** Integer
demands in `[-2^k, 2^k]` with `k ≥ 1`. Some decision tree of height at most `2k + 3` solves the
price problem (`two_dim_fast_strategy_intVal`), and no decision tree of height at most `2k`
does (`two_dim_lower_pow_two`). -/
theorem two_dim_window_pow_two (k : ℕ) (hk : 1 ≤ k) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s) ∧
    (∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s) :=
  ⟨two_dim_fast_strategy_intVal (2 ^ k) k le_rfl, fun S hS => two_dim_lower_pow_two k hk S hS⟩

end SPLP
