import Mathlib
import SPLP.RoundingStrict

/-!
# Rounding with exact labels: a lower bound for one phase

The family `hypA g d`, `hypB g d` of `SPLP/RoundingStrict.lean` (two coordinates, integer
demands in `[g, 2g)`, offsets `0 ≤ d < g`) with its label rules `oraA d`, `oraB d`, which are
consistent with their hypothesis at every real point and differ only on the line
`p 1 - p 0 = d`.

A deterministic adaptive rule is a function `ask` from the list of answers received so far to
the next query point, which may be any real point; `transcript ask O n` is the list of the
first `n` answers of the oracle `O`.

* `exists_blind`: if `2 ^ q ≤ g`, some offset `d` has its line avoided by the first `q`
  queries, so the rule sees the same answers from `oraA d` and from `oraB d`.
* `phase_lower_bound`: if `2 ^ q ≤ g`, then for every rule making `q` queries and returning a
  point there are a hypothesis with demands in `[g, 2g)` and an oracle consistent with it at
  every real point such that some surplus at the returned point is at least `g`. At the origin
  all surpluses of that hypothesis are below `2g`. So bringing the maximum surplus from below
  `2g` to below `g` takes more than `log₂ g` exact-label queries in the worst case, whatever
  the method.
* `round_phase_lower_bound`: in particular the returned point does not meet the demands
  rounded down to multiples of `g`. Solving the rounded problem, by any method with access to
  exact labels only, takes more than `log₂ g` queries, although the rounded demands of the
  family take the single value `g`.
* `label_lower_bound`: the same for a rule that returns a label vector for the rounded
  hypothesis at the origin, where both of its slots have surplus `g > 0`. One label for the
  rounded hypothesis at one grid point costs more than `log₂ g` exact queries in the worst
  case.

Not proved here: anything about randomized rules; anything about more than two coordinates
(the family embeds, but that is not formalized); and anything about the total number of
queries of a scheme with several phases. The bounds for different phases do not add up: the
answers of one phase can serve the next, and for this family about `log₂ g` queries solve the
whole problem (bisection on the offset; not formalized).
-/

namespace SPLP

namespace RoundingLower

open RoundingStrict

/-! ### Adaptive rules -/

/-- The answers received by the rule `ask` in its first `n` queries to the oracle `O`: the
rule chooses each query point from the answers so far. -/
def transcript (ask : List Ans → Pt) (O : Pt → Ans) : ℕ → List Ans
  | 0 => []
  | n + 1 => transcript ask O n ++ [O (ask (transcript ask O n))]

/-- Two oracles that agree on the queries made give the same transcript. -/
theorem transcript_congr (ask : List Ans → Pt) (O O' : Pt → Ans) (n : ℕ)
    (h : ∀ j < n, O (ask (transcript ask O j)) = O' (ask (transcript ask O j))) :
    transcript ask O n = transcript ask O' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    simp only [transcript]
    rw [← ih', h n (Nat.lt_succ_self n)]

/-- The answer of `oraA d` when `d` lies below the queried difference. -/
def ansLow : Ans := fun i => if i = 0 then true else false

/-- The answer of `oraA d` when `d` lies above the queried difference. -/
def ansHigh : Ans := fun i => if i = 0 then false else true

theorem oraA_low {d : ℤ} {p : Pt} (h : (d : ℝ) < p 1 - p 0) : oraA d p = ansLow := by
  have h0 : oraA d p 0 = ansLow 0 := by
    rw [oraA_zero]
    exact decide_eq_true h.le
  have h1 : oraA d p 1 = ansLow 1 := by
    rw [oraA_one]
    exact decide_eq_false (not_le.2 h)
  have key : ∀ i : Fin 2, oraA d p i = ansLow i := Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact funext key

theorem oraA_high {d : ℤ} {p : Pt} (h : p 1 - p 0 < (d : ℝ)) : oraA d p = ansHigh := by
  have h0 : oraA d p 0 = ansHigh 0 := by
    rw [oraA_zero]
    exact decide_eq_false (not_le.2 h)
  have h1 : oraA d p 1 = ansHigh 1 := by
    rw [oraA_one]
    exact decide_eq_true h.le
  have key : ∀ i : Fin 2, oraA d p i = ansHigh i := Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact funext key

/-- The halving invariant: after `n` queries there is an interval `[lo, hi)` of offsets, of
size at least `(g + 1) / 2 ^ n - 1`, on which the transcript against `oraA d` does not depend
on `d` and no query has hit the line of `d`. -/
theorem exists_interval (ask : List Ans → Pt) (g : ℤ) (hg : 0 ≤ g) (n : ℕ) :
    ∃ lo hi : ℤ, 0 ≤ lo ∧ hi ≤ g ∧ lo ≤ hi ∧ g + 1 ≤ (hi - lo + 1) * 2 ^ n ∧
      ∃ L : List Ans, ∀ d : ℤ, lo ≤ d → d < hi →
        transcript ask (oraA d) n = L ∧
        ∀ j < n, (ask (transcript ask (oraA d) j)) 1 - (ask (transcript ask (oraA d) j)) 0
          ≠ (d : ℝ) := by
  induction n with
  | zero =>
    exact ⟨0, g, le_refl 0, le_refl g, hg, by simp, [], fun d _ _ =>
      ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  | succ n ih =>
    obtain ⟨lo, hi, hlo, hhi, hle, hsize, L, hL⟩ := ih
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ask L) 1 - (ask L) 0 := ⟨_, rfl⟩
    have hcf : ⌈δ⌉ ≤ ⌊δ⌋ + 1 := Int.ceil_le_floor_add_one δ
    have hfc : ⌊δ⌋ ≤ ⌈δ⌉ := Int.floor_le_ceil δ
    have hpow : (0 : ℤ) < 2 ^ n := by positivity
    by_cases hcase : hi - lo + 1 ≤ 2 * (min hi ⌈δ⌉ - lo + 1)
    · -- keep the offsets below the queried difference
      refine ⟨lo, min hi ⌈δ⌉, hlo, (min_le_left _ _).trans hhi, by omega, ?_,
        L ++ [ansLow], fun d hd1 hd2 => ?_⟩
      · have h1 : (hi - lo + 1) * 2 ^ n ≤ (2 * (min hi ⌈δ⌉ - lo + 1)) * 2 ^ n :=
          mul_le_mul_of_nonneg_right hcase hpow.le
        rw [pow_succ]
        linarith
      · have hd3 : d < hi := lt_of_lt_of_le hd2 (min_le_left _ _)
        have hd4 : (d : ℝ) < (ask L) 1 - (ask L) 0 := by
          rw [← hδ]
          exact Int.lt_ceil.1 (lt_of_lt_of_le hd2 (min_le_right _ _))
        obtain ⟨hT, hne⟩ := hL d hd1 hd3
        refine ⟨?_, fun j hj => ?_⟩
        · simp only [transcript]
          rw [hT, oraA_low hd4]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
          · exact hne j hj'
          · rw [hT]
            exact hd4.ne'
    · -- keep the offsets above the queried difference
      refine ⟨max lo (⌊δ⌋ + 1), hi, hlo.trans (le_max_left _ _), hhi, by omega, ?_,
        L ++ [ansHigh], fun d hd1 hd2 => ?_⟩
      · have h0 : hi - lo + 1 ≤ 2 * (hi - max lo (⌊δ⌋ + 1) + 1) := by omega
        have h1 : (hi - lo + 1) * 2 ^ n ≤ (2 * (hi - max lo (⌊δ⌋ + 1) + 1)) * 2 ^ n :=
          mul_le_mul_of_nonneg_right h0 hpow.le
        rw [pow_succ]
        linarith
      · have hd3 : lo ≤ d := (le_max_left _ _).trans hd1
        have hd4 : (ask L) 1 - (ask L) 0 < (d : ℝ) := by
          rw [← hδ]
          exact Int.floor_lt.1 (by
            have := (le_max_right lo (⌊δ⌋ + 1)).trans hd1
            omega)
        obtain ⟨hT, hne⟩ := hL d hd3 hd2
        refine ⟨?_, fun j hj => ?_⟩
        · simp only [transcript]
          rw [hT, oraA_high hd4]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
          · exact hne j hj'
          · rw [hT]
            exact hd4.ne

/-- **A blind offset.** If `2 ^ q ≤ g`, every rule leaves an offset `0 ≤ d < g` whose line it
does not query in its first `q` queries to `oraA d`; its transcripts against `oraA d` and
`oraB d` then agree. -/
theorem exists_blind (ask : List Ans → Pt) (g : ℤ) (q : ℕ) (hq : (2 : ℤ) ^ q ≤ g) :
    ∃ d : ℤ, 0 ≤ d ∧ d < g ∧ transcript ask (oraA d) q = transcript ask (oraB d) q := by
  have hpow : (0 : ℤ) < 2 ^ q := by positivity
  obtain ⟨lo, hi, hlo, hhi, hle, hsize, L, hL⟩ := exists_interval ask g (by omega) q
  have hlt : lo < hi := by
    by_contra hcon
    have h1 : hi - lo + 1 ≤ 1 := by omega
    have h2 : (hi - lo + 1) * 2 ^ q ≤ 1 * 2 ^ q := mul_le_mul_of_nonneg_right h1 hpow.le
    linarith
  refine ⟨lo, hlo, by omega, ?_⟩
  obtain ⟨-, hne⟩ := hL lo (le_refl lo) hlt
  exact transcript_congr ask _ _ q (fun j hj => oraA_eq_oraB (hne j hj))

/-- **Lower bound for one phase.** Let `2 ^ q ≤ g`. For every deterministic rule that makes
`q` label queries at real points of its choice (`ask`) and then returns a point (`out`), there
are a hypothesis `H` on two coordinates with integer demands in `[g, 2g)` and a label rule `O`,
consistent with `H` at every real point, such that some surplus of `H` at the returned point is
at least `g`. -/
theorem phase_lower_bound (g : ℤ) (q : ℕ) (hq : (2 : ℤ) ^ q ≤ g)
    (ask : List Ans → Pt) (out : List Ans → Pt) :
    ∃ (H : Hyp (Fin 2) ℤ) (O : Pt → Ans),
      (∀ s ∈ H.S, g ≤ H.a s ∧ H.a s < 2 * g) ∧
      (∀ p, H.ConsistentAt ival p (O p)) ∧
      ∃ s ∈ H.S, (g : ℝ) ≤ H.surplus ival (out (transcript ask O q)) s := by
  obtain ⟨d, hd0, hdg, hT⟩ := exists_blind ask g q hq
  by_cases hx : (out (transcript ask (oraA d) q)) 0 ≤ 0
  · refine ⟨hypA g d, oraA d, fun s _ => ?_, oraA_consistent g d,
      (0, true), mem_hypA.2 (Or.inl rfl), ?_⟩
    · simp only [hypA]
      split_ifs <;> constructor <;> omega
    · rw [hypA_surplus_zero]
      linarith
  · refine ⟨hypB g d, oraB d, fun s _ => ?_, oraB_consistent g d,
      (0, false), mem_hypB.2 (Or.inl rfl), ?_⟩
    · simp only [hypB]
      split_ifs <;> constructor <;> omega
    · rw [← hT]
      have hd : (0 : ℝ) ≤ d := by exact_mod_cast hd0
      rw [hypB_surplus_zero]
      linarith [not_le.1 hx]

/-- **Lower bound for solving the rounded problem.** Let `2 ^ q ≤ g`. For every deterministic
rule that makes `q` label queries at real points of its choice and then returns a point, there
are a hypothesis `H` on two coordinates with integer demands in `[g, 2g)` and a label rule `O`,
consistent with `H` at every real point, such that the returned point does not meet the
demands of `H` rounded down to multiples of `g`. -/
theorem round_phase_lower_bound (g : ℤ) (q : ℕ) (hq : (2 : ℤ) ^ q ≤ g)
    (ask : List Ans → Pt) (out : List Ans → Pt) :
    ∃ (H : Hyp (Fin 2) ℤ) (O : Pt → Ans),
      (∀ s ∈ H.S, g ≤ H.a s ∧ H.a s < 2 * g) ∧
      (∀ p, H.ConsistentAt ival p (O p)) ∧
      ∃ s ∈ H.S, 0 < (H.floorTo g).surplus ival (out (transcript ask O q)) s := by
  have hpow : (0 : ℤ) < 2 ^ q := by positivity
  have hg : 0 < g := by omega
  obtain ⟨H, O, h1, h2, s, hs, h3⟩ := phase_lower_bound g q hq ask out
  refine ⟨H, O, h1, h2, ?_⟩
  by_contra hcon
  have hmeet : ∀ u ∈ H.S, (H.floorTo g).surplus ival (out (transcript ask O q)) u ≤ 0 :=
    fun u hu => not_lt.1 (fun hlt => hcon ⟨u, hu, hlt⟩)
  exact absurd (H.surplus_lt_of_floorTo_meets hg hmeet s hs) (not_lt.2 h3)

/-- **Lower bound for one label of the rounded hypothesis.** Let `2 ^ q ≤ g`. For every
deterministic rule that makes `q` label queries at real points of its choice and then returns
a label vector, there are a hypothesis `H` on two coordinates with integer demands in
`[g, 2g)` and a label rule `O`, consistent with `H` at every real point, such that every slot
of the rounded hypothesis has surplus `g` at the origin and the returned label vector is not
consistent with the rounded hypothesis there, even in the weak convention. -/
theorem label_lower_bound (g : ℤ) (q : ℕ) (hq : (2 : ℤ) ^ q ≤ g)
    (ask : List Ans → Pt) (out : List Ans → Ans) :
    ∃ (H : Hyp (Fin 2) ℤ) (O : Pt → Ans),
      (∀ s ∈ H.S, g ≤ H.a s ∧ H.a s < 2 * g) ∧
      (∀ p, H.ConsistentAt ival p (O p)) ∧
      (∀ s, (H.floorTo g).surplus ival (fun _ => 0) s = g) ∧
      ¬ (H.floorTo g).ConsistentAtPos ival (fun _ => 0) (out (transcript ask O q)) := by
  have hpow : (0 : ℤ) < 2 ^ q := by positivity
  have hg : 0 < g := by omega
  obtain ⟨d, hd0, hdg, hT⟩ := exists_blind ask g q hq
  by_cases hz : out (transcript ask (oraA d) q) 0 = true
  · refine ⟨hypB g d, oraB d, fun s _ => ?_, oraB_consistent g d,
      floorTo_hypB_surplus hg hd0 hdg, fun h => ?_⟩
    · simp only [hypB]
      split_ifs <;> constructor <;> omega
    · have h2 := floorTo_hypB_label hg hd0 hdg h 0
      rw [← hT, hz] at h2
      exact absurd h2 (by decide)
  · refine ⟨hypA g d, oraA d, fun s _ => ?_, oraA_consistent g d,
      floorTo_hypA_surplus hg hd0 hdg, fun h => ?_⟩
    · simp only [hypA]
      split_ifs <;> constructor <;> omega
    · exact hz (floorTo_hypA_label hg hd0 hdg h 0)

end RoundingLower

end SPLP
