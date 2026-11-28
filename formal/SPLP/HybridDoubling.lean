import Mathlib
import SPLP.HybridBound

/-!
# Unknown error of the prediction: doubling with a verifier

A statement in the **abstract query model** (`SPLP/Strategy.lean`), continuing
`SPLP/HybridSearch.lean` and `SPLP/HybridBound.lean`. The radius `E` of the search from a prediction is not known. The
strategy `hybridDoubling ok p⁰ K` runs the attempts `hybridSearch p⁰ (2^k)` for
`k = 0, 1, …, K` and stops at the first attempt whose result passes a **verifier**
`ok : (ι → ℝ) → Prop`.

## What is assumed

The verifier is an assumption of the abstract model: a decidable predicate on price vectors.
Nothing is said about its cost. Two properties are used, each only where it is stated:

* *soundness*, `∀ x, ok x → Acc x` for whatever notion `Acc` of an acceptable answer the user
  has: the strategy only returns points with `ok`, so soundness is what makes the answer
  acceptable. A returned point need not meet the demands of the hypothesis unless `Acc` says
  so.
* *completeness*, `∀ x, (x meets every demand of H) → ok x`: this is what makes the attempt
  with a large enough radius stop.

In the intended application (not formalized here) `ok` is an exact check of an optimality
certificate. Nothing is said about the cost of a label or of the market step inside the
searches.

## What is proved

* `Strat.attempts`, `Strat.attempts_spec`, `Strat.attempts_height`, `Strat.attempts_sound`:
  the general "try in turn, stop at the first verified result" combinator. A result
  `some (j, x)` means that attempt `j` returned `x` and `ok x` holds; by the definition the
  verifier is evaluated once after each attempt that ran, so `j + 1 - k` times.
* `hybridDoubling_correct`: integer demand values, an integral prediction `p⁰`, every surplus
  of `H` at `p⁰` at most `E` with `1 ≤ E`, `⌈log₂ E⌉ ≤ K`, a complete verifier. On every
  branch whose answers agree with `H` wherever its maximum surplus is positive, the strategy
  returns `some (j, x)` with `ok x`, `j ≤ ⌈log₂ E⌉` (at most `⌈log₂ E⌉ + 1` attempts and
  verifications) and the number of label queries on the branch is at most
  `∑_{k ≤ ⌈log₂ E⌉} Q(N, 2^k) ≤ (⌈log₂ E⌉ + 1) · Q(N, 2E)`, where
  `Q(N, E) = hybridQ ι E = 2 r₀(E) (2N)^46` (closed form: `hybridQ_le`).
* `hybridDoubling_height`, `hybridDoubling_robust`: whatever the prediction, the hypothesis and
  the answers, every branch has at most `∑_{k ≤ K} Q(N, 2^k) ≤ (K + 1) · Q(N, 2^K)` label
  queries; with `K = ⌈log₂ R⌉`, `R ≥ 1`, at most `(⌈log₂ R⌉ + 1) · Q(N, 2R)`.
* `hybridDoubling_sound`: every returned point passes the verifier, on every branch.
* `hybridDoubling_witness`: the assumptions can hold together (a hypothesis tight at an
  integer point, the exact verifier, a rule answering every query).

`⌈log₂ E⌉` is `Nat.clog 2 E`.

Not proved: that the attempts with a radius below the error are rejected (they may succeed
earlier), and any lower bound.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### Attempts in turn with a verifier -/

namespace Strat

variable {ι α : Type*}

/-- Run the strategies `A k, A (k+1), …`, at most `n` of them. After each one evaluate the
verifier `ok` on its result and stop at the first accepted result, returning the index of the
attempt and the result; return `none` if all `n` results are rejected. -/
def attempts (ok : α → Prop) [DecidablePred ok] (A : ℕ → Strat ι α) :
    ℕ → ℕ → Strat ι (Option (ℕ × α))
  | 0, _ => .done none
  | n + 1, k =>
      (A k).bind (fun x => if ok x then .done (some (k, x)) else attempts ok A n (k + 1))

variable {ok : α → Prop} [DecidablePred ok] {A : ℕ → Strat ι α}

theorem trace_attempts_succ {n k : ℕ} {tr : List ((ι → ℝ) × (ι → Bool))}
    {res : Option (ℕ × α)} (h : Trace (attempts ok A (n + 1) k) tr res) :
    ∃ a t₁ t₂, Trace (A k) t₁ a ∧ tr = t₁ ++ t₂ ∧
      ((ok a ∧ t₂ = [] ∧ res = some (k, a)) ∨
        (¬ ok a ∧ Trace (attempts ok A n (k + 1)) t₂ res)) := by
  obtain ⟨a, t₁, t₂, h₁, h₂, rfl⟩ := (trace_bind_iff _ _ _ _).1 h
  refine ⟨a, t₁, t₂, h₁, rfl, ?_⟩
  by_cases hok : ok a
  · simp only [hok, ↓reduceIte] at h₂
    obtain ⟨rfl, rfl⟩ := trace_done_iff.1 h₂
    exact Or.inl ⟨hok, rfl, rfl⟩
  · simp only [hok, ↓reduceIte] at h₂
    exact Or.inr ⟨hok, h₂⟩

section Height

variable [Fintype ι] [DecidableEq ι]

/-- **Soundness and cost of a successful branch.** A result `some (j, x)` comes from attempt
`j` (so `x` is the result of a branch of `A j`), passes the verifier, and the branch asked at
most as many queries as the heights of the attempts `k, …, j` add up to. -/
theorem attempts_sound {n k j : ℕ} {tr : List ((ι → ℝ) × (ι → Bool))} {x : α}
    (h : Trace (attempts ok A n k) tr (some (j, x))) :
    ok x ∧ k ≤ j ∧ j < k + n ∧ tr.length ≤ ∑ i ∈ Ico k (j + 1), (A i).height := by
  induction n generalizing k tr with
  | zero =>
    obtain ⟨-, h'⟩ := trace_done_iff.1 h
    exact absurd h' (by simp)
  | succ n ih =>
    obtain ⟨a, t₁, t₂, h₁, rfl, ⟨hok, rfl, hres⟩ | ⟨-, h₂⟩⟩ := trace_attempts_succ h
    · obtain ⟨rfl, rfl⟩ : j = k ∧ x = a := by simpa using hres
      refine ⟨hok, le_rfl, by omega, ?_⟩
      simpa using h₁.length_le_height
    · obtain ⟨hx, hkj, hjn, hlen⟩ := ih h₂
      refine ⟨hx, by omega, by omega, ?_⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < j + 1), List.length_append]
      exact Nat.add_le_add h₁.length_le_height hlen

/-- If attempt `k` itself produced the result, the branch is a branch of `A k`. -/
theorem trace_of_attempts_first {n k : ℕ} {tr : List ((ι → ℝ) × (ι → Bool))} {x : α}
    (h : Trace (attempts ok A n k) tr (some (k, x))) : Trace (A k) tr x := by
  cases n with
  | zero =>
    obtain ⟨-, h'⟩ := trace_done_iff.1 h
    exact absurd h' (by simp)
  | succ n =>
    obtain ⟨a, t₁, t₂, h₁, rfl, ⟨-, rfl, hres⟩ | ⟨-, h₂⟩⟩ := trace_attempts_succ h
    · obtain rfl : x = a := by simpa using hres
      simpa using h₁
    · have := (attempts_sound h₂).2.1
      omega

/-- Every branch of `n` attempts from `k` asks at most as many queries as the heights of
these attempts add up to. -/
theorem attempts_length_le {n k : ℕ} {tr : List ((ι → ℝ) × (ι → Bool))}
    {res : Option (ℕ × α)} (h : Trace (attempts ok A n k) tr res) :
    tr.length ≤ ∑ i ∈ Ico k (k + n), (A i).height := by
  induction n generalizing k tr with
  | zero =>
    obtain ⟨rfl, -⟩ := trace_done_iff.1 h
    simp
  | succ n ih =>
    obtain ⟨a, t₁, t₂, h₁, rfl, ⟨-, rfl, -⟩ | ⟨-, h₂⟩⟩ := trace_attempts_succ h
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (n + 1))]
      simpa using Nat.le_add_right_of_le h₁.length_le_height
    · have := ih h₂
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (n + 1)), List.length_append]
      rw [show k + 1 + n = k + (n + 1) by omega] at this
      exact Nat.add_le_add h₁.length_le_height this

/-- **Robustness.** The height of `n` attempts from `k` is at most the sum of their
heights, whatever the verifier. -/
theorem attempts_height (ok : α → Prop) [DecidablePred ok] (A : ℕ → Strat ι α) (n k : ℕ) :
    (attempts ok A n k).height ≤ ∑ i ∈ Ico k (k + n), (A i).height :=
  height_le_of_trace _ _ (fun _ _ h => attempts_length_le h)

/-- **Attempts in turn.** Let `good` constrain the answers and let attempt `m`, with
`k ≤ m < k + n`, be *complete*: every result it reaches under `good` passes the verifier.
Then on every branch of `attempts ok A n k` with answers allowed by `good` the result is
`some (j, x)` with `ok x` and `k ≤ j ≤ m`, and the branch asks at most as many queries as the
heights of the attempts `k, …, j` add up to. -/
theorem attempts_spec {good : (ι → ℝ) → (ι → Bool) → Prop} {n k m : ℕ}
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × α)}
    (h : Trace (attempts ok A n k) tr res) (hgood : ∀ p ∈ tr, good p.1 p.2)
    (hkm : k ≤ m) (hmn : m < k + n) (hm : ∀ x, (A m).Reaches good x → ok x) :
    ∃ j x, res = some (j, x) ∧ ok x ∧ k ≤ j ∧ j ≤ m ∧
      tr.length ≤ ∑ i ∈ Ico k (j + 1), (A i).height := by
  have key : ∃ j x, res = some (j, x) ∧ j ≤ m := by
    induction n generalizing k tr with
    | zero => omega
    | succ n ih =>
      obtain ⟨a, t₁, t₂, h₁, rfl, ⟨-, rfl, hres⟩ | ⟨hnok, h₂⟩⟩ := trace_attempts_succ h
      · exact ⟨k, a, hres, hkm⟩
      · have hk : k ≠ m := by
          rintro rfl
          exact hnok (hm a (reaches_iff_trace.2
            ⟨t₁, h₁, fun p hp => hgood p (List.mem_append_left _ hp)⟩))
        exact ih h₂ (fun p hp => hgood p (List.mem_append_right _ hp)) (by omega) (by omega)
  obtain ⟨j, x, rfl, hjm⟩ := key
  obtain ⟨hx, hkj, -, hlen⟩ := attempts_sound h
  exact ⟨j, x, rfl, hx, hkj, hjm, hlen⟩

end Height

end Strat

/-! ### Doubling the radius -/

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The doubling strategy.** Attempts `k = 0, …, K`; attempt `k` is the search from the
prediction `p⁰` with radius `2^k`; stop at the first result accepted by the verifier. -/
noncomputable def hybridDoubling (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) (K : ℕ) :
    Strat ι (Option (ℕ × (ι → ℝ))) :=
  Strat.attempts ok (fun k => hybridSearch p (2 ^ k)) (K + 1) 0

omit [Nonempty ι] in
/-- `∑_{k ≤ m} Q(N, 2^k) ≤ (m + 1) · Q(N, 2^m)`. -/
theorem sum_hybridQ_le (m : ℕ) :
    ∑ k ∈ range (m + 1), hybridQ ι (2 ^ k) ≤ (m + 1) * hybridQ ι (2 ^ m) := by
  have h : ∀ k ∈ range (m + 1), hybridQ ι (2 ^ k) ≤ hybridQ ι (2 ^ m) := by
    intro k hk
    have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    exact hybridQ_mono (Nat.pow_le_pow_right (by norm_num) hk')
  simpa using Finset.sum_le_card_nsmul _ _ _ h

/-- For `E ≥ 1`, the first power of two that is at least `E` is at most `2E`. -/
theorem two_pow_clog_le {E : ℕ} (hE : 1 ≤ E) : 2 ^ Nat.clog 2 E ≤ 2 * E := by
  rcases Nat.lt_or_ge 1 E with h | h
  · have h1 : 2 ^ (Nat.clog 2 E - 1) < E := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hpos : 0 < Nat.clog 2 E := Nat.clog_pos (by norm_num) h
    have h2 : 2 ^ Nat.clog 2 E = 2 * 2 ^ (Nat.clog 2 E - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  · have hE1 : E = 1 := by omega
    subst hE1
    simp

omit [Nonempty ι] in
/-- `∑_{k ≤ ⌈log₂ E⌉} Q(N, 2^k) ≤ (⌈log₂ E⌉ + 1) · Q(N, 2E)` for `E ≥ 1`. -/
theorem sum_hybridQ_clog_le {E : ℕ} (hE : 1 ≤ E) :
    ∑ k ∈ range (Nat.clog 2 E + 1), hybridQ ι (2 ^ k)
      ≤ (Nat.clog 2 E + 1) * hybridQ ι (2 * E) :=
  (sum_hybridQ_le _).trans
    (Nat.mul_le_mul_left _ (hybridQ_mono (two_pow_clog_le hE)))

/-- **Robustness, general `K`.** Whatever the prediction, the verifier and the answers, every
branch of the doubling strategy asks at most `∑_{k ≤ K} Q(N, 2^k) ≤ (K + 1) · Q(N, 2^K)`
label vectors. -/
theorem hybridDoubling_height (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) (K : ℕ) :
    (hybridDoubling ok p K).height ≤ ∑ k ∈ range (K + 1), hybridQ ι (2 ^ k) ∧
    ∑ k ∈ range (K + 1), hybridQ ι (2 ^ k) ≤ (K + 1) * hybridQ ι (2 ^ K) := by
  refine ⟨?_, sum_hybridQ_le K⟩
  have h := Strat.attempts_height ok (fun k => hybridSearch p (2 ^ k)) (K + 1) 0
  rw [zero_add, ← Finset.range_eq_Ico] at h
  exact h.trans (Finset.sum_le_sum fun k _ => hybridSearch_height p (2 ^ k))

/-- **Robustness.** With attempts up to radius `2^⌈log₂ R⌉`, `R ≥ 1`: whatever the prediction,
the verifier and the answers, every branch asks at most `(⌈log₂ R⌉ + 1) · Q(N, 2R)` label
vectors. -/
theorem hybridDoubling_robust (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) {R : ℕ}
    (hR : 1 ≤ R) :
    (hybridDoubling ok p (Nat.clog 2 R)).height ≤ (Nat.clog 2 R + 1) * hybridQ ι (2 * R) :=
  (hybridDoubling_height ok p _).1.trans (sum_hybridQ_clog_le hR)

/-- Every point returned by the doubling strategy passes the verifier, on every branch. -/
theorem hybridDoubling_sound {ok : (ι → ℝ) → Prop} [DecidablePred ok] {p : ι → ℤ} {K j : ℕ}
    {tr : List ((ι → ℝ) × (ι → Bool))} {x : ι → ℝ}
    (h : (hybridDoubling ok p K).Trace tr (some (j, x))) : ok x ∧ j ≤ K := by
  obtain ⟨hx, -, hj, -⟩ := Strat.attempts_sound h
  exact ⟨hx, by omega⟩

/-- **Doubling with a verifier.** Integer demand values, an integral prediction `p⁰`, every
surplus of `H` at `p⁰` at most `E` with `E ≥ 1`, attempts up to `K ≥ ⌈log₂ E⌉`. Let the
verifier be complete for `H` (`ok x` whenever `x` meets every demand of `H`) and sound for
`Acc`. Then on every branch whose answers agree with `H` wherever its maximum surplus is
positive, the strategy returns `some (j, x)` with

* `ok x` and `Acc x`;
* `j ≤ ⌈log₂ E⌉`: at most `⌈log₂ E⌉ + 1` attempts, each followed by one verification;
* at most `∑_{k ≤ ⌈log₂ E⌉} Q(N, 2^k) ≤ (⌈log₂ E⌉ + 1) · Q(N, 2E)` label queries on the
  branch, with `Q(N, E) = 2 r₀(E) (2N)^46`. -/
theorem hybridDoubling_correct {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) {E K : ℕ} (hE1 : 1 ≤ E) (hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E)
    (hK : Nat.clog 2 E ≤ K) (ok Acc : (ι → ℝ) → Prop) [DecidablePred ok]
    (hsound : ∀ x, ok x → Acc x)
    (hcomplete : ∀ x, (∀ s ∈ H.S, val (H.a s) ≤ sp x s) → ok x)
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × (ι → ℝ))}
    (ht : (hybridDoubling ok p K).Trace tr res)
    (hcons : ∀ q ∈ tr, H.ConsistentAtPos val q.1 q.2) :
    ∃ j x, res = some (j, x) ∧ ok x ∧ Acc x ∧ j ≤ Nat.clog 2 E ∧
      tr.length ≤ ∑ k ∈ range (Nat.clog 2 E + 1), hybridQ ι (2 ^ k) ∧
      ∑ k ∈ range (Nat.clog 2 E + 1), hybridQ ι (2 ^ k)
        ≤ (Nat.clog 2 E + 1) * hybridQ ι (2 * E) := by
  have hm : ∀ x, (hybridSearch p (2 ^ Nat.clog 2 E)).Reaches
      (fun y z => H.ConsistentAtPos val y z) x → ok x := by
    intro x hx
    refine hcomplete x (hybridSearch_correct hint H p _ (fun s hs => ?_) x hx)
    have h2 : (E : ℝ) ≤ ((2 ^ Nat.clog 2 E : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) E
    exact (hE s hs).trans h2
  obtain ⟨j, x, rfl, hx, -, hj, hlen⟩ :=
    Strat.attempts_spec (good := fun y z => H.ConsistentAtPos val y z) ht hcons
      (Nat.zero_le _) (by omega) hm
  refine ⟨j, x, rfl, hx, hsound x hx, hj, ?_, sum_hybridQ_clog_le hE1⟩
  rw [Finset.range_eq_Ico]
  refine hlen.trans ((Finset.sum_le_sum fun k _ => hybridSearch_height p (2 ^ k)).trans ?_)
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))

/-- **The assumptions of `hybridDoubling_correct` can hold.** For a hypothesis tight at an
integer point `a` within `E ≥ 1` of `p⁰`, with the exact verifier "`x` meets every demand of
`H`" (sound and complete for that notion), the doubling strategy has a branch on which every
answer follows the rule "`true` at `i` iff `y_i < a_i`", and on every such branch it returns
some `(j, x)` with `j ≤ ⌈log₂ E⌉` and `x` meeting every demand. -/
theorem hybridDoubling_witness {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (a p : ι → ℤ) {E : ℕ} (hE1 : 1 ≤ E) (hH : ∀ s ∈ H.S, val (H.a s) = sgn s.2 * a s.1)
    (hp : ∀ i, |a i - p i| ≤ E)
    [DecidablePred fun x : ι → ℝ => ∀ s ∈ H.S, val (H.a s) ≤ sp x s] :
    (∃ res, (hybridDoubling (fun x => ∀ s ∈ H.S, val (H.a s) ≤ sp x s) p
      (Nat.clog 2 E)).Reaches (fun y z => z = fun i => decide (y i < a i)) res) ∧
    ∀ res, (hybridDoubling (fun x => ∀ s ∈ H.S, val (H.a s) ≤ sp x s) p
      (Nat.clog 2 E)).Reaches (fun y z => z = fun i => decide (y i < a i)) res →
      ∃ j x, res = some (j, x) ∧ j ≤ Nat.clog 2 E ∧ ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  refine ⟨Strat.exists_reaches_of_rule _ _, fun res hres => ?_⟩
  obtain ⟨tr, ht, hrule⟩ := Strat.reaches_iff_trace.1 hres
  obtain ⟨j, x, rfl, hx, -, hj, -⟩ := hybridDoubling_correct hint H p hE1
    (hybridSearch_witness hint H a p E hH hp).1 le_rfl _ _ (fun _ h => h) (fun _ h => h) ht
    (fun q hq => by rw [hrule q hq]; exact consistentAtPos_tight H a hH q.1)
  exact ⟨j, x, rfl, hj, hx⟩

end SPLP
