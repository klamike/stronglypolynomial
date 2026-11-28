import Mathlib
import SPLP.HybridDoubling
import SPLP.WalkFrom

/-!
# The hybrid: a cheap walk first, then doubling

A statement in the **abstract query model** (`SPLP/Strategy.lean`), continuing
`SPLP/HybridSearch.lean` and `SPLP/HybridDoubling.lean`. Nothing is said about the cost of a
label, of a verification or of the market step inside the searches.

`walkStrat n p` is the half-step walk of `SPLP/WalkFrom.lean` as a strategy: `n` label
queries, each followed by a move of every price by `1/2` in the direction of its label.

`hybrid ok p⁰ B₀ K` runs, in this order, stopping at the first result accepted by the
verifier `ok`:

* stage `0`: the walk from `p⁰` with exactly `2 B₀` queries;
* stage `k + 1`, for `k = 0, …, K`: the search from the prediction `p⁰` with radius `2^k`
  (`hybridSearch`).

A result `some (j, x)` means that stage `j` returned `x` and `ok x` holds; by the definition
of `Strat.attempts` the verifier was evaluated `j + 1` times.

## What is proved

* `walkStrat_reaches`, `walkStrat_height`, `walkStrat_trace_length`, `walkStrat_meets`: a
  branch of the walk strategy is a run `halfRun z p` of the walk; it asks exactly `n` queries;
  with `n = 2B`, integral surpluses at the start that are at most `B` and weakly consistent
  answers, its result meets every demand (`walkFrom_meets`).
* `hybrid_height`, `hybrid_robust`: whatever the prediction, the verifier and the answers,
  every branch asks at most `2 B₀ + ∑_{k ≤ K} Q(N, 2^k)` label vectors, which for
  `K = ⌈log₂ R⌉`, `R ≥ 1`, is at most `2 B₀ + (⌈log₂ R⌉ + 1) · Q(N, 2R)`.
* `hybrid_walk_stops`: if every surplus of `H` at `p⁰` is at most `B₀` and the verifier is
  complete for `H`, then on every branch with weakly consistent answers the hybrid returns
  `some (0, x)`: it stops after the walk, with exactly `2 B₀` label queries and one
  verification.
* `hybrid_correct`: if every surplus of `H` at `p⁰` is at most `E`, `1 ≤ E`, `⌈log₂ E⌉ ≤ K`
  and the verifier is complete for `H`, then on every branch with weakly consistent answers
  the hybrid returns `some (j, x)` with `ok x`, `j ≤ ⌈log₂ E⌉ + 1` (at most `⌈log₂ E⌉ + 2`
  verifications) and at most `2 B₀ + ∑_{k ≤ ⌈log₂ E⌉} Q(N, 2^k)
  ≤ 2 B₀ + (⌈log₂ E⌉ + 1) · Q(N, 2E)` label queries.
* `hybrid_sound`: every returned point passes the verifier.

The bound is a sum, not a minimum: the walk's `2 B₀` queries are paid also when the walk
fails. Not proved: any lower bound for the hybrid.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### The walk as a strategy -/

/-- The half-step walk with `n` label queries from `p`. -/
noncomputable def walkStrat : ℕ → (ι → ℝ) → Strat ι (ι → ℝ)
  | 0, p => .done p
  | n + 1, p => .ask p (fun z => walkStrat n (descentStep (1 / 2) p z))

/-- Prepend a first label to a sequence of labels. -/
def consLabel (z₀ : ι → Bool) (z : ℕ → ι → Bool) : ℕ → ι → Bool
  | 0 => z₀
  | m + 1 => z m

theorem halfRun_consLabel (z₀ : ι → Bool) (z : ℕ → ι → Bool) (p : ι → ℝ) (m : ℕ) :
    halfRun (consLabel z₀ z) p (m + 1) = halfRun z (descentStep (1 / 2) p z₀) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show descentStep (1 / 2) (halfRun (consLabel z₀ z) p (m + 1)) (z m)
      = descentStep (1 / 2) (halfRun z (descentStep (1 / 2) p z₀) m) (z m)
    rw [ih]

/-- A branch of the walk strategy is a run of the walk: there is a sequence of labels `z`
such that the result is `halfRun z p n` and the answer to query `m < n`, asked at
`halfRun z p m`, was `z m`. -/
theorem walkStrat_reaches {ok : (ι → ℝ) → (ι → Bool) → Prop} {n : ℕ} {p x : ι → ℝ}
    (h : (walkStrat n p).Reaches ok x) :
    ∃ z : ℕ → ι → Bool, x = halfRun z p n ∧ ∀ m, m < n → ok (halfRun z p m) (z m) := by
  induction n generalizing p with
  | zero =>
    cases h
    exact ⟨fun _ _ => true, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    cases h with
    | @ask _ _ z₀ _ hok rest =>
      obtain ⟨z, hx, hz⟩ := ih rest
      refine ⟨consLabel z₀ z, ?_, ?_⟩
      · rw [halfRun_consLabel]
        exact hx
      · intro m hm
        cases m with
        | zero => exact hok
        | succ m =>
          rw [halfRun_consLabel]
          exact hz m (by omega)

theorem walkStrat_trace_length {n : ℕ} {p x : ι → ℝ} {tr : List ((ι → ℝ) × (ι → Bool))}
    (h : (walkStrat n p).Trace tr x) : tr.length = n := by
  induction n generalizing p tr with
  | zero =>
    obtain ⟨rfl, -⟩ := Strat.trace_done_iff.1 h
    rfl
  | succ n ih =>
    obtain ⟨z, tr', rfl, h'⟩ := Strat.trace_ask_iff.1 h
    simp [ih h']

theorem walkStrat_height [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℝ) :
    (walkStrat n p).height = n := by
  obtain ⟨tr, a, ht, hl⟩ := Strat.exists_trace_height (walkStrat n p)
  rw [← hl, walkStrat_trace_length ht]

/-- **The walk strategy with budget `2B`.** If all surpluses of `H` at `p` are integers and at
most `B`, then on every branch of `walkStrat (2B) p` whose answers agree with `H` wherever
its maximum surplus is positive the result meets every demand of `H`. -/
theorem walkStrat_meets {val : V → ℝ} {H : Hyp ι V} (p : ι → ℝ) (hint : H.IntAt val p) (B : ℕ)
    (hB : ∀ s ∈ H.S, H.surplus val p s ≤ B) {x : ι → ℝ}
    (h : (walkStrat (2 * B) p).Reaches (fun y z => H.ConsistentAtPos val y z) x) :
    ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨z, rfl, hz⟩ := walkStrat_reaches h
  intro s hs
  have := walkFrom_meets z p hint B hB hz s hs
  simp only [Hyp.surplus] at this
  linarith

/-! ### The hybrid -/

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The stages of the hybrid: the walk with `2 B₀` queries, then the searches with radii
`1, 2, 4, …`. -/
noncomputable def hybridStage (p : ι → ℤ) (B₀ : ℕ) : ℕ → Strat ι (ι → ℝ)
  | 0 => walkStrat (2 * B₀) (toReal p)
  | k + 1 => hybridSearch p (2 ^ k)

/-- **The hybrid.** The walk from the prediction with `2 B₀` queries, then the searches from
the prediction with radii `2^0, …, 2^K`; stop at the first result accepted by the verifier. -/
noncomputable def hybrid (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) (B₀ K : ℕ) :
    Strat ι (Option (ℕ × (ι → ℝ))) :=
  Strat.attempts ok (hybridStage p B₀) (K + 2) 0

theorem sum_hybridStage_height_le (p : ι → ℤ) (B₀ m : ℕ) :
    ∑ i ∈ Ico 0 (m + 2), (hybridStage p B₀ i).height
      ≤ 2 * B₀ + ∑ k ∈ range (m + 1), hybridQ ι (2 ^ k) := by
  rw [← Finset.range_eq_Ico, Finset.sum_range_succ', add_comm]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun k _ => hybridSearch_height p (2 ^ k))
  exact (walkStrat_height _ _).le

/-- **Robustness, general `K`.** Whatever the prediction, the verifier and the answers, every
branch of the hybrid asks at most `2 B₀ + ∑_{k ≤ K} Q(N, 2^k) ≤ 2 B₀ + (K + 1) · Q(N, 2^K)`
label vectors. -/
theorem hybrid_height (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) (B₀ K : ℕ) :
    (hybrid ok p B₀ K).height ≤ 2 * B₀ + ∑ k ∈ range (K + 1), hybridQ ι (2 ^ k) ∧
    2 * B₀ + ∑ k ∈ range (K + 1), hybridQ ι (2 ^ k)
      ≤ 2 * B₀ + (K + 1) * hybridQ ι (2 ^ K) := by
  refine ⟨?_, Nat.add_le_add_left (sum_hybridQ_le K) _⟩
  have h := Strat.attempts_height ok (hybridStage p B₀) (K + 2) 0
  rw [zero_add] at h
  exact h.trans (sum_hybridStage_height_le p B₀ K)

/-- **Robustness.** With searches up to radius `2^⌈log₂ R⌉`, `R ≥ 1`: whatever the prediction,
the verifier and the answers, every branch of the hybrid asks at most
`2 B₀ + (⌈log₂ R⌉ + 1) · Q(N, 2R)` label vectors. -/
theorem hybrid_robust (ok : (ι → ℝ) → Prop) [DecidablePred ok] (p : ι → ℤ) (B₀ : ℕ) {R : ℕ}
    (hR : 1 ≤ R) :
    (hybrid ok p B₀ (Nat.clog 2 R)).height
      ≤ 2 * B₀ + (Nat.clog 2 R + 1) * hybridQ ι (2 * R) :=
  (hybrid_height ok p B₀ _).1.trans (Nat.add_le_add_left (sum_hybridQ_clog_le hR) _)

/-- Every point returned by the hybrid passes the verifier, on every branch. -/
theorem hybrid_sound {ok : (ι → ℝ) → Prop} [DecidablePred ok] {p : ι → ℤ} {B₀ K j : ℕ}
    {tr : List ((ι → ℝ) × (ι → Bool))} {x : ι → ℝ}
    (h : (hybrid ok p B₀ K).Trace tr (some (j, x))) : ok x ∧ j ≤ K + 1 := by
  obtain ⟨hx, -, hj, -⟩ := Strat.attempts_sound h
  exact ⟨hx, by omega⟩

theorem intAt_toReal {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) : H.IntAt val (toReal p) :=
  H.intAt_of_int val _ hint (fun i => ⟨p i, rfl⟩)

/-- **A good prediction costs `2 B₀` queries and one verification.** Integer demand values,
an integral prediction `p⁰`, every surplus of `H` at `p⁰` at most `B₀`, a verifier complete
for `H`. On every branch whose answers agree with `H` wherever its maximum surplus is
positive, the hybrid returns `some (0, x)`: the result of the walk, accepted by the verifier,
after exactly `2 B₀` label queries. -/
theorem hybrid_walk_stops {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) {B₀ : ℕ} (K : ℕ) (hB : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ B₀)
    (ok : (ι → ℝ) → Prop) [DecidablePred ok]
    (hcomplete : ∀ x, (∀ s ∈ H.S, val (H.a s) ≤ sp x s) → ok x)
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × (ι → ℝ))}
    (ht : (hybrid ok p B₀ K).Trace tr res)
    (hcons : ∀ q ∈ tr, H.ConsistentAtPos val q.1 q.2) :
    ∃ x, res = some (0, x) ∧ ok x ∧ tr.length = 2 * B₀ := by
  have hm : ∀ x, (hybridStage p B₀ 0).Reaches (fun y z => H.ConsistentAtPos val y z) x →
      ok x :=
    fun x hx => hcomplete x (walkStrat_meets _ (intAt_toReal hint H p) B₀ hB hx)
  obtain ⟨j, x, rfl, hx, -, hj, -⟩ :=
    Strat.attempts_spec (good := fun y z => H.ConsistentAtPos val y z) ht hcons
      le_rfl (by omega) hm
  obtain rfl : j = 0 := by omega
  exact ⟨x, rfl, hx, walkStrat_trace_length (Strat.trace_of_attempts_first ht)⟩

/-- **The hybrid.** Integer demand values, an integral prediction `p⁰`, every surplus of `H`
at `p⁰` at most `E` with `E ≥ 1`, searches up to `K ≥ ⌈log₂ E⌉`, a verifier complete for `H`
and sound for `Acc`. On every branch whose answers agree with `H` wherever its maximum
surplus is positive, the hybrid returns `some (j, x)` with

* `ok x` and `Acc x`;
* `j ≤ ⌈log₂ E⌉ + 1`: at most `⌈log₂ E⌉ + 2` stages, each followed by one verification;
* at most `2 B₀ + ∑_{k ≤ ⌈log₂ E⌉} Q(N, 2^k) ≤ 2 B₀ + (⌈log₂ E⌉ + 1) · Q(N, 2E)` label
  queries on the branch, with `Q(N, E) = 2 r₀(E) (2N)^46`. -/
theorem hybrid_correct {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (p : ι → ℤ) (B₀ : ℕ) {E K : ℕ} (hE1 : 1 ≤ E)
    (hE : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ E)
    (hK : Nat.clog 2 E ≤ K) (ok Acc : (ι → ℝ) → Prop) [DecidablePred ok]
    (hsound : ∀ x, ok x → Acc x)
    (hcomplete : ∀ x, (∀ s ∈ H.S, val (H.a s) ≤ sp x s) → ok x)
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × (ι → ℝ))}
    (ht : (hybrid ok p B₀ K).Trace tr res)
    (hcons : ∀ q ∈ tr, H.ConsistentAtPos val q.1 q.2) :
    ∃ j x, res = some (j, x) ∧ ok x ∧ Acc x ∧ j ≤ Nat.clog 2 E + 1 ∧
      tr.length ≤ 2 * B₀ + ∑ k ∈ range (Nat.clog 2 E + 1), hybridQ ι (2 ^ k) ∧
      2 * B₀ + ∑ k ∈ range (Nat.clog 2 E + 1), hybridQ ι (2 ^ k)
        ≤ 2 * B₀ + (Nat.clog 2 E + 1) * hybridQ ι (2 * E) := by
  have hm : ∀ x, (hybridStage p B₀ (Nat.clog 2 E + 1)).Reaches
      (fun y z => H.ConsistentAtPos val y z) x → ok x := by
    intro x hx
    refine hcomplete x (hybridSearch_correct hint H p _ (fun s hs => ?_) x hx)
    have h2 : (E : ℝ) ≤ ((2 ^ Nat.clog 2 E : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) E
    exact (hE s hs).trans h2
  obtain ⟨j, x, rfl, hx, -, hj, hlen⟩ :=
    Strat.attempts_spec (good := fun y z => H.ConsistentAtPos val y z) ht hcons
      (Nat.zero_le _) (by omega) hm
  refine ⟨j, x, rfl, hx, hsound x hx, hj, ?_,
    Nat.add_le_add_left (sum_hybridQ_clog_le hE1) _⟩
  refine hlen.trans (le_trans ?_ (sum_hybridStage_height_le p B₀ (Nat.clog 2 E)))
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))

/-- **The assumptions of `hybrid_walk_stops` and `hybrid_correct` can hold.** For a hypothesis
tight at an integer point `a` within `E ≥ 1` of `p⁰`, with the exact verifier "`x` meets every
demand of `H`", the hybrid has a branch on which every answer follows the rule "`true` at `i`
iff `y_i < a_i`"; on every such branch it returns some `(j, x)` with `j ≤ ⌈log₂ E⌉ + 1` and
`x` meeting every demand, and `j = 0` if `E ≤ B₀`. -/
theorem hybrid_witness {val : V → ℝ} (hint : ∀ v, ∃ n : ℤ, val v = n) (H : Hyp ι V)
    (a p : ι → ℤ) (B₀ : ℕ) {E : ℕ} (hE1 : 1 ≤ E)
    (hH : ∀ s ∈ H.S, val (H.a s) = sgn s.2 * a s.1) (hp : ∀ i, |a i - p i| ≤ E)
    [DecidablePred fun x : ι → ℝ => ∀ s ∈ H.S, val (H.a s) ≤ sp x s] :
    (∃ res, (hybrid (fun x => ∀ s ∈ H.S, val (H.a s) ≤ sp x s) p B₀
      (Nat.clog 2 E)).Reaches (fun y z => z = fun i => decide (y i < a i)) res) ∧
    ∀ res, (hybrid (fun x => ∀ s ∈ H.S, val (H.a s) ≤ sp x s) p B₀
      (Nat.clog 2 E)).Reaches (fun y z => z = fun i => decide (y i < a i)) res →
      ∃ j x, res = some (j, x) ∧ j ≤ Nat.clog 2 E + 1 ∧ (E ≤ B₀ → j = 0) ∧
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  refine ⟨Strat.exists_reaches_of_rule _ _, fun res hres => ?_⟩
  obtain ⟨tr, ht, hrule⟩ := Strat.reaches_iff_trace.1 hres
  have hE := (hybridSearch_witness hint H a p E hH hp).1
  have hcons : ∀ q ∈ tr, H.ConsistentAtPos val q.1 q.2 :=
    fun q hq => by rw [hrule q hq]; exact consistentAtPos_tight H a hH q.1
  obtain ⟨j, x, rfl, hx, -, hj, -⟩ := hybrid_correct hint H p B₀ hE1 hE le_rfl _ _
    (fun _ h => h) (fun _ h => h) ht hcons
  refine ⟨j, x, rfl, hj, fun hEB => ?_, hx⟩
  have hB : ∀ s ∈ H.S, H.surplus val (toReal p) s ≤ B₀ := fun s hs =>
    (hE s hs).trans (by exact_mod_cast hEB)
  obtain ⟨x', hres', -, -⟩ := hybrid_walk_stops hint H p (Nat.clog 2 E) hB _ (fun _ h => h)
    ht hcons
  simpa using (congrArg (Option.map Prod.fst) hres')

end SPLP
