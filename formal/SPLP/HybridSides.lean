import Mathlib
import SPLP.HybridWalk
import SPLP.SidesPredict

/-!
# The hybrid for the sides of a subspace

The setting of `SPLP/Sides.lean`: `C` is a subspace of `ι → ℝ`, a coordinate is on the `+`
side if some nonnegative vector of `C` is positive there and on the `-` side if some
nonnegative vector of `orth C` is; labels are **ideal** (`IdealLabel C y z`). Nothing is said
about how an ideal label vector is computed or what that costs, nor about the cost of the
market step inside the searches.

Given are an integral prediction `p⁰` and the hybrid of `SPLP/HybridWalk.lean`
(`hybrid ok p⁰ B₀ K`: the walk with `2 B₀` queries, then the searches from `p⁰` with radii
`2^0, …, 2^K`, stopping at the first result accepted by `ok`). A result `x` is read as a
claim: coordinate `i` is on the `+` side if `x i > p⁰ i` and on the `-` side if `x i < p⁰ i`.

## The quality of the prediction

`PlusWitnessAt C p⁰ B i` (`SPLP/SidesFrom.lean`): a nonnegative `c ∈ C` with `c i > 0` whose
scaled entries `c j · 2^(-p⁰ j)` on its support are in ratio at most `2^(B-1)`;
`MinusWitnessAt` likewise in `orth C`. If `p⁰` is within `E` of prices that balance the
witness within `2^k`, then `B = 2E + k + 1` (`plusWitnessAt_of_near`, `minusWitnessAt_of_near`
in `SPLP/SidesPredict.lean`).

## The verifier

* `SideCert C p⁰ x`: for every coordinate `i`, either `x i > p⁰ i` and `i` is on the `+` side,
  or `x i < p⁰ i` and `i` is on the `-` side. Since `PlusSide` and `MinusSide` are existence
  statements, `SideCert C p⁰ x` says that every claim read off `x` **has** a witness vector.
  A claim together with an explicit witness can be checked (membership in `C` or `orth C`,
  signs of the entries). The predicate is the existence of such certificates; **finding them
  is not part of the model** and is assumed here.
* It is sound, by `not_plusSide_and_minusSide`: `SideCert.decides` says that if
  `SideCert C p⁰ x` then `x i > p⁰ i` exactly on the `+` side and `x i < p⁰ i` exactly on the
  `-` side. Nothing about the prediction, the labels or the algorithm is used.
* It is complete for the searches (`sideCert_of_sidesAt`) only under the assumption that
  **every** coordinate has a `+` or `-` witness balanced by `p⁰` within `2^(B-1)`.

## What is proved

* `PlusWitnessAt.mono`, `MinusWitnessAt.mono`: a witness for `B` is one for every `B' ≥ B`.
* `search_sides`: on a branch of `hybridSearch p⁰ B`, `B ≥ 1`, with ideal answers, the result
  `x` has `x i ≥ p⁰ i + 1` for every `i` with `PlusWitnessAt C p⁰ B i` and `x i ≤ p⁰ i - 1` for
  every `i` with `MinusWitnessAt C p⁰ B i` (`SidesAt C p⁰ B x`). `walk_sides`: the same for the
  walk with `2B` queries (`sides_of_ideal_walk_from`).
* `hybridSides_correct`: any verifier that accepts every `x` with `SidesAt C p⁰ B x`, `B ≥ 1`,
  `⌈log₂ B⌉ ≤ K`. On every branch with ideal answers the hybrid returns `some (j, x)` with
  `ok x`, `j ≤ ⌈log₂ B⌉ + 1`, at most `2 B₀ + (⌈log₂ B⌉ + 1) · Q(N, 2B)` label queries, and
  `j = 0` with exactly `2 B₀` queries if `B ≤ B₀`.
* `hybridSides`: the same with the verifier `SideCert`, when every coordinate has a witness
  for `B`: the result decides the side of every coordinate.
* `hybridSides_sound`: with the verifier `SideCert`, whatever the prediction and the labels
  (ideal or not), a returned `x` decides the side of every coordinate correctly.
* `hybridSides_witness`: an instance, `C = span {(1, 1)}` with `p⁰ = (E, -E)` and
  `B = 2E + 1`.

Not proved: that a coordinate without a witness for `B` is decided; any way of producing the
certificates; any lower bound.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### Witnesses and radii -/

omit [Fintype ι] in
theorem PlusWitnessAt.mono {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {B B' : ℕ} {i : ι}
    (h : PlusWitnessAt C p B i) (hB : B ≤ B') : PlusWitnessAt C p B' i := by
  obtain ⟨c, hC, hc, hi, hr⟩ := h
  refine ⟨c, hC, hc, hi, fun j k hj hk => (hr j k hj hk).trans ?_⟩
  have h2 : (2 : ℝ) ^ (B - 1) ≤ 2 ^ (B' - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right h2 (mul_pos hk (Real.rpow_pos_of_pos two_pos _)).le

theorem MinusWitnessAt.mono {C : Submodule ℝ (ι → ℝ)} {p : ι → ℝ} {B B' : ℕ} {i : ι}
    (h : MinusWitnessAt C p B i) (hB : B ≤ B') : MinusWitnessAt C p B' i := by
  obtain ⟨u, hU, hu, hi, hr⟩ := h
  refine ⟨u, hU, hu, hi, fun j k hj hk => (hr j k hj hk).trans ?_⟩
  have h2 : (2 : ℝ) ^ (B - 1) ≤ 2 ^ (B' - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right h2 (mul_pos hk (Real.rpow_pos_of_pos two_pos _)).le

/-- The point `x` separates from `p`, by at least `1` and on the right side, every coordinate
that has a witness balanced by `p` within `2^(B-1)`. -/
def SidesAt (C : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (B : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, (PlusWitnessAt C p B i → p i + 1 ≤ x i) ∧ (MinusWitnessAt C p B i → x i ≤ p i - 1)

theorem SidesAt.anti {C : Submodule ℝ (ι → ℝ)} {p x : ι → ℝ} {B B' : ℕ}
    (h : SidesAt C p B' x) (hB : B ≤ B') : SidesAt C p B x :=
  fun i => ⟨fun hp => (h i).1 (hp.mono hB), fun hm => (h i).2 (hm.mono hB)⟩

/-! ### The verifier -/

/-- Every side claim read off `x` relative to `p` has a witness: for each coordinate, either
`x i > p i` and `i` is on the `+` side, or `x i < p i` and `i` is on the `-` side. -/
def SideCert (C : Submodule ℝ (ι → ℝ)) (p x : ι → ℝ) : Prop :=
  ∀ i, (p i < x i ∧ PlusSide C i) ∨ (x i < p i ∧ MinusSide C i)

/-- **Soundness of the certificate verifier.** If every claim read off `x` has a witness, then
`x i > p i` exactly on the `+` side and `x i < p i` exactly on the `-` side. -/
theorem SideCert.decides {C : Submodule ℝ (ι → ℝ)} {p x : ι → ℝ} (h : SideCert C p x)
    (i : ι) : (p i < x i ↔ PlusSide C i) ∧ (x i < p i ↔ MinusSide C i) := by
  have hnot := not_plusSide_and_minusSide C i
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨fun _ => h2, fun _ => h1⟩,
      ⟨fun h3 => absurd h1 (lt_asymm h3), fun h3 => absurd ⟨h2, h3⟩ hnot⟩⟩
  · exact ⟨⟨fun h3 => absurd h1 (lt_asymm h3), fun h3 => absurd ⟨h3, h2⟩ hnot⟩,
      ⟨fun _ => h2, fun _ => h1⟩⟩

/-- **Completeness of the certificate verifier**, when every coordinate has a witness balanced
by `p` within `2^(B-1)`. -/
theorem sideCert_of_sidesAt {C : Submodule ℝ (ι → ℝ)} {p x : ι → ℝ} {B : ℕ}
    (hall : ∀ i, PlusWitnessAt C p B i ∨ MinusWitnessAt C p B i) (hx : SidesAt C p B x) :
    SideCert C p x := by
  intro i
  rcases hall i with h | h
  · exact Or.inl ⟨by linarith [(hx i).1 h], h.plusSide⟩
  · exact Or.inr ⟨by linarith [(hx i).2 h], h.minusSide⟩

/-! ### The search and the walk decide sides relative to the prediction -/

theorem toReal_int (p : ι → ℤ) (i : ι) : ∃ k : ℤ, toReal p i = k := ⟨p i, rfl⟩

/-- **The walk with `2B` queries**, `B ≥ 1`, with ideal answers, separates every coordinate
that has a witness balanced by `p⁰` within `2^(B-1)`. -/
theorem walk_sides (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) {B : ℕ} (hB : 1 ≤ B) {x : ι → ℝ}
    (h : (walkStrat (2 * B) (toReal p)).Reaches (fun y z => IdealLabel C y z) x) :
    SidesAt C (toReal p) B x := by
  obtain ⟨z, rfl, hz⟩ := walkStrat_reaches h
  exact fun i => sides_of_ideal_walk_from C (toReal p) (toReal_int p) B hB z hz i

variable [DecidableEq ι] [Nonempty ι]

/-- **The search from the prediction with radius `B`**, `B ≥ 1`, with ideal answers, separates
every coordinate that has a witness balanced by `p⁰` within `2^(B-1)`: `x i ≥ p⁰ i + 1` for a
`+` witness and `x i ≤ p⁰ i - 1` for a `-` witness. At most `Q(N, B) = 2 r₀(B) (2N)^46` label
queries (`hybridSearch_height`). -/
theorem search_sides (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) {B : ℕ} (hB : 1 ≤ B) {x : ι → ℝ}
    (h : (hybridSearch p B).Reaches (fun y z => IdealLabel C y z) x) :
    SidesAt C (toReal p) B x := by
  intro i
  constructor
  · rintro ⟨c, hC, hc, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift_at hB (fun j => -toReal p j)
      (fun j => ⟨-p j, by simp [toReal]⟩) ⟨i, hi⟩ hr
    have hw : (witnessHypInt true c b ⟨i, hi⟩).IsWitness ival true c b :=
      witnessHypInt_isWitness true c b ⟨i, hi⟩
    have hmem : (i, true) ∈ (witnessHypInt true c b ⟨i, hi⟩).S := (hw.1 _).2 ⟨rfl, hi⟩
    have hE : ∀ s ∈ (witnessHypInt true c b ⟨i, hi⟩).S,
        (witnessHypInt true c b ⟨i, hi⟩).surplus ival (toReal p) s ≤ B := by
      intro s hs
      obtain ⟨hs2, hs1⟩ := (hw.1 s).1 hs
      have h1 := (hb s.1 hs1).2
      simp only [Hyp.surplus, sp]
      rw [hw.2 s hs, hs2]
      simp only [sgn, ite_true, one_mul]
      linarith
    have hm := hybridSearch_correct (val := ival) (fun v => ⟨v, rfl⟩) _ p B hE x
      (h.mono (fun y z hz => (hz.consistentAt_plus hw hC hc).pos)) (i, true) hmem
    rw [hw.2 _ hmem] at hm
    simp only [sp, sgn, ite_true, one_mul] at hm
    linarith [(hb i hi).1]
  · rintro ⟨u, hU, hu, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift_at hB (toReal p) (toReal_int p) ⟨i, hi⟩ hr
    have hw : (witnessHypInt false u b ⟨i, hi⟩).IsWitness ival false u b :=
      witnessHypInt_isWitness false u b ⟨i, hi⟩
    have hmem : (i, false) ∈ (witnessHypInt false u b ⟨i, hi⟩).S := (hw.1 _).2 ⟨rfl, hi⟩
    have hE : ∀ s ∈ (witnessHypInt false u b ⟨i, hi⟩).S,
        (witnessHypInt false u b ⟨i, hi⟩).surplus ival (toReal p) s ≤ B := by
      intro s hs
      obtain ⟨hs2, hs1⟩ := (hw.1 s).1 hs
      have h1 := (hb s.1 hs1).2
      simp only [Hyp.surplus, sp]
      rw [hw.2 s hs, hs2]
      simp only [sgn, Bool.false_eq_true, ite_false]
      linarith
    have hm := hybridSearch_correct (val := ival) (fun v => ⟨v, rfl⟩) _ p B hE x
      (h.mono (fun y z hz => (hz.consistentAt_minus hw hU hu).pos)) (i, false) hmem
    rw [hw.2 _ hmem] at hm
    simp only [sp, sgn, Bool.false_eq_true, ite_false] at hm
    linarith [(hb i hi).1]

/-! ### The hybrid -/

/-- **The hybrid for sides, any verifier.** Let `B ≥ 1`, `⌈log₂ B⌉ ≤ K`, and let the verifier
accept every point that separates all coordinates with a witness balanced by `p⁰` within
`2^(B-1)`; let it be sound for `Acc`. On every branch of the hybrid with ideal answers the
result is `some (j, x)` with

* `ok x` and `Acc x`;
* `j ≤ ⌈log₂ B⌉ + 1` (at most `⌈log₂ B⌉ + 2` verifications);
* at most `2 B₀ + (⌈log₂ B⌉ + 1) · Q(N, 2B)` label queries on the branch;
* `j = 0` and exactly `2 B₀` label queries if `B ≤ B₀`. -/
theorem hybridSides_correct (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) (B₀ : ℕ) {B K : ℕ}
    (hB : 1 ≤ B) (hK : Nat.clog 2 B ≤ K) (ok Acc : (ι → ℝ) → Prop) [DecidablePred ok]
    (hsound : ∀ x, ok x → Acc x)
    (hcomplete : ∀ x, SidesAt C (toReal p) B x → ok x)
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × (ι → ℝ))}
    (ht : (hybrid ok p B₀ K).Trace tr res)
    (hideal : ∀ q ∈ tr, IdealLabel C q.1 q.2) :
    ∃ j x, res = some (j, x) ∧ ok x ∧ Acc x ∧ j ≤ Nat.clog 2 B + 1 ∧
      tr.length ≤ 2 * B₀ + (Nat.clog 2 B + 1) * hybridQ ι (2 * B) ∧
      (B ≤ B₀ → j = 0 ∧ tr.length = 2 * B₀) := by
  have hm : ∀ x, (hybridStage p B₀ (Nat.clog 2 B + 1)).Reaches
      (fun y z => IdealLabel C y z) x → ok x := by
    intro x hx
    have hpow : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog (by norm_num) B
    exact hcomplete x ((search_sides C p (hB.trans hpow) hx).anti hpow)
  obtain ⟨j, x, rfl, hx, -, hj, hlen⟩ :=
    Strat.attempts_spec (good := fun y z => IdealLabel C y z) ht hideal
      (Nat.zero_le _) (by omega) hm
  refine ⟨j, x, rfl, hx, hsound x hx, hj, ?_, fun hBB => ?_⟩
  · refine hlen.trans (le_trans ?_ ((sum_hybridStage_height_le p B₀ (Nat.clog 2 B)).trans
      (Nat.add_le_add_left (sum_hybridQ_clog_le hB) _)))
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
  · have hm0 : ∀ x, (hybridStage p B₀ 0).Reaches (fun y z => IdealLabel C y z) x → ok x :=
      fun x hx => hcomplete x ((walk_sides C p (hB.trans hBB) hx).anti hBB)
    obtain ⟨j', x', hres, -, -, hj', -⟩ :=
      Strat.attempts_spec (good := fun y z => IdealLabel C y z) ht hideal
        le_rfl (by omega) hm0
    obtain ⟨rfl, rfl⟩ : j = j' ∧ x = x' := by simpa using hres
    obtain rfl : j = 0 := by omega
    exact ⟨rfl, walkStrat_trace_length (Strat.trace_of_attempts_first ht)⟩

/-- **The hybrid decides all sides.** Let every coordinate have a `+` or a `-` witness
balanced by the integral prediction `p⁰` within `2^(B-1)`, `B ≥ 1`, `⌈log₂ B⌉ ≤ K`, and let
the verifier be `SideCert C p⁰` (every claim read off the result has a witness). On every
branch of the hybrid with ideal answers the result is `some (j, x)` with `j ≤ ⌈log₂ B⌉ + 1`;
`x i > p⁰ i` exactly on the `+` side and `x i < p⁰ i` exactly on the `-` side; the branch asks
at most `2 B₀ + (⌈log₂ B⌉ + 1) · Q(N, 2B)` label vectors, and exactly `2 B₀` if `B ≤ B₀`. -/
theorem hybridSides (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) (B₀ : ℕ) {B K : ℕ}
    (hB : 1 ≤ B) (hK : Nat.clog 2 B ≤ K)
    (hall : ∀ i, PlusWitnessAt C (toReal p) B i ∨ MinusWitnessAt C (toReal p) B i)
    [DecidablePred (SideCert C (toReal p))]
    {tr : List ((ι → ℝ) × (ι → Bool))} {res : Option (ℕ × (ι → ℝ))}
    (ht : (hybrid (SideCert C (toReal p)) p B₀ K).Trace tr res)
    (hideal : ∀ q ∈ tr, IdealLabel C q.1 q.2) :
    ∃ j x, res = some (j, x) ∧ j ≤ Nat.clog 2 B + 1 ∧
      (∀ i, (toReal p i < x i ↔ PlusSide C i) ∧ (x i < toReal p i ↔ MinusSide C i)) ∧
      tr.length ≤ 2 * B₀ + (Nat.clog 2 B + 1) * hybridQ ι (2 * B) ∧
      (B ≤ B₀ → j = 0 ∧ tr.length = 2 * B₀) := by
  obtain ⟨j, x, rfl, -, hx, hj, hlen, h0⟩ := hybridSides_correct C p B₀ hB hK
    (SideCert C (toReal p)) (SideCert C (toReal p)) (fun _ h => h)
    (fun x hx => sideCert_of_sidesAt hall hx) ht hideal
  exact ⟨j, x, rfl, hj, hx.decides, hlen, h0⟩

/-- **With the certificate verifier the answer is never wrong**: whatever the prediction, the
budget and the labels (ideal or not), a point returned by the hybrid decides the side of
every coordinate. -/
theorem hybridSides_sound (C : Submodule ℝ (ι → ℝ)) (p : ι → ℤ) (B₀ K : ℕ)
    [DecidablePred (SideCert C (toReal p))]
    {tr : List ((ι → ℝ) × (ι → Bool))} {j : ℕ} {x : ι → ℝ}
    (ht : (hybrid (SideCert C (toReal p)) p B₀ K).Trace tr (some (j, x))) :
    ∀ i, (toReal p i < x i ↔ PlusSide C i) ∧ (x i < toReal p i ↔ MinusSide C i) :=
  (hybrid_sound ht).1.decides

/-! ### A witness -/

open SidesExample

/-- The integral prediction `(E, -E)`. -/
def skewPred (E : ℕ) : Fin 2 → ℤ := ![(E : ℤ), -(E : ℤ)]

theorem toReal_skewPred (E : ℕ) : toReal (skewPred E) = skewStart E := by
  funext i
  fin_cases i <;> simp [toReal, skewPred, skewStart]

/-- **The assumptions of `hybridSides` can hold.** On `C = span {(1, 1)}` with the prediction
`p⁰ = (E, -E)` both coordinates have a `+` witness with `B = 2E + 1`
(`plusWitnessAt_span_one`). The hybrid has a branch with ideal answers, and on every such
branch it returns some `(j, x)` with `j ≤ ⌈log₂ (2E + 1)⌉ + 1` and `x i > p⁰ i` for both
coordinates. -/
theorem hybridSides_witness (E B₀ : ℕ)
    [DecidablePred (SideCert (line 1) (toReal (skewPred E)))] :
    (∃ res, (hybrid (SideCert (line 1) (toReal (skewPred E))) (skewPred E) B₀
      (Nat.clog 2 (2 * E + 1))).Reaches (fun y z => IdealLabel (line 1) y z) res) ∧
    ∀ res, (hybrid (SideCert (line 1) (toReal (skewPred E))) (skewPred E) B₀
      (Nat.clog 2 (2 * E + 1))).Reaches (fun y z => IdealLabel (line 1) y z) res →
      ∃ j x, res = some (j, x) ∧ j ≤ Nat.clog 2 (2 * E + 1) + 1 ∧
        ∀ i, toReal (skewPred E) i < x i := by
  constructor
  · obtain ⟨res, hres⟩ := Strat.exists_reaches_of_rule
      (hybrid (SideCert (line 1) (toReal (skewPred E))) (skewPred E) B₀
        (Nat.clog 2 (2 * E + 1)))
      (fun y => Classical.choose (exists_idealLabel (line 1) y))
    exact ⟨res, hres.mono (fun y z hz => by
      rw [hz]; exact Classical.choose_spec (exists_idealLabel (line 1) y))⟩
  · intro res hres
    obtain ⟨tr, ht, hideal⟩ := Strat.reaches_iff_trace.1 hres
    have hall : ∀ i, PlusWitnessAt (line 1) (toReal (skewPred E)) (2 * E + 1) i ∨
        MinusWitnessAt (line 1) (toReal (skewPred E)) (2 * E + 1) i := by
      intro i
      rw [toReal_skewPred]
      exact Or.inl (plusWitnessAt_span_one E i)
    obtain ⟨j, x, rfl, hj, hx, -, -⟩ := hybridSides (line 1) (skewPred E) B₀
      (by omega : 1 ≤ 2 * E + 1) le_rfl hall ht hideal
    exact ⟨j, x, rfl, hj, fun i => (hx i).1.2 (plusSide_line one_pos i)⟩

end SPLP
