import SPLP.SidesTest
import SPLP.Descent
import SPLP.RoundingGrid

/-!
# A walk with larger steps, from the tolerant test with a low threshold

`sides_of_ideal_walk` uses `2R` label queries, each label being correct only on the visible
coordinates. `SPLP/SidesTest.lean` shows that the tolerant feasibility test with threshold
`θ ≤ 2 ^ (-(G + 1))` and tolerance `(N - 1) ε < θ²` gives labels that are correct on every
slot within `G` of the maximum surplus (`tolLabel_consistentAtMargin_plus/minus`), and
`SPLP/Descent.lean` shows that with such labels one may move by `e₁ ≤ G / 2` per query
(`descent_meets_demands`). This file combines the two.

## Result

`sides_of_margin_walk`: let `R ≥ 1`, `e₁ ≥ 1` and `R ≤ n₁ * e₁`. Let `0 ≤ ε`, `0 < θ`,
`θ * 2 ^ (2 e₁ + 1) ≤ 1` and `(N - 1) * ε < θ * θ`, `N` the number of coordinates. Start at
the origin; at each of the first `n₁` steps move every price by `e₁` in the direction of its
label, afterwards by `1`; the label vector at each step is that of the tolerant tests at the
current point (`tolLabel C ε θ`, any defaults). Let `n ≥ n₁ + e₁ - 1` and let the labels at the
steps before `n` be of this kind. Then the point `x` at step `n` has `x i ≥ 1` for every `i`
with a `+` witness of entry ratio at most `2 ^ (R - 1)` and `x i ≤ -1` for every `i` with such
a `-` witness.

The number of queries is `n₁ + e₁ - 1` with `n₁ = ⌈R / e₁⌉`; for `R ≤ e₁ * e₁` and `n₁ = e₁`
it is `2 e₁ - 1`, against `2R`. The price is in the test: the threshold is at most
`2 ^ (-(2 e₁ + 1))` and the tolerance below `4 ^ (-(2 e₁ + 1)) / (N - 1)`.

## How the pieces fit

They fit without change. The tolerant label is consistent with margin `G` at **every** point,
also where all demands are met (`Hyp.ConsistentAtMargin`, the convention of
`descent_meets_demands`), because the proof in `SPLP/SidesTest.lean` never uses that a surplus
is nonnegative. The strict variant `descent_meets_demands_pos` of
`SPLP/DescentScopeMargin.lean` is therefore not needed, and every step from `n₁ + e₁ - 1` on
is valid. What does **not** follow is a version for ideal labels: `IdealLabel` constrains only
visible coordinates (margin `0`), so the larger steps need the tolerant test itself, with the
low threshold, and not merely some ideal label vector. `exists_margin_walk` shows that the
assumptions can be met (`ε = 0`, `θ = 2 ^ (-(2 e₁ + 1))`).

Nothing is said about the cost of a test.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-- A descent run depends only on the labels at earlier steps. -/
theorem descentRun_congr (e : ℕ → ℕ) (z z' : ℕ → ι → Bool) (p₀ : ι → ℝ) :
    ∀ n, (∀ m, m < n → z m = z' m) → descentRun e z p₀ n = descentRun e z' p₀ n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show descentStep (e n : ℝ) (descentRun e z p₀ n) (z n)
      = descentStep (e n : ℝ) (descentRun e z' p₀ n) (z' n)
    rw [ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h n (Nat.lt_succ_self n)]

/-- For every rule `ρ` mapping a step and a point to a label vector there is a label sequence
that follows it along its own descent run. -/
theorem exists_descentRun_labels (e : ℕ → ℕ) (ρ : ℕ → (ι → ℝ) → ι → Bool) (p₀ : ι → ℝ) :
    ∃ z : ℕ → ι → Bool, ∀ n, z n = ρ n (descentRun e z p₀ n) := by
  let x : ℕ → ι → ℝ := fun n => Nat.rec p₀ (fun m p => descentStep (e m : ℝ) p (ρ m p)) n
  have hx : ∀ n, descentRun e (fun n => ρ n (x n)) p₀ n = x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show descentStep (e n : ℝ) (descentRun e (fun n => ρ n (x n)) p₀ n) (ρ n (x n))
        = descentStep (e n : ℝ) (x n) (ρ n (x n))
      rw [ih]
  exact ⟨fun n => ρ n (x n), fun n => by rw [hx]⟩

variable [Fintype ι]

/-- The margin descent from the origin meets the demands of a witness hypothesis whose demands
lie in `[1, R]`: with labels consistent with margin `G ≥ 2 e₁` with every witness hypothesis
of `c` on the side `h`, at every step, every coordinate of the support of `c` is at least `1`
on that side from step `n₁ + e₁ - 1` on. -/
theorem descent_meets_witness (h : Bool) (R : ℕ) {c : ι → ℝ} {b : ℤ}
    (hrange : ∀ j, 0 < c j →
      1 ≤ ⌊Real.logb 2 (c j)⌋ + b ∧ ⌊Real.logb 2 (c j)⌋ + b ≤ R)
    {G : ℝ} (n₁ e₁ : ℕ) (he₁ : 1 ≤ e₁) (heG : 2 * (e₁ : ℝ) ≤ G) (hn₁ : R ≤ n₁ * e₁)
    (z : ℕ → ι → Bool)
    (hcons : ∀ H : Hyp ι ℤ, H.IsWitness ival h c b → ∀ n,
      H.ConsistentAtMargin ival G (descentRun (twoPhase n₁ e₁) z (fun _ => 0) n) (z n)) :
    ∀ n, n₁ + (e₁ - 1) ≤ n → ∀ j, 0 < c j →
      1 ≤ sgn h * descentRun (twoPhase n₁ e₁) z (fun _ => 0) n j := by
  intro n hn j hj
  have hw : (witnessHypInt h c b ⟨j, hj⟩).IsWitness ival h c b :=
    witnessHypInt_isWitness h c b ⟨j, hj⟩
  have hmem : (j, h) ∈ (witnessHypInt h c b ⟨j, hj⟩).S := (hw.1 _).2 ⟨rfl, hj⟩
  have hint : (witnessHypInt h c b ⟨j, hj⟩).IntAt ival (fun _ => 0) :=
    Hyp.intAt_of_int ival _ _ (fun v => ⟨v, rfl⟩) (fun _ => ⟨0, by simp⟩)
  have hB : ∀ s ∈ (witnessHypInt h c b ⟨j, hj⟩).S,
      (witnessHypInt h c b ⟨j, hj⟩).surplus ival (fun _ => 0) s ≤ ((R : ℤ) : ℝ) := by
    intro s hs
    have h1 := (hrange s.1 ((hw.1 s).1 hs).2).2
    simp only [Hyp.surplus, sp, mul_zero, sub_zero]
    rw [hw.2 s hs]
    exact_mod_cast h1
  have hm := descent_meets_demands n₁ e₁ he₁ heG z (fun _ => 0) (hcons _ hw) hint hB
    (by exact_mod_cast hn₁) n hn (j, h) hmem
  simp only [Hyp.surplus, sp] at hm
  rw [hw.2 _ hmem] at hm
  have h1 : ((1 : ℤ) : ℝ) ≤ ((⌊Real.logb 2 (c j)⌋ + b : ℤ) : ℝ) := by
    exact_mod_cast (hrange j hj).1
  push_cast at h1 hm
  linarith

/-- **The walk with larger steps.** Let `R ≥ 1`, `e₁ ≥ 1`, `R ≤ n₁ * e₁`, `0 ≤ ε`, `0 < θ`,
`θ * 2 ^ (2 e₁ + 1) ≤ 1` and `(N - 1) * ε < θ * θ`. Start at the origin, move every price by
`e₁` in the direction of its label during the first `n₁` steps and by `1` afterwards, where the
label vector at each step before `n` is that of the tolerant tests with tolerance `ε` and
threshold `θ` at the current point. If `n ≥ n₁ + e₁ - 1`, the point `x` at step `n` has
`x i ≥ 1` if `i` has a `+` witness of ratio at most `2 ^ (R - 1)` and `x i ≤ -1` if it has such
a `-` witness. The cost of a test is not modelled. -/
theorem sides_of_margin_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R) (n₁ e₁ : ℕ)
    (he₁ : 1 ≤ e₁) (hn₁ : R ≤ n₁ * e₁) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ0 : 0 < θ)
    (hθG : θ * (2 : ℝ) ^ (2 * (e₁ : ℝ) + 1) ≤ 1)
    (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ * θ) (d : ℕ → ι → Bool) (z : ℕ → ι → Bool)
    (n : ℕ) (hn : n₁ + (e₁ - 1) ≤ n)
    (hz : ∀ m, m < n →
      z m = tolLabel C ε θ (d m) (descentRun (twoPhase n₁ e₁) z (fun _ => 0) m)) (i : ι) :
    (PlusWitness C R i → 1 ≤ descentRun (twoPhase n₁ e₁) z (fun _ => 0) n i) ∧
    (MinusWitness C R i → descentRun (twoPhase n₁ e₁) z (fun _ => 0) n i ≤ -1) := by
  -- continue the labels after step `n` by the same rule
  obtain ⟨z', hz'⟩ := exists_descentRun_labels (twoPhase n₁ e₁)
    (fun m p => if m < n then z m else tolLabel C ε θ (d m) p) (fun _ => (0 : ℝ))
  have hagree : ∀ m, m < n → z m = z' m := fun m hm => by rw [hz' m, ite_eq_left hm]
  have hrun : ∀ m, m ≤ n → descentRun (twoPhase n₁ e₁) z (fun _ => 0) m
      = descentRun (twoPhase n₁ e₁) z' (fun _ => 0) m :=
    fun m hm => descentRun_congr _ z z' _ m (fun k hk => hagree k (lt_of_lt_of_le hk hm))
  have hall : ∀ m, z' m
      = tolLabel C ε θ (d m) (descentRun (twoPhase n₁ e₁) z' (fun _ => 0) m) := by
    intro m
    by_cases hm : m < n
    · rw [← hagree m hm, ← hrun m hm.le]
      exact hz m hm
    · rw [hz' m, ite_eq_right hm]
  rw [hrun n le_rfl]
  constructor
  · rintro ⟨c, hC, hc, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := descent_meets_witness true R hb n₁ e₁ he₁ le_rfl hn₁ z'
      (fun H hw m => by
        rw [hall m]
        exact tolLabel_consistentAtMargin_plus hε hθ0.le hθG hw hC hc _ _) n hn i hi
    simpa [sgn] using h
  · rintro ⟨u, hU, hu, hi, hr⟩
    obtain ⟨b, hb⟩ := exists_shift hR ⟨i, hi⟩ hr
    have h := descent_meets_witness false R hb n₁ e₁ he₁ le_rfl hn₁ z'
      (fun H hw m => by
        rw [hall m]
        exact tolLabel_consistentAtMargin_minus hε hθ0 hθG hmargin hw hU hu _ _) n hn i hi
    simp only [sgn, Bool.false_eq_true, ite_false] at h
    linarith

/-- **The assumptions of `sides_of_margin_walk` can be met.** For every `e₁` the threshold
`θ = 2 ^ (-(2 e₁ + 1))` with tolerance `ε = 0` satisfies the two conditions, and for every
subspace, schedule and defaults there is a label sequence that follows the tolerant tests
along its own run. -/
theorem exists_margin_walk (e₁ : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ * (2 : ℝ) ^ (2 * (e₁ : ℝ) + 1) ≤ 1 ∧
      ((Fintype.card ι - 1 : ℕ) : ℝ) * 0 < θ * θ ∧
      ∀ (C : Submodule ℝ (ι → ℝ)) (n₁ : ℕ) (d : ℕ → ι → Bool), ∃ z : ℕ → ι → Bool,
        ∀ m, z m = tolLabel C 0 θ (d m) (descentRun (twoPhase n₁ e₁) z (fun _ => 0) m) := by
  have hpos : 0 < (2 : ℝ) ^ (2 * (e₁ : ℝ) + 1) := Real.rpow_pos_of_pos two_pos _
  refine ⟨((2 : ℝ) ^ (2 * (e₁ : ℝ) + 1))⁻¹, inv_pos.2 hpos, ?_, ?_, fun C n₁ d => ?_⟩
  · rw [inv_mul_cancel₀ hpos.ne']
  · rw [mul_zero]
    exact mul_pos (inv_pos.2 hpos) (inv_pos.2 hpos)
  · exact exists_descentRun_labels (twoPhase n₁ e₁) (fun m p => tolLabel C 0 _ (d m) p) _

end SPLP
