import Mathlib
import SPLP.ThreeDimSteps

/-!
# Three coordinates: an explicit nested strategy with `2 (2k + 3)(k + 4)` queries

For two coordinates `SPLP/TwoDimFast.lean` has an explicit strategy with `2k + 3` queries for
demands in `[-2^k, 2^k]`. Here that tree is lifted to three coordinates by a bisection on the
third coordinate in front of every query. The number of queries is quadratic in `k`, not
linear: the linear count `5k + 13` of `normalized_halving_strategy_intVal` is known only for a
strategy whose queries are minimizers over the whole surviving family.

The lift (`ThreeDim.lift i0 i1 j`). Let the two-coordinate tree ask at `x`. On the line of
points `(x, t)` (coordinates `i0`, `i1` equal to `x`, coordinate `j` equal to `t`) run a
bisection over `t = c / 4`, `c ∈ (-2^(k+2), 2^(k+2))`, that reads only the label of `j`
(`k + 3` queries), take for `t*` the half-integer one of the two final ends, ask once more at
`(x, t*)` and pass the labels of `i0`, `i1` to the two-coordinate tree.

Why it works (`ThreeDim.lift_reaches`). Let `d` be a full hypothesis with integer demands at
most `R ≤ 2^k`, and `κ` the largest surplus of the slots of `i0`, `i1` at `x`; it does not
depend on `t`. A label `+` of `j` at `(x, t)` says that the slot `(j, -)` is not on top with
positive surplus: its surplus is `≤ 0`, or `< κ`, or less than that of `(j, +)`
(`ThreeDim.inner_step`). The two ends of the bisection keep these two statements, and when
they are a quarter apart both surpluses of `j` at the half-integer end are at most
`max κ 0` (`ThreeDim.endpoint`, integer arithmetic; `2κ` is an integer because the
two-coordinate tree asks at half-integer points, `ThreeDim.fastRefuter_half`). So at `(x, t*)`
every slot of `i0`, `i1` that is on top among those four with positive surplus is on top among
all six, and the labels of `i0`, `i1` agree with the restriction of `d` to these two
coordinates (`ThreeDim.outer_step`). Hence a branch of the lifted tree that agrees with `d`
gives a branch of the two-coordinate tree that agrees with the restriction, and there is none
when `i0` or `i1` is an infeasible coordinate of `d` (`TwoDim.fastRefuter_no_reach`).

The refuting tree `ThreeDim.refuter k` runs the lift with `(i0, i1, j) = (0, 1, 2)` and then
with `(1, 2, 0)`: every infeasible hypothesis has an infeasible coordinate among `0, 1` or
among `1, 2`.

Main statements: `ThreeDim.lift_reaches`, `ThreeDim.lift_height`, `ThreeDim.refuter_no_reach`,
`ThreeDim.refuter_height`, `three_dim_nested_strategy`, `three_dim_nested_strategy_intVal`.
-/

namespace SPLP

open Finset

namespace ThreeDim

/-! ### The inner bisection -/

/-- Bisection of the integer interval `(lo, lo + 2 ^ n)` on the label of coordinate `j`: ask
at `q (c / 4)` for the midpoint `c` and keep the upper half when the label is `+`. When the
interval has length one, continue with `cont lo`. -/
noncomputable def inner {α : Type*} (q : ℝ → Fin 3 → ℝ) (j : Fin 3)
    (cont : ℤ → Strat (Fin 3) α) : ℕ → ℤ → Strat (Fin 3) α
  | 0, lo => cont lo
  | n + 1, lo => .ask (q (((lo + 2 ^ n : ℤ) : ℝ) / 4))
      (fun z => if z j then inner q j cont n (lo + 2 ^ n) else inner q j cont n lo)

theorem inner_height {α : Type*} (q : ℝ → Fin 3 → ℝ) (j : Fin 3) (cont : ℤ → Strat (Fin 3) α)
    (m : ℕ) (hc : ∀ lo, (cont lo).height ≤ m) :
    ∀ n lo, (inner q j cont n lo).height ≤ n + m := by
  intro n
  induction n with
  | zero => intro lo; simpa [inner] using hc lo
  | succ n ih =>
    intro lo
    rw [inner]
    refine (Strat.height_ask_le (m := n + m) fun z => ?_).trans (by omega)
    split_ifs
    · exact ih _
    · exact ih _

/-- A branch through the inner bisection keeps the statement `PL` at the lower end and `PH`
at the upper end, and continues into `cont` at the final lower end. -/
theorem inner_reaches {α : Type*} {ok : (Fin 3 → ℝ) → (Fin 3 → Bool) → Prop}
    (q : ℝ → Fin 3 → ℝ) (j : Fin 3) (cont : ℤ → Strat (Fin 3) α) (L H : ℤ → Prop)
    (hstep : ∀ (c : ℤ) z, ok (q ((c : ℝ) / 4)) z → (z j = true → L c) ∧ (z j = false → H c)) :
    ∀ n lo a, L lo → H (lo + 2 ^ n) → (inner q j cont n lo).Reaches ok a →
      ∃ lo', L lo' ∧ H (lo' + 1) ∧ (cont lo').Reaches ok a := by
  intro n
  induction n with
  | zero =>
    intro lo a hL hH h
    exact ⟨lo, hL, by simpa using hH, by simpa [inner] using h⟩
  | succ n ih =>
    intro lo a hL hH h
    rw [inner] at h
    have hp : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases h with
    | @ask x next z a hok rest =>
      obtain ⟨k1, k2⟩ := hstep _ _ hok
      cases hz : z j
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at rest
        exact ih _ _ hL (k2 hz) rest
      · simp only [hz, ↓reduceIte] at rest
        refine ih _ _ (k1 hz) ?_ rest
        rw [add_assoc, ← hp]
        exact hH

/-! ### The lift -/

/-- Lift a tree on the coordinates `i0`, `i1` to three coordinates: in front of every query
`x` run the bisection on the coordinate `j` along the line through `x`, then ask at
`(x, t*)` and pass the labels of `i0`, `i1` on. At the leaves continue with `cont`. -/
noncomputable def lift (i0 i1 j : Fin 3) (k : ℕ) (cont : Strat (Fin 3) Unit) :
    Strat (Fin 2) Unit → Strat (Fin 3) Unit
  | .done _ => cont
  | .ask x next =>
    inner (emb i1 j x) j
      (fun lo => .ask (emb i1 j x (((tstar lo : ℤ) : ℝ) / 4))
        (fun z => lift i0 i1 j k cont (next ![z i0, z i1])))
      (k + 3) (-2 ^ (k + 2))

/-- The lift asks `k + 4` queries for every query of the tree it lifts. -/
theorem lift_height (i0 i1 j : Fin 3) (k : ℕ) (cont : Strat (Fin 3) Unit) :
    ∀ S : Strat (Fin 2) Unit,
      (lift i0 i1 j k cont S).height ≤ S.height * (k + 4) + cont.height := by
  intro S
  induction S with
  | done a => simp [lift, Strat.height]
  | ask x next ih =>
    rw [lift]
    have hsup : ∀ z2, (next z2).height ≤ Finset.univ.sup fun z => (next z).height :=
      fun z2 => Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z2)
    refine (inner_height _ _ _
      ((Finset.univ.sup fun z => (next z).height) * (k + 4) + cont.height + 1) (fun lo => ?_)
      _ _).trans ?_
    · refine Strat.height_ask_le fun z => (ih _).trans ?_
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hsup _)) _
    · simp only [Strat.height]
      ring_nf
      omega

/-- **A branch of the lift gives a branch of the lifted tree.** Let `d` be a full hypothesis
on three coordinates with integer demands at most `R ≤ 2 ^ k`, and `S` a tree on two
coordinates all of whose queries have half-integer coordinates. If a branch of the lift of `S`
agrees with `d`, then a branch of `S` agrees with the restriction of `d` to the coordinates
`i0`, `i1`, and a branch of the continuation agrees with `d`. -/
theorem lift_reaches {i0 i1 j : Fin 3} (h01 : i0 ≠ i1) (h0j : i0 ≠ j) (h1j : i1 ≠ j)
    (R k : ℕ) (hR : R ≤ 2 ^ k) (D : Slot (Fin 3) → ℤ) (hD : ∀ s, D s ≤ R)
    (cont : Strat (Fin 3) Unit) :
    ∀ S : Strat (Fin 2) Unit, S.Forall HalfPt (fun _ => True) →
      ∀ a, (lift i0 i1 j k cont S).Reaches (Full.Cons D) a →
        S.Reaches (TwoDim.Cons (res i0 i1 D)) () ∧ cont.Reaches (Full.Cons D) a := by
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp2 : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have hp3 : (2 : ℤ) ^ (k + 3) = 8 * 2 ^ k := by ring
  intro S
  induction S with
  | done u =>
    intro _ a h
    exact ⟨.done (), by simpa [lift] using h⟩
  | ask x next ih =>
    intro hF a h
    rw [Strat.forall_ask_iff] at hF
    obtain ⟨⟨X0, X1, hX0, hX1⟩, hFn⟩ := hF
    rw [lift] at h
    have d1 := hD (j, true)
    have d2 := hD (j, false)
    obtain ⟨lo', hL, hH, hc⟩ := inner_reaches (emb i1 j x) j _
      (PL j D (Ktop i0 i1 D X0 X1)) (PH j D (Ktop i0 i1 D X0 X1))
      (fun c z hok => inner_step h01 h0j h1j D x X0 X1 hX0 hX1 c z hok)
      (k + 3) (-2 ^ (k + 2)) a (by unfold PL; omega) (by unfold PH; omega) h
    cases hc with
    | @ask x' next' z a hok rest =>
      obtain ⟨r2, rc⟩ := ih _ (hFn _) a rest
      exact ⟨.ask (outer_step h01 h0j h1j D x X0 X1 hX0 hX1 lo' hL hH z hok) r2, rc⟩

/-! ### The refuting tree -/

/-- The refuting tree for demands at most `2 ^ k`: the lift of `TwoDim.fastRefuter k` on the
coordinates `0, 1` with the bisection on coordinate `2`, followed by the lift on the
coordinates `1, 2` with the bisection on coordinate `0`. -/
noncomputable def refuter (k : ℕ) : Strat (Fin 3) Unit :=
  lift 0 1 2 k (lift 1 2 0 k (.done ()) (TwoDim.fastRefuter k)) (TwoDim.fastRefuter k)

/-- The refuting tree asks at most `2 (2k + 3)(k + 4)` queries on every branch. -/
theorem refuter_height (k : ℕ) : (refuter k).height ≤ 2 * ((2 * k + 3) * (k + 4)) := by
  unfold refuter
  have h1 := lift_height 0 1 2 k (lift 1 2 0 k (.done ()) (TwoDim.fastRefuter k))
    (TwoDim.fastRefuter k)
  have h2 := lift_height 1 2 0 k (.done ()) (TwoDim.fastRefuter k)
  have h3 := Nat.mul_le_mul_right (k + 4) (TwoDim.fastRefuter_height k)
  simp only [Strat.height] at h2
  omega

/-- **Every infeasible full hypothesis is refuted on every branch.** Integer demands at most
`R ≤ 2 ^ k` on all six slots, two of them contradicting each other on some coordinate: no
branch of `refuter k` agrees with the hypothesis at every query. -/
theorem refuter_no_reach (R k : ℕ) (hR : R ≤ 2 ^ k) (D : Slot (Fin 3) → ℤ)
    (hD : ∀ s, D s ≤ R) (hinf : ∃ i, 0 < D (i, true) + D (i, false)) (a : Unit) :
    ¬ (refuter k).Reaches (Full.Cons D) a := by
  intro h
  unfold refuter at h
  obtain ⟨r1, hc⟩ := lift_reaches (i0 := 0) (i1 := 1) (j := 2) (by decide) (by decide)
    (by decide) R k hR D hD _ _ (fastRefuter_half k) a h
  obtain ⟨r2, -⟩ := lift_reaches (i0 := 1) (i1 := 2) (j := 0) (by decide) (by decide)
    (by decide) R k hR D hD _ _ (fastRefuter_half k) a hc
  obtain ⟨i, hi⟩ := hinf
  have hcases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hcases i with rfl | rfl | rfl
  · exact TwoDim.fastRefuter_no_reach R k hR (res 0 1 D) (fun s => hD _)
      (Or.inl (by simpa [res] using hi)) () r1
  · exact TwoDim.fastRefuter_no_reach R k hR (res 0 1 D) (fun s => hD _)
      (Or.inr (by simpa [res] using hi)) () r1
  · exact TwoDim.fastRefuter_no_reach R k hR (res 1 2 D) (fun s => hD _)
      (Or.inr (by simpa [res] using hi)) () r2

end ThreeDim

open ThreeDim in
/-- **Three coordinates, an explicit strategy with `2 (2k + 3)(k + 4)` queries.** Integer
demands of absolute value at most `R ≤ 2 ^ k` on three coordinates. There is a decision tree
that asks at most `2 (2k + 3)(k + 4)` label vectors on every branch and whose result meets
every demand of every hypothesis that agrees with all answers on the branch (weak convention).
The tree is `ThreeDim.refuter k` with results attached to its leaves; its queries are given by
an explicit recursion, its results by `Strat.exists_of_refuter` (not constructively). -/
theorem three_dim_nested_strategy {V : Type*} (R k : ℕ) (hR : R ≤ 2 ^ k) (val : V → ℝ)
    (hint : ∀ v, ∃ n : ℤ, val v = n) (hrange : ∀ v, |val v| ≤ R) :
    ∃ S : Strat (Fin 3) (Fin 3 → ℝ), S.height ≤ 2 * ((2 * k + 3) * (k + 4)) ∧
      ∀ H : Hyp (Fin 3) V, ∀ x, S.Reaches (fun p z => H.ConsistentAtPos val p z) x →
        ∀ s ∈ H.S, val (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hcorr⟩ := Full.strategy_of_refuter R val hint hrange (refuter k)
    (fun d hd hinf a => refuter_no_reach R k hR d hd hinf a)
  exact ⟨S, hS ▸ refuter_height k, hcorr⟩

/-- `three_dim_nested_strategy` for the demand values `-R, …, R` of the library: for
`R ≤ 2 ^ k` there is a decision tree of height at most `2 (2k + 3)(k + 4)` whose result meets
every demand of every hypothesis on three coordinates that agrees with all answers on its
branch. -/
theorem three_dim_nested_strategy_intVal (R k : ℕ) (hR : R ≤ 2 ^ k) :
    ∃ S : Strat (Fin 3) (Fin 3 → ℝ), S.height ≤ 2 * ((2 * k + 3) * (k + 4)) ∧
      ∀ H : Hyp (Fin 3) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  refine three_dim_nested_strategy R k hR (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) ?_
  intro v
  have h1 : (v : ℝ) ≤ 2 * R := by
    have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
  rw [intVal, abs_le]
  constructor <;> linarith

end SPLP
