import Mathlib
import SPLP.NestedChain

/-!
# The lift with an arbitrary certified inner search

`Nested.liftAt` puts a bisection of one coordinate in front of every query. What the proof of
`Nested.lift_reaches` uses of the bisection is only its last point. This file states the lift
for any inner search with that property, on any set `B` of new coordinates.

* `Nested.CertSearch A B R g g' srch`: for every outer point `x` on the grid `1 / 2 ^ g`
  (coordinates of `A`), `srch x` is a tree whose result is a point `p`; its queries and its
  result are on the grid `1 / 2 ^ g'` (coordinates of `A ∪ B`); and for every full integer
  hypothesis `D` with demands at most `R`: if all answers on a branch satisfy `Ok (A ∪ B) D`,
  then every answer at the result `p` that satisfies `Ok (A ∪ B) D` satisfies `Ok A D` at `x`.
* `Nested.liftBy srch T`: in front of every query `x` of `T` run `srch x`, ask at its result
  and pass the answer to `T`. `Nested.liftBy_reaches`, `Nested.liftBy_height`,
  `Nested.liftBy_grid`: a branch of the lift gives a branch of `T`; the lift asks `h + 1`
  queries for every query of `T` when the inner searches ask at most `h`.
* `Nested.bisSearch_cert` (the witness): the bisection of one coordinate `j ∉ A` is a certified
  search for `B = {j}` with `k + g + 2` queries and `g' = g + 1`. With it `liftBy` has the count
  of `liftAt`.

What a faster strategy needs. If, for a **pair** `B` of coordinates, a certified search with
`h` queries, `h` linear in `k + g`, were given by an explicit recursion, then by
`liftBy_reaches` and `liftBy_height` a two-coordinate tree with `q` queries would lift to `N`
coordinates with `q ∏ (h + 1)` queries, one factor for every two further coordinates: degree
`⌈N/2⌉` in `k` instead of `N - 1`. No such pair search is constructed here; the only witness
of `CertSearch` in this file is the bisection of a single coordinate.
-/

namespace SPLP

open Finset

namespace Strat

variable {ι α β : Type*}

theorem Forall.bind' {P : (ι → ℝ) → Prop} {Q : α → Prop} {Q' : β → Prop} {S : Strat ι α}
    {f : α → Strat ι β} (hS : S.Forall P Q) (hf : ∀ a, Q a → (f a).Forall P Q') :
    (S.bind f).Forall P Q' := by
  induction hS with
  | done h => exact hf _ h
  | ask h _ ih => exact .ask h ih

end Strat

namespace Nested

variable {ι : Type*} [DecidableEq ι]

/-- A certified inner search for the new coordinates `B`: see the module docstring. -/
structure CertSearch (A B : Finset ι) (R g g' : ℕ) (srch : (ι → ℝ) → Strat ι (ι → ℝ)) :
    Prop where
  grid : ∀ x, OnGrid A g x → (srch x).Forall (OnGrid (A ∪ B) g') (OnGrid (A ∪ B) g')
  cert : ∀ (D : Slot ι → ℤ), (∀ s, D s ≤ R) → ∀ (pos : Prop) (θ : ℝ), 0 ≤ θ →
    ∀ x, OnGrid A g x → ∀ p, (srch x).Reaches (Ok (A ∪ B) D pos θ) p →
      ∀ z, Ok (A ∪ B) D pos θ p z → Ok A D pos θ x z

/-- In front of every query `x` run the inner search `srch x`, ask at its result and pass the
answer on. -/
noncomputable def liftBy (srch : (ι → ℝ) → Strat ι (ι → ℝ)) : Strat ι Unit → Strat ι Unit
  | .done u => .done u
  | .ask x next => (srch x).bind (fun p => .ask p (fun z => liftBy srch (next z)))

/-- **A branch of the lift gives a branch of the lifted tree**, for any certified inner
search. -/
theorem liftBy_reaches {A B : Finset ι} {R g g' : ℕ} {srch : (ι → ℝ) → Strat ι (ι → ℝ)}
    (hs : CertSearch A B R g g' srch) (D : Slot ι → ℤ) (hD : ∀ s, D s ≤ R) (pos : Prop)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ T : Strat ι Unit, T.Forall (OnGrid A g) (fun _ => True) →
      ∀ a, (liftBy srch T).Reaches (Ok (A ∪ B) D pos θ) a → T.Reaches (Ok A D pos θ) a := by
  intro T
  induction T with
  | done u =>
    intro _ a h
    cases h
    exact .done _
  | ask x next ih =>
    intro hF a h
    rw [Strat.forall_ask_iff] at hF
    rw [liftBy, Strat.reaches_bind_iff] at h
    obtain ⟨p, hp, hrest⟩ := h
    cases hrest with
    | ask hok rest =>
      exact .ask (hs.cert D hD pos θ hθ x hF.1 p hp _ hok) (ih _ (hF.2 _) a rest)

/-- The lift asks `h + 1` queries for every query of the tree it lifts. -/
theorem liftBy_height [Fintype ι] (srch : (ι → ℝ) → Strat ι (ι → ℝ)) (h : ℕ)
    (hh : ∀ x, (srch x).height ≤ h) :
    ∀ T : Strat ι Unit, (liftBy srch T).height ≤ T.height * (h + 1) := by
  intro T
  induction T with
  | done a => simp [liftBy, Strat.height]
  | ask x next ih =>
    rw [liftBy]
    have hsup : ∀ z2, (next z2).height ≤ Finset.univ.sup fun z => (next z).height :=
      fun z2 => Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z2)
    refine (Strat.height_bind_le _ _
      ((Finset.univ.sup fun z => (next z).height) * (h + 1) + 1) (fun p => ?_)).trans ?_
    · refine Strat.height_ask_le fun z => (ih _).trans ?_
      exact Nat.mul_le_mul_right _ (hsup _)
    · have := hh x
      simp only [Strat.height]
      ring_nf
      omega

/-- The queries of the lift are on the finer grid in the coordinates of `A ∪ B`. -/
theorem liftBy_grid {A B : Finset ι} {R g g' : ℕ} {srch : (ι → ℝ) → Strat ι (ι → ℝ)}
    (hs : CertSearch A B R g g' srch) :
    ∀ T : Strat ι Unit, T.Forall (OnGrid A g) (fun _ => True) →
      (liftBy srch T).Forall (OnGrid (A ∪ B) g') (fun _ => True) := by
  intro T
  induction T with
  | done a => intro _; exact .done trivial
  | ask x next ih =>
    intro hF
    rw [Strat.forall_ask_iff] at hF
    rw [liftBy]
    exact (hs.grid x hF.1).bind' fun p hp => .ask hp (fun z => ih z (hF.2 z))

/-! ### The witness: the bisection of one coordinate -/

/-- The bisection of the coordinate `j` on the line through `x`, with the even end of the last
bracket as result. -/
noncomputable def bisSearch (j : ι) (g k : ℕ) (x : ι → ℝ) : Strat ι (ι → ℝ) :=
  inner (line x j g) j (fun lo => .done (line x j g (tstar lo))) (k + g + 2)
    (-2 ^ (k + g + 1))

theorem bisSearch_height [Fintype ι] (j : ι) (g k : ℕ) (x : ι → ℝ) :
    (bisSearch j g k x).height ≤ k + g + 2 := by
  have := inner_height (line x j g) j (fun lo => (.done (line x j g (tstar lo)) : Strat ι (ι → ℝ)))
    0 (fun lo => by simp [Strat.height]) (k + g + 2) (-2 ^ (k + g + 1))
  simpa [bisSearch] using this

/-- **The bisection is a certified search** for the single coordinate `j ∉ A`, for demands at
most `R ≤ 2 ^ k`, from the grid `1 / 2 ^ g` to the grid `1 / 2 ^ (g + 1)`. -/
theorem bisSearch_cert {A : Finset ι} {j : ι} (hj : j ∉ A) (R k : ℕ) (hR : R ≤ 2 ^ k) (g : ℕ) :
    CertSearch A {j} R g (g + 1) (bisSearch j g k) := by
  have hR' : (R : ℤ) ≤ 2 ^ k := by exact_mod_cast hR
  have hp1 : (2 : ℤ) ^ (k + g + 1) = 2 * (2 ^ g * 2 ^ k) := by ring
  have hp2 : (2 : ℤ) ^ (k + g + 2) = 4 * (2 ^ g * 2 ^ k) := by ring
  refine ⟨fun x hx => ?_, fun D hD pos θ hθ x hx p hp z hz => ?_⟩
  · rw [Finset.union_singleton]
    exact inner_forall _ _ _ (fun c => onGrid_line g hx c)
      (fun lo => .done (onGrid_line g hx _)) _ _
  · rw [Finset.union_singleton] at hp hz
    have hmul : ∀ e, 2 ^ g * D (j, e) ≤ 2 ^ g * (2 : ℤ) ^ k := fun e =>
      mul_le_mul_of_nonneg_left ((hD _).trans hR') (by positivity)
    have d1 := hmul true
    have d2 := hmul false
    obtain ⟨lo', hL, hH, hc⟩ := inner_reaches (line x j g) j _ (PL A j D x g) (PH A j D x g)
      (fun c z hok => inner_step hj D x g c z hok.1)
      (k + g + 2) (-2 ^ (k + g + 1)) p (Or.inl (by omega)) (Or.inl (by omega)) hp
    cases hc
    exact outer_step hj D pos hθ x g hx lo' hL hH z hz

end Nested

end SPLP
