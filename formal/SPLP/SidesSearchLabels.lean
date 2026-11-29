import SPLP.SidesSearchKappa
import SPLP.SidesTest
import SPLP.SidesCentre

/-!
# The searches with labels from tests and from analytic centres

`SPLP/SidesSearch.lean` and `SPLP/SidesSearchKappa.lean` assume that every answer on the
branch is an ideal label vector. `SPLP/SidesTest.lean` and `SPLP/SidesCut.lean` give three
sufficient conditions for a label vector to be ideal at a price vector `p`:

* it is `testLabel C d p` for some default `d`: `true` where the exact `+` test passes, else
  `false` where the exact `-` test passes, else `d` (`testLabel_ideal`);
* it is `tolLabel C ε θ d p`, the same with the tolerant tests, for `0 ≤ ε`, `θ ≤ 1/2` and
  `(N - 1) ε < θ / 2` (`tolLabel_ideal`);
* it is `centreLabel ε p y` for an exact centre `y` of `C` at `p` with tolerance `ε`
  (`IsCentre C ε p y`), for `0 < ε` and `8 N² ε ≤ 1` (`centreLabel_ideal`).

This file states the search theorems for answers of these three kinds.

## Results

* `reaches_ideal_of_test`, `reaches_ideal_of_tol`, `reaches_ideal_of_centre`: a branch of any
  strategy all of whose answers are of one of the three kinds is a branch with ideal answers.
  `exists_test_branch`, `exists_tol_branch`, `exists_centre_branch`: every strategy has such
  a branch.
* `sign_eq_side_of_test_search`, `sign_eq_side_of_tol_search`, `sign_eq_side_of_centre_search`:
  the recursive search `sideSearch ι (⌈log₂ (κ C)⌉₊ + 1)` has a branch with answers of the
  given kind, and on every such branch the result `x` has `x i > 0` exactly on the `+` side
  and `x i < 0` exactly on the `-` side.
* `sign_eq_side_of_labels_halving`: the halving strategy with at most
  `2N (⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉ + 3) + 1` label queries, for the three kinds of answers.
* `figure1_test_search`, `figure1_tol_search`, `figure1_centre_search`: the subspace of Figure 1
  with `R = 5`, tolerance `ε = 1/16`, threshold `θ = 1/2`, centre tolerance `ε = 1/32`.

## What this does not say

The tests and the centre condition are **predicates**, not procedures: a test "passes" if a
vector with certain properties exists, and `IsCentre` is an exact first-order condition.
Nothing here decides a test, computes a centre or an approximation of one, or bounds the cost
of doing so. The counts are label vectors asked; per query that is `2N` tests (two per
coordinate) or one centre.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι] {α : Type*}

/-! ### Branches with answers from tests and centres -/

/-- A branch whose answers are exact-test labels (with any defaults) has ideal answers. -/
theorem reaches_ideal_of_test (C : Submodule ℝ (ι → ℝ)) {S : Strat ι α} {a : α}
    (h : S.Reaches (fun p z => ∃ d, z = testLabel C d p) a) :
    S.Reaches (fun p z => IdealLabel C p z) a :=
  h.mono (fun p z hz => by obtain ⟨d, rfl⟩ := hz; exact testLabel_ideal C d p)

/-- A branch whose answers are tolerant-test labels (with any defaults) has ideal answers,
for `0 ≤ ε`, `θ ≤ 1/2` and `(N - 1) ε < θ / 2`. -/
theorem reaches_ideal_of_tol (C : Submodule ℝ (ι → ℝ)) {ε θ : ℝ} (hε : 0 ≤ ε)
    (hθ : θ ≤ 1 / 2) (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) {S : Strat ι α} {a : α}
    (h : S.Reaches (fun p z => ∃ d, z = tolLabel C ε θ d p) a) :
    S.Reaches (fun p z => IdealLabel C p z) a :=
  h.mono (fun p z hz => by
    obtain ⟨d, rfl⟩ := hz; exact tolLabel_ideal C hε hθ hmargin d p)

/-- A branch whose answers are the labels of exact centres has ideal answers, for `0 < ε` and
`8 N² ε ≤ 1`. -/
theorem reaches_ideal_of_centre (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) {S : Strat ι α} {a : α}
    (h : S.Reaches (fun p z => ∃ y, IsCentre C ε p y ∧ z = centreLabel ε p y) a) :
    S.Reaches (fun p z => IdealLabel C p z) a :=
  h.mono (fun p z hz => by
    obtain ⟨y, hy, rfl⟩ := hz; exact centreLabel_ideal C hε hN hy)

/-- Every strategy has a branch answered by the exact tests with a fixed default. -/
theorem exists_test_branch (C : Submodule ℝ (ι → ℝ)) (d : ι → Bool) (S : Strat ι α) :
    ∃ a, S.Reaches (fun p z => ∃ d, z = testLabel C d p) a := by
  obtain ⟨a, ha⟩ := Strat.exists_reaches_of_rule S (testLabel C d)
  exact ⟨a, ha.mono (fun p z hz => ⟨d, hz⟩)⟩

/-- Every strategy has a branch answered by the tolerant tests with a fixed default. -/
theorem exists_tol_branch (C : Submodule ℝ (ι → ℝ)) (ε θ : ℝ) (d : ι → Bool)
    (S : Strat ι α) : ∃ a, S.Reaches (fun p z => ∃ d, z = tolLabel C ε θ d p) a := by
  obtain ⟨a, ha⟩ := Strat.exists_reaches_of_rule S (tolLabel C ε θ d)
  exact ⟨a, ha.mono (fun p z hz => ⟨d, hz⟩)⟩

/-- Every strategy has a branch answered by exact centres, for `ε > 0`. -/
theorem exists_centre_branch (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε) (S : Strat ι α) :
    ∃ a, S.Reaches (fun p z => ∃ y, IsCentre C ε p y ∧ z = centreLabel ε p y) a := by
  obtain ⟨a, ha⟩ := Strat.exists_reaches_of_rule S
    (fun p => centreLabel ε p (Classical.choose (exists_isCentre C hε p)))
  exact ⟨a, ha.mono (fun p z hz =>
    ⟨_, Classical.choose_spec (exists_isCentre C hε p), hz⟩)⟩

/-! ### The recursive search -/

section Search

variable [DecidableEq ι] [Nonempty ι]

/-- **The recursive search with the exact tests.** For `R = ⌈log₂ (κ C)⌉₊ + 1`, the search
`sideSearch ι R` has a branch on which every answer is the label vector of the exact tests
at the queried point, and on every such branch the result `x` has `x i > 0` exactly on the `+`
side and `x i < 0` exactly on the `-` side. At most `2 r₀ (2N)^46` label vectors, each
standing for `2N` tests; the tests are predicates. -/
theorem sign_eq_side_of_test_search (C : Submodule ℝ (ι → ℝ)) :
    (∃ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ d, z = testLabel C d p) x) ∧
    ∀ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ d, z = testLabel C d p) x →
      ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  ⟨exists_test_branch C (fun _ => false) _, fun _ hx i =>
    sign_eq_side_of_ideal_search_logb C (reaches_ideal_of_test C hx) i⟩

/-- **The recursive search with the tolerant tests**, for `0 ≤ ε`, `θ ≤ 1/2` and
`(N - 1) ε < θ / 2`. The same statement with the label vectors of the tolerant tests. -/
theorem sign_eq_side_of_tol_search (C : Submodule ℝ (ι → ℝ)) {ε θ : ℝ} (hε : 0 ≤ ε)
    (hθ : θ ≤ 1 / 2) (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2) :
    (∃ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ d, z = tolLabel C ε θ d p) x) ∧
    ∀ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ d, z = tolLabel C ε θ d p) x →
      ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  ⟨exists_tol_branch C ε θ (fun _ => false) _, fun _ hx i =>
    sign_eq_side_of_ideal_search_logb C (reaches_ideal_of_tol C hε hθ hmargin hx) i⟩

/-- **The recursive search with one exact centre per query**, for `0 < ε` and `8 N² ε ≤ 1`.
The same statement with, at each queried point `p`, the label vector read off some exact
centre of `C` at `p` with tolerance `ε`. -/
theorem sign_eq_side_of_centre_search (C : Submodule ℝ (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1) :
    (∃ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ y, IsCentre C ε p y ∧ z = centreLabel ε p y) x) ∧
    ∀ x, (sideSearch ι (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1)).Reaches
      (fun p z => ∃ y, IsCentre C ε p y ∧ z = centreLabel ε p y) x →
      ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) :=
  ⟨exists_centre_branch C hε _, fun _ hx i =>
    sign_eq_side_of_ideal_search_logb C (reaches_ideal_of_centre C hε hN hx) i⟩

end Search

/-! ### The halving strategy -/

/-- **Halving with labels from tests or centres.** Let `0 ≤ ε`, `θ ≤ 1/2`,
`(N - 1) ε < θ / 2`, `0 < ε'` and `8 N² ε' ≤ 1`. For every subspace `C` there is a strategy
with at most `2N (⌈log₂ (⌈log₂ (κ C)⌉₊ + 1)⌉ + 3) + 1` label queries on every branch such
that, on every branch all of whose answers are exact-test labels, or all of whose answers are
tolerant-test labels, or all of whose answers are labels of exact centres with tolerance
`ε'`, the result `x` has `x i > 0` exactly on the `+` side and `x i < 0` exactly on the `-`
side; and it has a branch of each of the three kinds. Non-constructive. -/
theorem sign_eq_side_of_labels_halving [DecidableEq ι] (C : Submodule ℝ (ι → ℝ)) {ε θ ε' : ℝ}
    (hε : 0 ≤ ε) (hθ : θ ≤ 1 / 2) (hmargin : (Fintype.card ι - 1 : ℕ) * ε < θ / 2)
    (hε' : 0 < ε') (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε' ≤ 1) :
    ∃ S : Strat ι (ι → ℝ),
      S.height ≤ 2 * Fintype.card ι
        * (Nat.clog 2 (⌈Real.logb 2 (circuitImbalance C)⌉₊ + 1) + 3) + 1 ∧
      (∃ x, S.Reaches (fun p z => ∃ d, z = testLabel C d p) x) ∧
      (∃ x, S.Reaches (fun p z => ∃ d, z = tolLabel C ε θ d p) x) ∧
      (∃ x, S.Reaches (fun p z => ∃ y, IsCentre C ε' p y ∧ z = centreLabel ε' p y) x) ∧
      ∀ x, (S.Reaches (fun p z => ∃ d, z = testLabel C d p) x ∨
          S.Reaches (fun p z => ∃ d, z = tolLabel C ε θ d p) x ∨
          S.Reaches (fun p z => ∃ y, IsCentre C ε' p y ∧ z = centreLabel ε' p y) x) →
        ∀ i, (0 < x i ↔ PlusSide C i) ∧ (x i < 0 ↔ MinusSide C i) := by
  obtain ⟨S, hS, -, h⟩ := sign_eq_side_of_ideal_halving_logb C
  refine ⟨S, hS, exists_test_branch C (fun _ => false) S,
    exists_tol_branch C ε θ (fun _ => false) S, exists_centre_branch C hε' S, fun x hx => ?_⟩
  rcases hx with hx | hx | hx
  · exact h x (reaches_ideal_of_test C hx)
  · exact h x (reaches_ideal_of_tol C hε hθ hmargin hx)
  · exact h x (reaches_ideal_of_centre C hε' hN hx)

/-! ### Figure 1 -/

/-- **Figure 1, exact tests.** For `C = span {(1/16, 1)}` and `R = 5`, on every branch of the
recursive search answered by the exact tests both prices end at `≥ 1`; such a branch
exists. -/
theorem figure1_test_search :
    (∃ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ d, z = testLabel (Submodule.span ℝ {fig1}) d p) x) ∧
    ∀ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ d, z = testLabel (Submodule.span ℝ {fig1}) d p) x → ∀ i, 1 ≤ x i :=
  ⟨exists_test_branch _ (fun _ => false) _,
    fun x hx => figure1_search.2 x (reaches_ideal_of_test _ hx)⟩

/-- **Figure 1, tolerant tests** with tolerance `1/16` and threshold `1/2`. -/
theorem figure1_tol_search :
    (∃ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ d, z = tolLabel (Submodule.span ℝ {fig1}) (1 / 16) (1 / 2) d p) x) ∧
    ∀ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ d, z = tolLabel (Submodule.span ℝ {fig1}) (1 / 16) (1 / 2) d p) x →
      ∀ i, 1 ≤ x i :=
  ⟨exists_tol_branch _ _ _ (fun _ => false) _,
    fun x hx => figure1_search.2 x
      (reaches_ideal_of_tol _ (by norm_num) le_rfl (by norm_num) hx)⟩

/-- **Figure 1, centres** with tolerance `1/32` (`8 · 2² · (1/32) = 1`). -/
theorem figure1_centre_search :
    (∃ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ y, IsCentre (Submodule.span ℝ {fig1}) (1 / 32) p y ∧
        z = centreLabel (1 / 32) p y) x) ∧
    ∀ x, (sideSearch (Fin 2) 5).Reaches
      (fun p z => ∃ y, IsCentre (Submodule.span ℝ {fig1}) (1 / 32) p y ∧
        z = centreLabel (1 / 32) p y) x → ∀ i, 1 ≤ x i :=
  ⟨exists_centre_branch _ (by norm_num) _,
    fun x hx => figure1_search.2 x
      (reaches_ideal_of_centre _ (by norm_num) (by norm_num) hx)⟩

end SPLP
