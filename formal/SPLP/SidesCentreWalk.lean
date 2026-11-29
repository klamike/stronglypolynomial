import SPLP.SidesApproxCentre
import SPLP.SidesTol

/-!
# The half-step walk with approximate centres, and with checked labels

`SPLP/SidesApproxCentre.lean` shows that the threshold labels of an approximate centre are
ideal, and that labels passing the two cut checks of an arbitrary pair `y ∈ C`, `g ∈ orth C`
are ideal. This file feeds both to the walk theorem `sides_of_ideal_walk` and to its tolerance
version `sides_at_tolerance`. `N` is the number of coordinates and `halfRun z (fun _ => 0) n`
is the point of the walk after `n` half-steps from the origin.

* `sides_of_approxCentre_walk`: let `R ≥ 1`, `0 < ε`, `0 ≤ δ` and `4 (1 + δ) N² ε ≤ 1 - δ`.
  If at each step `n < 2R` the vector `y n` is an approximate centre (`IsApproxCentre`) at the
  current point and the labels are its threshold labels, then the point `x` after `2R` steps
  has `x i ≥ 1` for every `i` with a `+` witness of ratio at most `2 ^ (R - 1)` and `x i ≤ -1`
  for every `i` with such a `-` witness. `sides_of_approxCentre_walk_third` is the case
  `δ = 1/3`, `8 N² ε ≤ 1`.
* `sides_of_checked_walk`: the same conclusion when at each step `n < 2R` some `y n ∈ C` and
  `g n ∈ orth C`, **however obtained**, are such that every label `true` passes the `+` check
  of `y n` and every label `false` passes the `-` check of `g n` (`PlusCheck`, `MinusCheck`:
  `2N` inequalities per step).
* `sides_at_tolerance_approxCentre`, `sides_at_tolerance_checked`: the same with the
  hypotheses of `sides_at_tolerance`: every `τ`-robust side is decided when
  `1 / τ ≤ 2 ^ (R - 1)`.
* `exists_approxCentre_walk`: sequences of approximate centre pairs and labels along the walk
  exist (they are exact centres; no algorithm is given).

What is assumed: that the vectors `y n` (and `g n`) are given. Nothing here says how they are
computed or how many Newton steps that takes; see `SPLP/SidesWarmStart.lean` for what is
proved about starting points.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-- **The walk with approximate centres.** Let `R ≥ 1`, `0 < ε`, `0 ≤ δ` and
`4 (1 + δ) N² ε ≤ 1 - δ`. At each step `n < 2R` of the half-step walk from the origin let
`y n` be an approximate centre of `C` at the current point with tolerance `ε` and accuracy
`δ`, and let the label vector be the threshold labels of `y n`. Then the point `x` reached
after `2R` steps has `x i ≥ 1` if `i` has a `+` witness of ratio at most `2 ^ (R - 1)` and
`x i ≤ -1` if it has such a `-` witness. The cost of computing `y n` is not modelled. -/
theorem sides_of_approxCentre_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    (y : ℕ → ι → ℝ) (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → IsApproxCentre C ε δ (halfRun z (fun _ => 0) n) (y n))
    (hz : ∀ n, n < 2 * R → z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z
    (fun n hn => by rw [hz n hn]; exact approxCentreLabel_ideal C hε hδ0 hcond (hy n hn)) i

/-- **The walk with approximate centres of accuracy `1/3`**, at the tolerance `8 N² ε ≤ 1`
of the exact theorem `sides_of_centre_walk`. -/
theorem sides_of_approxCentre_walk_third (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) (hN : 8 * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1)
    (y : ℕ → ι → ℝ) (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → IsApproxCentre C ε (1 / 3) (halfRun z (fun _ => 0) n) (y n))
    (hz : ∀ n, n < 2 * R → z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_approxCentre_walk C R hR hε (by norm_num) (by linarith) y z hy hz i

/-- **The walk with checked labels.** Let `R ≥ 1`. At each step `n < 2R` of the half-step
walk from the origin let `y n ∈ C` and `g n ∈ orth C` be arbitrary vectors such that, at the
current point, every label `true` of `z n` passes the `+` check of `y n` and every label
`false` passes the `-` check of `g n`. Then the point `x` reached after `2R` steps has
`x i ≥ 1` if `i` has a `+` witness of ratio at most `2 ^ (R - 1)` and `x i ≤ -1` if it has
such a `-` witness. Nothing is assumed about how `y n` and `g n` were found. -/
theorem sides_of_checked_walk (C : Submodule ℝ (ι → ℝ)) (R : ℕ) (hR : 1 ≤ R)
    (y g : ℕ → ι → ℝ) (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → y n ∈ C) (hg : ∀ n, n < 2 * R → g n ∈ orth C)
    (hz : ∀ n, n < 2 * R → ∀ i,
      (z n i = true → PlusCheck (halfRun z (fun _ => 0) n) (y n) i) ∧
      (z n i = false → MinusCheck (halfRun z (fun _ => 0) n) (g n) i)) (i : ι) :
    (PlusWitness C R i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (MinusWitness C R i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_of_ideal_walk C R hR z
    (fun n hn => idealLabel_of_checks (hy n hn) (hg n hn) _ (hz n hn)) i

/-- **Approximate centres decide every robust side.** Let `τ > 0`, `R ≥ 1` and
`1 / τ ≤ 2 ^ (R - 1)`; let `0 < ε`, `0 ≤ δ` and `4 (1 + δ) N² ε ≤ 1 - δ`. If the labels at the
steps `n < 2R` are the threshold labels of approximate centres at the current point, the
point `x` after `2R` steps has `x i ≥ 1` for every `i` that is `τ`-robustly on the `+` side
and `x i ≤ -1` for every `i` that is `τ`-robustly on the `-` side. -/
theorem sides_at_tolerance_approxCentre (C : Submodule ℝ (ι → ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (R : ℕ) (hR : 1 ≤ R) (hτR : 1 / τ ≤ 2 ^ (R - 1)) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hcond : 4 * (1 + δ) * (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 - δ)
    (y : ℕ → ι → ℝ) (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → IsApproxCentre C ε δ (halfRun z (fun _ => 0) n) (y n))
    (hz : ∀ n, n < 2 * R → z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n)) (i : ι) :
    (RobustPlus C τ i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (RobustMinus C τ i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_at_tolerance C hτ R hR hτR z
    (fun n hn => by rw [hz n hn]; exact approxCentreLabel_ideal C hε hδ0 hcond (hy n hn)) i

/-- **Checked labels decide every robust side.** The tolerance version of
`sides_of_checked_walk`. -/
theorem sides_at_tolerance_checked (C : Submodule ℝ (ι → ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (R : ℕ) (hR : 1 ≤ R) (hτR : 1 / τ ≤ 2 ^ (R - 1)) (y g : ℕ → ι → ℝ) (z : ℕ → ι → Bool)
    (hy : ∀ n, n < 2 * R → y n ∈ C) (hg : ∀ n, n < 2 * R → g n ∈ orth C)
    (hz : ∀ n, n < 2 * R → ∀ i,
      (z n i = true → PlusCheck (halfRun z (fun _ => 0) n) (y n) i) ∧
      (z n i = false → MinusCheck (halfRun z (fun _ => 0) n) (g n) i)) (i : ι) :
    (RobustPlus C τ i → 1 ≤ halfRun z (fun _ => 0) (2 * R) i) ∧
    (RobustMinus C τ i → halfRun z (fun _ => 0) (2 * R) i ≤ -1) :=
  sides_at_tolerance C hτ R hR hτR z
    (fun n hn => idealLabel_of_checks (hy n hn) (hg n hn) _ (hz n hn)) i

/-- **Sequences satisfying the hypotheses exist.** For `0 < ε` and `0 ≤ δ` there are
sequences `y n`, `g n` and labels `z n` such that at every step `(y n, g n)` is an
approximate centre pair at the current point of the walk driven by `z` and `z n` is the
threshold label vector of `y n`. (The proof takes exact centres; it is not an algorithm.) -/
theorem exists_approxCentre_walk (C : Submodule ℝ (ι → ℝ)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) :
    ∃ (y g : ℕ → ι → ℝ) (z : ℕ → ι → Bool), ∀ n,
      IsApproxCentrePair C ε δ (halfRun z (fun _ => 0) n) (y n) (g n) ∧
        z n = centreLabel ε (halfRun z (fun _ => 0) n) (y n) := by
  obtain ⟨z, hz⟩ := exists_halfRun_labels
    (fun q => centreLabel ε q (Classical.choose (exists_isApproxCentre C hε hδ q)))
    (fun _ => (0 : ℝ))
  exact ⟨fun n => Classical.choose (exists_isApproxCentre C hε hδ (halfRun z (fun _ => 0) n)),
    fun n => Classical.choose (Classical.choose_spec
      (exists_isApproxCentre C hε hδ (halfRun z (fun _ => 0) n))), z,
    fun n => ⟨Classical.choose_spec (Classical.choose_spec
      (exists_isApproxCentre C hε hδ (halfRun z (fun _ => 0) n))), hz n⟩⟩

end SPLP
