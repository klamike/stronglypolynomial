import Mathlib
import SPLP.StrictFeedback

/-!
# Weak consistency: the root market on one coordinate with one demand value

The instance of the counterexample in `SPLP/StrictFail.lean`: one coordinate, the single
demand value `1` (`val1`), the hypothesis `x ≥ 1` (`hypGe`) and the labelling rule
"`true` iff `x < 1`" (`ruleLt`), which is weakly consistent with the hypothesis at every
point (`consistentPos_of_ruleLt`).

At the root only the experts with threshold `0` bid. Their gains are computed for the
feedback and the price ranges that occur (`gain_plus_true`, …, `gain_hasplus_neg`), and
`probe_facts` reads off the market lemma what a minimizer can be: it lies in `[0, 1]`, and it
is `1` only when the all-`+` expert weighs at least twice as much as the all-`-` expert.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

/-! ### One coordinate, one demand value -/

/-- The valuation with the single demand value `1`. -/
def val1 : Unit → ℝ := fun _ => 1

/-- The hypothesis with the single slot `+` and demand `1`: `x ≥ 1`. -/
def hypGe : Hyp Unit Unit := ⟨{((), true)}, ⟨_, Finset.mem_singleton_self _⟩, fun _ => ()⟩

/-- The labelling rule: `true` iff the queried price is below `1`. -/
noncomputable def ruleLt : List ℕ → (Unit → ℝ) → (Unit → Bool) := fun _ x _ => decide (x () < 1)

/-- Every record whose labels come from `ruleLt` is weakly consistent with `hypGe`. -/
theorem consistentPos_of_ruleLt {E : Type*} (X : Exec Unit E) :
    ∀ pos, X.LabelsFrom ruleLt pos → X.ConsistentPos val1 hypGe := by
  induction X with
  | leaf x wOut => intro _ _; trivial
  | node T y z child w x ih =>
    intro pos h τ
    refine ⟨?_, ih τ _ (h τ).2⟩
    intro s hs _ hpos
    have hs' : s = ((), true) := by simpa [hypGe] using hs
    subst hs'
    have hlt : (child τ).x () < 1 := by
      have h1 : (0 : ℝ) < 1 - sgn true * (child τ).x () := hpos
      rw [sgn_true] at h1
      linarith
    rw [(h τ).1]
    simp [ruleLt, hlt]

section D1

variable {k D : ℕ}

/-- The expert guessing the slot `+` everywhere, threshold `0`. -/
def ePlus : Expert Unit Unit k D := (fun _ => ((), true), fun _ => (), none)

/-- The expert guessing the slot `-` everywhere, threshold `0`. -/
def eMinus : Expert Unit Unit k D := (fun _ => ((), false), fun _ => (), none)

/-- The expert guessing `+` in its first position and `-` elsewhere, threshold `0`. -/
def eMix : Expert Unit Unit k D := (fun q => ((), decide ((q : ℕ) = 0)), fun _ => (), none)

variable (hist : ℕ → Unit → ℝ)

theorem thr_d1_none (e : Expert Unit Unit k D) (he : e.2.2 = none) :
    thr val1 0 hist e = some 0 := by
  obtain ⟨s, b, d⟩ := e
  simp only at he
  subst he
  rfl

theorem thr_d1_some (e : Expert Unit Unit k D) (he : e.2.2 ≠ none) :
    thr val1 0 hist e = none := by
  obtain ⟨s, b, d⟩ := e
  cases d with
  | none => exact absurd rfl he
  | some t =>
    obtain ⟨j, p, b'⟩ := t
    simp [thr]

theorem util_d1 (e : Expert Unit Unit k D) (he : e.2.2 = none) (q : Fin k) (y : Unit → ℝ) :
    util (bidOf val1 0 hist) (dirOf val1 0 hist) e (some q) y = 1 - sgn (e.1 q).2 * y () := by
  rw [util_some_of_thr (thr_d1_none hist e he)]
  show (1 : ℝ) - 0 - sgn (e.1 q).2 * y () = 1 - sgn (e.1 q).2 * y ()
  ring

theorem pay_d1 (e : Expert Unit Unit k D) (he : e.2.2 = none) (q : Fin k) (v : Unit → Bool) :
    pay (dirOf val1 0 hist) e (some q) (vreal v) = sgn (e.1 q).2 * sgn (v ()) := by
  rw [pay_some_of_thr (thr_d1_none hist e he), sgn_mul_sgn]

/-- All slots `+`, price below `1`, feedback `true`: the expert wins. -/
theorem gain_plus_true (e : Expert Unit Unit k D) (he : e.2.2 = none)
    (hall : ∀ q, (e.1 q).2 = true) (hk : 0 < k) {y : Unit → ℝ} {v : Unit → Bool}
    (hy : y () < 1) (hv : v () = true) : gain val1 0 hist y v e = 1 := by
  refine le_antisymm (gain_bounds val1 0 hist e y v).2 ?_
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  cases o with
  | none =>
    exfalso
    have h1 := util_le_best (bidOf val1 0 hist) (dirOf val1 0 hist) e (some ⟨0, hk⟩) y
    rw [← ho, util_none, util_d1 hist e he, hall, sgn_true] at h1
    linarith
  | some q =>
    rw [pay_d1 hist e he, hall, sgn_true, hv, sgn_true]
    norm_num

/-- All slots `+`, price `1`, feedback `false`: the expert is tied with its outside option
and loses. -/
theorem gain_plus_false (e : Expert Unit Unit k D) (he : e.2.2 = none)
    (hall : ∀ q, (e.1 q).2 = true) (hk : 0 < k) {y : Unit → ℝ} {v : Unit → Bool}
    (hy : y () = 1) (hv : v () = false) : gain val1 0 hist y v e = -1 := by
  refine le_antisymm ?_ (gain_bounds val1 0 hist e y v).1
  have hu : ∀ q, util (bidOf val1 0 hist) (dirOf val1 0 hist) e (some q) y = 0 := by
    intro q
    rw [util_d1 hist e he, hall q, sgn_true, hy]
    ring
  have hbest : util (bidOf val1 0 hist) (dirOf val1 0 hist) e (some ⟨0, hk⟩) y
      = best (bidOf val1 0 hist) (dirOf val1 0 hist) e y := by
    refine le_antisymm (util_le_best _ _ _ _ _) (best_le_of_forall _ _ _ _ _ (fun o => ?_))
    cases o with
    | none => exact le_of_eq (by rw [util_none, hu])
    | some q => exact le_of_eq (by rw [hu q, hu ⟨0, hk⟩])
  have h := minPay_le (bidOf val1 0 hist) (dirOf val1 0 hist) e y (vreal v) (some ⟨0, hk⟩) hbest
  rw [pay_d1 hist e he, hall, sgn_true, hv, sgn_false] at h
  have h' : gain val1 0 hist y v e ≤ 1 * -1 := h
  linarith

/-- All slots `+`, price above `1`: only the outside option is best, the gain is `0`. -/
theorem gain_plus_above (e : Expert Unit Unit k D) (he : e.2.2 = none)
    (hall : ∀ q, (e.1 q).2 = true) {y : Unit → ℝ} (v : Unit → Bool) (hy : 1 < y ()) :
    0 ≤ gain val1 0 hist y v e := by
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  cases o with
  | none => rw [pay_none]
  | some q =>
    exfalso
    have h1 := util_le_best (bidOf val1 0 hist) (dirOf val1 0 hist) e none y
    rw [← ho, util_none, util_d1 hist e he, hall q, sgn_true] at h1
    linarith

/-- A slot `-`, price at least `0`, feedback `true`: the expert loses. -/
theorem gain_minus_true (e : Expert Unit Unit k D) (he : e.2.2 = none) (qm : Fin k)
    (hq : (e.1 qm).2 = false) {y : Unit → ℝ} {v : Unit → Bool} (hy : 0 ≤ y ())
    (hv : v () = true) : gain val1 0 hist y v e = -1 := by
  refine le_antisymm ?_ (gain_bounds val1 0 hist e y v).1
  have hbest : util (bidOf val1 0 hist) (dirOf val1 0 hist) e (some qm) y
      = best (bidOf val1 0 hist) (dirOf val1 0 hist) e y := by
    refine le_antisymm (util_le_best _ _ _ _ _) (best_le_of_forall _ _ _ _ _ (fun o => ?_))
    rw [util_d1 hist e he qm, hq, sgn_false]
    cases o with
    | none => rw [util_none]; linarith
    | some q =>
      rw [util_d1 hist e he q]
      rcases sgn_cases (e.1 q).2 with h | h
      · rw [h]; linarith
      · rw [h]
  have h := minPay_le (bidOf val1 0 hist) (dirOf val1 0 hist) e y (vreal v) (some qm) hbest
  rw [pay_d1 hist e he, hq, sgn_false, hv, sgn_true] at h
  have h' : gain val1 0 hist y v e ≤ -1 * 1 := h
  linarith

/-- A slot `-`, positive price, feedback `false`: the expert wins. -/
theorem gain_minus_false (e : Expert Unit Unit k D) (he : e.2.2 = none) (qm : Fin k)
    (hq : (e.1 qm).2 = false) {y : Unit → ℝ} {v : Unit → Bool} (hy : 0 < y ())
    (hv : v () = false) : gain val1 0 hist y v e = 1 := by
  refine le_antisymm (gain_bounds val1 0 hist e y v).2 ?_
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  have hbig := util_le_best (bidOf val1 0 hist) (dirOf val1 0 hist) e (some qm) y
  rw [util_d1 hist e he qm, hq, sgn_false, ← ho] at hbig
  cases o with
  | none => rw [util_none] at hbig; linarith
  | some q =>
    rw [util_d1 hist e he q] at hbig
    rw [pay_d1 hist e he, hv, sgn_false]
    rcases sgn_cases (e.1 q).2 with h | h
    · rw [h] at hbig; linarith
    · rw [h]; norm_num

/-- A slot `+`, negative price, feedback `true`: the expert wins. -/
theorem gain_hasplus_neg (e : Expert Unit Unit k D) (he : e.2.2 = none) (qp : Fin k)
    (hq : (e.1 qp).2 = true) {y : Unit → ℝ} {v : Unit → Bool} (hy : y () < 0)
    (hv : v () = true) : gain val1 0 hist y v e = 1 := by
  refine le_antisymm (gain_bounds val1 0 hist e y v).2 ?_
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  have hbig := util_le_best (bidOf val1 0 hist) (dirOf val1 0 hist) e (some qp) y
  rw [util_d1 hist e he qp, hq, sgn_true, ← ho] at hbig
  cases o with
  | none => rw [util_none] at hbig; linarith
  | some q =>
    rw [util_d1 hist e he q] at hbig
    rw [pay_d1 hist e he, hv, sgn_true]
    rcases sgn_cases (e.1 q).2 with h | h
    · rw [h]; norm_num
    · rw [h] at hbig; linarith

theorem expert_all_true (e : Expert Unit Unit k D) (he : e.2.2 = none)
    (h : ∀ q, (e.1 q).2 = true) : e = ePlus := by
  obtain ⟨s, b, d⟩ := e
  simp only at he h
  subst he
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext q
    exact Prod.ext rfl (h q)
  · funext q
    rfl

theorem expert_all_false (e : Expert Unit Unit k D) (he : e.2.2 = none)
    (h : ∀ q, (e.1 q).2 = false) : e = eMinus := by
  obtain ⟨s, b, d⟩ := e
  simp only at he h
  subst he
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext q
    exact Prod.ext rfl (h q)
  · funext q
    rfl

/-- **What a minimizer of the root market looks like.** If the experts `eMix` and `eMinus`
have equal weight, a minimizer `y` satisfies `0 ≤ y ≤ 1`, and `y = 1` is possible only when
`ePlus` weighs at least twice as much as `eMinus`. -/
theorem probe_facts (hk : 2 ≤ k) (w : Expert Unit Unit k D → ℝ) (hw : ∀ e, 0 < w e)
    (heq : w eMix = w eMinus) (y : Unit → ℝ)
    (hmin : ∀ y', Phi val1 0 hist w y ≤ Phi val1 0 hist w y') :
    0 ≤ y () ∧ y () ≤ 1 ∧ (y () = 1 → 2 * w eMinus ≤ w ePlus) := by
  classical
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hmix0 : ((eMix : Expert Unit Unit k D).1 ⟨0, hk0⟩).2 = true := by simp [eMix]
  have hmix1 : ((eMix : Expert Unit Unit k D).1 ⟨1, hk1⟩).2 = false := by simp [eMix]
  have hPX : (ePlus : Expert Unit Unit k D) ≠ eMix := by
    intro h
    have h1 : ((ePlus : Expert Unit Unit k D).1 ⟨1, hk1⟩).2
        = ((eMix : Expert Unit Unit k D).1 ⟨1, hk1⟩).2 := by rw [h]
    rw [hmix1] at h1
    exact Bool.noConfusion h1
  have hPM : (ePlus : Expert Unit Unit k D) ≠ eMinus := by
    intro h
    have h1 : ((ePlus : Expert Unit Unit k D).1 ⟨0, hk0⟩).2
        = ((eMinus : Expert Unit Unit k D).1 ⟨0, hk0⟩).2 := by rw [h]
    exact Bool.noConfusion h1
  have hXM : (eMix : Expert Unit Unit k D) ≠ eMinus := by
    intro h
    have h1 : ((eMix : Expert Unit Unit k D).1 ⟨0, hk0⟩).2
        = ((eMinus : Expert Unit Unit k D).1 ⟨0, hk0⟩).2 := by rw [h]
    rw [hmix0] at h1
    exact Bool.noConfusion h1
  have hfalse : ∀ e : Expert Unit Unit k D, e ≠ ePlus → e.2.2 = none →
      ∃ q, (e.1 q).2 = false := by
    intro e hne he
    by_contra hcon
    exact hne (expert_all_true e he (fun q => by
      by_contra hq
      exact hcon ⟨q, by simpa using hq⟩))
  have htrue : ∀ e : Expert Unit Unit k D, e ≠ eMinus → e.2.2 = none →
      ∃ q, (e.1 q).2 = true := by
    intro e hne he
    by_contra hcon
    exact hne (expert_all_false e he (fun q => by
      by_contra hq
      exact hcon ⟨q, by simpa using hq⟩))
  -- positive price and feedback `false`
  have hdown : 0 < y () →
      w ePlus * gain val1 0 hist y (fun _ => false) (ePlus : Expert Unit Unit k D)
        + w eMix + w eMinus ≤ 0 := by
    intro hy
    have hsum := market_gain_le val1 0 hist w (fun e => (hw e).le) y hmin (fun _ => false)
    have h3 := sum_three_le (fun e => w e * gain val1 0 hist y (fun _ => false) e)
      ePlus eMix eMinus hPX hPM hXM (by
        intro e h1 _ _
        by_cases he : e.2.2 = none
        · obtain ⟨q, hq⟩ := hfalse e h1 he
          rw [gain_minus_false hist e he q hq hy rfl, mul_one]
          exact (hw e).le
        · rw [gain_of_inactive _ _ _ _ (thr_d1_some hist e he), mul_zero])
    rw [gain_minus_false hist eMix rfl ⟨1, hk1⟩ hmix1 hy rfl,
      gain_minus_false hist eMinus rfl ⟨0, hk0⟩ rfl hy rfl] at h3
    linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hneg
    rw [not_le] at hneg
    have hsum := market_gain_le val1 0 hist w (fun e => (hw e).le) y hmin (fun _ => true)
    have h3 := sum_three_le (fun e => w e * gain val1 0 hist y (fun _ => true) e)
      ePlus eMix eMinus hPX hPM hXM (by
        intro e _ _ h3
        by_cases he : e.2.2 = none
        · obtain ⟨q, hq⟩ := htrue e h3 he
          rw [gain_hasplus_neg hist e he q hq hneg rfl, mul_one]
          exact (hw e).le
        · rw [gain_of_inactive _ _ _ _ (thr_d1_some hist e he), mul_zero])
    rw [gain_hasplus_neg hist ePlus rfl ⟨0, hk0⟩ rfl hneg rfl,
      gain_hasplus_neg hist eMix rfl ⟨0, hk0⟩ hmix0 hneg rfl] at h3
    have hg := (gain_bounds val1 0 hist (eMinus : Expert Unit Unit k D) y (fun _ => true)).1
    have hm : -(w eMinus)
        ≤ w eMinus * gain val1 0 hist y (fun _ => true) (eMinus : Expert Unit Unit k D) := by
      nlinarith [hw (eMinus : Expert Unit Unit k D)]
    linarith [hw (ePlus : Expert Unit Unit k D)]
  · by_contra hgt
    rw [not_le] at hgt
    have h := hdown (by linarith)
    have hg := gain_plus_above hist (ePlus : Expert Unit Unit k D) rfl (fun _ => rfl)
      (fun _ => false) hgt
    have hp : 0 ≤ w ePlus * gain val1 0 hist y (fun _ => false) ePlus :=
      mul_nonneg (hw _).le hg
    linarith [hw (eMix : Expert Unit Unit k D), hw (eMinus : Expert Unit Unit k D)]
  · intro hy1
    have h := hdown (by linarith)
    rw [gain_plus_false hist ePlus rfl (fun _ => rfl) hk0 hy1 rfl] at h
    linarith

end D1

end SPLP
