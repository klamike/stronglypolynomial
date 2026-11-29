import Mathlib
import SPLP.Amortized
import SPLP.StrictFeedback

/-!
# What a child search must guarantee, and what it buys for experts of arity `k`

One step of the recursive price search proposes a point `y`, runs a child search and charges
the experts by the feedback `feedback y x z` computed from the child's final point `x` and the
label `z` asked there. Labels are judged with the weak convention `Hyp.ConsistentAtPos`.

* `ChildBrings val H C t'`: the guarantee of a child search `C` for a hypothesis `H`. On every
  branch of `C` that `H` agrees with, the final point has every surplus of `H` at most `t'`,
  and `H` agrees with the final label.
* `feedback_of_childBrings`: under this guarantee with `t' > 0`, the feedback at any proposal
  `y` is right on every slot of `H` whose surplus at `y` is at least `t'` (this is
  `feedback_correct_pos` read for a child search).
* Witness: `walkChild n y` (`n` half steps from `y`, then one label). `walk_reaches_exists`
  describes its branches by label sequences, `walkChild_height` bounds its height by `n + 1`,
  and `walkChild_brings` shows `ChildBrings` with `t' = max (B₀ - n) 1 / 2` when the surpluses
  of `H` at `y` are integers with doubles at most `B₀`.
* Experts aligned with `H` (`trueExp H tup d₀`: `k` slots of `H` with their true demands)
  whose threshold is `t`:
  `gain_trueExp_nonneg_of_right`, `gain_trueExp_eq_one_of_hit`: if the feedback is right on
  the slots of surplus at least `t`, such an expert never loses, and it wins when one of its
  slots has surplus above `t`;
  `gain_trueExp_eq_one_of_hit_above`: if the feedback is right only on the slots of surplus at
  least `t' > t`, it wins when one of its slots has surplus at least `t'`.
* `attached_mass_light`, `attached_mass_heavy`: the family of aligned experts with slots drawn
  independently from a distribution `m` on the slots of `H` (weight `∏ q, m (tup q)`, total
  `1`) and the update `w ↦ w (1 + η gain)`. If the slots above the threshold have `m`-mass at
  least `γ`, the weight of the family after the update is at least
  `1 + η (1 - (1 - γ)^k)` when the child is at least as good as the experts' threshold
  (`t' ≤ t`), and at least `1 - η + 2 η (1 - (1 - γ)^k)` when it is not (`t < t'`).
  This is property (ii) of `WeightScheme` for one step, with
  `θ = 1 / (1 + η q)` respectively `θ = 1 / (1 - η + 2 η q)`, `q = 1 - (1 - γ)^k`.
* `attached_mass_of_child_light`, `attached_mass_of_child_heavy`: the same with the feedback
  taken from a child search satisfying `ChildBrings`.
* `walk_child_mass_root`: a complete instance. Root experts (threshold `0`, description
  `none`) of arity `k`, charged by the feedback of the walk child of `n` half steps.
-/

set_option linter.unusedSectionVars false

namespace SPLP

open Finset

variable {ι V : Type*}

/-! ### The half-step walk as a child search -/

theorem halfRun_congr (z z' : ℕ → ι → Bool) (p : ι → ℝ) :
    ∀ n, (∀ m, m < n → z m = z' m) → halfRun z p n = halfRun z' p n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show descentStep (1 / 2) (halfRun z p n) (z n) = descentStep (1 / 2) (halfRun z' p n) (z' n)
    rw [ih (fun m hm => h m (by omega)), h n (by omega)]

/-- A branch of `n` steps of the half-step walk from `p` is the run `halfRun z p` of a label
sequence `z` whose first `n` labels satisfy `ok` at the points of the run. -/
theorem walk_reaches_exists {ok : (ι → ℝ) → (ι → Bool) → Prop} (p : ι → ℝ) :
    ∀ n x, (Strat.iter (askStep (fun q : ι → ℝ => q) (descentStep (1 / 2))) n p).Reaches ok x →
      ∃ z : ℕ → ι → Bool, (∀ m, m < n → ok (halfRun z p m) (z m)) ∧ x = halfRun z p n := by
  intro n
  induction n with
  | zero =>
    intro x h
    cases h
    exact ⟨fun _ _ => false, fun m hm => absurd hm (Nat.not_lt_zero m), rfl⟩
  | succ n ih =>
    intro x h
    rw [Strat.iter_add] at h
    obtain ⟨x', h1, h2⟩ := (Strat.reaches_bind_iff _ _ _).1 h
    rw [Strat.iter] at h2
    obtain ⟨x'', h3, h4⟩ := (Strat.reaches_bind_iff _ _ _).1 h2
    obtain ⟨zn, hzn, rfl⟩ := (reaches_askStep_iff _ _ _ _).1 h3
    cases h4
    obtain ⟨z, hz, rfl⟩ := ih x' h1
    let z' : ℕ → ι → Bool := fun m => if m < n then z m else zn
    have hpre : ∀ m, m ≤ n → halfRun z' p m = halfRun z p m := fun m hm =>
      halfRun_congr z' z p m (fun j hj => by simp [z', show j < n by omega])
    refine ⟨z', fun m hm => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
      · rw [hpre m hlt.le]
        simpa [z', hlt] using hz m hlt
      · rw [hpre m le_rfl]
        simpa [z'] using hzn
    · show descentStep (1 / 2) (halfRun z p n) zn = descentStep (1 / 2) (halfRun z' p n) (z' n)
      rw [hpre n le_rfl]
      simp [z']

/-- The walk child: `n` half steps from `y` (ask at the current point, move every price by
`1/2` in the direction of its label), then one more label at the point reached. It returns
that point and that label. -/
noncomputable def walkChild (n : ℕ) (y : ι → ℝ) : Strat ι ((ι → ℝ) × (ι → Bool)) :=
  (Strat.iter (askStep (fun q : ι → ℝ => q) (descentStep (1 / 2))) n y).bind
    (fun x => .ask x (fun z => .done (x, z)))

theorem walkChild_height [Fintype ι] [DecidableEq ι] (n : ℕ) (y : ι → ℝ) :
    (walkChild n y).height ≤ n + 1 := by
  have h1 := Strat.iter_height_le (askStep (fun q : ι → ℝ => q) (descentStep (1 / 2))) 1
    (askStep_height _ _) n y
  have h2 := Strat.height_bind_le
    (Strat.iter (askStep (fun q : ι → ℝ => q) (descentStep (1 / 2))) n y)
    (fun x => (.ask x (fun z => .done (x, z)) : Strat ι ((ι → ℝ) × (ι → Bool)))) 1
    (fun x => Strat.height_ask_le (m := 0) (fun z => by simp [Strat.height]))
  unfold walkChild
  omega

/-! ### The guarantee of a child search -/

/-- **The guarantee of a child search for the hypothesis `H`.** On every branch of `C` that
`H` agrees with (weak convention), the returned point has every surplus of `H` at most `t'`,
and `H` agrees with the returned label at the returned point. -/
def ChildBrings (val : V → ℝ) (H : Hyp ι V) (C : Strat ι ((ι → ℝ) × (ι → Bool))) (t' : ℝ) :
    Prop :=
  ∀ xz, C.Reaches (fun p z => H.ConsistentAtPos val p z) xz →
    (∀ s ∈ H.S, H.surplus val xz.1 s ≤ t') ∧ H.ConsistentAtPos val xz.1 xz.2

/-- **Feedback from a child search.** If the child search `C` satisfies `ChildBrings` for `H`
with a positive `t'`, then on every branch of `C` that `H` agrees with, the feedback at any
proposal `y` computed from the child's result carries the sign of every slot of `H` whose
surplus at `y` is at least `t'`. -/
theorem feedback_of_childBrings (val : V → ℝ) (H : Hyp ι V)
    (C : Strat ι ((ι → ℝ) × (ι → Bool))) (t' : ℝ) (ht' : 0 < t')
    (hC : ChildBrings val H C t') (y : ι → ℝ) (xz : (ι → ℝ) × (ι → Bool))
    (hreach : C.Reaches (fun p z => H.ConsistentAtPos val p z) xz) :
    ∀ s ∈ H.S, t' ≤ H.surplus val y s → feedback y xz.1 xz.2 s.1 = s.2 :=
  feedback_correct_pos val H y xz.1 xz.2 t' ht' (hC xz hreach).1 (hC xz hreach).2

/-- **Witness: the walk child.** If the surpluses of `H` at `y` are integers whose doubles
are at most `B₀`, the walk child of `n` half steps from `y` satisfies `ChildBrings` with
`t' = max (B₀ - n) 1 / 2`. -/
theorem walkChild_brings (val : V → ℝ) (H : Hyp ι V) (y : ι → ℝ) (hint : H.IntAt val y)
    (B₀ : ℕ) (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val y s ≤ B₀) (n : ℕ) :
    ChildBrings val H (walkChild n y) (((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) / 2) := by
  intro xz h
  unfold walkChild at h
  obtain ⟨x, h1, h2⟩ := (Strat.reaches_bind_iff _ _ _).1 h
  cases h2 with
  | ask hok rest =>
    cases rest
    obtain ⟨z, hz, rfl⟩ := walk_reaches_exists y n x h1
    refine ⟨fun s hs => ?_, hok⟩
    have hb := (lockstep_pos_inv z y hint B₀ hB₀ n hz).2 s hs
    show H.surplus val (halfRun z y n) s ≤ _
    linarith

/-- The feedback of the walk child of `n` half steps from a point `y` with integer surpluses
is right on every slot of `H` whose surplus at `y` is at least `max (B₀ - n) 1 / 2`. -/
theorem walkChild_feedback (val : V → ℝ) (H : Hyp ι V) (y : ι → ℝ) (hint : H.IntAt val y)
    (B₀ : ℕ) (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val y s ≤ B₀) (n : ℕ)
    (xz : (ι → ℝ) × (ι → Bool))
    (hreach : (walkChild n y).Reaches (fun p z => H.ConsistentAtPos val p z) xz) :
    ∀ s ∈ H.S, ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) / 2 ≤ H.surplus val y s →
      feedback y xz.1 xz.2 s.1 = s.2 := by
  refine feedback_of_childBrings val H _ _ ?_ (walkChild_brings val H y hint B₀ hB₀ n) y xz hreach
  have : (1 : ℤ) ≤ max ((B₀ : ℤ) - n) 1 := le_max_right _ _
  have h1 : (1 : ℝ) ≤ ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) := by exact_mod_cast this
  linarith

/-! ### Charging the experts aligned with a hypothesis -/

section Charge

variable {k D : ℕ} [Fintype ι] [DecidableEq ι]
variable {val : V → ℝ} {H : Hyp ι V} {l : ℕ} {hist : ℕ → ι → ℝ}
  {d₀ : Option (Fin D × Slot ι)} {t : ℝ}

/-- Root experts (description `none`) have threshold `0`. -/
theorem thr_trueExp_none (val : V → ℝ) (H : Hyp ι V) (l : ℕ) (hist : ℕ → ι → ℝ)
    (tup : Fin k → Slot ι) :
    thr val l hist (trueExp (D := D) H tup none) = some 0 := by
  simp [thr, trueExp]

/-- An aligned expert with a pivot at an earlier level `j < l` has as threshold the surplus of
the pivot slot at the proposal of that level. -/
theorem thr_trueExp_pivot (val : V → ℝ) (H : Hyp ι V) (l : ℕ) (hist : ℕ → ι → ℝ)
    (tup : Fin k → Slot ι) (j : Fin D) (p : Slot ι) (hj : (j : ℕ) < l) :
    thr val l hist (trueExp H tup (some (j, p))) = some (H.surplus val (hist j) p) := by
  simp [thr, trueExp, hj, Hyp.surplus]

theorem util_trueExp_of_thr (tup : Fin k → Slot ι)
    (hthr : thr val l hist (trueExp H tup d₀) = some t) (q : Fin k) (y : ι → ℝ) :
    util (bidOf val l hist) (dirOf val l hist) (trueExp H tup d₀) (some q) y
      = H.surplus val y (tup q) - t := by
  rw [util_some_of_thr hthr]
  simp [trueExp, Hyp.surplus]
  ring

theorem pay_trueExp_of_thr (tup : Fin k → Slot ι)
    (hthr : thr val l hist (trueExp H tup d₀) = some t) (q : Fin k) (v : ι → Bool) :
    pay (dirOf val l hist) (trueExp H tup d₀) (some q) (vreal v)
      = if v (tup q).1 = (tup q).2 then 1 else -1 := by
  rw [pay_some_of_thr hthr]
  rfl

/-- **An aligned expert never loses** when the feedback is right on every slot of `H` whose
surplus is at least the expert's threshold. -/
theorem gain_trueExp_nonneg_of_right (tup : Fin k → Slot ι)
    (hthr : thr val l hist (trueExp H tup d₀) = some t) (y : ι → ℝ) (v : ι → Bool)
    (hv : ∀ s ∈ H.S, t ≤ H.surplus val y s → v s.1 = s.2) (htup : ∀ q, tup q ∈ H.S) :
    0 ≤ gain val l hist y v (trueExp H tup d₀) := by
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  cases o with
  | none => rw [pay_none]
  | some q =>
    have h0 : (0 : ℝ) ≤ H.surplus val y (tup q) - t := by
      rw [← util_trueExp_of_thr tup hthr q y, ho,
        ← util_none val l hist (trueExp H tup d₀) y]
      exact util_le_best _ _ _ _ _
    rw [pay_trueExp_of_thr tup hthr, if_pos (hv _ (htup q) (by linarith))]
    norm_num

/-- **An aligned expert wins** when the feedback is right on every slot of `H` whose surplus
is at least the expert's threshold and one of its slots has surplus above the threshold. -/
theorem gain_trueExp_eq_one_of_hit (tup : Fin k → Slot ι)
    (hthr : thr val l hist (trueExp H tup d₀) = some t) (y : ι → ℝ) (v : ι → Bool)
    (hv : ∀ s ∈ H.S, t ≤ H.surplus val y s → v s.1 = s.2) (htup : ∀ q, tup q ∈ H.S)
    (hhit : ∃ q, t < H.surplus val y (tup q)) :
    gain val l hist y v (trueExp H tup d₀) = 1 := by
  obtain ⟨q₀, hq₀⟩ := hhit
  have hbest : H.surplus val y (tup q₀) - t
      ≤ best (bidOf val l hist) (dirOf val l hist) (trueExp H tup d₀) y := by
    have := util_le_best (bidOf val l hist) (dirOf val l hist) (trueExp H tup d₀) (some q₀) y
    rwa [util_trueExp_of_thr tup hthr] at this
  refine le_antisymm (gain_bounds val l hist _ y v).2 ?_
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  cases o with
  | none =>
    rw [util_none] at ho
    linarith
  | some q =>
    rw [util_trueExp_of_thr tup hthr] at ho
    rw [pay_trueExp_of_thr tup hthr, if_pos (hv _ (htup q) (by linarith))]

/-- **An aligned expert wins above a higher threshold.** If the feedback is right only on the
slots of `H` whose surplus is at least `t' > t` and one of the expert's slots has surplus at
least `t'`, the expert wins. -/
theorem gain_trueExp_eq_one_of_hit_above (tup : Fin k → Slot ι)
    (hthr : thr val l hist (trueExp H tup d₀) = some t) (y : ι → ℝ) (v : ι → Bool)
    (t' : ℝ) (htt' : t < t') (hv : ∀ s ∈ H.S, t' ≤ H.surplus val y s → v s.1 = s.2)
    (htup : ∀ q, tup q ∈ H.S) (hhit : ∃ q, t' ≤ H.surplus val y (tup q)) :
    gain val l hist y v (trueExp H tup d₀) = 1 := by
  obtain ⟨q₀, hq₀⟩ := hhit
  have hbest : t' - t ≤ best (bidOf val l hist) (dirOf val l hist) (trueExp H tup d₀) y := by
    have := util_le_best (bidOf val l hist) (dirOf val l hist) (trueExp H tup d₀) (some q₀) y
    rw [util_trueExp_of_thr tup hthr] at this
    linarith
  refine le_antisymm (gain_bounds val l hist _ y v).2 ?_
  refine le_minPay _ _ _ _ _ _ (fun o ho => ?_)
  cases o with
  | none =>
    rw [util_none] at ho
    linarith
  | some q =>
    rw [util_trueExp_of_thr tup hthr] at ho
    rw [pay_trueExp_of_thr tup hthr, if_pos (hv _ (htup q) (by linarith))]

/-- A product weight vanishes on a tuple that leaves the support. -/
theorem prod_tuple_eq_zero_of_not_mem (m : Slot ι → ℝ) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (tup : Fin k → Slot ι) (h : ¬ ∀ q, tup q ∈ H.S) : ∏ q, m (tup q) = 0 := by
  obtain ⟨q, hq⟩ := not_forall.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ q) (hsupp _ hq)

/-- **Property (ii) for arity `k`, child at least as good as the threshold.** Aligned experts
with threshold `t`, slots drawn independently from a distribution `m` on the slots of `H`;
feedback `v` right on every slot of `H` of surplus at least `t` at `y`; the slots of surplus
above `t` have `m`-mass at least `γ`. After the update `w ↦ w (1 + η gain)` the weight of the
family, which was `1`, is at least `1 + η (1 - (1 - γ)^k)`. -/
theorem attached_mass_light (hthr : ∀ tup : Fin k → Slot ι,
      thr val l hist (trueExp H tup d₀) = some t) (y : ι → ℝ) (v : ι → Bool)
    (hv : ∀ s ∈ H.S, t ≤ H.surplus val y s → v s.1 = s.2)
    (m : Slot ι → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (hsum : ∑ s, m s = 1) (γ : ℝ)
    (hγ : γ ≤ ∑ s, if t < H.surplus val y s then m s else 0) (η : ℝ) (hη : 0 ≤ η) :
    1 + η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, (∏ q, m (tup q))
          * (1 + η * gain val l hist y v (trueExp H tup d₀)) := by
  have hhit := hit_mass m hm0 hsum (fun s => t < H.surplus val y s) γ hγ k
  have htot : ∑ tup : Fin k → Slot ι, ∏ q, m (tup q) = 1 := by
    rw [sum_prod_tuple, hsum, one_pow]
  have hterm : ∀ tup : Fin k → Slot ι,
      (∏ q, m (tup q)) + η * (if ∃ q, t < H.surplus val y (tup q) then ∏ q, m (tup q) else 0)
        ≤ (∏ q, m (tup q)) * (1 + η * gain val l hist y v (trueExp H tup d₀)) := by
    intro tup
    by_cases hall : ∀ q, tup q ∈ H.S
    · have hp : 0 ≤ ∏ q, m (tup q) := Finset.prod_nonneg (fun q _ => hm0 _)
      by_cases hex : ∃ q, t < H.surplus val y (tup q)
      · rw [if_pos hex, gain_trueExp_eq_one_of_hit tup (hthr tup) y v hv hall hex]
        linarith
      · rw [if_neg hex]
        have hg := gain_trueExp_nonneg_of_right tup (hthr tup) y v hv hall
        nlinarith [mul_nonneg hp (mul_nonneg hη hg)]
    · rw [prod_tuple_eq_zero_of_not_mem m hsupp tup hall]
      simp
  calc 1 + η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, ((∏ q, m (tup q))
          + η * (if ∃ q, t < H.surplus val y (tup q) then ∏ q, m (tup q) else 0)) := by
        rw [Finset.sum_add_distrib, htot, ← Finset.mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hhit hη]
    _ ≤ _ := Finset.sum_le_sum (fun tup _ => hterm tup)

/-- **Property (ii) for arity `k`, child weaker than the threshold.** As
`attached_mass_light`, but the feedback is right only on the slots of `H` of surplus at least
`t' > t`, and the slots of surplus at least `t'` have `m`-mass at least `γ`. The weight of the
family after the update is at least `1 - η + 2 η (1 - (1 - γ)^k)`: it grows when
`(1 - γ)^k < 1/2`. -/
theorem attached_mass_heavy (hthr : ∀ tup : Fin k → Slot ι,
      thr val l hist (trueExp H tup d₀) = some t) (y : ι → ℝ) (v : ι → Bool)
    (t' : ℝ) (htt' : t < t') (hv : ∀ s ∈ H.S, t' ≤ H.surplus val y s → v s.1 = s.2)
    (m : Slot ι → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (hsum : ∑ s, m s = 1) (γ : ℝ)
    (hγ : γ ≤ ∑ s, if t' ≤ H.surplus val y s then m s else 0) (η : ℝ) (hη : 0 ≤ η) :
    1 - η + 2 * η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, (∏ q, m (tup q))
          * (1 + η * gain val l hist y v (trueExp H tup d₀)) := by
  have hhit := hit_mass m hm0 hsum (fun s => t' ≤ H.surplus val y s) γ hγ k
  have htot : ∑ tup : Fin k → Slot ι, ∏ q, m (tup q) = 1 := by
    rw [sum_prod_tuple, hsum, one_pow]
  have hterm : ∀ tup : Fin k → Slot ι,
      (1 - η) * (∏ q, m (tup q))
        + 2 * η * (if ∃ q, t' ≤ H.surplus val y (tup q) then ∏ q, m (tup q) else 0)
        ≤ (∏ q, m (tup q)) * (1 + η * gain val l hist y v (trueExp H tup d₀)) := by
    intro tup
    by_cases hall : ∀ q, tup q ∈ H.S
    · have hp : 0 ≤ ∏ q, m (tup q) := Finset.prod_nonneg (fun q _ => hm0 _)
      by_cases hex : ∃ q, t' ≤ H.surplus val y (tup q)
      · rw [if_pos hex,
          gain_trueExp_eq_one_of_hit_above tup (hthr tup) y v t' htt' hv hall hex]
        linarith
      · rw [if_neg hex]
        have hg := (gain_bounds val l hist (trueExp H tup d₀) y v).1
        nlinarith [mul_nonneg hp hη]
    · rw [prod_tuple_eq_zero_of_not_mem m hsupp tup hall]
      simp
  calc 1 - η + 2 * η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, ((1 - η) * (∏ q, m (tup q))
          + 2 * η * (if ∃ q, t' ≤ H.surplus val y (tup q) then ∏ q, m (tup q) else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htot, ← Finset.mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hhit hη]
    _ ≤ _ := Finset.sum_le_sum (fun tup _ => hterm tup)

/-- `attached_mass_light` with the feedback of a child search: the child satisfies
`ChildBrings` with `0 < t' ≤ t`. -/
theorem attached_mass_of_child_light (hthr : ∀ tup : Fin k → Slot ι,
      thr val l hist (trueExp H tup d₀) = some t)
    (C : Strat ι ((ι → ℝ) × (ι → Bool))) (t' : ℝ) (ht' : 0 < t') (htt' : t' ≤ t)
    (hC : ChildBrings val H C t') (y : ι → ℝ) (xz : (ι → ℝ) × (ι → Bool))
    (hreach : C.Reaches (fun p z => H.ConsistentAtPos val p z) xz)
    (m : Slot ι → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (hsum : ∑ s, m s = 1) (γ : ℝ)
    (hγ : γ ≤ ∑ s, if t < H.surplus val y s then m s else 0) (η : ℝ) (hη : 0 ≤ η) :
    1 + η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, (∏ q, m (tup q))
          * (1 + η * gain val l hist y (feedback y xz.1 xz.2) (trueExp H tup d₀)) :=
  attached_mass_light hthr y _
    (fun s hs h => feedback_of_childBrings val H C t' ht' hC y xz hreach s hs (htt'.trans h))
    m hm0 hsupp hsum γ hγ η hη

/-- `attached_mass_heavy` with the feedback of a child search: the child satisfies
`ChildBrings` with `t' > t` and `t' > 0`. -/
theorem attached_mass_of_child_heavy (hthr : ∀ tup : Fin k → Slot ι,
      thr val l hist (trueExp H tup d₀) = some t)
    (C : Strat ι ((ι → ℝ) × (ι → Bool))) (t' : ℝ) (ht' : 0 < t') (htt' : t < t')
    (hC : ChildBrings val H C t') (y : ι → ℝ) (xz : (ι → ℝ) × (ι → Bool))
    (hreach : C.Reaches (fun p z => H.ConsistentAtPos val p z) xz)
    (m : Slot ι → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (hsum : ∑ s, m s = 1) (γ : ℝ)
    (hγ : γ ≤ ∑ s, if t' ≤ H.surplus val y s then m s else 0) (η : ℝ) (hη : 0 ≤ η) :
    1 - η + 2 * η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, (∏ q, m (tup q))
          * (1 + η * gain val l hist y (feedback y xz.1 xz.2) (trueExp H tup d₀)) :=
  attached_mass_heavy hthr y _ t' htt'
    (feedback_of_childBrings val H C t' ht' hC y xz hreach) m hm0 hsupp hsum γ hγ η hη

/-- **A complete instance: root experts charged by a walk child.** Root experts of arity `k`
(threshold `0`), a proposal `y` at which the surpluses of `H` are integers with doubles at
most `B₀`, the walk child of `n` half steps from `y`, a distribution `m` on the slots of `H`
that gives mass at least `γ` to the slots whose surplus at `y` is at least
`max (B₀ - n) 1 / 2`. On every branch of the child that `H` agrees with, the weight of the
aligned family after the update with the child's feedback is at least
`1 - η + 2 η (1 - (1 - γ)^k)`. -/
theorem walk_child_mass_root (val : V → ℝ) (H : Hyp ι V) (l : ℕ) (hist : ℕ → ι → ℝ)
    (y : ι → ℝ) (hint : H.IntAt val y) (B₀ : ℕ)
    (hB₀ : ∀ s ∈ H.S, 2 * H.surplus val y s ≤ B₀) (n : ℕ) (xz : (ι → ℝ) × (ι → Bool))
    (hreach : (walkChild n y).Reaches (fun p z => H.ConsistentAtPos val p z) xz)
    (m : Slot ι → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hsupp : ∀ s, s ∉ H.S → m s = 0)
    (hsum : ∑ s, m s = 1) (γ : ℝ)
    (hγ : γ ≤ ∑ s, if ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) / 2 ≤ H.surplus val y s
      then m s else 0) (η : ℝ) (hη : 0 ≤ η) :
    1 - η + 2 * η * (1 - (1 - γ) ^ k)
      ≤ ∑ tup : Fin k → Slot ι, (∏ q, m (tup q))
          * (1 + η * gain val l hist y (feedback y xz.1 xz.2)
              (trueExp (D := D) H tup none)) := by
  have hpos : (0 : ℝ) < ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) / 2 := by
    have : (1 : ℤ) ≤ max ((B₀ : ℤ) - n) 1 := le_max_right _ _
    have h1 : (1 : ℝ) ≤ ((max ((B₀ : ℤ) - n) 1 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  exact attached_mass_of_child_heavy (fun tup => thr_trueExp_none val H l hist tup)
    (walkChild n y) _ hpos hpos (walkChild_brings val H y hint B₀ hB₀ n) y xz hreach
    m hm0 hsupp hsum γ hγ η hη

end Charge

end SPLP
