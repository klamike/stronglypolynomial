import Mathlib
import SPLP.TwoDimUniform
import SPLP.TwoDimSix

/-!
# Two coordinates: classes of hypotheses that a tree of bounded height refutes

Preparation for `SPLP/TwoDimTriangle.lean` and `SPLP/TwoDimFormula.lean` (the number of queries
for every range). Notation as in `SPLP/TwoDimGap.lean`: a full hypothesis `d` on two coordinates
with integer demands; a query at the point with sum `σ` and difference `δ` has four answers, and
an answer that agrees with `d` gives one of the facts `SideLo d σ δ`, `SideHi d σ δ`,
`DiffLo d δ σ`, `DiffHi d δ σ` (`TwoDim.rot_step_strong`).

* `TwoDim.Rng R d`: `d` is infeasible and all its demands are at most `R`.
* `TwoDim.Ref R b P`: some decision tree of height at most `b` has no branch that agrees with a
  hypothesis `d` with `Rng R d` and `P d`. `Ref.mono` (a smaller class, more queries),
  `Ref.query` (one query, a subtree for each of the four facts), `Ref.fastBox` (the strategy
  `TwoDim.fast` on a rectangle of `2^nu` by `2^nv`; the condition `Last` is needed only when
  `nu = 0` or `nv = 0`, `fast_no_reach_succ`).
* `TwoDim.Frame R`: four families of facts `L s δ`, `Rt s δ`, `D t σ`, `U t σ` with the rules
  used by the recursive strategies: the query rule, the rule for `fast`, moving a side outward,
  and eight rules that derive a fact on one side of a rectangle from a fact on an adjacent side
  and the range (for example `topL`: from `L s δ`, for `t ≥ 2R - 1 - s` and `t > δ`, the fact
  `U t (s + 1)`). `Frame.base` is the frame of the four facts above (`derived_*` are linear
  integer arithmetic); `Frame.transpose` exchanges sum and difference, `Frame.mirror` changes
  the sign of the difference. A statement proved for every frame holds in all eight
  orientations.
-/

namespace SPLP

namespace TwoDim

/-- An infeasible full hypothesis with integer demands at most `R`. -/
def Rng (R : ℤ) (d : Slot (Fin 2) → ℤ) : Prop :=
  (0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) ∧ ∀ s, d s ≤ R

/-- Some decision tree of height at most `b` has no branch that agrees at every query with a
hypothesis `d` such that `Rng R d` and `P d`. -/
def Ref (R : ℤ) (b : ℕ) (P : (Slot (Fin 2) → ℤ) → Prop) : Prop :=
  ∃ T : Strat (Fin 2) Unit, T.height ≤ b ∧ ∀ d, Rng R d → P d → ∀ a, ¬ T.Reaches (Cons d) a

theorem Ref.mono {R : ℤ} {b b' : ℕ} {P P' : (Slot (Fin 2) → ℤ) → Prop} (h : Ref R b' P')
    (hb : b' ≤ b) (hP : ∀ d, Rng R d → P d → P' d) : Ref R b P := by
  obtain ⟨T, hT, hr⟩ := h
  exact ⟨T, hT.trans hb, fun d hd hp a => hr d hd (hP d hd hp) a⟩

/-- One query at the point with sum `σ` and difference `δ`. -/
theorem Ref.query {R : ℤ} {b : ℕ} {P : (Slot (Fin 2) → ℤ) → Prop} (σ δ : ℤ)
    (h1 : Ref R b (fun d => P d ∧ SideLo d σ δ)) (h2 : Ref R b (fun d => P d ∧ SideHi d σ δ))
    (h3 : Ref R b (fun d => P d ∧ DiffLo d δ σ)) (h4 : Ref R b (fun d => P d ∧ DiffHi d δ σ)) :
    Ref R (b + 1) P := by
  obtain ⟨pp, hpp, rpp⟩ := h1
  obtain ⟨mm, hmm, rmm⟩ := h2
  obtain ⟨pm, hpm, rpm⟩ := h3
  obtain ⟨mp, hmp, rmp⟩ := h4
  refine ⟨qnode σ δ pp mm pm mp, qnode_height σ δ pp mm pm mp b hpp hmm hpm hmp,
    fun d hd hp a => ?_⟩
  exact qnode_no_reach d hd.1 σ δ pp mm pm mp (fun hs => rpp d hd ⟨hp, hs⟩)
    (fun hs => rmm d hd ⟨hp, hs⟩) (fun hs => rpm d hd ⟨hp, hs⟩) (fun hs => rmp d hd ⟨hp, hs⟩) a

/-- `fast_no_reach` for a rectangle with both sides longer than one: the condition `Last` is
not needed, because the first query is asked at the centre. -/
theorem fast_no_reach_succ (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ)
    (h1 : SideLo d lu δ₁) (h2 : SideHi d (lu + 2 ^ (nu + 1)) δ₂) (h3 : DiffLo d lv σ₁)
    (h4 : DiffHi d (lv + 2 ^ (nv + 1)) σ₂)
    (hc : Corners lu (lu + 2 ^ (nu + 1)) lv (lv + 2 ^ (nv + 1)) δ₁ δ₂ σ₁ σ₂) (a : Unit) :
    ¬ (fast (nu + 1) (nv + 1) lu lv δ₁ δ₂ σ₁ σ₂).Reaches (Cons d) a := by
  intro h
  rw [fast] at h
  have hpu : (2 : ℤ) ^ (nu + 1) = 2 ^ nu + 2 ^ nu := by ring
  have hpv : (2 : ℤ) ^ (nv + 1) = 2 ^ nv + 2 ^ nv := by ring
  have hu0 : (0 : ℤ) < 2 ^ nu := by positivity
  have hv0 : (0 : ℤ) < 2 ^ nv := by positivity
  cases h with
  | @ask x next z a hok rest =>
    have key := rot_step_strong d hinf (lu + 2 ^ nu) (lv + 2 ^ nv)
      (by simp only [pt_zero, pt_one]; ring) (by simp only [pt_zero, pt_one]; ring) hok
    obtain ⟨k1, k2, k3, k4⟩ := key
    unfold Corners at hc
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp only [hz0, hz1] at rest
    · refine fast_no_reach d hinf _ nu (nv + 1) lu lv δ₁ (lv + 2 ^ nv) σ₁ σ₂ a rfl h1
        (k2 hz0 hz1) h3 h4 ?_ (Or.inl ⟨nv, rfl, Or.inr rfl⟩) rest
      unfold Corners
      omega
    · refine fast_no_reach d hinf _ (nu + 1) nv lu lv δ₁ δ₂ σ₁ (lu + 2 ^ nu) a rfl h1 h2 h3
        (k4 hz0 hz1) ?_ (Or.inr ⟨nu, rfl, Or.inr rfl⟩) rest
      unfold Corners
      omega
    · refine fast_no_reach d hinf _ (nu + 1) nv lu (lv + 2 ^ nv) δ₁ δ₂ (lu + 2 ^ nu) σ₂ a rfl
        h1 h2 (k3 hz0 hz1) ?_ ?_ (Or.inr ⟨nu, rfl, Or.inl rfl⟩) rest
      · rw [add_assoc, ← hpv]; exact h4
      · unfold Corners
        omega
    · refine fast_no_reach d hinf _ nu (nv + 1) (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₂ σ₁ σ₂ a rfl
        (k1 hz0 hz1) ?_ h3 h4 ?_ (Or.inl ⟨nv, rfl, Or.inl rfl⟩) rest
      · rw [add_assoc, ← hpu]; exact h2
      · unfold Corners
        omega

/-- The strategy `fast` on the rectangle `(lu, lu + 2^nu) × (lv, lv + 2^nv)`. -/
theorem Ref.fastBox {R : ℤ} (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ)
    (hc : Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂)
    (hl : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂ ∨ (1 ≤ nu ∧ 1 ≤ nv)) :
    Ref R (nu + nv - 1) (fun d => SideLo d lu δ₁ ∧ SideHi d (lu + 2 ^ nu) δ₂ ∧
      DiffLo d lv σ₁ ∧ DiffHi d (lv + 2 ^ nv) σ₂) := by
  refine ⟨TwoDim.fast nu nv lu lv δ₁ δ₂ σ₁ σ₂, fast_height _ _ _ _ _ _ _ _ _ rfl,
    fun d hd hp a => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rcases hl with hl | ⟨hu, hv⟩
  · exact fast_no_reach d hd.1 _ _ _ _ _ _ _ _ _ a rfl h1 h2 h3 h4 hc hl
  · obtain ⟨nu, rfl⟩ : ∃ k, nu = k + 1 := ⟨nu - 1, by omega⟩
    obtain ⟨nv, rfl⟩ : ∃ k, nv = k + 1 := ⟨nv - 1, by omega⟩
    exact fast_no_reach_succ d hd.1 nu nv lu lv δ₁ δ₂ σ₁ σ₂ h1 h2 h3 h4 hc a

/-! ### Facts that follow from the range -/

section derived

variable (d : Slot (Fin 2) → ℤ) (R : ℤ)

theorem derived_topL (s δ t : ℤ) (hr : Rng R d) (h : SideLo d s δ) (ht : 2 * R - 1 - s ≤ t)
    (hδ : δ < t) : DiffHi d t (s + 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold SideLo at h
  unfold DiffHi
  omega

theorem derived_botL (s δ t : ℤ) (hr : Rng R d) (h : SideLo d s δ) (ht : 2 * R - 1 - s ≤ -t)
    (hδ : t < δ) : DiffLo d t (s + 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold SideLo at h
  unfold DiffLo
  omega

theorem derived_topR (s δ t : ℤ) (hr : Rng R d) (h : SideHi d s δ) (ht : 2 * R - 1 + s ≤ t)
    (hδ : δ < t) : DiffHi d t (s - 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold SideHi at h
  unfold DiffHi
  omega

theorem derived_botR (s δ t : ℤ) (hr : Rng R d) (h : SideHi d s δ) (ht : 2 * R - 1 + s ≤ -t)
    (hδ : t < δ) : DiffLo d t (s - 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold SideHi at h
  unfold DiffLo
  omega

theorem derived_rightD (t σ s : ℤ) (hr : Rng R d) (h : DiffLo d t σ) (hs : 2 * R - 1 - t ≤ s)
    (hσ : σ < s) : SideHi d s (t + 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold DiffLo at h
  unfold SideHi
  omega

theorem derived_leftD (t σ s : ℤ) (hr : Rng R d) (h : DiffLo d t σ) (hs : 2 * R - 1 - t ≤ -s)
    (hσ : s < σ) : SideLo d s (t + 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold DiffLo at h
  unfold SideLo
  omega

theorem derived_rightU (t σ s : ℤ) (hr : Rng R d) (h : DiffHi d t σ) (hs : 2 * R - 1 + t ≤ s)
    (hσ : σ < s) : SideHi d s (t - 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold DiffHi at h
  unfold SideHi
  omega

theorem derived_leftU (t σ s : ℤ) (hr : Rng R d) (h : DiffHi d t σ) (hs : 2 * R - 1 + t ≤ -s)
    (hσ : s < σ) : SideLo d s (t - 1) := by
  obtain ⟨hinf, hd⟩ := hr
  have a1 := hd (0, true); have a2 := hd (0, false); have a3 := hd (1, true)
  have a4 := hd (1, false)
  unfold DiffHi at h
  unfold SideLo
  omega

end derived

/-! ### Frames -/

/-- Four families of facts about a hypothesis, indexed by a side of a rectangle (`L`, `Rt`: the
value of the first coordinate, then the second coordinate of the query that produced the side;
`D`, `U`: the value of the second coordinate, then the first coordinate of the query), with the
rules that the recursive strategies use. -/
structure Frame (R : ℤ) where
  /-- `L s δ d`: the fact given by the answer that moves the lower side of the first coordinate
  to `s`, at a query whose second coordinate is `δ`. -/
  L : ℤ → ℤ → (Slot (Fin 2) → ℤ) → Prop
  /-- The same for the upper side of the first coordinate. -/
  Rt : ℤ → ℤ → (Slot (Fin 2) → ℤ) → Prop
  /-- `D t σ d`: the lower side of the second coordinate moves to `t`, at a query whose first
  coordinate is `σ`. -/
  D : ℤ → ℤ → (Slot (Fin 2) → ℤ) → Prop
  /-- The same for the upper side of the second coordinate. -/
  U : ℤ → ℤ → (Slot (Fin 2) → ℤ) → Prop
  query : ∀ (b : ℕ) (P : (Slot (Fin 2) → ℤ) → Prop) (σ δ : ℤ),
    Ref R b (fun d => P d ∧ L σ δ d) → Ref R b (fun d => P d ∧ Rt σ δ d) →
    Ref R b (fun d => P d ∧ D δ σ d) → Ref R b (fun d => P d ∧ U δ σ d) → Ref R (b + 1) P
  fast : ∀ (nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ),
    Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂ →
    (Last nu nv lu lv δ₁ δ₂ σ₁ σ₂ ∨ (1 ≤ nu ∧ 1 ≤ nv)) →
    Ref R (nu + nv - 1)
      (fun d => L lu δ₁ d ∧ Rt (lu + 2 ^ nu) δ₂ d ∧ D lv σ₁ d ∧ U (lv + 2 ^ nv) σ₂ d)
  slideL : ∀ d s s' δ, L s δ d → s' ≤ s → L s' δ d
  slideR : ∀ d s s' δ, Rt s δ d → s ≤ s' → Rt s' δ d
  slideD : ∀ d t t' σ, D t σ d → t' ≤ t → D t' σ d
  slideU : ∀ d t t' σ, U t σ d → t ≤ t' → U t' σ d
  topL : ∀ d s δ t, Rng R d → L s δ d → 2 * R - 1 - s ≤ t → δ < t → U t (s + 1) d
  botL : ∀ d s δ t, Rng R d → L s δ d → 2 * R - 1 - s ≤ -t → t < δ → D t (s + 1) d
  topR : ∀ d s δ t, Rng R d → Rt s δ d → 2 * R - 1 + s ≤ t → δ < t → U t (s - 1) d
  botR : ∀ d s δ t, Rng R d → Rt s δ d → 2 * R - 1 + s ≤ -t → t < δ → D t (s - 1) d
  rightD : ∀ d t σ s, Rng R d → D t σ d → 2 * R - 1 - t ≤ s → σ < s → Rt s (t + 1) d
  leftD : ∀ d t σ s, Rng R d → D t σ d → 2 * R - 1 - t ≤ -s → s < σ → L s (t + 1) d
  rightU : ∀ d t σ s, Rng R d → U t σ d → 2 * R - 1 + t ≤ s → σ < s → Rt s (t - 1) d
  leftU : ∀ d t σ s, Rng R d → U t σ d → 2 * R - 1 + t ≤ -s → s < σ → L s (t - 1) d

/-- The frame of the facts `SideLo`, `SideHi`, `DiffLo`, `DiffHi`: the first coordinate is the
sum `x₀ + x₁`, the second the difference `x₀ - x₁`. -/
def Frame.base (R : ℤ) : Frame R where
  L := fun s δ d => SideLo d s δ
  Rt := fun s δ d => SideHi d s δ
  D := fun t σ d => DiffLo d t σ
  U := fun t σ d => DiffHi d t σ
  query := fun _ _ σ δ h1 h2 h3 h4 => Ref.query σ δ h1 h2 h3 h4
  fast := fun nu nv lu lv δ₁ δ₂ σ₁ σ₂ hc hl => Ref.fastBox nu nv lu lv δ₁ δ₂ σ₁ σ₂ hc hl
  slideL := by
    intro d s s' δ h hs
    unfold SideLo at h ⊢
    omega
  slideR := by
    intro d s s' δ h hs
    unfold SideHi at h ⊢
    omega
  slideD := by
    intro d t t' σ h hs
    unfold DiffLo at h ⊢
    omega
  slideU := by
    intro d t t' σ h hs
    unfold DiffHi at h ⊢
    omega
  topL := fun d s δ t hr h ht hδ => derived_topL d R s δ t hr h ht hδ
  botL := fun d s δ t hr h ht hδ => derived_botL d R s δ t hr h ht hδ
  topR := fun d s δ t hr h ht hδ => derived_topR d R s δ t hr h ht hδ
  botR := fun d s δ t hr h ht hδ => derived_botR d R s δ t hr h ht hδ
  rightD := fun d t σ s hr h hs hσ => derived_rightD d R t σ s hr h hs hσ
  leftD := fun d t σ s hr h hs hσ => derived_leftD d R t σ s hr h hs hσ
  rightU := fun d t σ s hr h hs hσ => derived_rightU d R t σ s hr h hs hσ
  leftU := fun d t σ s hr h hs hσ => derived_leftU d R t σ s hr h hs hσ

theorem corners_transpose {s₁ s₂ d₁ d₂ δ₁ δ₂ σ₁ σ₂ : ℤ} (h : Corners s₁ s₂ d₁ d₂ δ₁ δ₂ σ₁ σ₂) :
    Corners d₁ d₂ s₁ s₂ σ₁ σ₂ δ₁ δ₂ := by
  unfold Corners at h ⊢
  omega

theorem last_transpose {nu nv : ℕ} {lu lv δ₁ δ₂ σ₁ σ₂ : ℤ}
    (h : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂ ∨ (1 ≤ nu ∧ 1 ≤ nv)) :
    Last nv nu lv lu σ₁ σ₂ δ₁ δ₂ ∨ (1 ≤ nv ∧ 1 ≤ nu) := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨h.2, h.1⟩

/-- The frame with the two coordinates exchanged. -/
def Frame.transpose {R : ℤ} (F : Frame R) : Frame R where
  L := F.D
  Rt := F.U
  D := F.L
  U := F.Rt
  query := fun b P σ δ h1 h2 h3 h4 => F.query b P δ σ h3 h4 h1 h2
  fast := fun nu nv lu lv δ₁ δ₂ σ₁ σ₂ hc hl =>
    (F.fast nv nu lv lu σ₁ σ₂ δ₁ δ₂ (corners_transpose hc) (last_transpose hl)).mono
      (by omega) (fun _ _ h => ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
  slideL := F.slideD
  slideR := F.slideU
  slideD := F.slideL
  slideU := F.slideR
  topL := F.rightD
  botL := F.leftD
  topR := F.rightU
  botR := F.leftU
  rightD := F.topL
  leftD := F.botL
  rightU := F.topR
  leftU := F.botR

theorem corners_mirror {s₁ s₂ d₁ w δ₁ δ₂ σ₁ σ₂ : ℤ}
    (h : Corners s₁ s₂ d₁ (d₁ + w) δ₁ δ₂ σ₁ σ₂) :
    Corners s₁ s₂ (-(d₁ + w)) (-(d₁ + w) + w) (-δ₁) (-δ₂) σ₂ σ₁ := by
  unfold Corners at h ⊢
  omega

theorem last_mirror {nu nv : ℕ} {lu lv δ₁ δ₂ σ₁ σ₂ : ℤ}
    (h : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂ ∨ (1 ≤ nu ∧ 1 ≤ nv)) :
    Last nu nv lu (-(lv + 2 ^ nv)) (-δ₁) (-δ₂) σ₂ σ₁ ∨ (1 ≤ nu ∧ 1 ≤ nv) := by
  rcases h with (⟨n, rfl, h⟩ | ⟨n, hn, h⟩) | h
  · refine Or.inl (Or.inl ⟨n, rfl, ?_⟩)
    have e : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  · exact Or.inl (Or.inr ⟨n, hn, h.symm⟩)
  · exact Or.inr h

/-- The frame with the sign of the second coordinate changed. -/
def Frame.mirror {R : ℤ} (F : Frame R) : Frame R where
  L := fun s δ => F.L s (-δ)
  Rt := fun s δ => F.Rt s (-δ)
  D := fun t σ => F.U (-t) σ
  U := fun t σ => F.D (-t) σ
  query := fun b P σ δ h1 h2 h3 h4 => F.query b P σ (-δ) h1 h2 h4 h3
  fast := fun nu nv lu lv δ₁ δ₂ σ₁ σ₂ hc hl =>
    (F.fast nu nv lu (-(lv + 2 ^ nv)) (-δ₁) (-δ₂) σ₂ σ₁ (corners_mirror hc) (last_mirror hl)).mono
      le_rfl (fun d _ h => ⟨h.1, h.2.1, h.2.2.2, by
        have e : -(lv + 2 ^ nv) + 2 ^ nv = -lv := by ring
        rw [e]
        exact h.2.2.1⟩)
  slideL := fun d s s' δ h hs => F.slideL d s s' (-δ) h hs
  slideR := fun d s s' δ h hs => F.slideR d s s' (-δ) h hs
  slideD := fun d t t' σ h hs => F.slideU d (-t) (-t') σ h (by omega)
  slideU := fun d t t' σ h hs => F.slideD d (-t) (-t') σ h (by omega)
  topL := fun d s δ t hr h ht hδ => F.botL d s (-δ) (-t) hr h (by omega) (by omega)
  botL := fun d s δ t hr h ht hδ => F.topL d s (-δ) (-t) hr h (by omega) (by omega)
  topR := fun d s δ t hr h ht hδ => F.botR d s (-δ) (-t) hr h (by omega) (by omega)
  botR := fun d s δ t hr h ht hδ => F.topR d s (-δ) (-t) hr h (by omega) (by omega)
  rightD := fun d t σ s hr h hs hσ => by
    have := F.rightU d (-t) σ s hr h (by omega) hσ
    rwa [show -t - 1 = -(t + 1) by ring] at this
  leftD := fun d t σ s hr h hs hσ => by
    have := F.leftU d (-t) σ s hr h (by omega) hσ
    rwa [show -t - 1 = -(t + 1) by ring] at this
  rightU := fun d t σ s hr h hs hσ => by
    have := F.rightD d (-t) σ s hr h (by omega) hσ
    rwa [show -t + 1 = -(t - 1) by ring] at this
  leftU := fun d t σ s hr h hs hσ => by
    have := F.leftD d (-t) σ s hr h (by omega) hσ
    rwa [show -t + 1 = -(t - 1) by ring] at this

end TwoDim

end SPLP
