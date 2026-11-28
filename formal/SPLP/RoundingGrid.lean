import Mathlib
import SPLP.Strict

/-!
# Rounding demands down to a grid: what exact labels give at grid points

Integer demands are rounded down to multiples of a grid step `g > 0` (`Hyp.floorTo`), and
labels are judged with the weak convention `Hyp.ConsistentAtPos` (a label is constrained only
when the maximum surplus is positive). All statements are about one query point; nothing here
is a statement about a run of the price search.

What is proved at points of the grid `g ℤ^ι` (`OnGrid`):

* `Hyp.floorTo_max_of_max`: a slot of maximum true surplus has maximum rounded surplus. The
  converse fails: several slots can tie for the rounded maximum while only one has the true
  maximum.
* `Hyp.exists_label_floorTo`: exact labels are correct on at least one slot of maximum rounded
  surplus. They need not be correct on the others (`RoundingStrict.single_fail`).
* `Hyp.floorTo_consistentAtPos_of_unique`: if one slot has strictly the largest rounded
  surplus, exact labels are labels for the rounded hypothesis. This needs the query point on
  the grid: at a point of the half grid `(g/2) ℤ^ι`, where the half-integral proposals of a
  price search on the rounded demands lie, it fails (`RoundingStrict.halfGrid_fail`).
* `Hyp.rankTo_consistentAtPos_iff`, `Hyp.rankTo_consistentAt_iff`: rounding with a rank inside
  each level. Replace the remainder `a mod g` of every demand by `ρ (a mod g)`, where `ρ` is
  strictly increasing on the remainders that occur, has values in `[0, g)` and is positive
  exactly on the positive remainders (`RankFor`). At every grid point the new hypothesis is
  consistent with exactly the same label vectors as the original one, in both conventions.
  `rankFor_remRank` gives such a `ρ` with values at most the number of slots (`remRank_le`)
  when `g` exceeds that number, so at grid points a hypothesis is label-equivalent to one with
  demands `g m + j`, `0 ≤ j ≤ |S|`. This holds at grid points only
  (`RoundingStrict.rank_offGrid_fail`).
* `Hyp.surplus_lt_of_floorTo_meets` and `Hyp.floorTo_consistentAtPos_of_near`: a point that
  meets the rounded demands leaves every true surplus below `g`; conversely, from any point `p`
  whose true surpluses are all below `g`, the direction from a grid point `x` to `p`
  (`dirLabel`) is a valid label for the rounded hypothesis at `x`. So the labels of the rounded
  problem on the grid are available without further queries once a solution of the rounded
  problem is known. `floorTo_labels_of_lockstep` (in `SPLP/RoundingStrict.lean`) obtains such
  a point from exact labels with a number of queries linear in the range.

`Hyp.ConsistentAtPos.transfer` is the general sufficient condition behind these statements.
The counterexamples are in `SPLP/RoundingStrict.lean`, the lower bound in
`SPLP/RoundingLower.lean`.
-/

namespace SPLP

variable {ι : Type*}

/-- The valuation of integer demands. -/
abbrev ival : ℤ → ℝ := fun v => (v : ℝ)

/-- The hypothesis with every demand rounded down to a multiple of `g`. -/
def Hyp.floorTo (g : ℤ) (H : Hyp ι ℤ) : Hyp ι ℤ where
  S := H.S
  ne := H.ne
  a := fun s => g * (H.a s / g)

/-- The hypothesis with every demand `g m + r`, `0 ≤ r < g`, replaced by `g m + ρ r`. -/
def Hyp.rankTo (g : ℤ) (ρ : ℤ → ℤ) (H : Hyp ι ℤ) : Hyp ι ℤ where
  S := H.S
  ne := H.ne
  a := fun s => g * (H.a s / g) + ρ (H.a s % g)

/-- The point `x` lies on the grid `g ℤ^ι`. -/
def OnGrid (g : ℤ) (x : ι → ℝ) : Prop := ∀ i, ∃ m : ℤ, x i = g * m

/-- The label vector pointing from `x` towards `p`. -/
noncomputable def dirLabel (x p : ι → ℝ) : ι → Bool := fun i => decide (x i < p i)

/-! ### A general sufficient condition -/

/-- If every slot of positive maximum surplus for `H'` at `x` has positive maximum surplus for
`H` at `x`, then labels for `H` at `x` are labels for `H'` at `x`. -/
theorem Hyp.ConsistentAtPos.transfer {V V' : Type*} {val : V → ℝ} {val' : V' → ℝ}
    {H : Hyp ι V} {H' : Hyp ι V'} {x : ι → ℝ} {z : ι → Bool}
    (h : H.ConsistentAtPos val x z)
    (hmax : ∀ s ∈ H'.S, (∀ u ∈ H'.S, H'.surplus val' x u ≤ H'.surplus val' x s) →
      0 < H'.surplus val' x s →
      s ∈ H.S ∧ (∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x s) ∧ 0 < H.surplus val x s) :
    H'.ConsistentAtPos val' x z := by
  intro s hs hm hpos
  obtain ⟨hsS, hm', hpos'⟩ := hmax s hs hm hpos
  exact h s hsS hm' hpos'

/-! ### Levels and remainders at grid points -/

/-- Comparison of `g L + r` with `0 ≤ r < g`: first the level `L`, then the remainder. -/
theorem lex_le_iff {g L L' r r' : ℤ} (hr : 0 ≤ r) (hrg : r < g) (hr' : 0 ≤ r') (hrg' : r' < g) :
    g * L + r ≤ g * L' + r' ↔ L < L' ∨ (L = L' ∧ r ≤ r') := by
  have hg : 0 ≤ g := by omega
  constructor
  · intro h
    rcases lt_trichotomy L L' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      exact Or.inr ⟨rfl, by linarith⟩
    · exfalso
      have h2 : g * (L' + 1) ≤ g * L := mul_le_mul_of_nonneg_left (by omega) hg
      rw [mul_add, mul_one] at h2
      linarith
  · rintro (h1 | ⟨rfl, h2⟩)
    · have h2 : g * (L + 1) ≤ g * L' := mul_le_mul_of_nonneg_left (by omega) hg
      rw [mul_add, mul_one] at h2
      linarith
    · linarith

theorem sp_onGrid {g : ℤ} {x : ι → ℝ} (hx : OnGrid g x) (s : Slot ι) :
    ∃ m : ℤ, sp x s = g * m := by
  obtain ⟨m, hm⟩ := hx s.1
  cases hb : s.2 with
  | true => exact ⟨m, by simp [sp, sgn, hb, hm]⟩
  | false => exact ⟨-m, by simp [sp, sgn, hb, hm]⟩

/-- At a grid point every slot has an integer level `L`: its rounded surplus is `g L`, its true
surplus is `g L + (a mod g)`, and its surplus after `rankTo` is `g L + ρ (a mod g)`. -/
theorem Hyp.surplus_decomp {g : ℤ} (H : Hyp ι ℤ) {x : ι → ℝ} (hx : OnGrid g x) (s : Slot ι) :
    ∃ L : ℤ, (H.floorTo g).surplus ival x s = ((g * L : ℤ) : ℝ) ∧
      H.surplus ival x s = ((g * L + H.a s % g : ℤ) : ℝ) ∧
      ∀ ρ : ℤ → ℤ, (H.rankTo g ρ).surplus ival x s = ((g * L + ρ (H.a s % g) : ℤ) : ℝ) := by
  obtain ⟨m, hm⟩ := sp_onGrid hx s
  have ha : ((H.a s : ℤ) : ℝ) = ((g * (H.a s / g) + H.a s % g : ℤ) : ℝ) := by
    rw [Int.mul_ediv_add_emod]
  refine ⟨H.a s / g - m, ?_, ?_, fun ρ => ?_⟩
  · simp only [Hyp.surplus, Hyp.floorTo, ival, hm]
    push_cast
    ring
  · simp only [Hyp.surplus, ival, hm]
    rw [ha]
    push_cast
    ring
  · simp only [Hyp.surplus, Hyp.rankTo, ival, hm]
    push_cast
    ring

/-! ### Rounding down -/

theorem Hyp.floorTo_le {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) (s : Slot ι) :
    (H.floorTo g).a s ≤ H.a s := by
  have h1 := Int.mul_ediv_add_emod (H.a s) g
  have h2 := Int.emod_nonneg (H.a s) hg.ne'
  simp only [Hyp.floorTo]
  linarith

theorem Hyp.lt_floorTo_add {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) (s : Slot ι) :
    H.a s < (H.floorTo g).a s + g := by
  have h1 := Int.mul_ediv_add_emod (H.a s) g
  have h2 := Int.emod_lt_of_pos (H.a s) hg
  simp only [Hyp.floorTo]
  linarith

/-- The rounded surplus is at most the true surplus, at every point. -/
theorem Hyp.floorTo_surplus_le {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) (x : ι → ℝ) (s : Slot ι) :
    (H.floorTo g).surplus ival x s ≤ H.surplus ival x s := by
  have h : (((H.floorTo g).a s : ℤ) : ℝ) ≤ ((H.a s : ℤ) : ℝ) := by
    exact_mod_cast H.floorTo_le hg s
  simp only [Hyp.surplus, ival]
  linarith

/-- **Meeting the rounded demands leaves every true surplus below `g`**, at every point. -/
theorem Hyp.surplus_lt_of_floorTo_meets {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x : ι → ℝ}
    (hmeet : ∀ s ∈ H.S, (H.floorTo g).surplus ival x s ≤ 0) :
    ∀ s ∈ H.S, H.surplus ival x s < g := by
  intro s hs
  have h := hmeet s hs
  have h2 : ((H.a s : ℤ) : ℝ) < (((H.floorTo g).a s + g : ℤ) : ℝ) := by
    exact_mod_cast H.lt_floorTo_add hg s
  push_cast at h2
  simp only [Hyp.surplus, ival] at h ⊢
  linarith

/-- At a grid point, a slot of maximum true surplus has maximum rounded surplus. -/
theorem Hyp.floorTo_max_of_max {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x : ι → ℝ}
    (hx : OnGrid g x) (s u : Slot ι) (h : H.surplus ival x u ≤ H.surplus ival x s) :
    (H.floorTo g).surplus ival x u ≤ (H.floorTo g).surplus ival x s := by
  obtain ⟨Ls, hs1, hs2, -⟩ := H.surplus_decomp hx s
  obtain ⟨Lu, hu1, hu2, -⟩ := H.surplus_decomp hx u
  rw [hs2, hu2] at h
  rw [hs1, hu1]
  have h' : g * Lu + H.a u % g ≤ g * Ls + H.a s % g := by exact_mod_cast h
  have hle : Lu ≤ Ls := by
    rcases (lex_le_iff (Int.emod_nonneg _ hg.ne') (Int.emod_lt_of_pos _ hg)
      (Int.emod_nonneg _ hg.ne') (Int.emod_lt_of_pos _ hg)).1 h' with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  exact_mod_cast mul_le_mul_of_nonneg_left hle hg.le

/-- At a grid point, a strictly larger rounded surplus is a strictly larger true surplus. -/
theorem Hyp.lt_of_floorTo_lt {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x : ι → ℝ}
    (hx : OnGrid g x) (s u : Slot ι)
    (h : (H.floorTo g).surplus ival x u < (H.floorTo g).surplus ival x s) :
    H.surplus ival x u < H.surplus ival x s := by
  by_contra hcon
  exact absurd (H.floorTo_max_of_max hg hx u s (not_lt.1 hcon)) (not_le.2 h)

/-- **Exact labels are correct on one rounded maximizer.** At a grid point, labels for `H`
are correct on at least one slot of maximum rounded surplus (when that maximum is positive). -/
theorem Hyp.exists_label_floorTo {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x : ι → ℝ}
    (hx : OnGrid g x) {z : ι → Bool} (h : H.ConsistentAtPos ival x z) :
    ∃ s ∈ H.S, (∀ u ∈ H.S, (H.floorTo g).surplus ival x u ≤ (H.floorTo g).surplus ival x s) ∧
      (0 < (H.floorTo g).surplus ival x s → z s.1 = s.2) := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image H.S (fun u => H.surplus ival x u) H.ne
  refine ⟨s, hs, fun u hu => H.floorTo_max_of_max hg hx s u (hmax u hu), fun hpos => ?_⟩
  exact h s hs hmax (lt_of_lt_of_le hpos (H.floorTo_surplus_le hg x s))

/-- **A unique rounded maximizer.** At a grid point where one slot has strictly the largest
rounded surplus, labels for `H` are labels for the rounded hypothesis. -/
theorem Hyp.floorTo_consistentAtPos_of_unique {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x : ι → ℝ}
    (hx : OnGrid g x) {z : ι → Bool} (h : H.ConsistentAtPos ival x z) (s₀ : Slot ι)
    (hs₀ : s₀ ∈ H.S)
    (huniq : ∀ u ∈ H.S, u ≠ s₀ →
      (H.floorTo g).surplus ival x u < (H.floorTo g).surplus ival x s₀) :
    (H.floorTo g).ConsistentAtPos ival x z := by
  refine h.transfer (fun s hs hm hpos => ?_)
  have hs' : s ∈ H.S := hs
  have hs0 : s = s₀ := by
    by_contra hne
    exact absurd (hm s₀ hs₀) (not_le.2 (huniq s hs' hne))
  have hpos0 : 0 < (H.floorTo g).surplus ival x s₀ := by
    rw [← hs0]
    exact hpos
  rw [hs0]
  refine ⟨hs₀, fun u hu => ?_, lt_of_lt_of_le hpos0 (H.floorTo_surplus_le hg x s₀)⟩
  by_cases hus : u = s₀
  · rw [hus]
  · exact (H.lt_of_floorTo_lt hg hx s₀ u (huniq u hu hus)).le

/-- **Labels from a point within `g`.** If every true surplus at `p` is below `g`, then at
every grid point `x` the direction from `x` to `p` is a label for the rounded hypothesis. -/
theorem Hyp.floorTo_consistentAtPos_of_near {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) {x p : ι → ℝ}
    (hx : OnGrid g x) (hp : ∀ s ∈ H.S, H.surplus ival p s < g) :
    (H.floorTo g).ConsistentAtPos ival x (dirLabel x p) := by
  rintro ⟨i, b⟩ hs - hpos
  have hs' : (i, b) ∈ H.S := hs
  obtain ⟨L, hL, -, -⟩ := H.surplus_decomp hx (i, b)
  have hge : (g : ℝ) ≤ (H.floorTo g).surplus ival x (i, b) := by
    rw [hL] at hpos ⊢
    have h1 : 0 < g * L := by exact_mod_cast hpos
    have h2 : 0 < L := by
      by_contra hcon
      have : g * L ≤ g * 0 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hg.le
      rw [mul_zero] at this
      linarith
    have h3 : g * 1 ≤ g * L := mul_le_mul_of_nonneg_left (by omega) hg.le
    rw [mul_one] at h3
    exact_mod_cast h3
  have h1 := H.floorTo_surplus_le hg x (i, b)
  have h2 := hp (i, b) hs'
  have hsp : sp x (i, b) < sp p (i, b) := by
    simp only [Hyp.surplus] at hge h1 h2
    linarith
  cases b with
  | true =>
    have : x i < p i := by simpa [sp, sgn] using hsp
    simp [dirLabel, this]
  | false =>
    have : p i < x i := by simpa [sp, sgn] using hsp
    simp [dirLabel, not_lt.2 this.le]

/-! ### Rounding with a rank inside each level -/

/-- `ρ` is a rank for the remainders of `H` modulo `g`: strictly increasing on the remainders
that occur, with values in `[0, g)`, and positive exactly on the positive remainders. -/
structure RankFor (g : ℤ) (ρ : ℤ → ℤ) (H : Hyp ι ℤ) : Prop where
  mono : ∀ s ∈ H.S, ∀ u ∈ H.S, H.a s % g < H.a u % g → ρ (H.a s % g) < ρ (H.a u % g)
  nonneg : ∀ s ∈ H.S, 0 ≤ ρ (H.a s % g)
  lt : ∀ s ∈ H.S, ρ (H.a s % g) < g
  pos : ∀ s ∈ H.S, (0 < ρ (H.a s % g) ↔ 0 < H.a s % g)

theorem RankFor.le_iff {g : ℤ} {ρ : ℤ → ℤ} {H : Hyp ι ℤ} (hρ : RankFor g ρ H) {s u : Slot ι}
    (hs : s ∈ H.S) (hu : u ∈ H.S) :
    ρ (H.a u % g) ≤ ρ (H.a s % g) ↔ H.a u % g ≤ H.a s % g := by
  constructor
  · intro h
    by_contra hcon
    exact absurd (hρ.mono s hs u hu (not_le.1 hcon)) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h1 | h1
    · exact (hρ.mono u hu s hs h1).le
    · rw [h1]

/-- At a grid point, `rankTo` keeps the order of the surpluses. -/
theorem Hyp.rankTo_le_iff {g : ℤ} (hg : 0 < g) {ρ : ℤ → ℤ} {H : Hyp ι ℤ} (hρ : RankFor g ρ H)
    {x : ι → ℝ} (hx : OnGrid g x) {s u : Slot ι} (hs : s ∈ H.S) (hu : u ∈ H.S) :
    (H.rankTo g ρ).surplus ival x u ≤ (H.rankTo g ρ).surplus ival x s ↔
      H.surplus ival x u ≤ H.surplus ival x s := by
  obtain ⟨Ls, -, hs2, hs3⟩ := H.surplus_decomp hx s
  obtain ⟨Lu, -, hu2, hu3⟩ := H.surplus_decomp hx u
  rw [hs2, hu2, hs3 ρ, hu3 ρ, Int.cast_le, Int.cast_le,
    lex_le_iff (hρ.nonneg u hu) (hρ.lt u hu) (hρ.nonneg s hs) (hρ.lt s hs),
    lex_le_iff (Int.emod_nonneg _ hg.ne') (Int.emod_lt_of_pos _ hg)
      (Int.emod_nonneg _ hg.ne') (Int.emod_lt_of_pos _ hg), hρ.le_iff hs hu]

/-- At a grid point, `rankTo` keeps the sign of every surplus. -/
theorem Hyp.rankTo_sign {g : ℤ} (hg : 0 < g) {ρ : ℤ → ℤ} {H : Hyp ι ℤ} (hρ : RankFor g ρ H)
    {x : ι → ℝ} (hx : OnGrid g x) {s : Slot ι} (hs : s ∈ H.S) :
    (0 ≤ (H.rankTo g ρ).surplus ival x s ↔ 0 ≤ H.surplus ival x s) ∧
    (0 < (H.rankTo g ρ).surplus ival x s ↔ 0 < H.surplus ival x s) := by
  obtain ⟨L, -, h2, h3⟩ := H.surplus_decomp hx s
  have hr0 := Int.emod_nonneg (H.a s) hg.ne'
  have hrg := Int.emod_lt_of_pos (H.a s) hg
  have hq0 := hρ.nonneg s hs
  have hqg := hρ.lt s hs
  have hpos := hρ.pos s hs
  have key1 := lex_le_iff (L := 0) (L' := L) (le_refl 0) hg hq0 hqg
  have key2 := lex_le_iff (L := 0) (L' := L) (le_refl 0) hg hr0 hrg
  have key3 := lex_le_iff (L := L) (L' := 0) hq0 hqg (le_refl 0) hg
  have key4 := lex_le_iff (L := L) (L' := 0) hr0 hrg (le_refl 0) hg
  simp only [mul_zero, add_zero] at key1 key2 key3 key4
  rw [h2, h3 ρ]
  constructor
  · rw [← Int.cast_zero, Int.cast_le, Int.cast_le, key1, key2]
    constructor <;> rintro (h | ⟨h, -⟩) <;> first | exact Or.inl h | exact Or.inr ⟨h, by omega⟩
  · rw [← Int.cast_zero, Int.cast_lt, Int.cast_lt, ← not_le, ← not_le, key3, key4]
    constructor
    · rintro h (h1 | ⟨h1, h2⟩)
      · exact h (Or.inl h1)
      · exact h (Or.inr ⟨h1, not_lt.1 (fun hc => absurd (hpos.1 hc) (not_lt.2 h2))⟩)
    · rintro h (h1 | ⟨h1, h2⟩)
      · exact h (Or.inl h1)
      · exact h (Or.inr ⟨h1, not_lt.1 (fun hc => absurd (hpos.2 hc) (not_lt.2 h2))⟩)

/-- **Rank rounding, weak convention.** At a grid point the hypothesis with ranked remainders
is consistent with exactly the label vectors the original hypothesis is consistent with. -/
theorem Hyp.rankTo_consistentAtPos_iff {g : ℤ} (hg : 0 < g) {ρ : ℤ → ℤ} {H : Hyp ι ℤ}
    (hρ : RankFor g ρ H) {x : ι → ℝ} (hx : OnGrid g x) (z : ι → Bool) :
    (H.rankTo g ρ).ConsistentAtPos ival x z ↔ H.ConsistentAtPos ival x z := by
  constructor
  · intro h s hs hmax hpos
    exact h s hs (fun u hu => (Hyp.rankTo_le_iff hg hρ hx hs hu).2 (hmax u hu))
      ((Hyp.rankTo_sign hg hρ hx hs).2.2 hpos)
  · intro h s hs hmax hpos
    have hs' : s ∈ H.S := hs
    exact h s hs' (fun u hu => (Hyp.rankTo_le_iff hg hρ hx hs' hu).1 (hmax u hu))
      ((Hyp.rankTo_sign hg hρ hx hs').2.1 hpos)

/-- **Rank rounding, the preprint's convention.** The same with `Hyp.ConsistentAt`. -/
theorem Hyp.rankTo_consistentAt_iff {g : ℤ} (hg : 0 < g) {ρ : ℤ → ℤ} {H : Hyp ι ℤ}
    (hρ : RankFor g ρ H) {x : ι → ℝ} (hx : OnGrid g x) (z : ι → Bool) :
    (H.rankTo g ρ).ConsistentAt ival x z ↔ H.ConsistentAt ival x z := by
  constructor
  · intro h s hs hmax hpos
    exact h s hs (fun u hu => (Hyp.rankTo_le_iff hg hρ hx hs hu).2 (hmax u hu))
      ((Hyp.rankTo_sign hg hρ hx hs).1.2 hpos)
  · intro h s hs hmax hpos
    have hs' : s ∈ H.S := hs
    exact h s hs' (fun u hu => (Hyp.rankTo_le_iff hg hρ hx hs' hu).1 (hmax u hu))
      ((Hyp.rankTo_sign hg hρ hx hs').1.1 hpos)

/-- A point that meets the ranked demands leaves every true surplus below `g`. -/
theorem Hyp.surplus_lt_of_rankTo_meets {g : ℤ} (hg : 0 < g) {ρ : ℤ → ℤ} {H : Hyp ι ℤ}
    (hρ : RankFor g ρ H) {x : ι → ℝ}
    (hmeet : ∀ s ∈ H.S, (H.rankTo g ρ).surplus ival x s ≤ 0) :
    ∀ s ∈ H.S, H.surplus ival x s < g := by
  intro s hs
  have h := hmeet s hs
  have h1 := H.lt_floorTo_add hg s
  have h2 := hρ.nonneg s hs
  have h3 : ((H.a s : ℤ) : ℝ) < (((H.rankTo g ρ).a s + g : ℤ) : ℝ) := by
    have : H.a s < (H.rankTo g ρ).a s + g := by
      simp only [Hyp.rankTo, Hyp.floorTo] at h1 ⊢
      linarith
    exact_mod_cast this
  push_cast at h3
  simp only [Hyp.surplus, ival] at h ⊢
  linarith

/-! ### A rank with at most `|S|` positive values -/

/-- The rank of a remainder: the number of remainders of `H` modulo `g`, together with zero,
that are smaller. -/
def remRank (g : ℤ) (H : Hyp ι ℤ) (r : ℤ) : ℤ :=
  (((insert 0 (H.S.image (fun s => H.a s % g))).filter (fun t => t < r)).card : ℤ)

/-- The ranks of the remainders that occur are at most the number of slots. -/
theorem remRank_le (g : ℤ) (H : Hyp ι ℤ) {s : Slot ι} (hs : s ∈ H.S) :
    remRank g H (H.a s % g) ≤ H.S.card := by
  have hsub : (insert 0 (H.S.image (fun s => H.a s % g))).filter (fun t => t < H.a s % g)
      ⊆ (insert 0 (H.S.image (fun s => H.a s % g))).erase (H.a s % g) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_erase.2 ⟨ht.2.ne, ht.1⟩
  have hmem : H.a s % g ∈ insert 0 (H.S.image (fun s => H.a s % g)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 : (insert 0 (H.S.image (fun s => H.a s % g))).card ≤ H.S.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  simp only [remRank]
  have : ((insert 0 (H.S.image (fun s => H.a s % g))).filter
      (fun t => t < H.a s % g)).card ≤ H.S.card := by omega
  exact_mod_cast this

/-- **A rank exists.** When the grid step exceeds the number of slots, `remRank` is a rank for
the remainders of `H`, with values at most `|S|` (`remRank_le`). -/
theorem rankFor_remRank {g : ℤ} (hg : 0 < g) (H : Hyp ι ℤ) (hS : (H.S.card : ℤ) < g) :
    RankFor g (remRank g H) H := by
  refine ⟨fun s hs u hu h => ?_, fun s _ => by simp [remRank], fun s hs =>
    lt_of_le_of_lt (remRank_le g H hs) hS, fun s hs => ?_⟩
  · simp only [remRank]
    have hss : (insert 0 (H.S.image (fun s => H.a s % g))).filter (fun t => t < H.a s % g)
        ⊂ (insert 0 (H.S.image (fun s => H.a s % g))).filter (fun t => t < H.a u % g) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.trans h⟩
      · have hmem : H.a s % g ∈ (insert 0 (H.S.image (fun s => H.a s % g))).filter
            (fun t => t < H.a u % g) :=
          Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs), h⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    exact_mod_cast Finset.card_lt_card hss
  · simp only [remRank]
    constructor
    · intro hpos
      by_contra hcon
      have h0 : H.a s % g = 0 := le_antisymm (not_lt.1 hcon) (Int.emod_nonneg _ hg.ne')
      rw [h0] at hpos
      have hempty : (insert 0 (H.S.image (fun s => H.a s % g))).filter (fun t => t < 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 (fun t ht => ?_)
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact lt_irrefl _
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
          exact not_lt.2 (Int.emod_nonneg _ hg.ne')
      rw [hempty] at hpos
      simp at hpos
    · intro hpos
      have hmem : (0 : ℤ) ∈ (insert 0 (H.S.image (fun s => H.a s % g))).filter
          (fun t => t < H.a s % g) :=
        Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hpos⟩
      exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩

end SPLP
