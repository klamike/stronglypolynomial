import Mathlib
import SPLP.TwoDimRef

/-!
# Two coordinates: the steps of the recursive strategy

Preparation for `SPLP/TwoDimTriangle.lean`. Notation of `SPLP/TwoDimRef.lean`: a frame `F` with
facts `F.L s δ`, `F.Rt s δ`, `F.D t σ`, `F.U t σ`, and `Ref R b P`: some tree of height at most
`b` refutes every infeasible hypothesis with demands at most `R` that satisfies `P`.

The states of the strategy are described by a bound `T` on `2R - 1 - s₁ - d₁`, where
`(s₁, d₁)` is the corner of the region: the centres that remain are the pairs `(s, d)` with
`s > s₁`, `d > d₁` and `s + d ≤ 2R - 1`, so `T - 2` bounds the length of the legs of the
triangle. Each of the following says that every state of one kind is refuted in `b` queries, in
every frame.

* `TriOK R b T`: the corner `(s₁, d₁)` with a fact `L s₁ δ₁` and a fact `D d₁ σ₁`, where one of
  the two records lies strictly inside (`d₁ < δ₁ ∨ s₁ < σ₁`) and `δ₁ ≤ d₁ + T - 1`,
  `σ₁ ≤ s₁ + T - 1`.
* `BoxOK R b T W H`: in addition a fact `Rt (s₁ + W) δ₂` with `d₁ < δ₂ ∨ σ₁ < s₁ + W` and
  `δ₂ ≤ d₁ + H - 1`.
* `SideOK R b T a g`: the same with `W = a` and `δ₂ = d₁ + g`; `LeftOK R b T W H g`: the same
  as `BoxOK` with `δ₁ = d₁ + g`.
* `DSOK R b T W`: facts `L s₁ 0` and `Rt (s₁ + W) 0` with `2R - 1 - s₁ ≤ T`;
  `HDOK R b T`: the fact `L s₁ 0` alone.

Leaves (all are calls of `TwoDim.fast` through `Frame.fast`, with the upper side, and in three
cases the right or the lower side, derived from the range): `box_fast`, `side_gap`, `left_gap`,
`corner_leaf`, `ds_fast`, `hd_base`, `box_zero_one`. Steps (one query each): `tri_step`,
`tri_base`, `box_step`, `ds_step`, `hd_step`, and `diamond_ref` for the first query at the
origin. The conditions of every step are linear inequalities between its parameters.
-/

namespace SPLP

namespace TwoDim

variable {R : ℤ}

/-- Corner states with a left and a lower record. -/
def TriOK (R : ℤ) (b : ℕ) (T : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ d₁ δ₁ σ₁ : ℤ), 2 * R - 1 - s₁ - d₁ ≤ T → (d₁ < δ₁ ∨ s₁ < σ₁) →
    δ₁ ≤ d₁ + T - 1 → σ₁ ≤ s₁ + T - 1 → Ref R b (fun d => F.L s₁ δ₁ d ∧ F.D d₁ σ₁ d)

/-- Corner states with a left, a right and a lower record. -/
def BoxOK (R : ℤ) (b : ℕ) (T W H : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ d₁ δ₁ δ₂ σ₁ : ℤ), 2 * R - 1 - s₁ - d₁ ≤ T → (d₁ < δ₁ ∨ s₁ < σ₁) →
    (d₁ < δ₂ ∨ σ₁ < s₁ + W) → δ₁ ≤ d₁ + T - 1 → δ₂ ≤ d₁ + H - 1 → σ₁ ≤ s₁ + T - 1 →
    Ref R b (fun d => F.L s₁ δ₁ d ∧ F.Rt (s₁ + W) δ₂ d ∧ F.D d₁ σ₁ d)

/-- `BoxOK` with the right record at `(s₁ + a, d₁ + g)`. -/
def SideOK (R : ℤ) (b : ℕ) (T a g : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ d₁ δ₁ σ₁ : ℤ), 2 * R - 1 - s₁ - d₁ ≤ T → (d₁ < δ₁ ∨ s₁ < σ₁) →
    δ₁ ≤ d₁ + T - 1 → σ₁ ≤ s₁ + T - 1 →
    Ref R b (fun d => F.L s₁ δ₁ d ∧ F.Rt (s₁ + a) (d₁ + g) d ∧ F.D d₁ σ₁ d)

/-- `BoxOK` with the left record at `(s₁, d₁ + g)`. -/
def LeftOK (R : ℤ) (b : ℕ) (T W H g : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ d₁ δ₂ σ₁ : ℤ), 2 * R - 1 - s₁ - d₁ ≤ T → (d₁ < δ₂ ∨ σ₁ < s₁ + W) →
    δ₂ ≤ d₁ + H - 1 → σ₁ ≤ s₁ + T - 1 →
    Ref R b (fun d => F.L s₁ (d₁ + g) d ∧ F.Rt (s₁ + W) δ₂ d ∧ F.D d₁ σ₁ d)

/-- Strips with both records at height `0`. -/
def DSOK (R : ℤ) (b : ℕ) (T W : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ : ℤ), 2 * R - 1 - s₁ ≤ T →
    Ref R b (fun d => F.L s₁ 0 d ∧ F.Rt (s₁ + W) 0 d)

/-- Half planes with the record at height `0`. -/
def HDOK (R : ℤ) (b : ℕ) (T : ℤ) : Prop :=
  ∀ (F : Frame R) (s₁ : ℤ), 2 * R - 1 - s₁ ≤ T → Ref R b (fun d => F.L s₁ 0 d)

theorem TriOK.mono {b b' : ℕ} {T T' : ℤ} (h : TriOK R b' T') (hb : b' ≤ b) (hT : T ≤ T') :
    TriOK R b T := fun F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4 =>
  (h F s₁ d₁ δ₁ σ₁ (by omega) h2 (by omega) (by omega)).mono hb (fun _ _ hp => hp)

theorem BoxOK.mono {b b' : ℕ} {T T' W W' H H' : ℤ} (h : BoxOK R b' T' W' H') (hb : b' ≤ b)
    (hT : T ≤ T') (hW : W = W') (hH : H ≤ H') : BoxOK R b T W H := by
  subst hW
  exact fun F s₁ d₁ δ₁ δ₂ σ₁ h1 h2 h3 h4 h5 h6 =>
    (h F s₁ d₁ δ₁ δ₂ σ₁ (by omega) h2 h3 (by omega) (by omega) (by omega)).mono hb
      (fun _ _ hp => hp)

theorem SideOK.mono {b b' : ℕ} {T T' a a' g g' : ℤ} (h : SideOK R b' T' a' g') (hb : b' ≤ b)
    (hT : T ≤ T') (ha : a = a') (hg : g = g') : SideOK R b T a g := by
  subst ha hg
  exact fun F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4 =>
    (h F s₁ d₁ δ₁ σ₁ (by omega) h2 (by omega) (by omega)).mono hb (fun _ _ hp => hp)

theorem LeftOK.mono {b b' : ℕ} {T T' W W' H H' g g' : ℤ} (h : LeftOK R b' T' W' H' g')
    (hb : b' ≤ b) (hT : T ≤ T') (hW : W = W') (hH : H ≤ H') (hg : g = g') :
    LeftOK R b T W H g := by
  subst hW hg
  exact fun F s₁ d₁ δ₂ σ₁ h1 h2 h3 h4 =>
    (h F s₁ d₁ δ₂ σ₁ (by omega) h2 (by omega) (by omega)).mono hb (fun _ _ hp => hp)

theorem DSOK.mono {b b' : ℕ} {T T' W W' : ℤ} (h : DSOK R b' T' W') (hb : b' ≤ b)
    (hT : T ≤ T') (hW : W = W') : DSOK R b T W := by
  subst hW
  exact fun F s₁ h1 => (h F s₁ (by omega)).mono hb (fun _ _ hp => hp)

theorem HDOK.mono {b b' : ℕ} {T T' : ℤ} (h : HDOK R b' T') (hb : b' ≤ b) (hT : T ≤ T') :
    HDOK R b T := fun F s₁ h1 => (h F s₁ (by omega)).mono hb (fun _ _ hp => hp)

theorem side_of_box {b : ℕ} {T a g HR : ℤ} (h : BoxOK R b T a HR) (hg : 1 ≤ g)
    (hHR : g + 1 ≤ HR) : SideOK R b T a g := fun F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4 =>
  h F s₁ d₁ δ₁ (d₁ + g) σ₁ h1 h2 (Or.inl (by omega)) h3 (by omega) h4

theorem left_of_box {b : ℕ} {T W H g : ℤ} (h : BoxOK R b T W H) (hg : 1 ≤ g)
    (hT : g + 1 ≤ T) : LeftOK R b T W H g := fun F s₁ d₁ δ₂ σ₁ h1 h2 h3 h4 =>
  h F s₁ d₁ (d₁ + g) δ₂ σ₁ h1 (Or.inl (by omega)) h2 (by omega) h3 h4

theorem box_of_tri {b : ℕ} {T W H : ℤ} (h : TriOK R b T) : BoxOK R b T W H :=
  fun F s₁ d₁ δ₁ _ σ₁ h1 h2 _ h4 _ h6 =>
    (h F s₁ d₁ δ₁ σ₁ h1 h2 h4 h6).mono le_rfl (fun _ _ hp => ⟨hp.1, hp.2.2⟩)

/-! ### Leaves -/

/-- A rectangle of `2^nu` by `2^nv` with both sides longer than one: `fast`, the upper side
derived from the left record. -/
theorem box_fast (nu nv : ℕ) (hnu : 1 ≤ nu) (hnv : 1 ≤ nv) :
    BoxOK R (nu + nv - 1) (2 ^ nv) (2 ^ nu) (2 ^ nv) := by
  intro F s₁ d₁ δ₁ δ₂ σ₁ h1 h2 h3 h4 h5 _
  have hc : Corners s₁ (s₁ + 2 ^ nu) d₁ (d₁ + 2 ^ nv) δ₁ δ₂ σ₁ (s₁ + 1) := by
    unfold Corners
    omega
  refine (F.fast nu nv s₁ d₁ δ₁ δ₂ σ₁ (s₁ + 1) hc (Or.inr ⟨hnu, hnv⟩)).mono le_rfl
    (fun d hr hp => ⟨hp.1, hp.2.1, hp.2.2, ?_⟩)
  exact F.topL d s₁ δ₁ (d₁ + 2 ^ nv) hr hp.1 (by omega) (by omega)

/-- A unit gap whose right record is at height `d₁ + g`: `fast` on the rows
`(d₁ + g - 2^n, d₁ + g + 2^n)`. -/
theorem side_gap (n : ℕ) {T g : ℤ} (hg : g ≤ 2 ^ n) (hT : T ≤ g + 2 ^ n) :
    SideOK R n T 1 g := by
  intro F s₁ d₁ δ₁ σ₁ h1 h2 h3 _
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have e : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have hc : Corners s₁ (s₁ + 2 ^ 0) (d₁ + g - 2 ^ n) (d₁ + g - 2 ^ n + 2 ^ (n + 1)) δ₁ (d₁ + g)
      σ₁ (s₁ + 1) := by
    unfold Corners
    omega
  have hl : Last 0 (n + 1) s₁ (d₁ + g - 2 ^ n) δ₁ (d₁ + g) σ₁ (s₁ + 1) :=
    Or.inl ⟨n, rfl, Or.inr (by ring)⟩
  refine (F.fast 0 (n + 1) s₁ (d₁ + g - 2 ^ n) δ₁ (d₁ + g) σ₁ (s₁ + 1) hc (Or.inl hl)).mono
    (by omega) (fun d hr hp => ⟨hp.1, ?_, ?_, ?_⟩)
  · rw [e0]
    exact hp.2.1
  · exact F.slideD d d₁ _ σ₁ hp.2.2 (by omega)
  · exact F.topL d s₁ δ₁ _ hr hp.1 (by omega) (by omega)

/-- A unit gap whose left record is at height `d₁ + 2^n`: `fast` on the rows
`(d₁, d₁ + 2^(n+1))`. -/
theorem left_gap (n : ℕ) {T H : ℤ} (hT : T ≤ 2 ^ (n + 1)) (hH : H ≤ 2 ^ (n + 1)) :
    LeftOK R n T 1 H (2 ^ n) := by
  intro F s₁ d₁ δ₂ σ₁ h1 h2 h3 _
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have e : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have hc : Corners s₁ (s₁ + 2 ^ 0) d₁ (d₁ + 2 ^ (n + 1)) (d₁ + 2 ^ n) δ₂ σ₁ (s₁ + 1) := by
    unfold Corners
    omega
  have hl : Last 0 (n + 1) s₁ d₁ (d₁ + 2 ^ n) δ₂ σ₁ (s₁ + 1) := Or.inl ⟨n, rfl, Or.inl rfl⟩
  refine (F.fast 0 (n + 1) s₁ d₁ (d₁ + 2 ^ n) δ₂ σ₁ (s₁ + 1) hc (Or.inl hl)).mono
    (by omega) (fun d hr hp => ⟨hp.1, ?_, hp.2.2, ?_⟩)
  · rw [e0]
    exact hp.2.1
  · exact F.topL d s₁ (d₁ + 2 ^ n) _ hr hp.1 (by omega) (by omega)

/-- A corner with no centre left: the left record one above the corner, the lower record not
to the right of it. -/
theorem corner_leaf (F : Frame R) (s t σ : ℤ) (hσ : σ ≤ s) (hT : 2 * R - 1 - s - t ≤ 1) :
    Ref R 0 (fun d => F.L s (t + 1) d ∧ F.D t σ d) := by
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
  have hc : Corners s (s + 2 ^ 0) t (t + 2 ^ 1) (t + 1) (t + 1) σ (s + 1) := by
    unfold Corners
    omega
  have hl : Last 0 1 s t (t + 1) (t + 1) σ (s + 1) := Or.inl ⟨0, rfl, Or.inl (by rw [e0])⟩
  refine (F.fast 0 1 s t (t + 1) (t + 1) σ (s + 1) hc (Or.inl hl)).mono le_rfl
    (fun d hr hp => ⟨hp.1, ?_, hp.2, ?_⟩)
  · exact F.rightD d t σ _ hr hp.2 (by omega) (by omega)
  · exact F.topL d s (t + 1) _ hr hp.1 (by omega) (by omega)

/-- A strip of width `2^nu` with both records at height `0`: `fast` on the rows
`(-2^n, 2^n)`, both of them derived from the left record. -/
theorem ds_fast (nu n : ℕ) : DSOK R (nu + n) (2 ^ n) (2 ^ nu) := by
  intro F s₁ h1
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have e : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have hc : Corners s₁ (s₁ + 2 ^ nu) (-2 ^ n) (-2 ^ n + 2 ^ (n + 1)) 0 0 (s₁ + 1) (s₁ + 1) := by
    unfold Corners
    omega
  have hl : Last nu (n + 1) s₁ (-2 ^ n) 0 0 (s₁ + 1) (s₁ + 1) :=
    Or.inl ⟨n, rfl, Or.inl (by ring)⟩
  refine (F.fast nu (n + 1) s₁ (-2 ^ n) 0 0 (s₁ + 1) (s₁ + 1) hc (Or.inl hl)).mono (by omega)
    (fun d hr hp => ⟨hp.1, hp.2, ?_, ?_⟩)
  · exact F.botL d s₁ 0 _ hr hp.1 (by omega) (by omega)
  · exact F.topL d s₁ 0 _ hr hp.1 (by omega) (by omega)

/-- A half plane that contains at most one centre: `fast` on a rectangle of `2` by `2`, with
three sides derived from the range. -/
theorem hd_base : HDOK R 1 1 := by
  intro F s₁ h1
  have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
  have hc : Corners s₁ (s₁ + 2 ^ 1) (-1) (-1 + 2 ^ 1) 0 0 (s₁ + 1) (s₁ + 1) := by
    unfold Corners
    omega
  refine (F.fast 1 1 s₁ (-1) 0 0 (s₁ + 1) (s₁ + 1) hc (Or.inr ⟨le_rfl, le_rfl⟩)).mono le_rfl
    (fun d hr hp => ?_)
  have hD : F.D (-1) (s₁ + 1) d := F.botL d s₁ 0 _ hr hp (by omega) (by omega)
  refine ⟨hp, ?_, hD, ?_⟩
  · have := F.rightD d (-1) (s₁ + 1) (s₁ + 2 ^ 1) hr hD (by omega) (by omega)
    simpa using this
  · exact F.topL d s₁ 0 _ hr hp (by omega) (by omega)

/-! ### Steps -/

/-- **A corner.** One query at `(s₁ + w, d₁ + w)`: the answers that move the corner leave a
corner with `T - w`; the other two leave a strip of width `w` (the second in the transposed
frame). -/
theorem tri_step {b : ℕ} {T w : ℤ} (hw : 1 ≤ w) (hw2 : 2 * w + 1 ≤ T)
    (hc : TriOK R b (T - w)) (hs : SideOK R b T w w) : TriOK R (b + 1) T := by
  intro F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4
  refine F.query b _ (s₁ + w) (d₁ + w) ?_ ?_ ?_ ?_
  · exact (hc F (s₁ + w) d₁ (d₁ + w) σ₁ (by omega) (Or.inl (by omega)) (by omega)
      (by omega)).mono le_rfl (fun _ _ hp => ⟨hp.2, hp.1.2⟩)
  · exact (hs F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4).mono le_rfl (fun _ _ hp => ⟨hp.1.1, hp.2, hp.1.2⟩)
  · exact (hc F s₁ (d₁ + w) δ₁ (s₁ + w) (by omega) (Or.inr (by omega)) (by omega)
      (by omega)).mono le_rfl (fun _ _ hp => ⟨hp.1.1, hp.2⟩)
  · exact (hs F.transpose d₁ s₁ σ₁ δ₁ (by omega) (by omega) h4 h3).mono le_rfl
      (fun _ _ hp => ⟨hp.1.2, hp.2, hp.1.1⟩)

/-- **The smallest corner**: at most one centre, one query. -/
theorem tri_base : TriOK R 1 2 := by
  intro F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4
  have hs : SideOK R 0 2 1 1 := side_gap 0 (by norm_num) (by norm_num)
  refine F.query 0 _ (s₁ + 1) (d₁ + 1) ?_ ?_ ?_ ?_
  · exact (corner_leaf F (s₁ + 1) d₁ σ₁ (by omega) (by omega)).mono le_rfl
      (fun _ _ hp => ⟨hp.2, hp.1.2⟩)
  · exact (hs F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4).mono le_rfl (fun _ _ hp => ⟨hp.1.1, hp.2, hp.1.2⟩)
  · exact (corner_leaf F.transpose (d₁ + 1) s₁ δ₁ (by omega) (by omega)).mono le_rfl
      (fun _ _ hp => ⟨hp.2, hp.1.1⟩)
  · exact (hs F.transpose d₁ s₁ σ₁ δ₁ (by omega) (by omega) h4 h3).mono le_rfl
      (fun _ _ hp => ⟨hp.1.2, hp.2, hp.1.1⟩)

/-- **A strip under the diagonal.** One query at `(s₁ + a, d₁ + 2^n)`, for a strip of width
`W` whose records allow the heights up to `d₁ + 2·2^n`: the answer that moves the upper side
leaves a rectangle for `fast`; the others leave the strip of width `a`, the strip of width
`W - a`, and the same strip above `d₁ + 2^n`. -/
theorem box_step {b : ℕ} {T W H a : ℤ} (n k : ℕ) (hH : H = 2 * 2 ^ n) (ha : 1 ≤ a)
    (haW : a < W) (hk : a ≤ 2 ^ k) (hW : W ≤ 2 ^ k + a) (hT : a + 2 ^ n + 1 ≤ T)
    (hb : k + n ≤ b) (hR : SideOK R b T a (2 ^ n)) (hL : LeftOK R b (T - a) (W - a) H (2 ^ n))
    (hD : BoxOK R b (T - 2 ^ n) W (2 ^ n)) : BoxOK R (b + 1) T W H := by
  intro F s₁ d₁ δ₁ δ₂ σ₁ h1 h2 h3 h4 h5 h6
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have hpk : (0 : ℤ) < 2 ^ k := by positivity
  have e : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have eW : s₁ + a + (W - a) = s₁ + W := by ring
  refine F.query b _ (s₁ + a) (d₁ + 2 ^ n) ?_ ?_ ?_ ?_
  · have h := hL F (s₁ + a) d₁ δ₂ σ₁ (by omega) (by rw [eW]; exact h3) (by omega) (by omega)
    rw [eW] at h
    exact h.mono le_rfl (fun _ _ hp => ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)
  · exact (hR F s₁ d₁ δ₁ σ₁ h1 h2 h4 h6).mono le_rfl
      (fun _ _ hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩)
  · exact (hD F s₁ (d₁ + 2 ^ n) δ₁ δ₂ (s₁ + a) (by omega) (Or.inr (by omega))
      (Or.inr (by omega)) (by omega) (by omega) (by omega)).mono le_rfl
      (fun _ _ hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩)
  · have hc : Corners (s₁ + a - 2 ^ k) (s₁ + a - 2 ^ k + 2 ^ (k + 1)) d₁ (d₁ + 2 ^ n) δ₁ δ₂ σ₁
        (s₁ + a) := by
      unfold Corners
      omega
    have hl : Last (k + 1) n (s₁ + a - 2 ^ k) d₁ δ₁ δ₂ σ₁ (s₁ + a) :=
      Or.inr ⟨k, rfl, Or.inr (by ring)⟩
    refine (F.fast (k + 1) n (s₁ + a - 2 ^ k) d₁ δ₁ δ₂ σ₁ (s₁ + a) hc (Or.inl hl)).mono
      (by omega) (fun d _ hp => ⟨?_, ?_, hp.1.2.2, hp.2⟩)
    · exact F.slideL d s₁ _ δ₁ hp.1.1 (by omega)
    · exact F.slideR d (s₁ + W) _ δ₂ hp.1.2.1 (by omega)

/-- The strip of width `2` whose records allow the heights up to `d₁ + 2`, in one query. -/
theorem box_zero_one : BoxOK R 1 2 2 2 := by
  intro F s₁ d₁ δ₁ δ₂ σ₁ h1 h2 h3 h4 h5 _
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
  have hs : SideOK R 0 2 1 1 := side_gap 0 (by norm_num) (by norm_num)
  refine F.query 0 _ (s₁ + 1) (d₁ + 1) ?_ ?_ ?_ ?_
  · have hc : Corners (s₁ + 1) (s₁ + 1 + 2 ^ 0) d₁ (d₁ + 2 ^ 1) (d₁ + 1) δ₂ σ₁ (s₁ + 1 + 1) := by
      unfold Corners
      omega
    have hl : Last 0 1 (s₁ + 1) d₁ (d₁ + 1) δ₂ σ₁ (s₁ + 1 + 1) :=
      Or.inl ⟨0, rfl, Or.inl (by rw [e0])⟩
    refine (F.fast 0 1 (s₁ + 1) d₁ (d₁ + 1) δ₂ σ₁ (s₁ + 1 + 1) hc (Or.inl hl)).mono le_rfl
      (fun d hr hp => ⟨hp.2, ?_, hp.1.2.2, ?_⟩)
    · rw [show s₁ + 1 + 2 ^ 0 = s₁ + 2 by rw [e0]; ring]
      exact hp.1.2.1
    · exact F.topL d (s₁ + 1) (d₁ + 1) _ hr hp.2 (by omega) (by omega)
  · exact (hs F s₁ d₁ δ₁ σ₁ h1 h2 h4 (by omega)).mono le_rfl
      (fun _ _ hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩)
  · have hc : Corners s₁ (s₁ + 2 ^ 1) (d₁ + 1) (d₁ + 1 + 2 ^ 0) δ₁ δ₂ (s₁ + 1) (s₁ + 1) := by
      unfold Corners
      omega
    have hl : Last 1 0 s₁ (d₁ + 1) δ₁ δ₂ (s₁ + 1) (s₁ + 1) :=
      Or.inr ⟨0, rfl, Or.inl (by rw [e0])⟩
    refine (F.fast 1 0 s₁ (d₁ + 1) δ₁ δ₂ (s₁ + 1) (s₁ + 1) hc (Or.inl hl)).mono le_rfl
      (fun d hr hp => ⟨hp.1.1, ?_, hp.2, ?_⟩)
    · rw [e1]
      exact hp.1.2.1
    · exact F.topL d s₁ δ₁ _ hr hp.1.1 (by omega) (by omega)
  · have hc : Corners s₁ (s₁ + 2 ^ 1) d₁ (d₁ + 2 ^ 0) δ₁ δ₂ σ₁ (s₁ + 1) := by
      unfold Corners
      omega
    have hl : Last 1 0 s₁ d₁ δ₁ δ₂ σ₁ (s₁ + 1) := Or.inr ⟨0, rfl, Or.inr (by rw [e0])⟩
    refine (F.fast 1 0 s₁ d₁ δ₁ δ₂ σ₁ (s₁ + 1) hc (Or.inl hl)).mono le_rfl
      (fun d _ hp => ⟨hp.1.1, ?_, hp.1.2.2, ?_⟩)
    · rw [e1]
      exact hp.1.2.1
    · rw [e0]
      exact hp.2

/-- **A strip across the axis.** One query at `(s₁ + a, 0)`: the answers that move a side of
the second coordinate leave a strip under the diagonal (the second in the mirrored frame). -/
theorem ds_step {b : ℕ} {T W H a : ℤ} (hH : 1 ≤ H) (ha : 1 ≤ a) (haW : a < W)
    (hT : a + 1 ≤ T) (hR : DSOK R b T a) (hL : DSOK R b (T - a) (W - a))
    (hD : BoxOK R b T W H) : DSOK R (b + 1) T W := by
  intro F s₁ h1
  have eW : s₁ + a + (W - a) = s₁ + W := by ring
  refine F.query b _ (s₁ + a) 0 ?_ ?_ ?_ ?_
  · have h := hL F (s₁ + a) (by omega)
    rw [eW] at h
    exact h.mono le_rfl (fun _ _ hp => ⟨hp.2, hp.1.2⟩)
  · exact (hR F s₁ h1).mono le_rfl (fun _ _ hp => ⟨hp.1.1, hp.2⟩)
  · exact (hD F s₁ 0 0 0 (s₁ + a) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
      (by omega) (by omega)).mono le_rfl (fun _ _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  · refine (hD F.mirror s₁ 0 0 0 (s₁ + a) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (by omega) (by omega) (by omega)).mono le_rfl (fun d _ hp => ⟨?_, ?_, ?_⟩)
    · show F.L s₁ (-0) d
      simpa using hp.1.1
    · show F.Rt (s₁ + W) (-0) d
      simpa using hp.1.2
    · show F.U (-0) (s₁ + a) d
      simpa using hp.2

/-- **A half plane.** One query at `(s₁ + w, 0)`: a corner (twice, the second in the mirrored
frame), the half plane beyond `s₁ + w`, and the strip of width `w`. -/
theorem hd_step {b : ℕ} {T w : ℤ} (hw : 1 ≤ w) (hT : w + 1 ≤ T) (hD : TriOK R b T)
    (hL : HDOK R b (T - w)) (hR : DSOK R b T w) : HDOK R (b + 1) T := by
  intro F s₁ h1
  refine F.query b _ (s₁ + w) 0 ?_ ?_ ?_ ?_
  · exact (hL F (s₁ + w) (by omega)).mono le_rfl (fun _ _ hp => hp.2)
  · exact (hR F s₁ h1).mono le_rfl (fun _ _ hp => hp)
  · exact (hD F s₁ 0 0 (s₁ + w) (by omega) (Or.inr (by omega)) (by omega) (by omega)).mono le_rfl
      (fun _ _ hp => hp)
  · refine (hD F.mirror s₁ 0 0 (s₁ + w) (by omega) (Or.inr (by omega)) (by omega)
      (by omega)).mono le_rfl (fun d _ hp => ⟨?_, ?_⟩)
    · show F.L s₁ (-0) d
      simpa using hp.1
    · show F.U (-0) (s₁ + w) d
      simpa using hp.2

/-- **The first query**, at the origin: each answer leaves a half plane, in one of four
frames. -/
theorem diamond_ref {b : ℕ} {T : ℤ} (h : HDOK R b T) (hT : 2 * R - 1 ≤ T) :
    Ref R (b + 1) (fun _ => True) := by
  refine Ref.query 0 0 ?_ ?_ ?_ ?_
  · exact (h (Frame.base R) 0 (by omega)).mono le_rfl (fun _ _ hp => hp.2)
  · refine (h (Frame.base R).transpose.mirror.transpose 0 (by omega)).mono le_rfl
      (fun d _ hp => ?_)
    show SideHi d (-0) 0
    simpa using hp.2
  · exact (h (Frame.base R).transpose 0 (by omega)).mono le_rfl (fun _ _ hp => hp.2)
  · refine (h (Frame.base R).mirror.transpose 0 (by omega)).mono le_rfl (fun d _ hp => ?_)
    show DiffHi d (-0) 0
    simpa using hp.2

end TwoDim

end SPLP
