import Mathlib
import SPLP.PlanarSurvive

/-!
# Several free coordinates: the game of the pinned centres, and virtual queries

`SPLP/PlanarSurvive.lean` plays the pinned sub-game with two free coordinates. Here the number
of free coordinates is arbitrary (an index type `κ` with at least two elements), embedded in
the `N` coordinates `ι` of the price problem with all other coordinates fixed.

For a centre `c`, a query `p` and an answer `σ` put `e_k = σ_k (c_k - p_k)`. The answer is
right in the farthest coordinates of `c` exactly when `max e + min e > 0`, that is, when some
coordinate `l` (a pivot) has `e_l + e_k > 0` for every other `k` (`MidLower.Piv`; only the
direction used below is proved: `MidLower.points_put`).

* `MidLower.KSurv q A`: the set `A` of integer centres on the coordinates `κ` survives `q`
  queries of this game: for every query some answer has a pivot at every centre of a subset
  that survives `q - 1` queries.
* `MidLower.survives_of_ksurv`: then the centres of `ι` with these free coordinates (and the
  others fixed) survive `q` queries in the sense of `MidLower.Survives`;
  `MidLower.boxSurvives_of_ksurv`: so boxes with `|κ|` coordinates of `w + 1` points survive
  what the cube `[0, w]^κ` survives. With `MidLower.BoxSurvives.freeze` this turns a statement
  about three coordinates into one about any number.
* `MidLower.Piv.of_virtual`: **virtual queries.** Let `p₀` be any point (not a query that was
  asked) and `ρ = p - p₀`. If `σ_l ρ_l + σ_k ρ_k ≤ 0` for every `k ≠ l`, every centre for
  which `l` is a pivot of `σ` at `p₀` has `l` as a pivot of `σ` at `p`. So the adversary may
  fix `p₀`, and answer the real query `p` by an answer chosen from the signs and the order of
  the `|ρ_k|` alone; what it keeps is a set defined by `p₀`. The far-corner step
  `MidLower.psurv_square` and the split by a line are special cases.
* `MidLower.ksurv_one`: two different centres survive one query.
* `MidLower.ksurv_refl`: the game is invariant under reflections of coordinates.
* `MidLower.ksurv_far_corner`: **the far corner**, for any number of free coordinates. If a set
  `B` of centres `c ≥ 0`, each with a coordinate `l` such that `c_l + c_k ≤ w - 1` for all
  `k ≠ l`, survives `q` queries, the cube `[0, w]^κ` survives `q + 1`: the first query is
  answered by the corner of the cube farthest from it, which keeps the mirror image of `B` at
  that corner. (`MidLower.psurv_square` is the case of two coordinates.)

`SPLP/CubeCert.lean` turns this into a test for three coordinates that the kernel evaluates.
-/

namespace SPLP

open Finset

namespace MidLower

open DimLogLower

variable {ι κ : Type*}

/-- `l` is a pivot of the answer `σ` at the query `p` for the centre `c`: with
`e_k = σ_k (c_k - p_k)`, `e_l + e_k > 0` for every `k ≠ l`. -/
def Piv (σ : κ → Bool) (l : κ) (c : κ → ℤ) (p : κ → ℝ) : Prop :=
  ∀ k, k ≠ l → 0 < sg (σ l) * ((c l : ℝ) - p l) + sg (σ k) * ((c k : ℝ) - p k)

/-- **The game on the free coordinates.** `KSurv q A`: for every query some answer has a pivot
at every centre of a subset of `A` that survives `q - 1` queries. -/
def KSurv : ℕ → Set (κ → ℤ) → Prop
  | 0, A => A.Nonempty
  | q + 1, A => ∀ p : κ → ℝ, ∃ (σ : κ → Bool) (A' : Set (κ → ℤ)), A' ⊆ A ∧ KSurv q A' ∧
      ∀ c ∈ A', ∃ l, Piv σ l c p

theorem KSurv.nonempty : ∀ {q : ℕ} {A : Set (κ → ℤ)}, KSurv q A → A.Nonempty
  | 0, _, h => h
  | _ + 1, _, h => by
    obtain ⟨σ, A', hsub, hs, -⟩ := h (fun _ => 0)
    exact hs.nonempty.mono hsub

theorem KSurv.mono {q : ℕ} {A B : Set (κ → ℤ)} (h : KSurv q A) (hAB : A ⊆ B) : KSurv q B := by
  cases q with
  | zero => exact Set.Nonempty.mono hAB h
  | succ q =>
    intro p
    obtain ⟨σ, A', hsub, hs, hp⟩ := h p
    exact ⟨σ, A', hsub.trans hAB, hs, hp⟩

/-- **Virtual queries.** If `σ_l (p_l - p₀_l) + σ_k (p_k - p₀_k) ≤ 0` for every `k ≠ l`, a pivot
`l` of `σ` at the point `p₀` is a pivot of `σ` at the query `p`. -/
theorem Piv.of_virtual {σ : κ → Bool} {l : κ} {c : κ → ℤ} {p p₀ : κ → ℝ}
    (hfree : ∀ k, k ≠ l → sg (σ l) * (p l - p₀ l) + sg (σ k) * (p k - p₀ k) ≤ 0)
    (h : Piv σ l c p₀) : Piv σ l c p := by
  intro k hk
  have h1 := h k hk
  have h2 := hfree k hk
  have e : sg (σ l) * ((c l : ℝ) - p l) + sg (σ k) * ((c k : ℝ) - p k)
      = (sg (σ l) * ((c l : ℝ) - p₀ l) + sg (σ k) * ((c k : ℝ) - p₀ k))
        - (sg (σ l) * (p l - p₀ l) + sg (σ k) * (p k - p₀ k)) := by ring
  rw [e]
  linarith

/-- Two different centres survive one query: the answer that points to one of them, other
than the query, has its farthest coordinate as a pivot. -/
theorem ksurv_one [Finite κ] [Nontrivial κ] {A : Set (κ → ℤ)} (c₁ c₂ : κ → ℤ) (h₁ : c₁ ∈ A)
    (h₂ : c₂ ∈ A) (hne : c₁ ≠ c₂) : KSurv 1 A := by
  intro p
  have key : ∀ c : κ → ℤ, c ∈ A → (∃ k, (c k : ℝ) ≠ p k) →
      ∃ (σ : κ → Bool) (A' : Set (κ → ℤ)), A' ⊆ A ∧ KSurv 0 A' ∧ ∀ c ∈ A', ∃ l, Piv σ l c p := by
    intro c hc ⟨k₀, hk₀⟩
    obtain ⟨l, hl⟩ := Finite.exists_max fun k => |(c k : ℝ) - p k|
    refine ⟨fun k => decide (p k < (c k : ℝ)), {c}, Set.singleton_subset_iff.2 hc,
      Set.singleton_nonempty _, ?_⟩
    intro c' hc'
    obtain rfl := Set.mem_singleton_iff.1 hc'
    refine ⟨l, fun k _ => ?_⟩
    rw [sg_decide_mul, sg_decide_mul]
    have h0 : 0 < |(c' k₀ : ℝ) - p k₀| := abs_pos.2 (sub_ne_zero.2 hk₀)
    have h3 := hl k₀
    have h4 := abs_nonneg ((c' k : ℝ) - p k)
    linarith
  by_cases hp : ∃ k, (c₁ k : ℝ) ≠ p k
  · exact key c₁ h₁ hp
  · refine key c₂ h₂ ?_
    by_contra hp2
    apply hne
    funext k
    have e1 : (c₁ k : ℝ) = p k := by
      by_contra hk
      exact hp ⟨k, hk⟩
    have e2 : (c₂ k : ℝ) = p k := by
      by_contra hk
      exact hp2 ⟨k, hk⟩
    exact_mod_cast e1.trans e2.symm

theorem sg_not (b : Bool) (x : ℝ) : sg (!b) * x = -(sg b * x) := by
  cases b <;> simp [sg]

/-- Reflection of the coordinates `k` with `F k` in the cube `[0, w]^κ`. -/
def reflK (F : κ → Bool) (w : ℤ) (c : κ → ℤ) : κ → ℤ := fun k => if F k then w - c k else c k

/-- The game is invariant under reflections of coordinates. -/
theorem ksurv_refl (F : κ → Bool) (w : ℤ) :
    ∀ (q : ℕ) (A : Set (κ → ℤ)), KSurv q A → KSurv q (reflK F w '' A) := by
  intro q
  induction q with
  | zero => exact fun A h => Set.Nonempty.image _ h
  | succ q ih =>
    intro A h p
    obtain ⟨σ, A', hsub, hs, hpiv⟩ := h (fun k => if F k then (w : ℝ) - p k else p k)
    refine ⟨fun k => if F k then !σ k else σ k, reflK F w '' A', Set.image_mono hsub, ih A' hs, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨l, hl⟩ := hpiv c hc
    have key : ∀ k, sg (if F k then !σ k else σ k) * ((reflK F w c k : ℝ) - p k)
        = sg (σ k) * ((c k : ℝ) - (if F k then (w : ℝ) - p k else p k)) := by
      intro k
      by_cases hF : F k
      · simp only [reflK, hF, ↓reduceIte]
        rw [sg_not]
        push_cast
        ring
      · simp only [reflK, hF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨l, fun k hk => ?_⟩
    rw [key l, key k]
    exact hl k hk

/-- **The far corner.** If a set `B` of centres with nonnegative coordinates at most `w`, each
with a coordinate `l` such that `c_l + c_k ≤ w - 1` for all `k ≠ l`, survives `q` queries, the
cube `[0, w]^κ` survives `q + 1` queries. -/
theorem ksurv_far_corner (w : ℤ) (q : ℕ) (B : Set (κ → ℤ))
    (hB : ∀ c ∈ B, (∀ k, 0 ≤ c k ∧ c k ≤ w) ∧ ∃ l, ∀ k, k ≠ l → c l + c k + 1 ≤ w)
    (h : KSurv q B) : KSurv (q + 1) {c : κ → ℤ | ∀ k, 0 ≤ c k ∧ c k ≤ w} := by
  intro p
  refine ⟨fun k => decide (p k ≤ (w : ℝ) / 2),
    reflK (fun k => decide (p k ≤ (w : ℝ) / 2)) w '' B, ?_, ksurv_refl _ w q B h, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ k
    have := (hB c hc).1 k
    simp only [reflK]
    split_ifs <;> omega
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨l, hl⟩ := (hB c hc).2
    have key : ∀ k, (w : ℝ) / 2 - (c k : ℝ) ≤ sg (decide (p k ≤ (w : ℝ) / 2))
        * ((reflK (fun k => decide (p k ≤ (w : ℝ) / 2)) w c k : ℝ) - p k) := by
      intro k
      by_cases hk : p k ≤ (w : ℝ) / 2
      · simp only [reflK, hk, decide_true, ↓reduceIte, sg]
        push_cast
        linarith
      · simp only [reflK, hk, decide_false, Bool.false_eq_true, ↓reduceIte, sg]
        linarith
    refine ⟨l, fun k hk => ?_⟩
    have h1 := key l
    have h2 := key k
    have h3 : ((c l + c k + 1 : ℤ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hl k hk
    push_cast at h3
    linarith

/-! ### From the free coordinates to all coordinates -/

/-- The integer vector with the values `a (e k) + c k` in the free coordinates `e k` and the
values of `a` elsewhere. -/
noncomputable def put (a : ι → ℤ) (e : κ → ι) (c : κ → ℤ) : ι → ℤ :=
  fun i => a i + Function.extend e c 0 i

theorem put_apply (a : ι → ℤ) {e : κ → ι} (he : Function.Injective e) (c : κ → ℤ) (k : κ) :
    put a e c (e k) = a (e k) + c k := by
  simp [put, he.extend_apply]

theorem put_apply' (a : ι → ℤ) (e : κ → ι) (c : κ → ℤ) (i : ι) (hi : ¬ ∃ k, e k = i) :
    put a e c i = a i := by
  simp [put, Function.extend_apply' _ _ _ hi]

/-- **A pivot in the free coordinates is enough.** A centre with free coordinates `c` and
known values elsewhere; the answer `σ` in the free coordinates and the direction of the known
value elsewhere. If `σ` has a pivot at `c` (for the query restricted to the free coordinates),
the answer is right in the farthest coordinates of the centre. -/
theorem points_put [Nontrivial κ] (θ : ℝ) (a : ι → ℤ) {e : κ → ι} (he : Function.Injective e)
    (c : κ → ℤ) (p : ι → ℝ) (σ : κ → Bool) (l : κ)
    (h : Piv σ l c (fun k => p (e k) - θ - (a (e k) : ℝ))) :
    Points (fun i => ((put a e c i : ℤ) : ℝ) + θ) p
      (Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ))) := by
  have hE : ∀ k, sg (Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ)) (e k))
      * (((put a e c (e k) : ℤ) : ℝ) + θ - p (e k))
      = sg (σ k) * ((c k : ℝ) - (p (e k) - θ - (a (e k) : ℝ))) := by
    intro k
    rw [he.extend_apply, put_apply a he]
    push_cast
    ring
  have hO : ∀ i, (¬ ∃ k, e k = i) →
      sg (Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ)) i)
        * (((put a e c i : ℤ) : ℝ) + θ - p i) = |((put a e c i : ℤ) : ℝ) + θ - p i| := by
    intro i hi
    rw [Function.extend_apply' _ _ _ hi, put_apply' a e c i hi]
    exact sg_decide_mul _ _
  intro f hf
  refine side_of_sg_pos _ _ _ ?_
  by_contra hc
  have hneg := abs_eq_neg_sg _ _ (not_lt.1 hc)
  obtain ⟨k₀, hk₀⟩ := exists_ne l
  have hp := h k₀ hk₀
  rw [← hE, ← hE] at hp
  have bl := sg_mul_le_abs (Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ)) (e l))
    (((put a e c (e l) : ℤ) : ℝ) + θ - p (e l))
  have bk := sg_mul_le_abs (Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ)) (e k₀))
    (((put a e c (e k₀) : ℤ) : ℝ) + θ - p (e k₀))
  have fl := hf (e l)
  have fk := hf (e k₀)
  simp only at fl fk
  by_cases hr : ∃ k, e k = f
  · obtain ⟨k, rfl⟩ := hr
    by_cases hkl : k = l
    · subst hkl
      linarith
    · have hp2 := h k hkl
      rw [← hE, ← hE] at hp2
      linarith
  · have h5 := hO f hr
    have h6 := abs_nonneg (((put a e c f : ℤ) : ℝ) + θ - p f)
    linarith

section

variable [Fintype ι] [DecidableEq ι] {α : Type*}

/-- **From the game to centres.** If the set `A` survives `q` queries of the game on the free
coordinates, the centres `put a e c`, `c ∈ A`, survive `q` queries. -/
theorem survives_of_ksurv [Nontrivial κ] (θ : ℝ) (α : Type*) (a : ι → ℤ) {e : κ → ι}
    (he : Function.Injective e) :
    ∀ (q : ℕ) (A : Set (κ → ℤ)), KSurv q A →
      Survives (ι := ι) θ α {l | ∃ c ∈ A, l = put a e c} q := by
  intro q
  induction q with
  | zero =>
    intro A h
    obtain ⟨c, hc⟩ := h
    exact survives_zero ⟨_, c, hc, rfl⟩
  | succ q ih =>
    intro A h
    refine survives_succ fun p => ?_
    obtain ⟨σ, A', hsub, hs, hpiv⟩ := h (fun k => p (e k) - θ - (a (e k) : ℝ))
    refine ⟨Function.extend e σ (fun i => decide (p i < (a i : ℝ) + θ)),
      {l | ∃ c ∈ A', l = put a e c}, ?_, ih A' hs, ?_⟩
    · rintro l ⟨c, hc, rfl⟩
      exact ⟨c, hsub hc, rfl⟩
    · rintro l ⟨c, hc, rfl⟩
      obtain ⟨l', hl'⟩ := hpiv c hc
      exact points_put θ a he c p σ l' hl'

/-- The cube `[0, w]^κ` of integer centres. -/
def cube (κ : Type*) (w : ℤ) : Set (κ → ℤ) := {c | ∀ k, 0 ≤ c k ∧ c k ≤ w}

/-- Boxes with `|κ|` coordinates of at least `w + 1` points survive what the cube `[0, w]^κ`
survives in the game. -/
theorem boxSurvives_of_ksurv [Fintype κ] [Nontrivial κ] (θ : ℝ) (α : Type*) (w q : ℕ)
    (h : KSurv q (cube κ (w : ℤ))) : BoxSurvives (ι := ι) θ α (Fintype.card κ) w q := by
  intro a b T hab hT hT'
  obtain ⟨f⟩ : Nonempty (κ ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hT)
  obtain ⟨e, he, heT⟩ : ∃ e : κ → ι, Function.Injective e ∧ ∀ k, e k ∈ T :=
    ⟨fun k => (f k : ι), Subtype.val_injective.comp f.injective, fun k => (f k).2⟩
  refine (survives_of_ksurv θ α a he q _ h).mono ?_ le_rfl
  rintro l ⟨c, hc, rfl⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show a i ≤ put a e c i
    by_cases hr : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hr
      rw [put_apply a he]
      have := (hc k).1
      omega
    · rw [put_apply' a _ c i hr]
  · show put a e c i ≤ b i
    by_cases hr : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hr
      rw [put_apply a he]
      have h1 := (hc k).2
      have h2 := hT' (e k) (heT k)
      omega
    · rw [put_apply' a _ c i hr]
      exact hab i

end

end MidLower

end SPLP
