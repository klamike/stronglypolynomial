import Mathlib
import SPLP.BlockMinors
import SPLP.DiffMulti

/-!
# The system of the preprint's Section 4.3 is a system of difference constraints

This file transcribes, from the text of the preprint (Sections 4.1 and 4.3; upstream's Lean
development has no counterpart of this system), the linear system whose solution is the
"common lift" of a price query, and proves that for a block-diagonal basis it is a system of
difference constraints, so that feasibility transfers along agreement of signs of integer
forms of 1-norm `N (E + 2) 2^E` instead of the `(N + 1) A^(N + 1)` of the preprint's Lemma 4.1.

Transcribed definitions (slots are `ι ⊕ ι`: `Sum.inl i` is the slot `(i, +1)`, `Sum.inr i`
the slot `(i, -1)`):

* `cofactorVec B0 k T s`: the cofactor vector (4.1), `c_s = det B0[[j], (T, s)]` with
  `j = k + 1` rows and `T` a list of `k` columns. (The same determinant as upstream's
  `circuitMinor`, `Geometry/Circuits.lean:23`.)
* `minorIdx k T s`: the index `u(s)` of that minor (number of rows, set of columns).
* `rho y p k T s = y_{u(s)} - h p_i` for `s = (i, h)`: the quantity `ρ_s(y, p)` of (4.2).
* `CommonLift B0 piv f p E y p̂`: the system of Section 4.3 at parameters `y` in the unknowns
  `p̂`, for the query data `(f, p)`: for every cofactor list `(k, T)`, with `t = piv k T` its
  pivot slot, and every slot `s` with `c_s ≠ 0`, writing `w = ρ_s(f, p) - ρ_t(f, p)`,
  `Δ = ρ_s(y, p̂) - ρ_t(y, p̂)` and `e = 2^-E`:
  `e ⌊w/e⌋ ≤ Δ ≤ e ⌈w/e⌉` if `w ≥ -E`, and `Δ ≤ -E` if `w < -E`.

Theorems:

* `cofactorVec_one_sided`: for a block-diagonal `B0`, the support of a cofactor vector lies
  on one side (from `block_minors_one_sided`).
* `commonLift_iff_diff`: for a block-diagonal `B0` and pivots on the supports, the system is
  equivalent to the family of difference constraints
  `2^E p̂ (liftA x) - 2^E p̂ (liftB x) ≤ evalForm y (liftF x)`, `x : LiftIdx r ι`.
* `liftF_norm`: if the pivots maximize `ρ(f, p)` on the supports, the integer forms `liftF x`
  have 1-norm at most `(E + 2) 2^E`.
* `commonLift_self`: the system holds at `(y, p̂) = (f, p)`.
* `commonLift_transfer`: hence, if every integer form of 1-norm at most `2^K` that is
  nonnegative at `f` is nonnegative at `g`, and `N (E + 2) 2^E ≤ 2^K`, the system has a
  solution `p̂` at `y = g`.
* `lift_norm_le_pow`, `preprint_K_ge`: `K = E + ⌈log₂ (E + 2)⌉ + ⌈log₂ N⌉` is enough for this,
  while any `K` with `2^K ≥ (N + 1) A^(N + 1)`, `A = (E + 5) 2^E`, is at least
  `(N + 1)(E + 2)`.
* `commonLift_gap_le`, `commonLift_gap_close`: what a solution gives: `Δ ≤ 0` always, and
  `|Δ - w| ≤ e` when `w ≥ -E`.
* `exists_pivotRule`: pivots with the two properties exist for every basis and query.

What remains a transcription: the definitions above, and the hypothesis that the basis is
block-diagonal (rows of `C` vanish on negative slots, rows of `C⊥` on positive slots).
-/

namespace SPLP

open Finset

variable {ι : Type*} {r : ℕ}

/-- The coordinate `i` of a slot `(i, h)`. -/
def slotCoord : ι ⊕ ι → ι := Sum.elim id id

/-- The sign `h` of a slot `(i, h)`. -/
def slotSign : ι ⊕ ι → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The cofactor vector (4.1): `c_s = det B0[[k+1], (T, s)]`. -/
noncomputable def cofactorVec (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (k : Fin r)
    (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) : ℝ :=
  (B0.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
    (Fin.lastCases (motive := fun _ => ι ⊕ ι) s T)).det

/-- Indices of minors: the number of rows (a prefix) and the set of columns. -/
abbrev MinorIdx (r : ℕ) (ι : Type*) := Fin (r + 1) × Finset (ι ⊕ ι)

/-- The index `u(s)` of the minor `det B0[[k+1], (T, s)]`. -/
def minorIdx [DecidableEq ι] (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) : MinorIdx r ι :=
  (k.succ, insert s (univ.image T))

/-- `ρ_s(y, p) = y_{u(s)} - h p_i` for `s = (i, h)`, as in (4.2). -/
def rho [DecidableEq ι] (y : MinorIdx r ι → ℝ) (p : ι → ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι)
    (s : ι ⊕ ι) : ℝ :=
  y (minorIdx k T s) - slotSign s * p (slotCoord s)

/-- `ρ_s(y, p) - ρ_t(y, p)`. -/
def gap [DecidableEq ι] (y : MinorIdx r ι → ℝ) (p : ι → ℝ) (k : Fin r) (T : Fin k → ι ⊕ ι)
    (s t : ι ⊕ ι) : ℝ :=
  rho y p k T s - rho y p k T t

/-- **The system of Section 4.3**, at parameters `y`, in the unknowns `ph`, for the query
data `(f, p)`, the cutoff `E` and the pivot slots `piv`. -/
def CommonLift [DecidableEq ι] (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι) (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)
    (y : MinorIdx r ι → ℝ) (ph : ι → ℝ) : Prop :=
  ∀ (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι), cofactorVec B0 k T s ≠ 0 →
    (-(E : ℝ) ≤ gap f p k T s (piv k T) →
      (1 / 2 : ℝ) ^ E * ⌊gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌋ ≤ gap y ph k T s (piv k T) ∧
      gap y ph k T s (piv k T) ≤ (1 / 2 : ℝ) ^ E * ⌈gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌉) ∧
    (gap f p k T s (piv k T) < -(E : ℝ) → gap y ph k T s (piv k T) ≤ -(E : ℝ))

/-- **One-sidedness of cofactor vectors.** If `B0` vanishes off its two diagonal blocks (rows
marked by `R` vanish on negative slots, the other rows on positive slots), two slots in the
support of one cofactor vector are on the same side. -/
theorem cofactorVec_one_sided (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (R : Fin r → Prop)
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (k : Fin r) (T : Fin k → ι ⊕ ι) (s s' : ι ⊕ ι)
    (hs : cofactorVec B0 k T s ≠ 0) (hs' : cofactorVec B0 k T s' ≠ 0) :
    s.isLeft = s'.isLeft := by
  classical
  have hagree : ∀ (a b : ι ⊕ ι) (i : Fin (k + 1)), i ≠ Fin.last k →
      Fin.lastCases (motive := fun _ => ι ⊕ ι) a T i
        = Fin.lastCases (motive := fun _ => ι ⊕ ι) b T i := by
    intro a b i
    refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) i
    simp
  have key : ∀ a b : ι ⊕ ι, cofactorVec B0 k T a ≠ 0 → cofactorVec B0 k T b ≠ 0 →
      a.isLeft = true → ¬ b.isLeft = true → False := by
    intro a b ha hb hal hbl
    exact block_minors_one_sided B0 R (fun s => s.isLeft = true) h0
      (Fin.castLE (Nat.succ_le_of_lt k.isLt))
      (Fin.lastCases (motive := fun _ => ι ⊕ ι) a T)
      (Fin.lastCases (motive := fun _ => ι ⊕ ι) b T) (Fin.last k) (hagree a b)
      (by simpa using hal) (by simpa using hbl) ⟨ha, hb⟩
  by_cases h1 : s.isLeft = true <;> by_cases h2 : s'.isLeft = true
  · rw [h1, h2]
  · exact (key s s' hs hs' h1 h2).elim
  · exact (key s' s hs' hs h2 h1).elim
  · rw [Bool.not_eq_true] at h1 h2; rw [h1, h2]

/-! ### The difference-constraint form -/

/-- For two slots on one side: the unknown that enters `ρ_s - ρ_t` with sign `+`. -/
def dA (s t : ι ⊕ ι) : ι := if s.isLeft then slotCoord t else slotCoord s

/-- For two slots on one side: the unknown that enters `ρ_s - ρ_t` with sign `-`. -/
def dB (s t : ι ⊕ ι) : ι := if s.isLeft then slotCoord s else slotCoord t

theorem price_diff (x : ι → ℝ) (s t : ι ⊕ ι) (h : s.isLeft = t.isLeft) :
    -(slotSign s * x (slotCoord s)) + slotSign t * x (slotCoord t) = x (dA s t) - x (dB s t) := by
  cases s <;> cases t <;> simp_all [slotSign, slotCoord, dA, dB] <;> ring

theorem gap_eq [DecidableEq ι] (y : MinorIdx r ι → ℝ) (x : ι → ℝ) (k : Fin r)
    (T : Fin k → ι ⊕ ι) (s t : ι ⊕ ι) (h : s.isLeft = t.isLeft) :
    gap y x k T s t = y (minorIdx k T s) - y (minorIdx k T t) + (x (dA s t) - x (dB s t)) := by
  rw [← price_diff x s t h]; unfold gap rho; ring

/-- The constraints of the family: a cofactor list `(k, T)`, a slot `s`, and a flag that
selects the upper (`true`) or the lower (`false`) bound on `Δ`. -/
abbrev LiftIdx (r : ℕ) (ι : Type*) := (Σ k : Fin r, (Fin k → ι ⊕ ι)) × (ι ⊕ ι) × Bool

variable [DecidableEq ι]

open Classical in
/-- Whether the constraint `x` is present: `s` is in the support, and for a lower bound
`w ≥ -E`. -/
def liftActive (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ) (x : LiftIdx r ι) : Prop :=
  cofactorVec B0 x.1.1 x.1.2 x.2.1 ≠ 0 ∧
    (x.2.2 = true ∨ -(E : ℝ) ≤ gap f p x.1.1 x.1.2 x.2.1 (piv x.1.1 x.1.2))

open Classical in
/-- The unknown with sign `+` in the constraint `x`. -/
noncomputable def liftA (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ) (x : LiftIdx r ι) : ι :=
  if liftActive B0 piv f p E x then
    (if x.2.2 = true then dA x.2.1 (piv x.1.1 x.1.2) else dB x.2.1 (piv x.1.1 x.1.2))
  else slotCoord x.2.1

open Classical in
/-- The unknown with sign `-` in the constraint `x`. -/
noncomputable def liftB (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ) (x : LiftIdx r ι) : ι :=
  if liftActive B0 piv f p E x then
    (if x.2.2 = true then dB x.2.1 (piv x.1.1 x.1.2) else dA x.2.1 (piv x.1.1 x.1.2))
  else slotCoord x.2.1

open Classical in
/-- The right-hand side of the constraint `x`, multiplied by `2^E`: an integer affine form in
the parameters. -/
noncomputable def liftF (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ)
    (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
    (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ) (x : LiftIdx r ι) :
    Option (MinorIdx r ι) → ℤ :=
  if liftActive B0 piv f p E x then
    (if x.2.2 = true then
      Pi.single none (if -(E : ℝ) ≤ gap f p x.1.1 x.1.2 x.2.1 (piv x.1.1 x.1.2)
          then ⌈gap f p x.1.1 x.1.2 x.2.1 (piv x.1.1 x.1.2) * 2 ^ E⌉ else -((E : ℤ) * 2 ^ E))
        + (Pi.single (some (minorIdx x.1.1 x.1.2 (piv x.1.1 x.1.2))) (2 ^ E)
          + Pi.single (some (minorIdx x.1.1 x.1.2 x.2.1)) (-2 ^ E))
    else
      Pi.single none (-⌊gap f p x.1.1 x.1.2 x.2.1 (piv x.1.1 x.1.2) * 2 ^ E⌋)
        + (Pi.single (some (minorIdx x.1.1 x.1.2 x.2.1)) (2 ^ E)
          + Pi.single (some (minorIdx x.1.1 x.1.2 (piv x.1.1 x.1.2))) (-2 ^ E)))
  else 0

section
variable (B0 : Matrix (Fin r) (ι ⊕ ι) ℝ) (piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι)
  (f : MinorIdx r ι → ℝ) (p : ι → ℝ) (E : ℕ)

private lemma half_pow (E : ℕ) : (1 / 2 : ℝ) ^ E = ((2 : ℝ) ^ E)⁻¹ := by rw [one_div, inv_pow]

variable [Fintype ι]

theorem lift_inactive (x : LiftIdx r ι) (h : ¬ liftActive B0 piv f p E x)
    (y : MinorIdx r ι → ℝ) (q : ι → ℝ) :
    q (liftA B0 piv f p E x) - q (liftB B0 piv f p E x) ≤ evalForm y (liftF B0 piv f p E x) := by
  simp [liftA, liftB, liftF, h, evalForm_zero]

theorem lift_upper_iff (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι)
    (hc : cofactorVec B0 k T s ≠ 0) (hside : s.isLeft = (piv k T).isLeft)
    (y : MinorIdx r ι → ℝ) (ph : ι → ℝ) :
    (2 ^ E * ph (liftA B0 piv f p E (⟨k, T⟩, s, true))
        - 2 ^ E * ph (liftB B0 piv f p E (⟨k, T⟩, s, true))
        ≤ evalForm y (liftF B0 piv f p E (⟨k, T⟩, s, true))) ↔
      ((-(E : ℝ) ≤ gap f p k T s (piv k T) →
          gap y ph k T s (piv k T) ≤
            (1 / 2 : ℝ) ^ E * ⌈gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌉) ∧
        (gap f p k T s (piv k T) < -(E : ℝ) → gap y ph k T s (piv k T) ≤ -(E : ℝ))) := by
  have hact : liftActive B0 piv f p E (⟨k, T⟩, s, true) := ⟨hc, Or.inl rfl⟩
  have hM : (0 : ℝ) < 2 ^ E := by positivity
  simp only [liftA, liftB, liftF, if_pos hact, if_true, evalForm_add, evalForm_single_none,
    evalForm_single_some]
  rw [gap_eq y ph k T s (piv k T) hside, half_pow, div_inv_eq_mul]
  by_cases hw : -(E : ℝ) ≤ gap f p k T s (piv k T)
  · rw [if_pos hw]
    constructor
    · intro h
      refine ⟨fun _ => ?_, fun h' => absurd hw (not_le.2 h')⟩
      rw [← div_eq_inv_mul, le_div_iff₀' hM]
      push_cast at h
      linarith
    · intro h
      have h1 := h.1 hw
      rw [← div_eq_inv_mul, le_div_iff₀' hM] at h1
      push_cast
      linarith
  · rw [if_neg hw]
    constructor
    · intro h
      refine ⟨fun h' => absurd h' hw, fun _ => ?_⟩
      push_cast at h
      nlinarith
    · intro h
      have h1 := h.2 (not_le.1 hw)
      push_cast
      nlinarith

theorem lift_lower_iff (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι)
    (hc : cofactorVec B0 k T s ≠ 0) (hside : s.isLeft = (piv k T).isLeft)
    (hw : -(E : ℝ) ≤ gap f p k T s (piv k T))
    (y : MinorIdx r ι → ℝ) (ph : ι → ℝ) :
    (2 ^ E * ph (liftA B0 piv f p E (⟨k, T⟩, s, false))
        - 2 ^ E * ph (liftB B0 piv f p E (⟨k, T⟩, s, false))
        ≤ evalForm y (liftF B0 piv f p E (⟨k, T⟩, s, false))) ↔
      (1 / 2 : ℝ) ^ E * ⌊gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌋ ≤ gap y ph k T s (piv k T) := by
  have hact : liftActive B0 piv f p E (⟨k, T⟩, s, false) := ⟨hc, Or.inr hw⟩
  have hM : (0 : ℝ) < 2 ^ E := by positivity
  simp only [liftA, liftB, liftF, if_pos hact, Bool.false_eq_true, if_false, evalForm_add,
    evalForm_single_none, evalForm_single_some]
  rw [gap_eq y ph k T s (piv k T) hside, half_pow, div_inv_eq_mul, ← div_eq_inv_mul,
    div_le_iff₀' hM]
  push_cast
  constructor <;> intro h <;> linarith

/-- **The system of Section 4.3 is a family of difference constraints**, for a block-diagonal
basis and pivots on the supports. -/
theorem commonLift_iff_diff (R : Fin r → Prop)
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (y : MinorIdx r ι → ℝ) (ph : ι → ℝ) :
    CommonLift B0 piv f p E y ph ↔
      ∀ x : LiftIdx r ι, 2 ^ E * ph (liftA B0 piv f p E x) - 2 ^ E * ph (liftB B0 piv f p E x)
        ≤ evalForm y (liftF B0 piv f p E x) := by
  constructor
  · intro h x
    by_cases hact : liftActive B0 piv f p E x
    · obtain ⟨⟨k, T⟩, s, up⟩ := x
      have hc : cofactorVec B0 k T s ≠ 0 := hact.1
      have hside := cofactorVec_one_sided B0 R h0 k T s (piv k T) hc (hsupp k T s hc)
      obtain ⟨hA, hB⟩ := h k T s hc
      cases up
      · have hw : -(E : ℝ) ≤ gap f p k T s (piv k T) := hact.2.resolve_left (by simp)
        exact (lift_lower_iff B0 piv f p E k T s hc hside hw y ph).2 (hA hw).1
      · exact (lift_upper_iff B0 piv f p E k T s hc hside y ph).2 ⟨fun hw => (hA hw).2, hB⟩
    · exact lift_inactive B0 piv f p E x hact y (fun i => 2 ^ E * ph i)
  · intro h k T s hc
    have hside := cofactorVec_one_sided B0 R h0 k T s (piv k T) hc (hsupp k T s hc)
    have hup := (lift_upper_iff B0 piv f p E k T s hc hside y ph).1 (h (⟨k, T⟩, s, true))
    exact ⟨fun hw => ⟨(lift_lower_iff B0 piv f p E k T s hc hside hw y ph).1
      (h (⟨k, T⟩, s, false)), hup.1 hw⟩, hup.2⟩

private lemma natAbs_le_of (c : ℤ) (n : ℕ) (h1 : -(n : ℤ) ≤ c) (h2 : c ≤ n) : c.natAbs ≤ n := by
  omega

/-- **The forms of the family have 1-norm at most `(E + 2) 2^E`**, if each pivot maximizes
`ρ(f, p)` on its support. -/
theorem liftF_norm
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (x : LiftIdx r ι) : normForm (liftF B0 piv f p E x) ≤ (E + 2) * 2 ^ E := by
  have h2 : ∀ c : ℤ, c.natAbs ≤ E * 2 ^ E → ∀ u v : MinorIdx r ι,
      normForm (Pi.single none c + (Pi.single (some u) ((2 : ℤ) ^ E)
        + Pi.single (some v) (-(2 : ℤ) ^ E))) ≤ (E + 2) * 2 ^ E := by
    intro c hcb u v
    refine (normForm_add_le _ _).trans ?_
    have h3 := normForm_add_le (Pi.single (some u) ((2 : ℤ) ^ E))
      (Pi.single (some v) (-(2 : ℤ) ^ E))
    have e1 : ((2 : ℤ) ^ E).natAbs = 2 ^ E := by simp [Int.natAbs_pow]
    have e2 : (-(2 : ℤ) ^ E).natAbs = 2 ^ E := by simp [Int.natAbs_pow]
    rw [normForm_single, normForm_single, e1, e2] at h3
    rw [normForm_single]
    have e3 : (E + 2) * 2 ^ E = E * 2 ^ E + 2 ^ E + 2 ^ E := by ring
    omega
  have hM : (0 : ℝ) ≤ 2 ^ E := by positivity
  by_cases hact : liftActive B0 piv f p E x
  · obtain ⟨⟨k, T⟩, s, up⟩ := x
    have hc : cofactorVec B0 k T s ≠ 0 := hact.1
    have hw0 := hmax k T s hc
    have hprod : gap f p k T s (piv k T) * 2 ^ E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw0 hM
    unfold liftF
    rw [if_pos hact]
    cases up
    · have hw : -(E : ℝ) ≤ gap f p k T s (piv k T) := hact.2.resolve_left (by simp)
      simp only [Bool.false_eq_true, if_false]
      refine h2 _ (natAbs_le_of _ _ ?_ ?_) _ _
      · have : (⌊gap f p k T s (piv k T) * 2 ^ E⌋ : ℝ) ≤ 0 := (Int.floor_le _).trans hprod
        have : ⌊gap f p k T s (piv k T) * 2 ^ E⌋ ≤ 0 := by exact_mod_cast this
        omega
      · have : ((-((E * 2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) ≤ gap f p k T s (piv k T) * 2 ^ E := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hw hM]
        have := Int.le_floor.2 this
        omega
    · simp only [if_true]
      by_cases hw : -(E : ℝ) ≤ gap f p k T s (piv k T)
      · rw [if_pos hw]
        refine h2 _ (natAbs_le_of _ _ ?_ ?_) _ _
        · have : ((-((E * 2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) ≤ ⌈gap f p k T s (piv k T) * 2 ^ E⌉ := by
            push_cast
            nlinarith [mul_le_mul_of_nonneg_right hw hM, Int.le_ceil (gap f p k T s (piv k T) * 2 ^ E)]
          exact_mod_cast this
        · have : ⌈gap f p k T s (piv k T) * 2 ^ E⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hprod)
          omega
      · rw [if_neg hw]
        refine h2 _ ?_ _ _
        rw [Int.natAbs_neg]
        exact le_of_eq (by simp [Int.natAbs_mul, Int.natAbs_pow])
  · simp [liftF, hact, normForm_zero]

omit [Fintype ι] in
/-- **The system holds at the query data itself.** -/
theorem commonLift_self : CommonLift B0 piv f p E f p := by
  intro k T s _
  have he : (0 : ℝ) < (1 / 2) ^ E := by positivity
  refine ⟨fun _ => ⟨?_, ?_⟩, fun hw => hw.le⟩
  · calc (1 / 2 : ℝ) ^ E * ⌊gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌋
        ≤ (1 / 2 : ℝ) ^ E * (gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) he.le
      _ = gap f p k T s (piv k T) := by field_simp
  · calc gap f p k T s (piv k T)
        = (1 / 2 : ℝ) ^ E * (gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E) := by field_simp
      _ ≤ (1 / 2 : ℝ) ^ E * ⌈gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌉ :=
          mul_le_mul_of_nonneg_left (Int.le_ceil _) he.le

/-- **Transfer of the common lift along sign agreement at norm `N (E + 2) 2^E`.** Let `B0` be
block-diagonal and let each pivot lie on its support and maximize `ρ(f, p)` there. If every
integer affine form of 1-norm at most `2^K` that is nonnegative at `f` is nonnegative at `g`,
and `N (E + 2) 2^E ≤ 2^K`, then the system of Section 4.3 has a solution at `y = g`. -/
theorem commonLift_transfer (R : Fin r → Prop)
    (h0 : ∀ a s, (R a ∧ ¬ s.isLeft = true) ∨ (¬ R a ∧ s.isLeft = true) → B0 a s = 0)
    (hsupp : ∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0)
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (g : MinorIdx r ι → ℝ) (K : ℕ)
    (hK : Fintype.card ι * ((E + 2) * 2 ^ E) ≤ 2 ^ K)
    (htype : ∀ G : Option (MinorIdx r ι) → ℤ, normForm G ≤ 2 ^ K →
      0 ≤ evalForm f G → 0 ≤ evalForm g G) :
    ∃ ph : ι → ℝ, CommonLift B0 piv f p E g ph := by
  have hself := (commonLift_iff_diff B0 piv f p E R h0 hsupp f p).1 (commonLift_self B0 piv f p E)
  obtain ⟨q, hq⟩ := diffFamily_feasible_of_type (liftA B0 piv f p E) (liftB B0 piv f p E)
    (liftF B0 piv f p E) ((E + 2) * 2 ^ E) (liftF_norm B0 piv f p E hmax) g f
    (fun G hG => htype G (hG.trans hK)) ⟨fun i => 2 ^ E * p i, hself⟩
  refine ⟨fun i => q i / 2 ^ E, (commonLift_iff_diff B0 piv f p E R h0 hsupp g _).2 fun x => ?_⟩
  have e : ∀ i, (2 : ℝ) ^ E * (q i / 2 ^ E) = q i := fun i => by field_simp
  rw [e, e]
  exact hq x

omit [Fintype ι] in
/-- At a solution, no slot of a support exceeds its pivot: `Δ ≤ 0`. -/
theorem commonLift_gap_le
    (hmax : ∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0)
    (y : MinorIdx r ι → ℝ) (ph : ι → ℝ) (h : CommonLift B0 piv f p E y ph)
    (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) (hc : cofactorVec B0 k T s ≠ 0) :
    gap y ph k T s (piv k T) ≤ 0 := by
  have he : (0 : ℝ) < (1 / 2) ^ E := by positivity
  obtain ⟨hA, hB⟩ := h k T s hc
  by_cases hw : -(E : ℝ) ≤ gap f p k T s (piv k T)
  · have h1 := (hA hw).2
    have h2 : ⌈gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌉ ≤ 0 :=
      Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg (hmax k T s hc) he.le)
    have h3 : ((⌈gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith
  · have h1 := hB (not_le.1 hw)
    have : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith

omit [Fintype ι] in
/-- At a solution, above the cutoff, `Δ` is within `2^-E` of `w`. -/
theorem commonLift_gap_close (y : MinorIdx r ι → ℝ) (ph : ι → ℝ)
    (h : CommonLift B0 piv f p E y ph)
    (k : Fin r) (T : Fin k → ι ⊕ ι) (s : ι ⊕ ι) (hc : cofactorVec B0 k T s ≠ 0)
    (hw : -(E : ℝ) ≤ gap f p k T s (piv k T)) :
    |gap y ph k T s (piv k T) - gap f p k T s (piv k T)| ≤ (1 / 2 : ℝ) ^ E := by
  have he : (0 : ℝ) < (1 / 2) ^ E := by positivity
  obtain ⟨h1, h2⟩ := (h k T s hc).1 hw
  have e : (1 / 2 : ℝ) ^ E * (gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E)
      = gap f p k T s (piv k T) := by field_simp
  have h3 := mul_le_mul_of_nonneg_left
    (Int.sub_one_lt_floor (gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E)).le he.le
  have h4 := mul_le_mul_of_nonneg_left
    (Int.ceil_lt_add_one (gap f p k T s (piv k T) / (1 / 2 : ℝ) ^ E)).le he.le
  rw [mul_sub, e, mul_one] at h3
  rw [mul_add, e, mul_one] at h4
  rw [abs_le]
  constructor <;> linarith

/-- **Pivots with the two properties exist** for every basis and every query. -/
theorem exists_pivotRule [Nonempty ι] :
    ∃ piv : (k : Fin r) → (Fin k → ι ⊕ ι) → ι ⊕ ι,
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → cofactorVec B0 k T (piv k T) ≠ 0) ∧
      (∀ k T s, cofactorVec B0 k T s ≠ 0 → gap f p k T s (piv k T) ≤ 0) := by
  classical
  have h : ∀ (k : Fin r) (T : Fin k → ι ⊕ ι), ∃ t : ι ⊕ ι,
      ∀ s, cofactorVec B0 k T s ≠ 0 →
        cofactorVec B0 k T t ≠ 0 ∧ rho f p k T s ≤ rho f p k T t := by
    intro k T
    by_cases hne : (univ.filter fun s => cofactorVec B0 k T s ≠ 0).Nonempty
    · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ (rho f p k T) hne
      exact ⟨t, fun s hs => ⟨(mem_filter.1 ht).2, hmax s (by simp [hs])⟩⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨Sum.inl i, fun s hs => absurd ⟨s, by simp [hs]⟩ hne⟩
  choose piv hpiv using h
  exact ⟨piv, fun k T s hs => (hpiv k T s hs).1, fun k T s hs => by
    unfold gap; linarith [(hpiv k T s hs).2]⟩

end

/-! ### What this means for `K` -/

/-- `K = E + ⌈log₂ (E + 2)⌉ + ⌈log₂ N⌉` satisfies `N (E + 2) 2^E ≤ 2^K`. -/
theorem lift_norm_le_pow (N E : ℕ) :
    N * ((E + 2) * 2 ^ E) ≤ 2 ^ (E + Nat.clog 2 (E + 2) + Nat.clog 2 N) := by
  have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have h2 : E + 2 ≤ 2 ^ Nat.clog 2 (E + 2) := Nat.le_pow_clog (by norm_num) _
  rw [pow_add, pow_add]
  calc N * ((E + 2) * 2 ^ E) = 2 ^ E * (E + 2) * N := by ring
    _ ≤ 2 ^ E * 2 ^ Nat.clog 2 (E + 2) * 2 ^ Nat.clog 2 N :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h1

/-- The preprint's choice: any `K` with `2^K ≥ (N + 1) A^(N + 1)`, `A = (E + 5) 2^E`, is at
least `(N + 1)(E + 2)`. -/
theorem preprint_K_ge (N E K : ℕ) (h : (N + 1) * ((E + 5) * 2 ^ E) ^ (N + 1) ≤ 2 ^ K) :
    (N + 1) * (E + 2) ≤ K := by
  have h0 : 2 ^ (E + 2) ≤ (E + 5) * 2 ^ E := by
    calc 2 ^ (E + 2) = 4 * 2 ^ E := by ring
      _ ≤ (E + 5) * 2 ^ E := Nat.mul_le_mul_right _ (by omega)
  have h1 : 2 ^ ((E + 2) * (N + 1)) ≤ ((E + 5) * 2 ^ E) ^ (N + 1) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h0 _
  have h2 : ((E + 5) * 2 ^ E) ^ (N + 1) ≤ (N + 1) * ((E + 5) * 2 ^ E) ^ (N + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h1.trans (h2.trans h))
  rw [mul_comm]; exact this

end SPLP
