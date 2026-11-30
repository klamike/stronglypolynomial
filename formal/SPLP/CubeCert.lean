import Mathlib
import SPLP.PivotGame

/-!
# Three free coordinates: a test for adversaries made of virtual queries

The game `MidLower.KSurv` of `SPLP/PivotGame.lean` on three coordinates. An adversary is
described by a tree (`CubeCert.Cert`). A node carries a point `p⁰ = P / 256` (`P` an integer
vector; `p⁰` is not a query) and a list of options `(σ, mode)` with a subtree each. An option
keeps, from the current list of centres, those `c` for which, with `e_k = σ_k (c_k - p⁰_k)`,

* `mode = l ∈ {0, 1, 2}`: `e_l + e_k > 0` for both `k ≠ l` (`l` is a pivot of `σ` at `p⁰`);
* `mode ≥ 3`: at least two of the three sums `e_j + e_k` are positive (some pivot).

For a real query `p` put `ρ = p - p⁰`, `ε_k = [ρ_k ≤ 0]`, `l` a coordinate with the largest
`|ρ_k|` and `s ≠ l` one with the smallest. By `MidLower.Piv.of_virtual` the answer `σ` is right
for everything that the option `(σ, mode)` keeps as soon as (`CubeCert.optFree_spec`)

* `mode = l` and `σ_l = ε_l`, or
* `mode ≥ 3` and `σ = ε` or `σ = ε` with the sign of `s` changed.

`CubeCert.cover` tests that for each of the `8 · 6` types `(ε, s, l)` the list of options of a
node contains such an option (`CubeCert.cover_spec`: then every real query has one).
`CubeCert.check q t L` tests the whole tree against a list `L` of centres: at depth `q ≥ 2`
the node must pass `cover` and every option must pass with the list it keeps and `q - 1`; at
`q = 1` the list must contain two different centres (`MidLower.ksurv_one`); at `q = 0` it must
be nonempty. In a tree an option is written as the number `4 z + mode` (`CubeCert.optOf`).

* `CubeCert.check_sound`: if `check q t L = true`, the centres of `L` survive `q` queries.
* `CubeCert.cubeList w`, `CubeCert.cornerList w`: the `(w + 1)³` centres of the cube `[0, w]³`
  and those of its corner at the origin (`min c + max c ≤ w - 1`), as lists.
  `CubeCert.ksurv_cube_of_corner`: if `check q t (cornerList w) = true`, the cube `[0, w]³`
  survives `q + 1` queries (the first query is answered by the far corner,
  `MidLower.ksurv_far_corner`).

The trees themselves are data (`SPLP/CubeSeven.lean` and its companions); the test is
evaluated by the kernel.
-/

namespace SPLP

namespace CubeCert

open MidLower

/-- A centre, a point `P` (read as `P / 256`), or a triple of the numbers `256 e_k`. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- An answer on three coordinates. -/
abbrev Sg := Bool × Bool × Bool

/-- A triple as a function on `Fin 3`. -/
def vec {β : Type*} (x : β × β × β) : Fin 3 → β := ![x.1, x.2.1, x.2.2]

/-- `x` or `-x`. -/
def sgi (b : Bool) (x : ℤ) : ℤ := if b then x else -x

/-- The numbers `256 σ_k (x_k - P_k / 256)`. -/
def ev (P : Pt) (σ : Sg) (x : Pt) : Pt :=
  (sgi σ.1 (256 * x.1 - P.1), sgi σ.2.1 (256 * x.2.1 - P.2.1), sgi σ.2.2 (256 * x.2.2 - P.2.2))

/-- The test of an option on the numbers `e`. -/
def keepE (mode : ℕ) (e : Pt) : Bool :=
  match mode with
  | 0 => decide (0 < e.1 + e.2.1) && decide (0 < e.1 + e.2.2)
  | 1 => decide (0 < e.1 + e.2.1) && decide (0 < e.2.1 + e.2.2)
  | 2 => decide (0 < e.1 + e.2.2) && decide (0 < e.2.1 + e.2.2)
  | _ => (decide (0 < e.1 + e.2.1) && decide (0 < e.1 + e.2.2)) ||
      (decide (0 < e.1 + e.2.1) && decide (0 < e.2.1 + e.2.2)) ||
      (decide (0 < e.1 + e.2.2) && decide (0 < e.2.1 + e.2.2))

/-- Does the option `(σ, mode)` at the point `P / 256` keep the centre `x`? -/
def keep (P : Pt) (σ : Sg) (mode : ℕ) (x : Pt) : Bool := keepE mode (ev P σ x)

/-- The point `P / 256`. -/
noncomputable def vp (P : Pt) : Fin 3 → ℝ := fun i => ((vec P i : ℤ) : ℝ) / 256

theorem sgi_cast (b : Bool) (x : ℤ) : ((sgi b x : ℤ) : ℝ) = sg b * (x : ℝ) := by
  cases b <;> simp [sgi, sg]

theorem ev_cast (P : Pt) (σ : Sg) (x : Pt) (i : Fin 3) :
    ((vec (ev P σ x) i : ℤ) : ℝ)
      = 256 * (sg (vec σ i) * (((vec x i : ℤ) : ℝ) - vp P i)) := by
  have key : ∀ (b : Bool) (y Q : ℤ),
      ((sgi b (256 * y - Q) : ℤ) : ℝ) = 256 * (sg b * ((y : ℝ) - (Q : ℝ) / 256)) := by
    intro b y Q
    rw [sgi_cast]
    push_cast
    ring
  fin_cases i <;> exact key _ _ _

/-- A pivot in the integer test is a pivot at the point `P / 256`. -/
theorem piv_of_ev (P : Pt) (σ : Sg) (x : Pt) (l : Fin 3)
    (h : ∀ k, k ≠ l → 0 < vec (ev P σ x) l + vec (ev P σ x) k) :
    Piv (vec σ) l (vec x) (vp P) := by
  intro k hk
  have h1 : (0 : ℝ) < ((vec (ev P σ x) l + vec (ev P σ x) k : ℤ) : ℝ) := by
    exact_mod_cast h k hk
  push_cast at h1
  rw [ev_cast, ev_cast] at h1
  linarith

/-- What an option keeps has a pivot at `P / 256`, the pivot `mode` when `mode < 3`. -/
theorem keep_spec (P : Pt) (σ : Sg) (mode : ℕ) (x : Pt) (h : keep P σ mode x = true) :
    ∃ l : Fin 3, (mode < 3 → (l : ℕ) = mode) ∧ Piv (vec σ) l (vec x) (vp P) := by
  unfold keep at h
  have p0 : 0 < (ev P σ x).1 + (ev P σ x).2.1 → 0 < (ev P σ x).1 + (ev P σ x).2.2 →
      Piv (vec σ) 0 (vec x) (vp P) := fun h1 h2 => piv_of_ev P σ x 0 (fun k hk => by
        fin_cases k
        · exact absurd rfl hk
        · exact h1
        · exact h2)
  have p1 : 0 < (ev P σ x).1 + (ev P σ x).2.1 → 0 < (ev P σ x).2.1 + (ev P σ x).2.2 →
      Piv (vec σ) 1 (vec x) (vp P) := fun h1 h2 => piv_of_ev P σ x 1 (fun k hk => by
        fin_cases k
        · show 0 < (ev P σ x).2.1 + (ev P σ x).1
          omega
        · exact absurd rfl hk
        · exact h2)
  have p2 : 0 < (ev P σ x).1 + (ev P σ x).2.2 → 0 < (ev P σ x).2.1 + (ev P σ x).2.2 →
      Piv (vec σ) 2 (vec x) (vp P) := fun h1 h2 => piv_of_ev P σ x 2 (fun k hk => by
        fin_cases k
        · show 0 < (ev P σ x).2.2 + (ev P σ x).1
          omega
        · show 0 < (ev P σ x).2.2 + (ev P σ x).2.1
          omega
        · exact absurd rfl hk)
  match mode, h with
  | 0, h =>
    simp only [keepE, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨0, fun _ => rfl, p0 h.1 h.2⟩
  | 1, h =>
    simp only [keepE, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨1, fun _ => rfl, p1 h.1 h.2⟩
  | 2, h =>
    simp only [keepE, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨2, fun _ => rfl, p2 h.1 h.2⟩
  | n + 3, h =>
    simp only [keepE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, fun hn => absurd hn (by omega), p0 h.1 h.2⟩
    · exact ⟨1, fun hn => absurd hn (by omega), p1 h.1 h.2⟩
    · exact ⟨2, fun hn => absurd hn (by omega), p2 h.1 h.2⟩

/-! ### Which options are right for a real query -/

/-- The pairs containing `l` are free for the answer `σ`: `σ_l ρ_l + σ_k ρ_k ≤ 0` for `k ≠ l`,
where `ρ` is the query minus the virtual point. -/
def Free (σ : Fin 3 → Bool) (l : Fin 3) (ρ : Fin 3 → ℝ) : Prop :=
  ∀ k, k ≠ l → sg (σ l) * ρ l + sg (σ k) * ρ k ≤ 0

/-- An option: an answer and a mode. -/
abbrev Opt := Sg × ℕ

/-- The option is right at the displacement `ρ`: every pivot that its mode allows is free. -/
def OptFree (o : Opt) (ρ : Fin 3 → ℝ) : Prop :=
  ∀ l : Fin 3, (o.2 < 3 → (l : ℕ) = o.2) → Free (vec o.1) l ρ

/-- Entry `i` of a triple of signs, `i` a natural number. -/
def selN (σ : Sg) (i : ℕ) : Bool :=
  match i with
  | 0 => σ.1
  | 1 => σ.2.1
  | _ => σ.2.2

/-- The answer `ε` with the sign of coordinate `s` changed. -/
def flipAt (ε : Sg) (s : ℕ) : Sg :=
  match s with
  | 0 => (!ε.1, ε.2.1, ε.2.2)
  | 1 => (ε.1, !ε.2.1, ε.2.2)
  | _ => (ε.1, ε.2.1, !ε.2.2)

/-- The option `o` is allowed for the type `(ε, s, l)`: pivot `l` with the sign of `ε` at `l`,
or any pivot with the answer `ε` or `ε` changed at `s`. -/
def optFree (ε : Sg) (s l : ℕ) (o : Opt) : Bool :=
  (o.2 == l && selN o.1 l == selN ε l) || (decide (3 ≤ o.2) && (o.1 == ε || o.1 == flipAt ε s))

theorem vec_selN (σ : Sg) (i : Fin 3) : vec σ i = selN σ i := by
  fin_cases i <;> rfl

theorem vec_flipAt (ε : Sg) (s i : Fin 3) :
    vec (flipAt ε s) i = if i = s then !vec ε i else vec ε i := by
  fin_cases s <;> fin_cases i <;> rfl

/-- **An allowed option is right.** `ρ` of type `(ε, s, l)`: `ε` records the signs, `l` has the
largest and `s ≠ l` the smallest absolute value. -/
theorem optFree_spec (ε : Sg) (s l : Fin 3) (ρ : Fin 3 → ℝ)
    (hsign : ∀ i, sg (vec ε i) * ρ i = -|ρ i|) (hmax : ∀ k, |ρ k| ≤ |ρ l|)
    (hmin : ∀ k, k ≠ s → |ρ s| ≤ |ρ k|) (o : Opt) (h : optFree ε s l o = true) :
    OptFree o ρ := by
  obtain ⟨σ, mode⟩ := o
  simp only [optFree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro l' hl' k hk
  simp only at hl' ⊢
  have ak := sg_mul_le_abs (vec σ k) (ρ k)
  have al := sg_mul_le_abs (vec σ l') (ρ l')
  rcases h with ⟨hm, hs⟩ | ⟨hm, hσ | hσ⟩
  · have e : l' = l := Fin.ext (by have := l.2; rw [hl' (by omega)]; exact hm)
    subst e
    have h1 : sg (vec σ l') * ρ l' = -|ρ l'| := by
      rw [vec_selN, hs, ← vec_selN, hsign]
    have h2 := hmax k
    linarith
  · subst hσ
    rw [hsign, hsign]
    have := abs_nonneg (ρ l')
    have := abs_nonneg (ρ k)
    linarith
  · subst hσ
    rw [vec_flipAt, vec_flipAt]
    by_cases c1 : l' = s
    · subst c1
      simp only [hk, ↓reduceIte]
      rw [sg_not, hsign, hsign]
      have := hmin k hk
      linarith
    · by_cases c2 : k = s
      · subst c2
        simp only [c1, ↓reduceIte]
        rw [sg_not, hsign, hsign]
        have := hmin l' c1
        linarith
      · simp only [c1, c2, ↓reduceIte]
        rw [hsign, hsign]
        have := abs_nonneg (ρ l')
        have := abs_nonneg (ρ k)
        linarith

/-- The eight answers. -/
def allSg : List Sg :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The six pairs `(s, l)` of different coordinates. -/
def allSL : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- The test of a list of options: every type `(ε, s, l)` has an allowed option. -/
def cover (opts : List Opt) : Bool :=
  allSg.all fun ε => allSL.all fun sl => opts.any fun o => optFree ε sl.1 sl.2 o

/-- Every displacement has a type. -/
theorem exists_type (ρ : Fin 3 → ℝ) :
    ∃ (ε : Sg) (s l : Fin 3), s ≠ l ∧ (∀ i, sg (vec ε i) * ρ i = -|ρ i|) ∧
      (∀ k, |ρ k| ≤ |ρ l|) ∧ (∀ k, k ≠ s → |ρ s| ≤ |ρ k|) := by
  have hsign : ∀ i, sg (vec (decide (ρ 0 ≤ 0), decide (ρ 1 ≤ 0), decide (ρ 2 ≤ 0)) i) * ρ i
      = -|ρ i| := by
    intro i
    have key : ∀ x : ℝ, sg (decide (x ≤ 0)) * x = -|x| := by
      intro x
      by_cases hx : x ≤ 0
      · simp [sg, hx, abs_of_nonpos hx]
      · simp [sg, hx, abs_of_pos (not_le.1 hx)]
    fin_cases i <;> exact key _
  have ord : ∃ s l : Fin 3, s ≠ l ∧ (∀ k, |ρ k| ≤ |ρ l|) ∧ (∀ k, k ≠ s → |ρ s| ≤ |ρ k|) := by
    rcases le_total |ρ 0| |ρ 1| with h01 | h01 <;> rcases le_total |ρ 1| |ρ 2| with h12 | h12 <;>
      rcases le_total |ρ 0| |ρ 2| with h02 | h02
    · exact ⟨0, 2, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨0, 2, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨0, 1, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨2, 1, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨1, 2, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨1, 0, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨2, 0, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
    · exact ⟨2, 0, by decide, fun k => by fin_cases k <;> simp <;> linarith,
        fun k _ => by fin_cases k <;> simp <;> linarith⟩
  obtain ⟨s, l, hsl, hmax, hmin⟩ := ord
  exact ⟨_, s, l, hsl, hsign, hmax, hmin⟩

/-- **A list of options that passes `cover` answers every real query.** -/
theorem cover_spec (opts : List Opt) (h : cover opts = true) (ρ : Fin 3 → ℝ) :
    ∃ o ∈ opts, OptFree o ρ := by
  obtain ⟨ε, s, l, hsl, hsign, hmax, hmin⟩ := exists_type ρ
  have hε : ε ∈ allSg := by
    obtain ⟨a, b, c⟩ := ε
    cases a <;> cases b <;> cases c <;> simp [allSg]
  have hsl' : ((s : ℕ), (l : ℕ)) ∈ allSL := by
    fin_cases s <;> fin_cases l <;> simp [allSL] at hsl ⊢
  simp only [cover, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨o, ho, hfree⟩ := h ε hε _ hsl'
  exact ⟨o, ho, optFree_spec ε s l ρ hsign hmax hmin o hfree⟩

/-! ### Trees and their test -/

/-- An option as a number: `4 z + mode`, where the bits of `z` are the three signs
(`1` is `+`; the lowest bit is coordinate 0) and `mode ∈ {0, 1, 2, 3}`. -/
def optOf (code : ℕ) : Opt :=
  ((code / 4 % 2 == 1, code / 8 % 2 == 1, code / 16 % 2 == 1), code % 4)

/-- An adversary: at a node, a point `(P₁, P₂, P₃) / 256`, the options (as numbers, see
`optOf`) whose kept list only has to contain two different centres (`lf`, used when one query
remains after the node), and the options that continue with a subtree (`ch`). -/
inductive Cert where
  | node (P₁ P₂ P₃ : ℤ) (lf : List ℕ) (ch : List (ℕ × Cert)) : Cert

/-- Does the list contain two different centres? -/
def twoDistinct : List Pt → Bool
  | [] => false
  | a :: t => t.any fun b => b != a

/-- What the option with the number `code` keeps of the list `L` at the point `P / 256`. -/
def kept (P : Pt) (code : ℕ) (L : List Pt) : List Pt :=
  L.filter (keep P (optOf code).1 (optOf code).2)

/-- **The test.** `check q t L`: at depth `0` the list is nonempty; at depth `1` it contains
two different centres; at depth `q + 2` the options of the node pass `cover`, every option of
`lf` keeps two different centres and `q = 0`, and every option of `ch` passes at depth `q + 1`
with the list it keeps. -/
def check : ℕ → Cert → List Pt → Bool
  | 0, _, L => !L.isEmpty
  | 1, _, L => twoDistinct L
  | q + 2, .node P₁ P₂ P₃ lf ch, L =>
    cover (lf.map optOf ++ ch.map fun x => optOf x.1) &&
      (lf.all fun o => q == 0 && twoDistinct (kept (P₁, P₂, P₃) o L)) &&
      ch.all fun x => check (q + 1) x.2 (kept (P₁, P₂, P₃) x.1 L)

theorem vec_injective : Function.Injective (vec : Pt → Fin 3 → ℤ) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
  simp_all [vec]

theorem twoDistinct_spec (L : List Pt) (h : twoDistinct L = true) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  cases L with
  | nil => simp [twoDistinct] at h
  | cons a t =>
    simp only [twoDistinct, List.any_eq_true, bne_iff_ne] at h
    obtain ⟨b, hb, hne⟩ := h
    exact ⟨a, by simp, b, by simp [hb], fun e => hne e.symm⟩

/-- The centres of a list, as a set. -/
def setOf (L : List Pt) : Set (Fin 3 → ℤ) := {c | ∃ x ∈ L, c = vec x}

theorem ksurv_one_of_twoDistinct (L : List Pt) (h : twoDistinct L = true) :
    KSurv 1 (setOf L) := by
  obtain ⟨a, ha, b, hb, hne⟩ := twoDistinct_spec L h
  exact ksurv_one (vec a) (vec b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun e => hne (vec_injective e))

/-- **A tree that passes the test is an adversary.** If `check q t L = true`, the centres of
the list `L` survive `q` queries of the game on three coordinates. -/
theorem check_sound : ∀ (q : ℕ) (t : Cert) (L : List Pt), check q t L = true →
    KSurv q (setOf L) := by
  intro q
  induction q with
  | zero =>
    intro t L h
    cases L with
    | nil => simp [check] at h
    | cons a s => exact ⟨vec a, a, by simp, rfl⟩
  | succ q ih =>
    intro t L h
    cases q with
    | zero =>
      simp only [check] at h
      exact ksurv_one_of_twoDistinct L h
    | succ q =>
      obtain ⟨P₁, P₂, P₃, lf, ch⟩ := t
      simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hcov, hlf⟩, hch⟩ := h
      intro p
      obtain ⟨o, ho, hfree⟩ := cover_spec _ hcov (fun i => p i - vp (P₁, P₂, P₃) i)
      -- the option is `optOf code`, and the list it keeps survives `q + 1` queries
      have hopt : ∃ code, o = optOf code ∧ KSurv (q + 1) (setOf (kept (P₁, P₂, P₃) code L)) := by
        rcases List.mem_append.1 ho with ho | ho
        · obtain ⟨code, hc, rfl⟩ := List.mem_map.1 ho
          obtain ⟨hq, htwo⟩ := hlf code hc
          subst hq
          exact ⟨code, rfl, ksurv_one_of_twoDistinct _ htwo⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
          exact ⟨x.1, rfl, ih _ _ (hch x hx)⟩
      obtain ⟨code, rfl, hs⟩ := hopt
      refine ⟨vec (optOf code).1, setOf (kept (P₁, P₂, P₃) code L), ?_, hs, ?_⟩
      · rintro c ⟨y, hy, rfl⟩
        exact ⟨y, (List.mem_filter.1 hy).1, rfl⟩
      · rintro c ⟨y, hy, rfl⟩
        obtain ⟨l, hl, hpiv⟩ := keep_spec _ _ _ _ (List.mem_filter.1 hy).2
        exact ⟨l, Piv.of_virtual (hfree l hl) hpiv⟩

/-! ### The cube and its corner -/

/-- The centres of the cube `[0, w]³`, as a list. -/
def cubeList (w : ℕ) : List Pt :=
  (List.range (w + 1)).flatMap fun (a : ℕ) => (List.range (w + 1)).flatMap fun (b : ℕ) =>
    (List.range (w + 1)).map fun (c : ℕ) => ((a : ℤ), (b : ℤ), (c : ℤ))

theorem cubeList_range (w : ℕ) (x : Pt) (hx : x ∈ cubeList w) (k : Fin 3) :
    0 ≤ vec x k ∧ vec x k ≤ (w : ℤ) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  have hd' := List.mem_range.1 hd
  fin_cases k <;> simp [vec] <;> omega

/-- At least two of the three sums of two coordinates are less than `w`. -/
def nearCorner (w : ℤ) (x : Pt) : Bool :=
  (decide (x.1 + x.2.1 < w) && decide (x.1 + x.2.2 < w)) ||
    (decide (x.1 + x.2.1 < w) && decide (x.2.1 + x.2.2 < w)) ||
    (decide (x.1 + x.2.2 < w) && decide (x.2.1 + x.2.2 < w))

/-- The corner of the cube `[0, w]³` at the origin: the centres with at least two of the three
sums `c_j + c_k` less than `w` (equivalently `min c + max c ≤ w - 1`). -/
def cornerList (w : ℕ) : List Pt := (cubeList w).filter (nearCorner (w : ℤ))

theorem nearCorner_spec (w : ℤ) (x : Pt) (h : nearCorner w x = true) :
    ∃ l : Fin 3, ∀ k, k ≠ l → vec x l + vec x k + 1 ≤ w := by
  simp only [nearCorner, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · refine ⟨0, fun k hk => ?_⟩
    fin_cases k
    · exact absurd rfl hk
    · show x.1 + x.2.1 + 1 ≤ w
      omega
    · show x.1 + x.2.2 + 1 ≤ w
      omega
  · refine ⟨1, fun k hk => ?_⟩
    fin_cases k
    · show x.2.1 + x.1 + 1 ≤ w
      omega
    · exact absurd rfl hk
    · show x.2.1 + x.2.2 + 1 ≤ w
      omega
  · refine ⟨2, fun k hk => ?_⟩
    fin_cases k
    · show x.2.2 + x.1 + 1 ≤ w
      omega
    · show x.2.2 + x.2.1 + 1 ≤ w
      omega
    · exact absurd rfl hk

/-- **The cube survives one query more than its corner.** If the test accepts a tree of depth
`q` for the corner of the cube `[0, w]³`, the cube survives `q + 1` queries
(`MidLower.ksurv_far_corner`). -/
theorem ksurv_cube_of_corner (w q : ℕ) (t : Cert) (h : check q t (cornerList w) = true) :
    KSurv (q + 1) (cube (Fin 3) (w : ℤ)) := by
  refine ksurv_far_corner (w : ℤ) q _ ?_ (check_sound q t _ h)
  rintro c ⟨x, hx, rfl⟩
  obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
  exact ⟨cubeList_range w x hx1, nearCorner_spec _ x hx2⟩

end CubeCert

end SPLP
