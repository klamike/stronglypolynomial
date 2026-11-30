import Mathlib
import SPLP.TwoDimSplit
import SPLP.TwoDimFast

/-!
# Two coordinates: lower bounds for every range, exact values near powers of two

Two coordinates, integer demands in `[-R, R]`. `SPLP/TwoDimExact.lean` and
`SPLP/TwoDimSixteen.lean` prove lower bounds for single values of `R` by explicit trees of
splits. Here the trees are built uniformly, by induction, from the split rule
`TwoDimSplit.dsurv_split_fst`, `dsurv_split_snd` of the game `TwoDimSplit.DSurv` on pairs
`(s, d)` (sum and difference of the two coordinates of a centre).

Regions of pairs:

* `TwoDimSplit.Rect p w h`: the rectangle with corner `p`, `w` values of `s` and `h` values of
  `d`. A rectangle of `2^a` by `2^b` pairs survives `a + b` queries (`dsurv_rect`).
* `TwoDimSplit.jac i = (2^i - (-1)^i)/3` (`0, 1, 1, 3, 5, 11, 21, …`), and `dsurv_lsh`:
  `jac i` columns of `2·2^c` pairs followed by `2^i - 2·jac i` columns of `2^c` pairs survive
  `i + c` queries (induction in steps of two: a rectangle of `2^i` by `2·2^c`, the region for
  `i`, a rectangle of `2^i` by `2^c`).
* `TwoDimSplit.Tri p n`: the triangle `s ≥ p.1`, `d ≥ p.2`, `(s - p.1) + (d - p.2) ≤ n`.
  `dsurv_tri`: it survives `2i` queries when `2n ≥ 3·2^i + jac i - 3` and `2i + 1` queries when
  `2n ≥ 5·2^i - jac i - 3`.
* `dsurv_dia`: the diamond `|s| + |d| ≤ n + 2` is cut by the lines `s = -1 | 0` and
  `d = -1 | 0` into four reflected triangles, each containing a copy of `Tri (0, 0) n` (the
  game is invariant under reflections and translations, `DSurv.preimage`). Hence
  `dsurv_dia_even`, `dsurv_dia_odd`: the diamond of radius `r` survives `2i + 2` queries when
  `2r ≥ 3·2^i + jac i + 1` and `2i + 3` queries when `2r ≥ 5·2^i - jac i + 1`.

Headline statements (weak convention; `_nonneg`: the preprint's):

* `two_dim_lower_even`: if `⌊(5·2^i + 5)/3⌋ ≤ 2R`, every decision tree of height at most
  `2i + 2` fails (`R ≥ 4, 8, 14, 28, 54` for `i = 2, …, 6`);
* `two_dim_lower_odd`: if `⌊(7·2^i + 5)/3⌋ ≤ 2R`, every decision tree of height at most
  `2i + 3` fails (`R ≥ 3, 6, 10, 20, 38` for `i = 1, …, 5`);
* `two_dim_exact_below_pow_two`: if `⌊(5·2^k + 5)/3⌋ ≤ 2R` and `R ≤ 2^k`, the number of queries
  is exactly `2k + 3` (upper bound: `two_dim_fast_strategy_intVal`);
* `two_dim_exact_pow_two`: in particular for `R = 2^k`, every `k ≥ 2`.

Not proved here: that these thresholds are the best that trees of splits give (a search says
so up to radius 107, that is up to 14 levels; it is not formalized), and any upper bound.
-/

namespace SPLP

namespace TwoDimSplit

/-- The rectangle with corner `p`: `w` consecutive values of `s` from `p.1` and `h` consecutive
values of `d` from `p.2`. -/
def Rect (p : ℤ × ℤ) (w h : ℤ) : Set (ℤ × ℤ) :=
  {x | p.1 ≤ x.1 ∧ x.1 < p.1 + w ∧ p.2 ≤ x.2 ∧ x.2 < p.2 + h}

/-- The triangle with corner `p` and legs of `n + 1` pairs:
`s ≥ p.1`, `d ≥ p.2`, `s + d ≤ p.1 + p.2 + n`. -/
def Tri (p : ℤ × ℤ) (n : ℤ) : Set (ℤ × ℤ) :=
  {x | p.1 ≤ x.1 ∧ p.2 ≤ x.2 ∧ x.1 + x.2 ≤ p.1 + p.2 + n}

/-- A column of `2^b` pairs survives `b` queries. -/
theorem dsurv_col (b : ℕ) : ∀ p : ℤ × ℤ, DSurv b (Rect p 1 (2 ^ b)) := by
  induction b with
  | zero => exact fun p => ⟨p, by simp [Rect]⟩
  | succ b ih =>
    intro p
    have hp : (0 : ℤ) < 2 ^ b := by positivity
    have e : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    have h := dsurv_split_snd (p.2 + 2 ^ b - 1) (ih p) (ih (p.1, p.2 + 2 ^ b))
      (fun x hx => by obtain ⟨-, -, -, h4⟩ := hx; omega)
      (fun x hx => by obtain ⟨-, -, h3, -⟩ := hx; dsimp only at h3; omega)
    refine h.mono ?_
    rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨by omega, by omega, by omega, by omega⟩
    · dsimp only at h1 h2 h3 h4
      exact ⟨by omega, by omega, by omega, by omega⟩

/-- A rectangle of `2^a` by `2^b` pairs survives `a + b` queries. -/
theorem dsurv_rect (a b : ℕ) : ∀ p : ℤ × ℤ, DSurv (a + b) (Rect p (2 ^ a) (2 ^ b)) := by
  induction a with
  | zero =>
    intro p
    rw [Nat.zero_add, pow_zero]
    exact dsurv_col b p
  | succ a ih =>
    intro p
    have hp : (0 : ℤ) < 2 ^ a := by positivity
    have e : (2 : ℤ) ^ (a + 1) = 2 * 2 ^ a := by ring
    have hq : a + 1 + b = (a + b) + 1 := by omega
    rw [hq]
    have h := dsurv_split_fst (p.1 + 2 ^ a - 1) (ih p) (ih (p.1 + 2 ^ a, p.2))
      (fun x hx => by obtain ⟨-, h2, -, -⟩ := hx; omega)
      (fun x hx => by obtain ⟨h1, -, -, -⟩ := hx; dsimp only at h1; omega)
    refine h.mono ?_
    rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨by omega, by omega, by omega, by omega⟩
    · dsimp only at h1 h2 h3 h4
      exact ⟨by omega, by omega, by omega, by omega⟩


/-! ### The numbers `0, 1, 1, 3, 5, 11, 21, …` -/

/-- `jac i = (2^i - (-1)^i) / 3`: `0, 1, 1, 3, 5, 11, 21, …`, defined by
`jac (i + 1) = 2^i - jac i`. -/
def jac : ℕ → ℤ
  | 0 => 0
  | i + 1 => 2 ^ i - jac i

theorem jac_succ (i : ℕ) : jac (i + 1) = 2 ^ i - jac i := rfl

/-- `3 · jac i = 2^i ∓ 1`. -/
theorem jac_three (i : ℕ) : 3 * jac i = 2 ^ i - 1 ∨ 3 * jac i = 2 ^ i + 1 := by
  induction i with
  | zero => left; simp [jac]
  | succ i ih =>
    have e : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [jac_succ]
    omega

theorem jac_nonneg (i : ℕ) : 0 ≤ jac i := by
  have hp : (0 : ℤ) < 2 ^ i := by positivity
  have := jac_three i
  omega

/-! ### Two rectangles side by side -/

/-- **`jac i` columns of `2·2^c` pairs followed by `2^i - 2·jac i` columns of `2^c` pairs
survive `i + c` queries.** For `i + 2` the region is a rectangle of `2^i` by `2·2^c`, the
region for `i`, and a rectangle of `2^i` by `2^c`, side by side. -/
theorem dsurv_lsh (c : ℕ) : ∀ (i : ℕ) (p : ℤ × ℤ),
    DSurv (i + c)
      (Rect p (jac i) (2 * 2 ^ c) ∪ Rect (p.1 + jac i, p.2) (2 ^ i - 2 * jac i) (2 ^ c)) := by
  have key : ∀ i : ℕ,
      (∀ p : ℤ × ℤ, DSurv (i + c)
        (Rect p (jac i) (2 * 2 ^ c) ∪ Rect (p.1 + jac i, p.2) (2 ^ i - 2 * jac i) (2 ^ c))) ∧
      (∀ p : ℤ × ℤ, DSurv (i + 1 + c)
        (Rect p (jac (i + 1)) (2 * 2 ^ c) ∪
          Rect (p.1 + jac (i + 1), p.2) (2 ^ (i + 1) - 2 * jac (i + 1)) (2 ^ c))) := by
    intro i
    induction i with
    | zero =>
      constructor
      · intro p
        rw [Nat.zero_add]
        refine (dsurv_col c p).mono fun x hx => Or.inr ?_
        obtain ⟨h1, h2, h3, h4⟩ := hx
        simp only [jac, pow_zero]
        exact ⟨by dsimp only; omega, by dsimp only; omega, h3, h4⟩
      · intro p
        have h := dsurv_col (c + 1) p
        rw [show 0 + 1 + c = c + 1 by omega]
        refine h.mono fun x hx => Or.inl ?_
        obtain ⟨h1, h2, h3, h4⟩ := hx
        have e : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
        simp only [jac, pow_zero]
        exact ⟨h1, by omega, h3, by omega⟩
    | succ i ih =>
      refine ⟨ih.2, fun p => ?_⟩
      have hP : (0 : ℤ) < 2 ^ i := by positivity
      have hj := jac_three i
      have hj0 := jac_nonneg i
      have e1 : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
      have e2 : (2 : ℤ) ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
      have ec : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
      have ej : jac (i + 1 + 1) = 2 ^ i + jac i := by rw [jac_succ, jac_succ]; omega
      have r1 : DSurv (i + c + 1) (Rect p (2 ^ i) (2 ^ (c + 1))) := dsurv_rect i (c + 1) p
      have r3 : DSurv (i + c) (Rect (p.1 + 2 * 2 ^ i - jac i, p.2) (2 ^ i) (2 ^ c)) :=
        dsurv_rect i c _
      have hm := ih.1 (p.1 + 2 ^ i, p.2)
      have h23 := dsurv_split_fst (p.1 + 2 * 2 ^ i - jac i - 1) hm r3
        (by
          rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> dsimp only at h1 h2 h3 h4 <;> omega)
        (fun x hx => by obtain ⟨h1, -, -, -⟩ := hx; dsimp only at h1; omega)
      have hall := dsurv_split_fst (p.1 + 2 ^ i - 1) r1 h23
        (fun x hx => by obtain ⟨-, h2, -, -⟩ := hx; omega)
        (by
          rintro x ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, h4⟩) <;>
            dsimp only at h1 h2 h3 h4 <;> omega)
      rw [show i + 1 + 1 + c = i + c + 1 + 1 by omega, ej, e2]
      refine hall.mono ?_
      rintro x (⟨h1, h2, h3, h4⟩ | (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only at h1 h2 h3 h4
        exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only at h1 h2 h3 h4
        exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
      · dsimp only at h1 h2 h3 h4
        exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
  exact fun i => (key i).1

/-! ### Triangles -/

/-- A rectangle next to a triangle: if the rectangle of `w` by `h` pairs at `p` and the
triangle at `(p.1 + w, p.2)` both survive `q` queries and fit in the triangle `Tri p n`, that
triangle survives `q + 1`. -/
theorem dsurv_tri_step {q : ℕ} (p : ℤ × ℤ) (w h n m : ℤ) (hw : 0 ≤ w) (hfit : w + h ≤ n + 2)
    (hm : w + m ≤ n) (h₁ : DSurv q (Rect p w h)) (h₂ : DSurv q (Tri (p.1 + w, p.2) m)) :
    DSurv (q + 1) (Tri p n) := by
  have h := dsurv_split_fst (p.1 + w - 1) h₁ h₂
    (fun x hx => by obtain ⟨-, h2, -, -⟩ := hx; omega)
    (fun x hx => by obtain ⟨h1, -, -⟩ := hx; dsimp only at h1; omega)
  refine h.mono ?_
  rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact ⟨h1, h3, by omega⟩
  · dsimp only at h1 h2 h3
    exact ⟨by omega, h2, by omega⟩

/-- **Triangles.** The triangle with legs of `n + 1` pairs survives `2i` queries when
`2n ≥ 3·2^i + jac i - 3` and `2i + 1` queries when `2n ≥ 5·2^i - jac i - 3`
(`n ≥ 0, 2, 5, 12, 25, 52, …` and `n ≥ 1, 3, 8, 17, 36, 73, …`). A triangle of the second
kind is the region of `dsurv_lsh` (with `c = i`) next to a triangle of the first kind; a
triangle of the first kind for `i + 1` is a rectangle of `2^i` by `2^(i+1)` next to a triangle
of the second kind for `i`. -/
theorem dsurv_tri (i : ℕ) :
    (∀ (n : ℤ) (p : ℤ × ℤ), 3 * 2 ^ i + jac i - 3 ≤ 2 * n → DSurv (2 * i) (Tri p n)) ∧
    (∀ (n : ℤ) (p : ℤ × ℤ), 5 * 2 ^ i - jac i - 3 ≤ 2 * n → DSurv (2 * i + 1) (Tri p n)) := by
  -- the second kind from the first
  have second : ∀ i : ℕ,
      (∀ (n : ℤ) (p : ℤ × ℤ), 3 * 2 ^ i + jac i - 3 ≤ 2 * n → DSurv (2 * i) (Tri p n)) →
      ∀ (n : ℤ) (p : ℤ × ℤ), 5 * 2 ^ i - jac i - 3 ≤ 2 * n → DSurv (2 * i + 1) (Tri p n) := by
    intro i hA n p hn
    have hP : (0 : ℤ) < 2 ^ i := by positivity
    have hj := jac_three i
    have hj0 := jac_nonneg i
    have hl := dsurv_lsh i i p
    rw [show i + i = 2 * i by omega] at hl
    have ht := hA (n - (2 ^ i - jac i)) (p.1 + (2 ^ i - jac i), p.2) (by omega)
    have h := dsurv_split_fst (p.1 + 2 ^ i - jac i - 1) hl ht
      (by
        rintro x (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · omega
        · dsimp only at h1 h2 h3 h4
          omega)
      (fun x hx => by obtain ⟨h1, -, -⟩ := hx; dsimp only at h1; omega)
    refine h.mono ?_
    rintro x ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h3, by omega⟩
    · dsimp only at h1 h2 h3 h4
      exact ⟨by omega, h3, by omega⟩
    · dsimp only at h1 h2 h3
      exact ⟨by omega, h2, by omega⟩
  induction i with
  | zero =>
    have first : ∀ (n : ℤ) (p : ℤ × ℤ), 3 * 2 ^ 0 + jac 0 - 3 ≤ 2 * n →
        DSurv (2 * 0) (Tri p n) := by
      intro n p hn
      simp only [jac, pow_zero] at hn
      exact ⟨p, le_rfl, le_rfl, by omega⟩
    exact ⟨first, second 0 first⟩
  | succ i ih =>
    have first : ∀ (n : ℤ) (p : ℤ × ℤ), 3 * 2 ^ (i + 1) + jac (i + 1) - 3 ≤ 2 * n →
        DSurv (2 * (i + 1)) (Tri p n) := by
      intro n p hn
      have hP : (0 : ℤ) < 2 ^ i := by positivity
      have hj := jac_three i
      have hj0 := jac_nonneg i
      have e1 : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
      rw [jac_succ] at hn
      have hr := dsurv_rect i (i + 1) p
      rw [show i + (i + 1) = 2 * i + 1 by omega] at hr
      exact dsurv_tri_step p (2 ^ i) (2 ^ (i + 1)) n (n - 2 ^ i) (by omega) (by omega) (by omega)
        hr (ih.2 _ _ (by omega))
    exact ⟨first, second (i + 1) first⟩

/-- **The game is invariant under reflections and translations** of the two coordinates. -/
theorem DSurv.preimage (e₁ e₂ t₁ t₂ : ℤ) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    ∀ (q : ℕ) (A : Set (ℤ × ℤ)), DSurv q A →
      DSurv q {x | (e₁ * x.1 + t₁, e₂ * x.2 + t₂) ∈ A} := by
  intro q
  induction q with
  | zero =>
    rintro A ⟨x, hx⟩
    refine ⟨(e₁ * (x.1 - t₁), e₂ * (x.2 - t₂)), ?_⟩
    have a1 : e₁ * (e₁ * (x.1 - t₁)) + t₁ = x.1 := by rcases h₁ with rfl | rfl <;> ring
    have a2 : e₂ * (e₂ * (x.2 - t₂)) + t₂ = x.2 := by rcases h₂ with rfl | rfl <;> ring
    show (e₁ * (e₁ * (x.1 - t₁)) + t₁, e₂ * (e₂ * (x.2 - t₂)) + t₂) ∈ A
    rw [a1, a2]
    exact hx
  | succ q ih =>
    intro A h a b
    obtain ⟨A', hsub, hs, hside⟩ := h (e₁ * a + t₁) (e₂ * b + t₂)
    refine ⟨{x | (e₁ * x.1 + t₁, e₂ * x.2 + t₂) ∈ A'}, fun x hx => hsub hx, ih A' hs, ?_⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      rcases hside with hside | hside | hside | hside <;>
      first
        | (refine Or.inl fun y hy => ?_
           have := hside _ hy
           push_cast at this
           linarith)
        | (refine Or.inr (Or.inl fun y hy => ?_)
           have := hside _ hy
           push_cast at this
           linarith)
        | (refine Or.inr (Or.inr (Or.inl fun y hy => ?_))
           have := hside _ hy
           push_cast at this
           linarith)
        | (refine Or.inr (Or.inr (Or.inr fun y hy => ?_))
           have := hside _ hy
           push_cast at this
           linarith)

/-- **From a triangle to the diamond.** If the triangle with legs of `n + 1` pairs survives
`q` queries, the diamond `|s| + |d| ≤ n + 2` survives `q + 2`: the lines between `s = -1` and
`s = 0` and between `d = -1` and `d = 0` cut it into four reflected triangles with legs of
`n + 3`, `n + 2`, `n + 2` and `n + 1` pairs. -/
theorem dsurv_dia (q : ℕ) (n : ℤ) (h : DSurv q (Tri (0, 0) n)) :
    DSurv (q + 2) {x | InDia (n + 2) x} := by
  have h3 := DSurv.preimage (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) q _ h
  have h2 := DSurv.preimage (-1) 1 (-1) 0 (Or.inr rfl) (Or.inl rfl) q _ h
  have h4 := DSurv.preimage 1 (-1) 0 (-1) (Or.inl rfl) (Or.inr rfl) q _ h
  have hl := dsurv_split_snd (-1) h3 h2
    (fun x hx => by obtain ⟨-, h2, -⟩ := hx; dsimp only at h2; omega)
    (fun x hx => by obtain ⟨-, h2, -⟩ := hx; dsimp only at h2; omega)
  have hr := dsurv_split_snd (-1) h4 h
    (fun x hx => by obtain ⟨-, h2, -⟩ := hx; dsimp only at h2; omega)
    (fun x hx => by obtain ⟨-, h2, -⟩ := hx; dsimp only at h2; omega)
  have hall := dsurv_split_fst (-1) hl hr
    (by
      rintro x (⟨h1, -, -⟩ | ⟨h1, -, -⟩) <;> dsimp only at h1 <;> omega)
    (by
      rintro x (⟨h1, -, -⟩ | ⟨h1, -, -⟩) <;> dsimp only at h1 <;> omega)
  refine hall.mono ?_
  rintro x ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)) <;>
    dsimp only at h1 h2 h3 <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- The diamond `|s| + |d| ≤ r` survives `2i + 2` queries when `2r ≥ 3·2^i + jac i + 1`
(`r ≥ 2, 4, 7, 14, 27, 54, …`). -/
theorem dsurv_dia_even (i : ℕ) (r : ℤ) (hr : 3 * 2 ^ i + jac i + 1 ≤ 2 * r) :
    DSurv (2 * i + 2) {x | InDia r x} := by
  have h := dsurv_dia (2 * i) (r - 2) ((dsurv_tri i).1 (r - 2) (0, 0) (by omega))
  rwa [show r - 2 + 2 = r by ring] at h

/-- The diamond `|s| + |d| ≤ r` survives `2i + 3` queries when `2r ≥ 5·2^i - jac i + 1`
(`r ≥ 3, 5, 10, 19, 38, 75, …`). -/
theorem dsurv_dia_odd (i : ℕ) (r : ℤ) (hr : 5 * 2 ^ i - jac i + 1 ≤ 2 * r) :
    DSurv (2 * i + 3) {x | InDia r x} := by
  have h := dsurv_dia (2 * i + 1) (r - 2) ((dsurv_tri i).2 (r - 2) (0, 0) (by omega))
  rwa [show r - 2 + 2 = r by ring] at h

end TwoDimSplit

open TwoDimSplit

/-- **Two coordinates: more than `2i + 2` queries when `2R ≥ ⌊(5·2^i + 5)/3⌋`** (preprint's
convention). Integer demands in `[-R, R]`. For every decision tree of height at most `2i + 2`
some hypothesis agrees with all answers of a branch whose result misses one of its demands. The
condition reads `R ≥ 2, 3, 4, 8, 14, 28, 54, …` for `i = 0, 1, 2, …`. -/
theorem two_dim_lower_even_nonneg (i R : ℕ) (hR : (5 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height ≤ 2 * i + 2) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ i := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ i = (P : ℤ) := by rw [hP]; push_cast; rfl
  rw [← hP] at hR
  have hj := jac_three i
  refine misses_of_dsurv_nonneg R (2 * i + 2) _ (fun x hx => hx)
    (dsurv_dia_even i (2 * R - 1) (by omega)) S hS

/-- `two_dim_lower_even_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem two_dim_lower_even (i R : ℕ) (hR : (5 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height ≤ 2 * i + 2) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := two_dim_lower_even_nonneg i R hR S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

/-- **Two coordinates: more than `2i + 3` queries when `2R ≥ ⌊(7·2^i + 5)/3⌋`** (preprint's
convention). Integer demands in `[-R, R]`. For every decision tree of height at most `2i + 3`
some hypothesis agrees with all answers of a branch whose result misses one of its demands. The
condition reads `R ≥ 2, 3, 6, 10, 20, 38, 76, …` for `i = 0, 1, 2, …`. -/
theorem two_dim_lower_odd_nonneg (i R : ℕ) (hR : (7 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height ≤ 2 * i + 3) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ i := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ i = (P : ℤ) := by rw [hP]; push_cast; rfl
  rw [← hP] at hR
  have hj := jac_three i
  refine misses_of_dsurv_nonneg R (2 * i + 3) _ (fun x hx => hx)
    (dsurv_dia_odd i (2 * R - 1) (by omega)) S hS

/-- `two_dim_lower_odd_nonneg` in the weak convention `Hyp.ConsistentAtPos`. -/
theorem two_dim_lower_odd (i R : ℕ) (hR : (7 * 2 ^ i + 5) / 3 ≤ 2 * R)
    (S : Strat (Fin 2) (Fin 2 → ℝ)) (hS : S.height ≤ 2 * i + 3) :
    ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
      S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
      ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨H, x, hx, hm⟩ := two_dim_lower_odd_nonneg i R hR S hS
  exact ⟨H, x, Strat.Reaches.weaken (fun _ _ h => h.pos) hx, hm⟩

/-- **Two coordinates, `⌊(5·2^k + 5)/3⌋ ≤ 2R` and `R ≤ 2^k`: exactly `2k + 3` queries** (weak
convention). Integer demands in `[-R, R]`. Some decision tree of height at most `2k + 3` returns
a point that meets every demand of every hypothesis that agrees with all answers on its branch
(`two_dim_fast_strategy_intVal`), and for every decision tree of height at most `2k + 2` some
hypothesis agrees with all answers of a branch whose result misses one of its demands. The
range of `R` is `4`; `8`; `14, 15, 16`; `28, …, 32`; `54, …, 64` for `k = 2, 3, 4, 5, 6`. -/
theorem two_dim_exact_below_pow_two (k R : ℕ) (hR : (5 * 2 ^ k + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 2 ^ k) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal R k hR', fun S hS => two_dim_lower_even k R hR S hS⟩

/-- `two_dim_exact_below_pow_two` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_below_pow_two_nonneg (k R : ℕ) (hR : (5 * 2 ^ k + 5) / 3 ≤ 2 * R)
    (hR' : R ≤ 2 ^ k) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * R + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s :=
  ⟨two_dim_fast_strategy_intVal_nonneg R k hR',
    fun S hS => two_dim_lower_even_nonneg k R hR S hS⟩

/-- For `k ≥ 2` the range of `two_dim_exact_below_pow_two` contains `R = 2^k`. -/
theorem pow_two_in_range (k : ℕ) (hk : 2 ≤ k) : (5 * 2 ^ k + 5) / 3 ≤ 2 * 2 ^ k := by
  have h : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- **Two coordinates, `R = 2^k` with `k ≥ 2`: exactly `2k + 3` queries** (weak convention). -/
theorem two_dim_exact_pow_two (k : ℕ) (hk : 2 ≤ k) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAtPos (intVal (2 ^ k)) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s :=
  two_dim_exact_below_pow_two k (2 ^ k) (pow_two_in_range k hk) le_rfl

/-- `two_dim_exact_pow_two` in the preprint's convention `Hyp.ConsistentAt`. -/
theorem two_dim_exact_pow_two_nonneg (k : ℕ) (hk : 2 ≤ k) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 3 ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal (2 ^ k)) p z) x →
        ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * k + 2 →
      ∃ (H : Hyp (Fin 2) (Fin (2 * 2 ^ k + 1))) (x : Fin 2 → ℝ),
        S.Reaches (fun p z => H.ConsistentAt (intVal (2 ^ k)) p z) x ∧
        ¬ ∀ s ∈ H.S, intVal (2 ^ k) (H.a s) ≤ sp x s :=
  two_dim_exact_below_pow_two_nonneg k (2 ^ k) (pow_two_in_range k hk) le_rfl

end SPLP
