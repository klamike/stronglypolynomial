import Mathlib
import SPLP.ContractionExplicit
import SPLP.ContractionLower

/-!
# Two coordinates: an upper and a lower bound for the same class of contractions

The class: maps `f` of `ℝ²` with `dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) dist x y` for all `x, y`
in the max norm whose fixed point `v` has `|v i| ≤ 2 ^ j`. An algorithm is a decision tree
that asks for the signs of `f p - p` at points `p` of its choice and returns a point; it
succeeds if the result is at distance less than `1/4` from `v`. In the upper bound the signs
may be arbitrary in the coordinates with `f p i = p i` (`SignLabel f 0`); in the lower bound
the map is such that all signs on the branch are strict (`StrictSigns`).

* `Strat.scale c S`: the tree `S` with every query and the result multiplied by `c`.
* `two_dim_contraction_upper`: some tree of height at most `2 (b + j) + 11` succeeds on every
  map of the class (the two-coordinate strategy of `SPLP/TwoDimFast.lean` through the bridge,
  with the smaller constants of `contraction_two_dim_fast_tight` and the scale
  `2 ^ j / 2 ^ (b + j + 3)`).
* `two_dim_contraction_window`: for `b ≥ j + 4`, some tree of height at most
  `2 (b + j) + 11` succeeds on every map of the class, and every tree of height at most
  `2 j + 1` fails on some map of the class (`two_dim_contraction_fails_uniform`).
* `maps_cube_of_lipschitz`: a map that is `(1 - γ)`-Lipschitz in the max norm, `0 ≤ γ ≤ 1`,
  with a fixed point `v`, `|v i| ≤ B`, maps the cube `[-L, L]^ι` to itself as soon as
  `2 B ≤ γ L`. So the maps of the class are self-maps of the square `[-L, L]²` for
  `L ≥ 2 ^ (b + j + 1)`.

Not proved: where between `2 j + 2` and `2 (b + j) + 11` the number of queries lies; in
particular whether the term `2 b` is needed.
-/

namespace SPLP

open Finset

variable {ι : Type*}

/-! ### Scaling a tree -/

/-- The tree `S` with every query and the result multiplied by `c`. -/
def Strat.scale (c : ℝ) : Strat ι (ι → ℝ) → Strat ι (ι → ℝ)
  | .done a => .done (c • a)
  | .ask p next => .ask (c • p) (fun z => (next z).scale c)

theorem Strat.scale_height_le [Fintype ι] [DecidableEq ι] (c : ℝ) (S : Strat ι (ι → ℝ)) :
    (S.scale c).height ≤ S.height := by
  induction S with
  | done a => simp [Strat.scale, Strat.height]
  | ask p next ih =>
    simp only [Strat.scale, Strat.height]
    refine Nat.succ_le_succ (Finset.sup_le (fun z _ => ?_))
    exact (ih z).trans (Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ _))

/-- A branch of the scaled tree is a branch of the tree, with the answers read at the scaled
queries. -/
theorem Strat.reaches_scale {c : ℝ} {ok : (ι → ℝ) → (ι → Bool) → Prop}
    (S : Strat ι (ι → ℝ)) : ∀ r, (S.scale c).Reaches ok r →
      ∃ x, r = c • x ∧ S.Reaches (fun p z => ok (c • p) z) x := by
  induction S with
  | done a =>
    intro r hr
    simp only [Strat.scale] at hr
    cases hr
    exact ⟨a, rfl, .done a⟩
  | ask p next ih =>
    intro r hr
    simp only [Strat.scale] at hr
    cases hr with
    | @ask _ _ z _ hok rest =>
      obtain ⟨x, hx, hreach⟩ := ih z r rest
      exact ⟨x, hx, .ask hok hreach⟩

/-! ### Self-maps of a cube -/

/-- **A contraction with a fixed point near the origin maps large cubes to themselves.** If
`f` is `(1 - γ)`-Lipschitz in the max norm, `0 ≤ γ ≤ 1`, `f v = v`, `|v i| ≤ B` for all `i`
and `2 B ≤ γ L`, then `|f x i| ≤ L` for all `i` whenever `|x i| ≤ L` for all `i`. -/
theorem maps_cube_of_lipschitz [Fintype ι] {γ B L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y)
    {v : ι → ℝ} (hv : f v = v) (hB : ∀ i, |v i| ≤ B) (hL : 2 * B ≤ γ * L) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ L) (i : ι) : |f x i| ≤ L := by
  have hBi := abs_le.1 (hB i)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i)
  have hLB : 0 ≤ L + B := by
    have := (abs_nonneg _).trans (hx i)
    linarith
  have hd : dist x v ≤ L + B := by
    rw [dist_pi_le_iff hLB]
    intro k
    have h1 := abs_le.1 (hx k)
    have h2 := abs_le.1 (hB k)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 : |f x i - v i| ≤ dist (f x) v := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist (f x) v i
  have h2 := hf x v
  rw [hv] at h2
  have h3 : (1 - γ) * dist x v ≤ (1 - γ) * (L + B) :=
    mul_le_mul_of_nonneg_left hd (by linarith)
  have h4 := abs_le.1 (h1.trans (h2.trans h3))
  have e : (1 - γ) * (L + B) = L + B - γ * L - γ * B := by ring
  have hgB := mul_nonneg hγ0 hB0
  rw [e] at h4
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, hBi.1, hBi.2]

/-! ### The upper bound in the units of the lower bound -/

/-- **Two coordinates: `2 (b + j) + 11` sign queries locate the fixed point within `1/4`.**
There is a decision tree on two coordinates of height at most `2 (b + j) + 11` such that for
every map `f` with `dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) dist x y` for all `x, y` in the max
norm and every point `v` with `f v = v` and `|v i| ≤ 2 ^ j`: the result `r` of a branch on
which every query `p` is answered by a vector of signs of `f p - p` (`SignLabel f 0`: right
wherever `f p i ≠ p i`, arbitrary elsewhere) has `dist r v < 1/4`. -/
theorem two_dim_contraction_upper (b j : ℕ) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + j) + 11 ∧
      ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
        (∀ x y, dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) * dist x y) → f v = v →
        (∀ i, |v i| ≤ 2 ^ j) →
        ∀ r, S.Reaches (fun p z => SignLabel f 0 p z) r → dist r v < 1 / 4 := by
  obtain ⟨S₀, hS₀, hcorr⟩ := contraction_two_dim_fast_tight b (j + 2)
  have hpj : (0 : ℝ) < 2 ^ j := by positivity
  set δ : ℝ := 1 / 2 ^ (b + (j + 2) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨S₀.scale ((2 : ℝ) ^ j * δ), (S₀.scale_height_le _).trans (by omega),
    fun f v hf hv hvB r hr => ?_⟩
  obtain ⟨x, rfl, hx⟩ := S₀.reaches_scale r hr
  -- the rescaled map and its fixed point
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => (1 / 2 ^ j : ℝ) • f ((2 : ℝ) ^ j • y) with hg
  set w : Fin 2 → ℝ := (1 / 2 ^ j : ℝ) • v with hw
  have hinv : (2 : ℝ) ^ j • w = v := by
    rw [hw, smul_smul]
    have : (2 : ℝ) ^ j * (1 / 2 ^ j) = 1 := by field_simp
    rw [this, one_smul]
  have hwB : ∀ i, |w i| ≤ 1 := by
    intro i
    have h1 := hvB i
    simp only [hw, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ j), one_div,
      inv_mul_le_iff₀ hpj]
    linarith
  have hgw : ∀ y, dist (g y) w ≤ (1 - 1 / 2 ^ b) * dist y w := by
    intro y
    have h1 := hf ((2 : ℝ) ^ j • y) v
    rw [hv] at h1
    have e1 : dist (g y) w = 1 / 2 ^ j * dist (f ((2 : ℝ) ^ j • y)) v := by
      simp only [hg, hw]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ j)]
    have e2 : dist ((2 : ℝ) ^ j • y) v = 2 ^ j * dist y w := by
      rw [← hinv, dist_smul₀, Real.norm_eq_abs, abs_of_pos hpj]
    rw [e1]
    rw [e2] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ j)
    have e3 : 1 / 2 ^ j * ((1 - 1 / 2 ^ b) * ((2 : ℝ) ^ j * dist y w))
        = (1 - 1 / 2 ^ b) * dist y w := by
      field_simp
    linarith
  have hlab : S₀.Reaches (fun p z =>
      SignLabel g (1 / 2 ^ (b + (j + 2) + 2)) (δ • p) z) x := by
    refine hx.mono (fun p z hz => ?_)
    have hscale : ((2 : ℝ) ^ j * δ) • p = (2 : ℝ) ^ j • δ • p := by rw [smul_smul]
    rw [hscale] at hz
    have hη : (0 : ℝ) ≤ 1 / 2 ^ (b + (j + 2) + 2) := by positivity
    have hmove : ∀ i, g (δ • p) i - (δ • p) i
        = 1 / 2 ^ j * (f ((2 : ℝ) ^ j • δ • p) i - ((2 : ℝ) ^ j • δ • p) i) := by
      intro i
      simp only [hg, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hinvpos : (0 : ℝ) < 1 / 2 ^ j := by positivity
    intro i
    constructor
    · intro hi
      refine (hz i).1 ?_
      rw [hmove i] at hi
      by_contra hne
      have := mul_nonpos_of_nonneg_of_nonpos hinvpos.le (not_lt.1 hne)
      linarith
    · intro hi
      refine (hz i).2 ?_
      rw [hmove i] at hi
      by_contra hne
      have := mul_nonneg hinvpos.le (by linarith [not_lt.1 hne] :
        (0 : ℝ) ≤ f ((2 : ℝ) ^ j • δ • p) i - ((2 : ℝ) ^ j • δ • p) i)
      linarith
  have hfin := hcorr g w hwB hgw x hlab
  have e4 : dist (((2 : ℝ) ^ j * δ) • x) v = 2 ^ j * dist (δ • x) w := by
    rw [← hinv, ← smul_smul, dist_smul₀, Real.norm_eq_abs, abs_of_pos hpj]
  rw [e4]
  have h5 := mul_lt_mul_of_pos_left hfin hpj
  have e5 : (2 : ℝ) ^ j * (1 / 2 ^ (j + 2)) = 1 / 4 := by
    rw [pow_add]
    field_simp
    norm_num
  linarith

/-- **Two coordinates: between `2 j + 2` and `2 (b + j) + 11` sign queries.** Let
`b ≥ j + 4`, and consider the maps `f` with
`dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) dist x y` for all `x, y` in the max norm that have a fixed
point `v` with `|v i| ≤ 2 ^ j`. Some decision tree of height at most `2 (b + j) + 11`,
answered by signs of `f p - p` (arbitrary where `f p i = p i`), returns a point at distance
less than `1/4` from `v` for every such map; and for every decision tree of height at most
`2 j + 1` there is such a map on which it has a branch answered by the signs of `f p - p`,
all of them strict, that returns a point at distance at least `1/4` from `v`. -/
theorem two_dim_contraction_window (b j : ℕ) (hb : j + 4 ≤ b) :
    (∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * (b + j) + 11 ∧
      ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
        (∀ x y, dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) * dist x y) → f v = v →
        (∀ i, |v i| ≤ 2 ^ j) →
        ∀ r, S.Reaches (fun p z => SignLabel f 0 p z) r → dist r v < 1 / 4) ∧
    ∀ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + 1 →
      ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
        (∀ x y, dist (f x) (f y) ≤ (1 - 1 / 2 ^ b) * dist x y) ∧ f v = v ∧
        (∀ i, |v i| ≤ 2 ^ j) ∧
        ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ 1 / 4 ≤ dist r v := by
  refine ⟨two_dim_contraction_upper b j, fun S hS => ?_⟩
  refine two_dim_contraction_fails_uniform j (by positivity) ?_ S hS
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h1 : (0 : ℝ) < 2 ^ j := by positivity
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have e : (8 : ℝ) * (1 / 2 ^ (j + 4 + d)) * 2 ^ j = 1 / (2 * 2 ^ d) := by
    rw [pow_add, pow_add]
    field_simp
    norm_num
  rw [e, div_lt_one (by positivity)]
  linarith

end SPLP
