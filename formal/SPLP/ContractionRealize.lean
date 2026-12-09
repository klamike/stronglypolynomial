import Mathlib
import SPLP.Contraction
import SPLP.DimLogAdversary

/-!
# Which sign answers come from a max-norm contraction

`SPLP/Contraction.lean` goes from a contraction to the price search: the signs of `f x - x`
are answers that a hypothesis built from the fixed point agrees with. This file goes the
other way. Given finitely many queries with a sign vector each and a point `m`, when is there
a map that is `(1 - γ)`-Lipschitz in the max norm, has the fixed point `m`, and moves every
query strictly in the direction of every one of its signs?

* `Apart γ a b i`: `a` lies above `b` in coordinate `i` by at least `1 - γ` times their
  max-norm distance, `(1 - γ) dist a b ≤ a i - b i`. `Apart.trans`: this is transitive for
  `γ ≤ 1` (the cones are nested).
* `StrictSigns f p z`: `f p i > p i` where `z i = true` and `f p i < p i` where
  `z i = false`, for every coordinate.
* `RightFor γ m p z`: the answer `z` at `p` does not label `+` a coordinate in which `p` is
  apart above `m`, nor `-` a coordinate in which `m` is apart above `p`.
* `SignData γ m D`: every query of the list `D` is `RightFor γ m`, and no query labelled `+`
  in a coordinate is apart, in that coordinate, above a query labelled `-`.
* `signData_iff_exists_lipschitz` (**the characterization**): for `0 ≤ γ ≤ 1`,
  `SignData γ m D` holds exactly when some map `f` with
  `dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` and `f m = m` has
  `StrictSigns f p z` for every `(p, z)` in `D`. The map of the "if" direction is the mean of
  the largest and the smallest `(1 - γ)`-Lipschitz function allowed by the data, coordinate
  by coordinate (`envMap`).
* `points_iff_rightFor_zero`: the label rule of the pinned hypotheses of the lower bounds
  (`DimLogLower.Points m p z`: every coordinate farthest from `m` carries the sign pointing
  to `m`) is `RightFor 0 m p z`.
* `rightFor_of_lipschitz`, `points_of_lipschitz`: the strict signs of a `(1 - γ)`-Lipschitz
  map with fixed point `m`, `0 ≤ γ`, are `RightFor γ m`, hence `Points m`.
* `le_of_apart`, `ge_of_apart` (**what a contraction is not free to answer**): if `p` is
  apart above `m` in coordinate `i` for the factor `1 - γ` (in particular if `i` is a
  farthest coordinate, but also if `|p i - m i|` is only within the factor `1 - γ` of the
  largest distance), then `f p i ≤ p i`; symmetrically below. For `γ > 0` this is more than
  `Points m` asks.
* `signData_two`: a non-degenerate instance (two queries, labels that differ).

Nothing here is about a strategy; `SPLP/ContractionTransfer.lean` uses the characterization.
-/

namespace SPLP

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The cones -/

/-- `a` lies above `b` in coordinate `i` by at least `1 - γ` times their max-norm distance. -/
def Apart (γ : ℝ) (a b : ι → ℝ) (i : ι) : Prop := (1 - γ) * dist a b ≤ a i - b i

/-- The cones are nested: for `γ ≤ 1`, `Apart` is transitive. -/
theorem Apart.trans {γ : ℝ} (hγ : γ ≤ 1) {a b c : ι → ℝ} {i : ι} (h₁ : Apart γ a b i)
    (h₂ : Apart γ b c i) : Apart γ a c i := by
  unfold Apart at *
  have h := mul_le_mul_of_nonneg_left (dist_triangle a b c) (sub_nonneg.2 hγ)
  linarith

/-- A larger `γ` has a larger cone. -/
theorem Apart.mono {γ γ' : ℝ} (hγ : γ ≤ γ') {a b : ι → ℝ} {i : ι} (h : Apart γ a b i) :
    Apart γ' a b i := by
  unfold Apart at *
  have h' : (1 - γ') * dist a b ≤ (1 - γ) * dist a b :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  linarith

/-- Every coordinate moves strictly in the direction of its sign. -/
def StrictSigns (f : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, (z i = true → p i < f p i) ∧ (z i = false → f p i < p i)

omit [Fintype ι] in
/-- Strict signs are sign labels with threshold `0`. -/
theorem StrictSigns.signLabel {f : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} {z : ι → Bool}
    (h : StrictSigns f p z) : SignLabel f 0 p z := by
  intro i
  constructor
  · intro hi
    cases hz : z i
    · have := (h i).2 hz
      linarith
    · rfl
  · intro hi
    cases hz : z i
    · rfl
    · have := (h i).1 hz
      linarith

/-- The answer `z` at `p` is admissible for the centre `m` and the factor `1 - γ`: no
coordinate in which `p` is apart above `m` is labelled `+`, and none in which `m` is apart
above `p` is labelled `-`. -/
def RightFor (γ : ℝ) (m p : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ i, (z i = true → ¬ Apart γ p m i) ∧ (z i = false → ¬ Apart γ m p i)

/-- A smaller `γ` asks less. -/
theorem RightFor.mono {γ γ' : ℝ} (hγ : γ ≤ γ') {m p : ι → ℝ} {z : ι → Bool}
    (h : RightFor γ' m p z) : RightFor γ m p z :=
  fun i => ⟨fun hz ha => (h i).1 hz (ha.mono hγ), fun hz ha => (h i).2 hz (ha.mono hγ)⟩

/-- The labelled queries `D` and the centre `m` are consistent for the factor `1 - γ`. -/
def SignData (γ : ℝ) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool))) : Prop :=
  (∀ q ∈ D, ∀ q' ∈ D, ∀ i, q.2 i = true → q'.2 i = false → ¬ Apart γ q.1 q'.1 i) ∧
    ∀ q ∈ D, RightFor γ m q.1 q.2

/-! ### The pinned label rule is the case `γ = 0` -/

/-- **The pinned label rule.** "Every coordinate farthest from `m` carries the sign pointing
from `p` to `m`" is the same as `RightFor 0 m p z`. -/
theorem points_iff_rightFor_zero (m p : ι → ℝ) (z : ι → Bool) :
    DimLogLower.Points m p z ↔ RightFor 0 m p z := by
  have hd : ∀ i, |m i - p i| ≤ dist p m := fun i => by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact dist_le_pi_dist p m i
  constructor
  · intro h i
    have hmax : dist p m ≤ |m i - p i| → DimLogLower.IsMax m p i := fun hi j => (hd j).trans hi
    constructor
    · intro hz ha
      unfold Apart at ha
      have h1 : dist p m ≤ |m i - p i| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      rcases h i (hmax h1) with ⟨-, hlt⟩ | ⟨hf, -⟩
      · have := dist_nonneg (x := p) (y := m)
        linarith
      · rw [hz] at hf
        exact Bool.noConfusion hf
    · intro hz ha
      unfold Apart at ha
      have h1 : dist p m ≤ |m i - p i| := by
        rw [dist_comm] at ha
        exact le_trans (by linarith) (le_abs_self _)
      rcases h i (hmax h1) with ⟨ht, -⟩ | ⟨-, hlt⟩
      · rw [hz] at ht
        exact Bool.noConfusion ht
      · have := dist_nonneg (x := m) (y := p)
        linarith
  · intro h i hi
    have hle : dist p m ≤ |m i - p i| := by
      rw [dist_pi_le_iff (abs_nonneg _)]
      intro j
      rw [Real.dist_eq, abs_sub_comm]
      exact hi j
    have hi' := h i
    cases hz : z i
    · right
      refine ⟨rfl, ?_⟩
      have hna := hi'.2 hz
      unfold Apart at hna
      rw [dist_comm] at hna
      by_contra hc
      have : |m i - p i| = m i - p i := abs_of_nonneg (by linarith)
      exact hna (by linarith)
    · left
      refine ⟨rfl, ?_⟩
      have hna := hi'.1 hz
      unfold Apart at hna
      by_contra hc
      have : |m i - p i| = p i - m i := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith)
      exact hna (by linarith)

/-! ### From a map to the data -/

/-- Two values of a `(1 - γ)`-Lipschitz map differ, in one coordinate, by at most `1 - γ`
times the distance of the arguments. -/
theorem coord_sub_le_of_lipschitz {γ : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) (a b : ι → ℝ) (i : ι) :
    f a i - f b i ≤ (1 - γ) * dist a b := by
  have h1 : |f a i - f b i| ≤ dist (f a) (f b) := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist (f a) (f b) i
  exact (le_abs_self _).trans (h1.trans (hf a b))

/-- **What a contraction is not free to answer, above.** If `f` is `(1 - γ)`-Lipschitz in
the max norm with `f m = m`, and `p` is apart above `m` in coordinate `i`, then
`f p i ≤ p i`. -/
theorem le_of_apart {γ : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {m : ι → ℝ} (hm : f m = m)
    {p : ι → ℝ} {i : ι} (h : Apart γ p m i) : f p i ≤ p i := by
  have h1 := coord_sub_le_of_lipschitz hf p m i
  rw [hm] at h1
  unfold Apart at h
  linarith

/-- **What a contraction is not free to answer, below.** If `m` is apart above `p` in
coordinate `i`, then `p i ≤ f p i`. -/
theorem ge_of_apart {γ : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {m : ι → ℝ} (hm : f m = m)
    {p : ι → ℝ} {i : ι} (h : Apart γ m p i) : p i ≤ f p i := by
  have h1 := coord_sub_le_of_lipschitz hf m p i
  rw [hm] at h1
  unfold Apart at h
  linarith

/-- The strict signs of a `(1 - γ)`-Lipschitz map with fixed point `m` are admissible for the
centre `m` and the factor `1 - γ`. -/
theorem rightFor_of_lipschitz {γ : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {m : ι → ℝ} (hm : f m = m)
    {p : ι → ℝ} {z : ι → Bool} (hz : StrictSigns f p z) : RightFor γ m p z := by
  intro i
  constructor
  · intro hi ha
    have := le_of_apart hf hm ha
    have := (hz i).1 hi
    linarith
  · intro hi ha
    have := ge_of_apart hf hm ha
    have := (hz i).2 hi
    linarith

/-- The strict signs of a map that is `(1 - γ)`-Lipschitz in the max norm, `0 ≤ γ`, with
fixed point `m`, label every coordinate farthest from `m` with the sign pointing to `m`: a
contraction answers as the pinned hypothesis with centre `m` allows. -/
theorem points_of_lipschitz {γ : ℝ} (hγ : 0 ≤ γ) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {m : ι → ℝ} (hm : f m = m)
    {p : ι → ℝ} {z : ι → Bool} (hz : StrictSigns f p z) : DimLogLower.Points m p z :=
  (points_iff_rightFor_zero m p z).2 ((rightFor_of_lipschitz hf hm hz).mono hγ)

/-- The data of a `(1 - γ)`-Lipschitz map with fixed point `m` are consistent. -/
theorem signData_of_lipschitz {γ : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) {m : ι → ℝ} (hm : f m = m)
    {D : List ((ι → ℝ) × (ι → Bool))} (hD : ∀ q ∈ D, StrictSigns f q.1 q.2) :
    SignData γ m D := by
  refine ⟨fun q hq q' hq' i hz hz' ha => ?_, fun q hq => rightFor_of_lipschitz hf hm (hD q hq)⟩
  have h1 := coord_sub_le_of_lipschitz hf q.1 q'.1 i
  have h2 := (hD q hq i).1 hz
  have h3 := (hD q' hq' i).2 hz'
  unfold Apart at ha
  linarith

/-! ### From the data to a map: the two envelopes -/

/-- The smallest `c`-Lipschitz function that is at least `m i` at `m` and at least `q i` at
every query `q` of `D` labelled `+` in coordinate `i`. -/
noncomputable def upEnv (c : ℝ) (i : ι) (m : ι → ℝ) :
    List ((ι → ℝ) × (ι → Bool)) → (ι → ℝ) → ℝ
  | [], x => m i - c * dist x m
  | q :: D, x =>
    if q.2 i = true then max (q.1 i - c * dist x q.1) (upEnv c i m D x) else upEnv c i m D x

/-- The largest `c`-Lipschitz function that is at most `m i` at `m` and at most `q i` at
every query `q` of `D` labelled `-` in coordinate `i`. -/
noncomputable def dnEnv (c : ℝ) (i : ι) (m : ι → ℝ) :
    List ((ι → ℝ) × (ι → Bool)) → (ι → ℝ) → ℝ
  | [], x => m i + c * dist x m
  | q :: D, x =>
    if q.2 i = false then min (q.1 i + c * dist x q.1) (dnEnv c i m D x) else dnEnv c i m D x

theorem abs_cone_sub {c : ℝ} (hc : 0 ≤ c) (t s : ℝ) (a x y : ι → ℝ) :
    |(t + s * (c * dist x a)) - (t + s * (c * dist y a))| ≤ |s| * (c * dist x y) := by
  have h1 := dist_triangle x y a
  have h2 := dist_triangle y x a
  rw [dist_comm y x] at h2
  have e : (t + s * (c * dist x a)) - (t + s * (c * dist y a))
      = s * (c * (dist x a - dist y a)) := by ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_le]
  constructor <;> linarith

theorem upEnv_lip {c : ℝ} (hc : 0 ≤ c) (i : ι) (m : ι → ℝ)
    (D : List ((ι → ℝ) × (ι → Bool))) (x y : ι → ℝ) :
    |upEnv c i m D x - upEnv c i m D y| ≤ c * dist x y := by
  have cone : ∀ (t : ℝ) (a : ι → ℝ),
      |(t - c * dist x a) - (t - c * dist y a)| ≤ c * dist x y := fun t a => by
    have h := abs_cone_sub hc t (-1) a x y
    simpa [sub_eq_add_neg] using h
  induction D with
  | nil => exact cone _ _
  | cons q D ih =>
    simp only [upEnv]
    split_ifs
    · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (cone _ _) ih)
    · exact ih

theorem dnEnv_lip {c : ℝ} (hc : 0 ≤ c) (i : ι) (m : ι → ℝ)
    (D : List ((ι → ℝ) × (ι → Bool))) (x y : ι → ℝ) :
    |dnEnv c i m D x - dnEnv c i m D y| ≤ c * dist x y := by
  have cone : ∀ (t : ℝ) (a : ι → ℝ),
      |(t + c * dist x a) - (t + c * dist y a)| ≤ c * dist x y := fun t a => by
    have h := abs_cone_sub hc t 1 a x y
    simpa using h
  induction D with
  | nil => exact cone _ _
  | cons q D ih =>
    simp only [dnEnv]
    split_ifs
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (cone _ _) ih)
    · exact ih

theorem le_upEnv_base (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) : m i - c * dist x m ≤ upEnv c i m D x := by
  induction D with
  | nil => exact le_rfl
  | cons q D ih =>
    simp only [upEnv]
    split_ifs
    · exact le_max_of_le_right ih
    · exact ih

theorem le_upEnv_mem (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) (q : (ι → ℝ) × (ι → Bool)) (hq : q ∈ D) (hz : q.2 i = true) :
    q.1 i - c * dist x q.1 ≤ upEnv c i m D x := by
  induction D with
  | nil => simp at hq
  | cons q' D ih =>
    simp only [upEnv]
    rcases List.mem_cons.1 hq with rfl | hq
    · split_ifs
      exact le_max_left _ _
    · split_ifs
      · exact le_max_of_le_right (ih hq)
      · exact ih hq

theorem upEnv_lt (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) (B : ℝ) (h0 : m i - c * dist x m < B)
    (h : ∀ q ∈ D, q.2 i = true → q.1 i - c * dist x q.1 < B) : upEnv c i m D x < B := by
  induction D with
  | nil => exact h0
  | cons q D ih =>
    have ih' := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    simp only [upEnv]
    split_ifs with hz
    · exact max_lt (h q List.mem_cons_self hz) ih'
    · exact ih'

theorem dnEnv_le_base (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) : dnEnv c i m D x ≤ m i + c * dist x m := by
  induction D with
  | nil => exact le_rfl
  | cons q D ih =>
    simp only [dnEnv]
    split_ifs
    · exact min_le_of_right_le ih
    · exact ih

theorem dnEnv_le_mem (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) (q : (ι → ℝ) × (ι → Bool)) (hq : q ∈ D) (hz : q.2 i = false) :
    dnEnv c i m D x ≤ q.1 i + c * dist x q.1 := by
  induction D with
  | nil => simp at hq
  | cons q' D ih =>
    simp only [dnEnv]
    rcases List.mem_cons.1 hq with rfl | hq
    · split_ifs
      exact min_le_left _ _
    · split_ifs
      · exact min_le_of_right_le (ih hq)
      · exact ih hq

theorem lt_dnEnv (c : ℝ) (i : ι) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) (B : ℝ) (h0 : B < m i + c * dist x m)
    (h : ∀ q ∈ D, q.2 i = false → B < q.1 i + c * dist x q.1) : B < dnEnv c i m D x := by
  induction D with
  | nil => exact h0
  | cons q D ih =>
    have ih' := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    simp only [dnEnv]
    split_ifs with hz
    · exact lt_min (h q List.mem_cons_self hz) ih'
    · exact ih'

/-- The map built from the data: in every coordinate the mean of the two envelopes. -/
noncomputable def envMap (c : ℝ) (m : ι → ℝ) (D : List ((ι → ℝ) × (ι → Bool)))
    (x : ι → ℝ) : ι → ℝ :=
  fun i => (upEnv c i m D x + dnEnv c i m D x) / 2

/-- `envMap` is `c`-Lipschitz in the max norm. -/
theorem envMap_lipschitz {c : ℝ} (hc : 0 ≤ c) (m : ι → ℝ)
    (D : List ((ι → ℝ) × (ι → Bool))) (x y : ι → ℝ) :
    dist (envMap c m D x) (envMap c m D y) ≤ c * dist x y := by
  rw [dist_pi_le_iff (mul_nonneg hc dist_nonneg)]
  intro i
  have h1 := abs_le.1 (upEnv_lip hc i m D x y)
  have h2 := abs_le.1 (dnEnv_lip hc i m D x y)
  rw [Real.dist_eq, abs_le]
  simp only [envMap]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **From consistent data to a map.** For `γ ≤ 1` and consistent data, `envMap (1 - γ) m D`
is `(1 - γ)`-Lipschitz in the max norm, fixes `m`, and moves every query of `D` strictly in
the direction of each of its signs. -/
theorem envMap_spec {γ : ℝ} (hγ : γ ≤ 1) {m : ι → ℝ} {D : List ((ι → ℝ) × (ι → Bool))}
    (hD : SignData γ m D) :
    (∀ x y, dist (envMap (1 - γ) m D x) (envMap (1 - γ) m D y) ≤ (1 - γ) * dist x y) ∧
      envMap (1 - γ) m D m = m ∧ ∀ q ∈ D, StrictSigns (envMap (1 - γ) m D) q.1 q.2 := by
  obtain ⟨hpair, hright⟩ := hD
  have hc : (0 : ℝ) ≤ 1 - γ := sub_nonneg.2 hγ
  refine ⟨envMap_lipschitz hc m D, ?_, ?_⟩
  · funext i
    have hup : upEnv (1 - γ) i m D m = m i := by
      refine le_antisymm ?_ (by simpa using le_upEnv_base (1 - γ) i m D m)
      by_contra hcon
      have hlt : upEnv (1 - γ) i m D m < upEnv (1 - γ) i m D m := by
        refine upEnv_lt (1 - γ) i m D m _ (by simpa using not_le.1 hcon) (fun q hq hz => ?_)
        have hna := (hright q hq i).1 hz
        unfold Apart at hna
        rw [dist_comm]
        linarith [not_le.1 hna, not_le.1 hcon]
      exact lt_irrefl _ hlt
    have hdn : dnEnv (1 - γ) i m D m = m i := by
      refine le_antisymm (by simpa using dnEnv_le_base (1 - γ) i m D m) ?_
      by_contra hcon
      have hlt : dnEnv (1 - γ) i m D m < dnEnv (1 - γ) i m D m := by
        refine lt_dnEnv (1 - γ) i m D m _ (by simpa using not_le.1 hcon) (fun q hq hz => ?_)
        have hna := (hright q hq i).2 hz
        unfold Apart at hna
        linarith [not_le.1 hna, not_le.1 hcon]
      exact lt_irrefl _ hlt
    simp only [envMap, hup, hdn]
    ring
  · intro q hq i
    constructor
    · intro hz
      have h1 : q.1 i ≤ upEnv (1 - γ) i m D q.1 := by
        simpa using le_upEnv_mem (1 - γ) i m D q.1 q hq hz
      have h2 : q.1 i < dnEnv (1 - γ) i m D q.1 := by
        refine lt_dnEnv (1 - γ) i m D q.1 _ ?_ (fun q' hq' hz' => ?_)
        · have hna := (hright q hq i).1 hz
          unfold Apart at hna
          linarith [not_le.1 hna]
        · have hna := hpair q hq q' hq' i hz hz'
          unfold Apart at hna
          linarith [not_le.1 hna]
      simp only [envMap]
      linarith
    · intro hz
      have h1 : dnEnv (1 - γ) i m D q.1 ≤ q.1 i := by
        simpa using dnEnv_le_mem (1 - γ) i m D q.1 q hq hz
      have h2 : upEnv (1 - γ) i m D q.1 < q.1 i := by
        refine upEnv_lt (1 - γ) i m D q.1 _ ?_ (fun q' hq' hz' => ?_)
        · have hna := (hright q hq i).2 hz
          unfold Apart at hna
          rw [dist_comm] at hna
          linarith [not_le.1 hna]
        · have hna := hpair q' hq' q hq i hz' hz
          unfold Apart at hna
          rw [dist_comm] at hna
          linarith [not_le.1 hna]
      simp only [envMap]
      linarith

/-- **Which sign answers come from a contraction.** Let `γ ≤ 1`, `m` a point and `D` a list
of queries with a sign vector each. There is a map `f` with
`dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm, `f m = m`, and
`f p i > p i` or `f p i < p i` according to the sign `z i`, for every `(p, z)` in `D` and
every coordinate `i`, exactly when: no query labelled `+` in a coordinate lies, in that
coordinate, at least `(1 - γ)` times their distance above a query labelled `-` or above
`m`, and `m` does not lie that far above a query labelled `-`. -/
theorem signData_iff_exists_lipschitz {γ : ℝ} (hγ : γ ≤ 1) (m : ι → ℝ)
    (D : List ((ι → ℝ) × (ι → Bool))) :
    SignData γ m D ↔ ∃ f : (ι → ℝ) → (ι → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f m = m ∧
        ∀ q ∈ D, StrictSigns f q.1 q.2 :=
  ⟨fun h => ⟨envMap (1 - γ) m D, envMap_spec hγ h⟩,
    fun ⟨_, hf, hm, hD⟩ => signData_of_lipschitz hf hm hD⟩

/-! ### An instance -/

/-- **`SignData` holds in a non-degenerate case**: centre `(2/3, 1/3)`, factor `1/2`, the
query `(-1, -1)` with the answer `(+, +)` and the query `(1, 0)` with the answer `(-, +)`
(these are the signs of `exMap` of `SPLP/ContractionBounds.lean` at the two points). -/
theorem signData_two :
    SignData (1 / 2) (![2 / 3, 1 / 3] : Fin 2 → ℝ)
      [((![-1, -1] : Fin 2 → ℝ), (![true, true] : Fin 2 → Bool)),
        ((![1, 0] : Fin 2 → ℝ), (![false, true] : Fin 2 → Bool))] := by
  refine (signData_iff_exists_lipschitz (by norm_num) _ _).2
    ⟨fun x => ![(x 1 + 1) / 2, x 0 / 2], fun x y => ?_, ?_, ?_⟩
  · have h0 : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist x y 0
    have h1 : |x 1 - y 1| ≤ dist x y := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist x y 1
    rw [abs_le] at h0 h1
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  · funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
  · intro q hq i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> fin_cases i <;> constructor <;> intro hz <;>
      simp at hz ⊢ <;> norm_num

end SPLP
