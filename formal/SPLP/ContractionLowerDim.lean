import Mathlib
import SPLP.ContractionTransfer
import SPLP.DimLogLower

/-!
# `N` coordinates: about `N log₂ R` sign queries on some contraction

The lower bound of `SPLP/DimLogLower.lean` (result 17: with `N` coordinates and integer
demands in `[-R, R]`, `N² (N k + 1) 2^k ≤ R`, no decision tree of height `h` with
`h + 3 ≤ k N` solves the price problem) is proved against the pinned hypotheses with centres
`DimLogLower.pinCtr R v`, the points with half-integer coordinates in `(-R, R)`. Here it is
carried over to contractions by the transfer of `SPLP/ContractionTransfer.lean`.

* `points_of_consistentAtPos`: for a pinned hypothesis (all slots, demands `x_i ≥ m_i + g` and
  `x_i ≤ m_i - g` with `g > 0`), an answer the hypothesis agrees with is right in the
  coordinates farthest from `m` (the converse of `DimLogLower.cons_of_max`).
* `dim_contraction_fails`: let `N² (N k + 1) 2^k ≤ R`. For every decision tree `S` on `N`
  coordinates whose results are points, of height `h` with `h + 4 ≤ k N`, there are `γ` with
  `0 < γ ≤ 1`, a map that is `(1 - γ)`-Lipschitz in the max norm on all of `ℝ^N` and a fixed
  point `v` of it with `|v i| ≤ R`, such that `S`, answered by the strict signs of `f p - p`,
  returns a point at distance at least `1/2` from `v`. **`γ` depends on the tree**; a factor
  fixed in advance is proved only for two coordinates
  (`two_dim_contraction_fails_uniform`).

The statement is about trees that see only signs, and about locating the fixed point among
points one apart; see the remarks in `SPLP/ContractionLower.lean`.
-/

namespace SPLP

open Finset

variable {ι V : Type*}

open DimLogLower

/-- **The label test, conversely.** Let `H` carry all slots, with the demands
`x_i ≥ m_i + g` and `x_i ≤ m_i - g`, `g > 0`. If `H` agrees with the answer `z` at `p` (weak
convention), every coordinate farthest from `m` has the label pointing from `p_i` to `m_i`. -/
theorem points_of_consistentAtPos (val : V → ℝ) (H : Hyp ι V) (m : ι → ℝ) (g : ℝ)
    (hg : 0 < g) (hl : ∀ i, val (H.a (i, true)) = g + m i)
    (hb : ∀ i, val (H.a (i, false)) = g - m i) (hS : ∀ s, s ∈ H.S) (p : ι → ℝ)
    (z : ι → Bool) (h : H.ConsistentAtPos val p z) : Points m p z := by
  have st : ∀ j, H.surplus val p (j, true) = g + (m j - p j) := fun j => by
    rw [Hyp.surplus_true, hl]; ring
  have sf : ∀ j, H.surplus val p (j, false) = g - (m j - p j) := fun j => by
    rw [Hyp.surplus_false, hb]; ring
  intro i hi
  have hall : ∀ u ∈ H.S, H.surplus val p u ≤ g + |m i - p i| := by
    rintro ⟨j, b⟩ -
    have h1 := hi j
    cases b
    · rw [sf]
      have := neg_abs_le (m j - p j)
      linarith
    · rw [st]
      have := le_abs_self (m j - p j)
      linarith
  have hpos : 0 < g + |m i - p i| := by
    have := abs_nonneg (m i - p i)
    linarith
  have ht : m i - p i = |m i - p i| → z i = true := fun e =>
    h (i, true) (hS _) (fun u hu => by rw [st, e]; exact hall u hu) (by rw [st, e]; exact hpos)
  have hf : -(m i - p i) = |m i - p i| → z i = false := fun e =>
    h (i, false) (hS _) (fun u hu => by rw [sf, sub_eq_add_neg, e]; exact hall u hu)
      (by rw [sf, sub_eq_add_neg, e]; exact hpos)
  rcases lt_trichotomy (p i) (m i) with hlt | heq | hgt
  · exact Or.inl ⟨ht (abs_of_pos (by linarith)).symm, hlt⟩
  · exfalso
    have e0 : m i - p i = 0 := by linarith
    have h1 := ht (by rw [e0, abs_zero])
    have h2 := hf (by rw [e0, abs_zero, neg_zero])
    rw [h1] at h2
    exact Bool.noConfusion h2
  · exact Or.inr ⟨hf (abs_of_neg (by linarith)).symm, hgt⟩

/-- Two centres of pinned hypotheses at distance less than `1` coincide. -/
theorem pinCtr_eq_of_dist_lt [Fintype ι] (R : ℕ) (v w : ι → Fin (2 * R))
    (h : dist (pinCtr R v) (pinCtr R w) < 2 * (1 / 2)) : pinCtr R v = pinCtr R w := by
  funext i
  have h1 : |pinCtr R v i - pinCtr R w i| ≤ dist (pinCtr R v) (pinCtr R w) := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  have h2 : |(((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ) : ℤ)| < 1 := by
    have e : (((((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ) : ℤ)) : ℝ)
        = pinCtr R v i - pinCtr R w i := by
      simp only [pinCtr]
      push_cast
      ring
    have h3 : |(((((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ) : ℤ)) : ℝ)| < 1 := by
      rw [e]
      linarith
    exact_mod_cast h3
  have h4 : ((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ) = 0 := Int.abs_lt_one_iff.1 h2
  have h5 : (v i : ℕ) = (w i : ℕ) := by omega
  simp only [pinCtr, h5]

/-- **`N` coordinates: with `h + 4 ≤ k N` sign queries every algorithm fails on some
contraction (factor depending on the algorithm).** Let `N² (N k + 1) 2^k ≤ R`. For every
decision tree `S` on `N` coordinates whose results are points, of height `h` with
`h + 4 ≤ k N`, there are `γ` with `0 < γ ≤ 1`, a map `f` with
`dist (f x) (f y) ≤ (1 - γ) dist x y` for all `x, y` in the max norm, and a point `v` with
`f v = v` and `|v i| ≤ R`, such that `S`, on a branch on which every query `p` is answered by
the strict signs of `f p - p`, returns a point `r` with `dist r v ≥ 1/2`. -/
theorem dim_contraction_fails [Fintype ι] [DecidableEq ι] [Nonempty ι] (R k : ℕ)
    (hR : Fintype.card ι ^ 2 * (Fintype.card ι * k + 1) * 2 ^ k ≤ R)
    (S : Strat ι (ι → ℝ)) (hS : S.height + 4 ≤ k * Fintype.card ι) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ (f : (ι → ℝ) → (ι → ℝ)) (v : ι → ℝ),
      (∀ x y, dist (f x) (f y) ≤ (1 - γ) * dist x y) ∧ f v = v ∧ (∀ i, |v i| ≤ R) ∧
      ∃ r, S.Reaches (fun p z => StrictSigns f p z) r ∧ 1 / 2 ≤ dist r v := by
  have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ (ι → ℝ)).direction = Fintype.card ι := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hcard : (Finset.univ : Finset (ι → Fin (2 * R))).card = (2 * R) ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨γ, g0, g1, c, ⟨v, rfl⟩, f, hf, hv, r, hr, hd⟩ :=
    contraction_fails_of_points (Set.range (pinCtr (ι := ι) R)) (1 / 2)
      (by
        rintro c ⟨v, rfl⟩ c' ⟨w, rfl⟩ h
        exact pinCtr_eq_of_dist_lt R v w h)
      S.height
      (fun T hT => by
        obtain ⟨v, -, a, ha⟩ := adversary (intVal R) (pinCtr R) (pinCtr_injective R) (1 / 2)
          (DimLogLower.pinHyp R) (fun _ _ => Finset.mem_univ _) (pinHyp_true R) (pinHyp_false R)
          (Fintype.card ι * k) T T.height le_rfl ⊤ Finset.univ
          (fun _ _ => AffineSubspace.mem_top _ _ _)
          (by rw [hdim, hcard]; exact arith_sharp _ R k _ hR (by omega))
        refine ⟨pinCtr R v, ⟨v, rfl⟩, a, ha.mono (fun p z hz => ?_)⟩
        exact points_of_consistentAtPos (intVal R) (DimLogLower.pinHyp R v) (pinCtr R v) (1 / 2)
          (by norm_num) (pinHyp_true R v) (pinHyp_false R v) (fun _ => Finset.mem_univ _) p z
          hz.pos)
      S le_rfl
  refine ⟨γ, g0, g1, f, pinCtr R v, hf, hv, fun i => ?_, r, hr, hd⟩
  have h1 : ((v i : ℕ) : ℝ) ≤ 2 * (R : ℝ) - 1 := by
    have : (v i : ℕ) + 1 ≤ 2 * R := (v i).2
    have h2 : (((v i : ℕ) + 1 : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have h0 : (0 : ℝ) ≤ ((v i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [pinCtr]
  rw [abs_le]
  constructor <;> linarith

end SPLP
