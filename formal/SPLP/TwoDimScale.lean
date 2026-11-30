import Mathlib
import SPLP.TwoDimSix

/-!
# Two coordinates: a refuting tree multiplied by `2^j`

`SPLP/TwoDimSix.lean` builds a strategy for demands at most `6` from a few queries
(`TwoDim.qnode`) followed by the strategy `TwoDim.fast` on a rectangle. The same tree with every
query point and every rectangle multiplied by `2^j` is a tree for demands at most `6·2^j`,
provided the invariant of `TwoDim.fast_no_reach` holds at each leaf at every scale. This file
has the two lemmas that such a tree needs, for any tree of this kind.

* `TwoDim.fast_leaf_scaled`: the invariant of `fast_no_reach` for the rectangle
  `(lu·2^j, (lu + 2^nu)·2^j) × (lv·2^j, (lv + 2^nv)·2^j)` with records multiplied by `2^j`. The
  conditions `Corners` and `Last` are those of the tree at scale one.
* `TwoDim.qnode_height_of`: the height of a query node, with the bound as an argument.
* `two_dim_strategy_of_scaled_refuter`: from a family of refuting trees `T j` for demands at
  most `R₀·2^j` of height at most `2j + b` to strategies for the demand values `-R, …, R` with
  `R ≤ R₀·2^j` (weak convention and the preprint's).
-/

namespace SPLP

namespace TwoDim

/-- `fast_leaf` at scale `2^j`. -/
theorem fast_leaf_scaled (d : Slot (Fin 2) → ℤ)
    (hinf : 0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false))
    (j nu nv : ℕ) (lu lv δ₁ δ₂ σ₁ σ₂ : ℤ)
    (h1 : SideLo d (lu * 2 ^ j) (δ₁ * 2 ^ j))
    (h2 : SideHi d ((lu + 2 ^ nu) * 2 ^ j) (δ₂ * 2 ^ j))
    (h3 : DiffLo d (lv * 2 ^ j) (σ₁ * 2 ^ j))
    (h4 : DiffHi d ((lv + 2 ^ nv) * 2 ^ j) (σ₂ * 2 ^ j))
    (hc : Corners lu (lu + 2 ^ nu) lv (lv + 2 ^ nv) δ₁ δ₂ σ₁ σ₂)
    (hl : Last nu nv lu lv δ₁ δ₂ σ₁ σ₂) (a : Unit) :
    ¬ (fast (nu + j) (nv + j) (lu * 2 ^ j) (lv * 2 ^ j) (δ₁ * 2 ^ j) (δ₂ * 2 ^ j) (σ₁ * 2 ^ j)
      (σ₂ * 2 ^ j)).Reaches (Cons d) a := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have e : ∀ (l : ℤ) (n : ℕ), l * 2 ^ j + 2 ^ (n + j) = (l + 2 ^ n) * 2 ^ j := fun l n => by
    rw [pow_add]; ring
  have m : ∀ x y : ℤ, x < y → x * 2 ^ j < y * 2 ^ j := fun x y h =>
    mul_lt_mul_of_pos_right h hP
  refine fast_leaf d hinf _ _ _ _ _ _ _ _ h1 (by rw [e]; exact h2) h3 (by rw [e]; exact h4)
    ?_ ?_ a
  · rw [e, e]
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact ⟨c1.imp (m _ _) (m _ _), c2.imp (m _ _) (m _ _), c3.imp (m _ _) (m _ _),
      c4.imp (m _ _) (m _ _)⟩
  · rcases hl with ⟨n, hn, h⟩ | ⟨n, hn, h⟩
    · refine Or.inl ⟨n + j, by omega, ?_⟩
      rw [e]
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · refine Or.inr ⟨n + j, by omega, ?_⟩
      rw [e]
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])

/-- The height of a query node, with the bound as an argument. -/
theorem qnode_height_of {σ δ : ℤ} {pp mm pm mp : Strat (Fin 2) Unit} (b b' : ℕ)
    (hb : b' + 1 ≤ b) (h1 : pp.height ≤ b') (h2 : mm.height ≤ b') (h3 : pm.height ≤ b')
    (h4 : mp.height ≤ b') : (qnode σ δ pp mm pm mp).height ≤ b :=
  (qnode_height σ δ pp mm pm mp b' h1 h2 h3 h4).trans hb

end TwoDim

open TwoDim in
/-- **From a family of refuting trees to strategies.** If for every `j` no branch of the tree
`T j` agrees with an infeasible full hypothesis with integer demands at most `R₀·2^j`, and
`T j` has height at most `2j + b`, then for the demand values `-R, …, R` with `R ≤ R₀·2^j`
there is a decision tree of height at most `2j + b` whose result meets every demand of every
hypothesis that agrees (weak convention) with all answers on its branch. -/
theorem two_dim_strategy_of_scaled_refuter (R₀ b : ℕ) (T : ℕ → Strat (Fin 2) Unit)
    (hT : ∀ (j : ℕ) (d : Slot (Fin 2) → ℤ), (∀ s, d s ≤ R₀ * 2 ^ j) →
      (0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) →
      ∀ a, ¬ (T j).Reaches (Cons d) a)
    (hh : ∀ j, (T j).height ≤ 2 * j + b) (R j : ℕ) (hR : R ≤ R₀ * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + b ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAtPos (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, hc⟩ := two_dim_strategy_of_refuter (R₀ * 2 ^ j) (T j)
    (fun d hd hinf a => hT j d (fun s => by have := hd s; push_cast at this; exact this) hinf a)
    (intVal R) (fun v => ⟨(v : ℤ) - R, by simp [intVal]⟩) (by
      intro v
      have h1 : (v : ℝ) ≤ 2 * R := by
        have : (v : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 v.2
        exact_mod_cast this
      have h2 : (0 : ℝ) ≤ (v : ℝ) := by positivity
      have h3 : (R : ℝ) ≤ ((R₀ * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hR
      rw [intVal, abs_le]
      constructor <;> linarith)
  exact ⟨S, hS.trans (hh j), hc⟩

open TwoDim in
/-- `two_dim_strategy_of_scaled_refuter` under the preprint's convention (labels constrained
also at maximum surplus zero). -/
theorem two_dim_strategy_of_scaled_refuter_nonneg (R₀ b : ℕ) (T : ℕ → Strat (Fin 2) Unit)
    (hT : ∀ (j : ℕ) (d : Slot (Fin 2) → ℤ), (∀ s, d s ≤ R₀ * 2 ^ j) →
      (0 < d (0, true) + d (0, false) ∨ 0 < d (1, true) + d (1, false)) →
      ∀ a, ¬ (T j).Reaches (Cons d) a)
    (hh : ∀ j, (T j).height ≤ 2 * j + b) (R j : ℕ) (hR : R ≤ R₀ * 2 ^ j) :
    ∃ S : Strat (Fin 2) (Fin 2 → ℝ), S.height ≤ 2 * j + b ∧
      ∀ H : Hyp (Fin 2) (Fin (2 * R + 1)), ∀ x,
        S.Reaches (fun p z => H.ConsistentAt (intVal R) p z) x →
        ∀ s ∈ H.S, intVal R (H.a s) ≤ sp x s := by
  obtain ⟨S, hS, h⟩ := two_dim_strategy_of_scaled_refuter R₀ b T hT hh R j hR
  exact ⟨S, hS, fun H x hx => h H x (Strat.Reaches.weaken (fun _ _ h => h.pos) hx)⟩

end SPLP
