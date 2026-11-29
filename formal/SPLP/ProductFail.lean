import Mathlib
import SPLP.HalvingRobustTree

/-!
# Ruled out: product weights cannot follow a diagonal answer

Two coordinates, integer demands (`V = ℤ`, read as real numbers). The pinned hypothesis
`pinZ c` has the demands `x_i ≥ c_i + 1` and `x_i ≤ c_i`; the family is `c ∈ [-R, R - 1]²`,
`(2R)²` infeasible hypotheses with demands in `[-R, R]`. A product weight on the family is
`f (c 0) * g (c 1)`.

* `sq_card_le_sum_mul_sum_of_matching`: Cauchy–Schwarz along a matching. If
  `1 ≤ f x * g (π x)` on a finite set `A` on which `π` is injective, then
  `|A|² ≤ (∑ x ∈ A, f x) * (∑ y ∈ π A, g y)`.
* `pinZ_infeasible`, `pinZ_consistent_pp`: `pinZ c` is infeasible, and it agrees with the
  answer `(+, +)` at the point `0` when `0 ≤ c 0 + c 1`.
* `product_majorant_mass`: if a nonnegative product weight is at least `1` on every member
  of the family that agrees with `(+, +)` at `0`, its total over the family is at least
  `(2R - 1)²`, out of `(2R)²` for the weight `1`.
* `product_update_rho_theta`: so a product update of the uniform weight that has properties
  (i) and (ii) of `WeightScheme` at that answer (total at most `ρ` times the old total, no
  agreeing member loses more than the factor `θ`) has `ρ θ ≥ (1 - 1/(2R))²`.
* `pinZ_consistent_pp_iff`, `pinZ_agree_half`: `pinZ c` agrees with `(+, +)` at `0` exactly
  when `0 ≤ c 0 + c 1`, and at most half of the family does. So the Bayesian update (keep the
  agreeing members) has `ρ = 1/2`, `θ = 1` at this answer, and no product update comes close.
-/

namespace SPLP

open Finset

/-- **Cauchy–Schwarz along a matching.** If `π` is injective on the finite set `A` and
`1 ≤ f x * g (π x)` there, with `f` and `g ∘ π` nonnegative on `A`, then
`|A|² ≤ (∑ x ∈ A, f x) * (∑ y ∈ A.image π, g y)`. -/
theorem sq_card_le_sum_mul_sum_of_matching {α β : Type*} [DecidableEq β] (A : Finset α)
    (π : α → β) (hπ : Set.InjOn π A) (f : α → ℝ) (g : β → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x)
    (hg : ∀ x ∈ A, 0 ≤ g (π x)) (h : ∀ x ∈ A, 1 ≤ f x * g (π x)) :
    (A.card : ℝ) ^ 2 ≤ (∑ x ∈ A, f x) * ∑ y ∈ A.image π, g y := by
  rw [Finset.sum_image hπ]
  have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A (r := fun _ => (1 : ℝ)) hf hg
    (fun x hx => by simpa using h x hx)
  simpa using h1

/-- The pinned hypothesis on two coordinates with integer demands `x_i ≥ c_i + 1` and
`x_i ≤ c_i` (slot `(i, +)` carries `c_i + 1`, slot `(i, -)` carries `-c_i`). -/
def pinZ (c : Fin 2 → ℤ) : Hyp (Fin 2) ℤ where
  S := Finset.univ
  ne := ⟨(0, true), Finset.mem_univ _⟩
  a := fun s => if s.2 then c s.1 + 1 else -c s.1

theorem pinZ_infeasible (c : Fin 2 → ℤ) : ¬ (pinZ c).Feasible (fun v : ℤ => (v : ℝ)) := by
  intro h
  have := h 0 (Finset.mem_univ _) (Finset.mem_univ _)
  simp [pinZ] at this
  linarith

/-- The demands of `pinZ c` lie in `[-R, R]` when `-R ≤ c i < R`. -/
theorem pinZ_demand_range (R : ℕ) (c : Fin 2 → ℤ) (hc : ∀ i, -(R : ℤ) ≤ c i ∧ c i < R)
    (s : Slot (Fin 2)) : -(R : ℤ) ≤ (pinZ c).a s ∧ (pinZ c).a s ≤ R := by
  obtain ⟨h1, h2⟩ := hc s.1
  simp only [pinZ]
  split_ifs <;> constructor <;> omega

/-- `pinZ c` agrees with the answer `(+, +)` at the point `0` when `0 ≤ c 0 + c 1`. -/
theorem pinZ_consistent_pp (c : Fin 2 → ℤ) (h : 0 ≤ c 0 + c 1) :
    (pinZ c).ConsistentAtPos (fun v : ℤ => (v : ℝ)) (fun _ => 0) (fun _ => true) := by
  rintro ⟨i, b⟩ _ hmax _
  cases b
  · exfalso
    have h0 := hmax (0, true) (Finset.mem_univ _)
    have h1 := hmax (1, true) (Finset.mem_univ _)
    simp only [Hyp.surplus, pinZ, sp, sgn] at h0 h1
    have hR : (0 : ℝ) ≤ (c 0 : ℝ) + (c 1 : ℝ) := by exact_mod_cast h
    fin_cases i <;> simp at h0 h1 <;> linarith
  · rfl

/-- **A product weight cannot cut along the diagonal.** Let `f, g ≥ 0` and let
`f (c 0) * g (c 1) ≥ 1` for every `c ∈ [-R, R - 1]²` such that the pinned hypothesis `pinZ c`
agrees with the answer `(+, +)` at the point `0`. Then the total of the product weight over
the family, `(∑ f) (∑ g)`, is at least `(2R - 1)²`; the weight `1` has total `(2R)²`. -/
theorem product_majorant_mass (R : ℕ) (hR : 1 ≤ R) (f g : ℤ → ℝ) (hf : ∀ c, 0 ≤ f c) (hg : ∀ c, 0 ≤ g c)
    (hmaj : ∀ c : Fin 2 → ℤ, (∀ i, -(R : ℤ) ≤ c i ∧ c i < R) →
      (pinZ c).ConsistentAtPos (fun v : ℤ => (v : ℝ)) (fun _ => 0) (fun _ => true) →
      1 ≤ f (c 0) * g (c 1)) :
    (2 * (R : ℝ) - 1) ^ 2
      ≤ (∑ c ∈ Finset.Ico (-(R : ℤ)) R, f c) * ∑ c ∈ Finset.Ico (-(R : ℤ)) R, g c := by
  set A : Finset ℤ := Finset.Ioo (-(R : ℤ)) R with hA
  have hmem : ∀ x ∈ A, -(R : ℤ) < x ∧ x < R := fun x hx => Finset.mem_Ioo.1 hx
  have hinj : Set.InjOn (fun x : ℤ => -x) A := fun x _ y _ hxy => neg_injective hxy
  have h1 := sq_card_le_sum_mul_sum_of_matching A (fun x : ℤ => -x) hinj f g
    (fun x _ => hf x) (fun x _ => hg _) (fun x hx => by
      obtain ⟨h1, h2⟩ := hmem x hx
      have := hmaj ![x, -x] (fun i => by fin_cases i <;> simp <;> omega)
        (pinZ_consistent_pp _ (by simp))
      simpa using this)
  have hcard : (A.card : ℝ) = 2 * (R : ℝ) - 1 := by
    rw [hA, Int.card_Ioo]
    have : ((R : ℤ) - -(R : ℤ) - 1).toNat = 2 * R - 1 := by omega
    rw [this]
    have h2 : 1 ≤ 2 * R := by omega
    push_cast [Nat.cast_sub h2]
    ring
  rw [hcard] at h1
  have hsubA : A ⊆ Finset.Ico (-(R : ℤ)) R := fun x hx => by
    obtain ⟨h1, h2⟩ := hmem x hx
    exact Finset.mem_Ico.2 ⟨h1.le, h2⟩
  have hsubI : A.image (fun x : ℤ => -x) ⊆ Finset.Ico (-(R : ℤ)) R := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2⟩ := hmem x hx
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hF : ∑ x ∈ A, f x ≤ ∑ c ∈ Finset.Ico (-(R : ℤ)) R, f c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubA (fun c _ _ => hf c)
  have hG : ∑ y ∈ A.image (fun x : ℤ => -x), g y ≤ ∑ c ∈ Finset.Ico (-(R : ℤ)) R, g c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun c _ _ => hg c)
  calc (2 * (R : ℝ) - 1) ^ 2
      ≤ (∑ x ∈ A, f x) * ∑ y ∈ A.image (fun x : ℤ => -x), g y := h1
    _ ≤ (∑ c ∈ Finset.Ico (-(R : ℤ)) R, f c) * ∑ c ∈ Finset.Ico (-(R : ℤ)) R, g c :=
        mul_le_mul hF hG (Finset.sum_nonneg fun y _ => hg y) (Finset.sum_nonneg fun c _ => hf c)

/-- **Properties (i) and (ii) force `ρ θ ≥ (1 - 1/(2R))²` for a product update.** Start from
the weight `1` on every member of the family `pinZ c`, `c ∈ [-R, R - 1]²`, and let the new
weight be the product `f (c 0) * g (c 1)`, `f, g ≥ 0`. If (ii) no member that agrees with the
answer `(+, +)` at `0` loses more than the factor `θ`, and (i) the new total is at most `ρ`
times the old total `(2R)²`, then `(1 - 1/(2R))² ≤ ρ θ`. -/
theorem product_update_rho_theta (R : ℕ) (hR : 1 ≤ R) (f g : ℤ → ℝ) (hf : ∀ c, 0 ≤ f c)
    (hg : ∀ c, 0 ≤ g c) (ρ θ : ℝ) (hθ : 0 ≤ θ)
    (hii : ∀ c : Fin 2 → ℤ, (∀ i, -(R : ℤ) ≤ c i ∧ c i < R) →
      (pinZ c).ConsistentAtPos (fun v : ℤ => (v : ℝ)) (fun _ => 0) (fun _ => true) →
      1 ≤ θ * (f (c 0) * g (c 1)))
    (hi : (∑ c ∈ Finset.Ico (-(R : ℤ)) R, f c) * (∑ c ∈ Finset.Ico (-(R : ℤ)) R, g c)
      ≤ ρ * (2 * (R : ℝ)) ^ 2) :
    (1 - 1 / (2 * (R : ℝ))) ^ 2 ≤ ρ * θ := by
  have h := product_majorant_mass R hR (fun c => θ * f c) g
    (fun c => mul_nonneg hθ (hf c)) hg
    (fun c hc hcons => by simpa [mul_assoc] using hii c hc hcons)
  rw [← Finset.mul_sum, mul_assoc] at h
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have h2 : (2 * (R : ℝ) - 1) ^ 2 ≤ ρ * θ * (2 * (R : ℝ)) ^ 2 := by
    calc (2 * (R : ℝ) - 1) ^ 2
        ≤ θ * ((∑ c ∈ Finset.Ico (-(R : ℤ)) R, f c) * ∑ c ∈ Finset.Ico (-(R : ℤ)) R, g c) := h
      _ ≤ θ * (ρ * (2 * (R : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hi hθ
      _ = ρ * θ * (2 * (R : ℝ)) ^ 2 := by ring
  have h3 : (1 - 1 / (2 * (R : ℝ))) ^ 2 = (2 * (R : ℝ) - 1) ^ 2 / (2 * (R : ℝ)) ^ 2 := by
    field_simp
  rw [h3, div_le_iff₀ (by positivity)]
  exact h2

/-- `pinZ c` agrees with the answer `(+, +)` at the point `0` exactly when `0 ≤ c 0 + c 1`. -/
theorem pinZ_consistent_pp_iff (c : Fin 2 → ℤ) :
    (pinZ c).ConsistentAtPos (fun v : ℤ => (v : ℝ)) (fun _ => 0) (fun _ => true)
      ↔ 0 ≤ c 0 + c 1 := by
  refine ⟨fun h => ?_, pinZ_consistent_pp c⟩
  by_contra hneg
  have hlt : c 0 + c 1 ≤ -1 := by omega
  have hltR : (c 0 : ℝ) + (c 1 : ℝ) ≤ -1 := by exact_mod_cast hlt
  -- the slot `(i, -)` of the smaller centre is a maximizing slot with the wrong label
  rcases le_total (c 0) (c 1) with h01 | h10
  · have h01R : (c 0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast h01
    have := h (0, false) (Finset.mem_univ _) (fun u _ => by
      rcases u with ⟨i, b⟩
      fin_cases i <;> cases b <;> simp [Hyp.surplus, pinZ, sp, sgn] <;> linarith)
      (by simp [Hyp.surplus, pinZ, sp, sgn]; linarith)
    simp at this
  · have h10R : (c 1 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast h10
    have := h (1, false) (Finset.mem_univ _) (fun u _ => by
      rcases u with ⟨i, b⟩
      fin_cases i <;> cases b <;> simp [Hyp.surplus, pinZ, sp, sgn] <;> linarith)
      (by simp [Hyp.surplus, pinZ, sp, sgn]; linarith)
    simp at this

open Classical in
/-- **At most half of the family agrees.** Among the `(2R)²` centres `c ∈ [-R, R - 1]²`, at
most half give a hypothesis `pinZ c` that agrees with the answer `(+, +)` at the point `0`. -/
theorem pinZ_agree_half (R : ℕ) :
    2 * ((Finset.Ico (-(R : ℤ)) R ×ˢ Finset.Ico (-(R : ℤ)) R).filter
      (fun c : ℤ × ℤ => (pinZ ![c.1, c.2]).ConsistentAtPos (fun v : ℤ => (v : ℝ))
        (fun _ => 0) (fun _ => true))).card ≤ (2 * R) ^ 2 := by
  set S := Finset.Ico (-(R : ℤ)) R ×ˢ Finset.Ico (-(R : ℤ)) R with hS
  set P : ℤ × ℤ → Prop := fun c => (pinZ ![c.1, c.2]).ConsistentAtPos (fun v : ℤ => (v : ℝ))
    (fun _ => 0) (fun _ => true) with hP
  have hPiff : ∀ c : ℤ × ℤ, P c ↔ 0 ≤ c.1 + c.2 := fun c => by
    rw [hP]
    simpa using pinZ_consistent_pp_iff ![c.1, c.2]
  have hle : (S.filter P).card ≤ (S.filter (fun c => ¬ P c)).card := by
    refine Finset.card_le_card_of_injOn (fun c : ℤ × ℤ => (-1 - c.1, -1 - c.2)) ?_ ?_
    · intro c hc
      have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc'.1
      rw [Finset.mem_Ico] at h1 h2
      have h3 := (hPiff c).1 hc'.2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_Ico.2 ⟨by simp only; omega, by simp only; omega⟩,
          Finset.mem_Ico.2 ⟨by simp only; omega, by simp only; omega⟩⟩, ?_⟩)
      rw [hPiff]
      simp only
      omega
    · intro c _ d _ hcd
      simp only [Prod.mk.injEq] at hcd
      exact Prod.ext (by omega) (by omega)
  have hsum := Finset.card_filter_add_card_filter_not (s := S) P
  have hcard : S.card = (2 * R) ^ 2 := by
    rw [hS, Finset.card_product, Int.card_Ico]
    have : ((R : ℤ) - -(R : ℤ)).toNat = 2 * R := by omega
    rw [this]
    ring
  have hgoal : 2 * (S.filter P).card ≤ (2 * R) ^ 2 := by omega
  exact hgoal

end SPLP
