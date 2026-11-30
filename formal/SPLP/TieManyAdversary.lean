import Mathlib
import SPLP.TieManyAnswer
import SPLP.BoxSurvive

/-!
# An adversary that tolerates `r` tied classes

The adversary of `SPLP/TieTwoAdversary.lean` with a parameter `r ≥ 1`, on the pinned family
(hidden centre, an answer only has to be right in the coordinates farthest from the centre,
`DimLogLower.Points`). The state is a finite set `T` of centres and a set `B` of coordinates
that spans the coordinates not constant on `T` (`TieTwo.Spans`). At a query, with a threshold
`q / (q + 1)`:

* if most centres are tame (their farthest coordinates fall into at most `r` link classes), an
  answer keeps the fraction `2 ^ (-r)` of them (`TieMany.caseTame`);
* otherwise, if at least half of the others are doubled (a tie inside a class), the adversary
  restricts to the fullest of at most `N` shares, which costs one spanning coordinate
  (`TieMany.caseDbl`);
* otherwise it restricts to the fullest of at most `(2 N) ^ (r + 1)` types of wild centres
  (`r + 1` tied classes), which costs `r` spanning coordinates (`TieMany.caseWild`).

So a query costs a factor `2 ^ r (q + 1) / q`, and a spanning coordinate costs a factor `K` for
any `K` with `2 (q + 1) N ≤ K` and `2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`: a number of order
`N ^ (1 + 1 / r)`.

* `TieMany.adversary`: a tree of height at most `n` has a branch all of whose answers are right
  for one centre of `T` as soon as `2 (2 ^ r (q + 1)) ^ n K ^ d ≤ (|T| + 1) q ^ n`, where
  `B.card ≤ d`.
* `TieMany.survives_finset`, `TieMany.boxSurvives_tieMany`: the same as statements
  `MidLower.Survives` and `MidLower.BoxSurvives` of `SPLP/BoxSurvive.lean`.
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieMany

open DimLogLower TieTwo

/-- Arithmetic of the tame case: `t` centres, `g` of them tame, `k` kept, `M = 2 ^ r`. -/
theorem arithTame (M q n K d t g k : ℕ) (hM : 2 ≤ M)
    (h1 : 2 * (M * (q + 1)) ^ (n + 1) * K ^ d ≤ (t + 1) * q ^ (n + 1))
    (h2 : q * t ≤ (q + 1) * g) (h3 : g ≤ M * k + 1) :
    2 * (M * (q + 1)) ^ n * K ^ d ≤ (k + 1) * q ^ n := by
  have e1 : (t + 1) * q ≤ M * (q + 1) * (k + 1) := by
    nlinarith [Nat.mul_le_mul_left (q + 1) h3, Nat.mul_le_mul_right (q + 1) hM]
  have e2 : M * (q + 1) * (2 * (M * (q + 1)) ^ n * K ^ d)
      ≤ M * (q + 1) * ((k + 1) * q ^ n) := by
    calc M * (q + 1) * (2 * (M * (q + 1)) ^ n * K ^ d)
        = 2 * (M * (q + 1)) ^ (n + 1) * K ^ d := by ring
      _ ≤ (t + 1) * q ^ (n + 1) := h1
      _ = (t + 1) * q * q ^ n := by ring
      _ ≤ M * (q + 1) * (k + 1) * q ^ n := Nat.mul_le_mul_right _ e1
      _ = M * (q + 1) * ((k + 1) * q ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left e2 (by positivity)

/-- Arithmetic of a restriction: `t` centres, `t'` kept at a cost `K ^ r`, the bound on the
spanning set falls from `d` to `d'` with `d' + r ≤ d`. -/
theorem arithDrop (P Q K r d d' t t' : ℕ) (hK : 0 < K)
    (h1 : 2 * P * K ^ d ≤ (t + 1) * Q) (h2 : t + 1 ≤ K ^ r * t') (hd : d' + r ≤ d) :
    2 * P * K ^ d' ≤ (t' + 1) * Q := by
  have e0 : K ^ (d' + r) ≤ K ^ d := Nat.pow_le_pow_right hK hd
  have e2 : K ^ r * (2 * P * K ^ d') ≤ K ^ r * ((t' + 1) * Q) := by
    calc K ^ r * (2 * P * K ^ d') = 2 * P * K ^ (d' + r) := by rw [pow_add]; ring
      _ ≤ 2 * P * K ^ d := Nat.mul_le_mul_left _ e0
      _ ≤ (t + 1) * Q := h1
      _ ≤ K ^ r * t' * Q := Nat.mul_le_mul_right _ h2
      _ ≤ K ^ r * (t' + 1) * Q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = K ^ r * ((t' + 1) * Q) := by ring
  exact Nat.le_of_mul_le_mul_left e2 (by positivity)

/-- **The adversary with `r` tolerated classes.** Centres `ctr c`, different `c` having
different centres; `r ≥ 1`; natural numbers `q`, `K` with `2 (q + 1) N ≤ K` and
`2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`. Let `T` be a finite set of indices and `B` a set of
coordinates spanning the coordinates that are not constant on `T`, with `B.card ≤ d`. A tree of
height at most `n` has a branch on which every answer is right, in all farthest coordinates,
for one and the same centre of `T`, as soon as
`2 (2 ^ r (q + 1)) ^ n K ^ d ≤ (|T| + 1) q ^ n`. -/
theorem adversary [Fintype ι] [DecidableEq ι] [Nonempty ι] (r : ℕ) (hr : 1 ≤ r)
    (ctr : κ → ι → ℝ) (hinj : Function.Injective ctr) (q K : ℕ)
    (hK1 : 2 * (q + 1) * Fintype.card ι ≤ K)
    (hKr : 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) ≤ K ^ r) {α : Type*} (S : Strat ι α) :
    ∀ n : ℕ, S.height ≤ n → ∀ (d : ℕ) (T : Finset κ) (B : Finset ι), Spans ctr T B →
      B.card ≤ d →
      2 * (2 ^ r * (q + 1)) ^ n * K ^ d ≤ (T.card + 1) * q ^ n →
      ∃ c ∈ T, ∃ a, S.Reaches (fun p z => Points (ctr c) p z) a := by
  classical
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hK1
  have hM : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  induction S with
  | done a =>
    intro n _ d T B _ _ hcard
    have hT : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h0 : q ≤ 2 ^ r * (q + 1) := by nlinarith
      have h1 : q ^ n ≤ (2 ^ r * (q + 1)) ^ n := Nat.pow_le_pow_left h0 n
      have h2 : 0 < (2 ^ r * (q + 1)) ^ n := by positivity
      have h3 : 0 < K ^ d := by positivity
      have h4 : (2 ^ r * (q + 1)) ^ n ≤ (2 ^ r * (q + 1)) ^ n * K ^ d :=
        Nat.le_mul_of_pos_right _ h3
      simp only [Finset.card_empty, zero_add, one_mul] at hcard
      nlinarith
    obtain ⟨c, hc⟩ := hT
    exact ⟨c, hc, a, .done a⟩
  | ask x next ih =>
    intro n hn
    simp only [Strat.height] at hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hnext : ∀ z, (next z).height ≤ n := fun z => by
      have hz : (next z).height ≤ Finset.univ.sup fun z => (next z).height :=
        Finset.le_sup (f := fun z => (next z).height) (Finset.mem_univ z)
      omega
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro T B hB hBc hcard
      by_cases hA : q * T.card
          ≤ (q + 1) * (T.filter fun c => ¬ Dbl ctr T x c ∧ ¬ Wild r ctr T x c).card
      · -- most centres are tame: answer so that the fraction `2 ^ (-r)` of them stays
        obtain ⟨z, T', hsub, hpts, hfrac⟩ := caseTame r ctr hinj x T
        obtain ⟨c, hc, a, ha⟩ := ih z n (hnext z) d T' B (hB.mono hsub) hBc
          (arithTame _ q n K d _ _ _ hM hcard hA hfrac)
        exact ⟨c, hsub hc, a, .ask (hpts c hc) ha⟩
      · have hsplit : (T.filter fun c => ¬ Dbl ctr T x c ∧ ¬ Wild r ctr T x c).card
            + (T.filter fun c => ¬ (¬ Dbl ctr T x c ∧ ¬ Wild r ctr T x c)).card = T.card :=
          Finset.card_filter_add_card_filter_not (s := T)
            (fun c => ¬ Dbl ctr T x c ∧ ¬ Wild r ctr T x c)
        have hunion : (T.filter fun c => ¬ (¬ Dbl ctr T x c ∧ ¬ Wild r ctr T x c)).card
            ≤ (T.filter fun c => Dbl ctr T x c).card
              + (T.filter fun c => Wild r ctr T x c).card := by
          refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
          intro c hc
          have hc' := Finset.mem_filter.1 hc
          by_cases hd : Dbl ctr T x c
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc'.1, hd⟩)
          · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc'.1, ?_⟩)
            by_contra hw
            exact hc'.2 ⟨hd, hw⟩
        have hnt : T.card + 1 ≤ (q + 1) * ((T.filter fun c => Dbl ctr T x c).card
            + (T.filter fun c => Wild r ctr T x c).card) := by
          rw [not_le] at hA
          nlinarith
        by_cases hDW : (T.filter fun c => Wild r ctr T x c).card
            ≤ (T.filter fun c => Dbl ctr T x c).card
        · -- many doubled centres: restrict to the fullest share; one spanning coordinate goes
          obtain ⟨T', hsub, hcount, hdrop⟩ := caseDbl ctr x T B hB
          have hBN : B.card ≤ Fintype.card ι := Finset.card_le_univ B
          have hbig : T.card + 1 ≤ K ^ 1 * T'.card := by
            rw [pow_one]
            calc T.card + 1 ≤ (q + 1) * ((T.filter fun c => Dbl ctr T x c).card
                  + (T.filter fun c => Wild r ctr T x c).card) := hnt
              _ ≤ (q + 1) * (2 * (T.filter fun c => Dbl ctr T x c).card) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ ≤ (q + 1) * (2 * (B.card * T'.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
              _ ≤ (q + 1) * (2 * (Fintype.card ι * T'.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBN))
              _ = 2 * (q + 1) * Fintype.card ι * T'.card := by ring
              _ ≤ K * T'.card := Nat.mul_le_mul_right _ hK1
          have hne : T'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            simp at hbig
          obtain ⟨B', hB', hB'c⟩ := hdrop hne
          obtain ⟨c, hc, a, ha⟩ := ihd (d - 1) (by omega) T' B' hB' (by omega)
            (arithDrop _ _ K 1 d _ _ _ hK hcard hbig (by omega))
          exact ⟨c, hsub hc, a, ha⟩
        · -- many wild centres: restrict to the fullest type; `r` spanning coordinates go
          obtain ⟨T', hsub, hcount, hdrop⟩ := caseWild r ctr x T
          have hbig : T.card + 1 ≤ K ^ r * T'.card := by
            calc T.card + 1 ≤ (q + 1) * ((T.filter fun c => Dbl ctr T x c).card
                  + (T.filter fun c => Wild r ctr T x c).card) := hnt
              _ ≤ (q + 1) * (2 * (T.filter fun c => Wild r ctr T x c).card) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ ≤ (q + 1) * (2 * ((2 * Fintype.card ι) ^ (r + 1) * T'.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
              _ = 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) * T'.card := by ring
              _ ≤ K ^ r * T'.card := Nat.mul_le_mul_right _ hKr
          have hne : T'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            simp at hbig
          obtain ⟨B', hB', hB'c⟩ := hdrop hne B hB
          obtain ⟨c, hc, a, ha⟩ := ihd (d - r) (by omega) T' B' hB' (by omega)
            (arithDrop _ _ K r d _ _ _ hK hcard hbig (by omega))
          exact ⟨c, hsub hc, a, ha⟩

section

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **A finite set of integer centres that survives `n` queries.** Let `r ≥ 1`,
`2 (q + 1) N ≤ K` and `2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`. A finite set `T` of integer vectors
(centres `l + θ`) survives `n` queries in the sense of `MidLower.Survives` as soon as
`2 (2 ^ r (q + 1)) ^ n K ^ N ≤ (|T| + 1) q ^ n`. -/
theorem survives_finset (r : ℕ) (hr : 1 ≤ r) (θ : ℝ) (α : Type*) (q K n : ℕ)
    (hK1 : 2 * (q + 1) * Fintype.card ι ≤ K)
    (hKr : 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) ≤ K ^ r) (T : Finset (ι → ℤ))
    (h : 2 * (2 ^ r * (q + 1)) ^ n * K ^ Fintype.card ι ≤ (T.card + 1) * q ^ n) :
    MidLower.Survives θ α (T : Set (ι → ℤ)) n := by
  intro S hS
  have hinj : Function.Injective (fun (l : ι → ℤ) (i : ι) => (l i : ℝ) + θ) := by
    intro l l' hll
    funext i
    have h1 := congrFun hll i
    simp only at h1
    have h2 : (l i : ℝ) = (l' i : ℝ) := by linarith
    exact_mod_cast h2
  obtain ⟨l, hl, x, hx⟩ := adversary r hr (fun (l : ι → ℤ) (i : ι) => (l i : ℝ) + θ) hinj q K
    hK1 hKr S n hS (Fintype.card ι) T Finset.univ (spans_univ _ T)
    (by rw [Finset.card_univ]) h
  exact ⟨l, Finset.mem_coe.2 hl, x, hx⟩

/-- **Boxes with `w + 1` points in every coordinate survive `n` queries** as soon as
`2 (2 ^ r (q + 1)) ^ n K ^ N ≤ ((w + 1) ^ N + 1) q ^ n`, for `r ≥ 1`, `2 (q + 1) N ≤ K` and
`2 (q + 1) (2 N) ^ (r + 1) ≤ K ^ r`. -/
theorem boxSurvives_tieMany (r : ℕ) (hr : 1 ≤ r) (θ : ℝ) (α : Type*) (q K n w : ℕ)
    (hK1 : 2 * (q + 1) * Fintype.card ι ≤ K)
    (hKr : 2 * (q + 1) * (2 * Fintype.card ι) ^ (r + 1) ≤ K ^ r)
    (h : 2 * (2 ^ r * (q + 1)) ^ n * K ^ Fintype.card ι
      ≤ ((w + 1) ^ Fintype.card ι + 1) * q ^ n) :
    MidLower.BoxSurvives (ι := ι) θ α (Fintype.card ι) w n := by
  intro a b T _ hT hw
  have hTu : T = Finset.univ :=
    Finset.eq_univ_of_card T (le_antisymm (Finset.card_le_univ T) hT)
  have hcard : (w + 1) ^ Fintype.card ι ≤ (Finset.Icc a b).card := by
    rw [Pi.card_Icc]
    calc (w + 1) ^ Fintype.card ι = ∏ _i : ι, (w + 1) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i, (Finset.Icc (a i) (b i)).card := Finset.prod_le_prod fun i _ => by
          rw [Int.card_Icc]
          have := hw i (hTu ▸ Finset.mem_univ i)
          omega
  have h1 := survives_finset r hr θ α q K n hK1 hKr (Finset.Icc a b)
    (h.trans (Nat.mul_le_mul_right _ (by omega)))
  rwa [Finset.coe_Icc] at h1

end

end TieMany

end SPLP
