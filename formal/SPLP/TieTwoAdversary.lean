import Mathlib
import SPLP.TieTwoAnswer
import SPLP.BoxSurvive

/-!
# An adversary that tolerates two tied classes

A variant of the adversary of `SPLP/DimLogAdversary.lean` for ranges between `N ^ (3/2)` and
`N ^ 3`, on the pinned family (hidden centre, an answer only has to be right in the coordinates
farthest from the centre, `DimLogLower.Points`).

The adversary of `DimLogLower.adversary` restricts the centres to a tie hyperplane as soon as a
fixed fraction of them has two tied classes of farthest coordinates; there are `2 N²`
hyperplanes and each costs one dimension, which is the origin of the condition
`R ≥ N² (N k + 1) 2 ^ k`. Here a centre with two tied classes is answered directly: some answer
is right for a quarter of such centres (`TieTwo.caseTame`). The adversary restricts only when a
fixed fraction of the centres has three tied classes: there are `4 N³` pairs of tie hyperplanes
and each pair costs two degrees of freedom (`TieTwo.caseWild`, `TieTwo.spans_drop`). So a query
costs a factor `4 (q + 1) / q` instead of `2 (q + 1) / q`, and the restrictions cost
`(4 (q + 1) N³) ^ (N / 2)` in total instead of `(2 (q + 1) N²) ^ N`.

* `TieTwo.adversary`: the state is a finite set `T` of centres and a set `B` of coordinates
  that spans the coordinates not constant on `T` (`TieTwo.Spans`), with `B.card ≤ 2 e + 1`. A
  tree of height at most `n` has a branch all of whose answers are right for one centre of `T`
  as soon as `2 (4 (q + 1)) ^ n (4 (q + 1) N³) ^ e ≤ (|T| + 1) q ^ n`.
* `TieTwo.survives_finset`, `TieTwo.boxSurvives_tieTwo`: the same as statements
  `MidLower.Survives` and `MidLower.BoxSurvives` of `SPLP/BoxSurvive.lean` (integer centres
  shifted by `θ`), so that it can be combined with the rules proved there.
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieTwo

open DimLogLower

/-- Arithmetic of the tame case: `t` centres, `g` of them tame, `k` kept. -/
theorem arithTame (q n K d t g k : ℕ)
    (h1 : 2 * (4 * (q + 1)) ^ (n + 1) * K ^ d ≤ (t + 1) * q ^ (n + 1))
    (h2 : q * t ≤ (q + 1) * g) (h3 : g ≤ 4 * k + 1) :
    2 * (4 * (q + 1)) ^ n * K ^ d ≤ (k + 1) * q ^ n := by
  have e1 : (t + 1) * q ≤ 4 * (q + 1) * (k + 1) := by
    nlinarith [Nat.mul_le_mul_left (q + 1) h3]
  have e2 : 4 * (q + 1) * (2 * (4 * (q + 1)) ^ n * K ^ d)
      ≤ 4 * (q + 1) * ((k + 1) * q ^ n) := by
    calc 4 * (q + 1) * (2 * (4 * (q + 1)) ^ n * K ^ d)
        = 2 * (4 * (q + 1)) ^ (n + 1) * K ^ d := by ring
      _ ≤ (t + 1) * q ^ (n + 1) := h1
      _ = (t + 1) * q * q ^ n := by ring
      _ ≤ 4 * (q + 1) * (k + 1) * q ^ n := Nat.mul_le_mul_right _ e1
      _ = 4 * (q + 1) * ((k + 1) * q ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left e2 (by omega)

/-- **The adversary.** Centres `ctr c`, different `c` having different centres. Let `T` be a
finite set of indices, `B` a set of coordinates spanning the coordinates that are not constant
on `T`, with `B.card ≤ 2 e + 1`, and let `q` be a natural number. A tree of height at most `n`
has a branch on which every answer is right, in all farthest coordinates, for one and the same
centre of `T`, as soon as `2 (4 (q + 1)) ^ n (4 (q + 1) N³) ^ e ≤ (|T| + 1) q ^ n`. -/
theorem adversary [Fintype ι] [DecidableEq ι] [Nonempty ι] (ctr : κ → ι → ℝ)
    (hinj : Function.Injective ctr) (q : ℕ) {α : Type*} (S : Strat ι α) :
    ∀ n : ℕ, S.height ≤ n → ∀ (e : ℕ) (T : Finset κ) (B : Finset ι), Spans ctr T B →
      B.card ≤ 2 * e + 1 →
      2 * (4 * (q + 1)) ^ n * (4 * (q + 1) * Fintype.card ι ^ 3) ^ e ≤ (T.card + 1) * q ^ n →
      ∃ c ∈ T, ∃ a, S.Reaches (fun p z => Points (ctr c) p z) a := by
  classical
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hK : 0 < 4 * (q + 1) * Fintype.card ι ^ 3 := by positivity
  induction S with
  | done a =>
    intro n _ e T B _ _ hcard
    have hT : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h1 : q ^ n ≤ (4 * (q + 1)) ^ n := Nat.pow_le_pow_left (by omega) n
      have h2 : 0 < (4 * (q + 1)) ^ n := by positivity
      have h3 : 0 < (4 * (q + 1) * Fintype.card ι ^ 3) ^ e := by positivity
      have h4 : (4 * (q + 1)) ^ n
          ≤ (4 * (q + 1)) ^ n * (4 * (q + 1) * Fintype.card ι ^ 3) ^ e :=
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
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ihe =>
      intro T B hB hBc hcard
      have hsplit : (T.filter fun c => Wild ctr T x c).card
          + (T.filter fun c => ¬ Wild ctr T x c).card = T.card :=
        Finset.card_filter_add_card_filter_not (s := T) (fun c => Wild ctr T x c)
      by_cases hA : q * T.card ≤ (q + 1) * (T.filter fun c => ¬ Wild ctr T x c).card
      · -- most centres are tame: answer so that a quarter of them stays
        obtain ⟨z, T', hsub, hpts, hquart⟩ := caseTame ctr hinj x T
        obtain ⟨c, hc, a, ha⟩ := ih z n (hnext z) e T' B (hB.mono hsub) hBc
          (arithTame q n _ e _ _ _ hcard hA hquart)
        exact ⟨c, hsub hc, a, .ask (hpts c hc) ha⟩
      · -- many centres are wild: restrict to the fullest pair of tie hyperplanes and look at
        -- the same query again
        obtain ⟨T', hsub, hcount, hdrop⟩ := caseWild ctr x T
        have hbig : T.card + 1 ≤ 4 * (q + 1) * Fintype.card ι ^ 3 * T'.card := by
          have h1 : T.card + 1 ≤ (q + 1) * (T.filter fun c => Wild ctr T x c).card := by
            rw [not_le] at hA
            nlinarith
          calc T.card + 1 ≤ (q + 1) * (T.filter fun c => Wild ctr T x c).card := h1
            _ ≤ (q + 1) * (4 * Fintype.card ι ^ 3 * T'.card) := Nat.mul_le_mul_left _ hcount
            _ = 4 * (q + 1) * Fintype.card ι ^ 3 * T'.card := by ring
        have hne : T'.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          simp at hbig
        obtain ⟨B', hB', hB'c⟩ := hdrop hne B hB
        obtain ⟨c, hc, a, ha⟩ := ihe (e - 1) (by omega) T' B' hB' (by omega)
          (arithB _ _ _ e _ _ _ hK hcard hbig (by omega))
        exact ⟨c, hsub hc, a, ha⟩

section

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **A finite set of integer centres that survives `n` queries.** A finite set `T` of integer
vectors (centres `l + θ`) survives `n` queries in the sense of `MidLower.Survives` as soon as
`2 (4 (q + 1)) ^ n (4 (q + 1) N³) ^ (N / 2) ≤ (|T| + 1) q ^ n` (`N / 2` rounded down). -/
theorem survives_finset (θ : ℝ) (α : Type*) (q n : ℕ) (T : Finset (ι → ℤ))
    (h : 2 * (4 * (q + 1)) ^ n * (4 * (q + 1) * Fintype.card ι ^ 3) ^ (Fintype.card ι / 2)
      ≤ (T.card + 1) * q ^ n) :
    MidLower.Survives θ α (T : Set (ι → ℤ)) n := by
  intro S hS
  have hinj : Function.Injective (fun (l : ι → ℤ) (i : ι) => (l i : ℝ) + θ) := by
    intro l l' hll
    funext i
    have h1 := congrFun hll i
    simp only at h1
    have h2 : (l i : ℝ) = (l' i : ℝ) := by linarith
    exact_mod_cast h2
  obtain ⟨l, hl, x, hx⟩ := adversary (fun (l : ι → ℤ) (i : ι) => (l i : ℝ) + θ) hinj q S n hS
    (Fintype.card ι / 2) T Finset.univ (spans_univ _ T) (by rw [Finset.card_univ]; omega) h
  exact ⟨l, Finset.mem_coe.2 hl, x, hx⟩

/-- **Boxes with `w + 1` points in every coordinate survive `n` queries** as soon as
`2 (4 (q + 1)) ^ n (4 (q + 1) N³) ^ (N / 2) ≤ ((w + 1) ^ N + 1) q ^ n`. -/
theorem boxSurvives_tieTwo (θ : ℝ) (α : Type*) (q n w : ℕ)
    (h : 2 * (4 * (q + 1)) ^ n * (4 * (q + 1) * Fintype.card ι ^ 3) ^ (Fintype.card ι / 2)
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
  have h1 := survives_finset θ α q n (Finset.Icc a b)
    (h.trans (Nat.mul_le_mul_right _ (by omega)))
  rwa [Finset.coe_Icc] at h1

end

end TieTwo

end SPLP
