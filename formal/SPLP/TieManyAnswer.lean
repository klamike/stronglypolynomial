import Mathlib
import SPLP.TieTwoAnswer
import SPLP.TieManyRank

/-!
# One query against centres with at most `r` tied classes

The three cases of the adversary of `SPLP/TieManyAdversary.lean`, for a finite set `T` of
centres `ctr c` and a query `p`, with the relations of `SPLP/TieTwoRank.lean`. Consider the
farthest coordinates of a centre that are not constant on `T` (`TieMany.Fnc`). The centre is

* *doubled* (`TieMany.Dbl`) if two of them are related but not linked at `p`;
* *wild* (`TieMany.Wild r`) if `r + 1` of them are pairwise not related;
* tame otherwise: they fall into at most `r` link classes.

The cases:

* `TieMany.caseTame`: some answer at `p` is right, on all farthest coordinates, for at least
  the fraction `2 ^ (-r)` of the tame centres other than `p` (`TieMany.fraction`).
* `TieMany.caseDbl`: the doubled centres are shared among the coordinates of a spanning set
  `B`; the fullest share `T'` makes one coordinate of `B` constant (`TieMany.cst_doubled`), so
  `T'` has a spanning set with one coordinate fewer.
* `TieMany.caseWild`: the wild centres are shared among at most `(2 N) ^ (r + 1)` types (`r + 1`
  coordinates, each with the side of the centre); the fullest share `T'` has a spanning set with
  `r` coordinates fewer (`TieMany.spans_drop_tuple`).
-/

namespace SPLP

open Finset

variable {ι κ : Type*}

namespace TieMany

open DimLogLower TieTwo

/-- A farthest coordinate of the centre `c` that is not constant on `T`. -/
def Fnc (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (c : κ) (i : ι) : Prop :=
  IsMax (ctr c) p i ∧ ¬ Cst ctr T i

/-- A centre is doubled at `p` on `T`: two of its farthest coordinates that are not constant on
`T` are related but not linked at `p`. -/
def Dbl (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (c : κ) : Prop :=
  ∃ i j, Fnc ctr T p c i ∧ Fnc ctr T p c j ∧ Rel ctr T i j ∧ ¬ Lnk ctr T p i j

/-- A centre is wild at `p` on `T`: `r + 1` of its farthest coordinates that are not constant
on `T` are pairwise not related. -/
def Wild (r : ℕ) (ctr : κ → ι → ℝ) (T : Finset κ) (p : ι → ℝ) (c : κ) : Prop :=
  ∃ t : Fin (r + 1) → ι, (∀ m, Fnc ctr T p c (t m)) ∧
    ∀ m m', m ≠ m' → ¬ Rel ctr T (t m) (t m')

/-- Prescribing the values of a function `ι → Bool` on a set of at most `r` points leaves at
least the fraction `2 ^ (-r)` of all functions. -/
theorem card_univ_le_pow [Fintype ι] [DecidableEq ι] (r : ℕ) (A : Finset ι) (hA : A.card ≤ r)
    (f : ι → Bool) :
    (Finset.univ : Finset (ι → Bool)).card ≤
      2 ^ r * ((Finset.univ : Finset (ι → Bool)).filter fun o => ∀ x ∈ A, o x = f x).card := by
  have hcard : (Finset.univ : Finset (A → Bool)).card ≤ 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by norm_num) hA
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ι → Bool)))
    (t := ((Finset.univ : Finset (ι → Bool)).filter fun o => ∀ x ∈ A, o x = f x) ×ˢ
      (Finset.univ : Finset (A → Bool)))
    (fun o => (fun x => if x ∈ A then f x else o x, fun x : A => o x)) ?_ ?_
  · rw [Finset.card_product] at h
    calc (Finset.univ : Finset (ι → Bool)).card
        ≤ ((Finset.univ : Finset (ι → Bool)).filter fun o => ∀ x ∈ A, o x = f x).card
          * (Finset.univ : Finset (A → Bool)).card := h
      _ ≤ ((Finset.univ : Finset (ι → Bool)).filter fun o => ∀ x ∈ A, o x = f x).card
          * 2 ^ r := Nat.mul_le_mul_left _ hcard
      _ = _ := Nat.mul_comm _ _
  · intro o _
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_univ,
      Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    intro x hx
    simp [hx]
  · intro o _ o' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    funext x
    by_cases hx : x ∈ A
    · exact congrFun h2 ⟨x, hx⟩
    · have := congrFun h1 x
      simpa [hx] using this

open Classical in
/-- **The fraction `2 ^ (-r)`.** Each `c ∈ G` prescribes the values of a function
`o : ι → Bool` on a set `A c` of at most `r` points (`o x = f c x` for `x ∈ A c`). Some `o`
meets the prescriptions of at least the fraction `2 ^ (-r)` of `G`. -/
theorem fraction [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Finset κ) (A : κ → Finset ι)
    (hA : ∀ c, (A c).card ≤ r) (f : κ → ι → Bool) :
    ∃ o : ι → Bool, G.card ≤ 2 ^ r * (G.filter fun c => ∀ x ∈ A c, o x = f c x).card := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    (fun o => (G.filter fun c => ∀ x ∈ A c, o x = f c x).card) Finset.univ_nonempty
  refine ⟨o, ?_⟩
  have hsw : ∑ c ∈ G, ((Finset.univ : Finset (ι → Bool)).filter
        fun o => ∀ x ∈ A c, o x = f c x).card
      = ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
        (G.filter fun c => ∀ x ∈ A c, o x = f c x).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : G.card * (Finset.univ : Finset (ι → Bool)).card
      ≤ 2 ^ r * ∑ c ∈ G, ((Finset.univ : Finset (ι → Bool)).filter
        fun o => ∀ x ∈ A c, o x = f c x).card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c _ => card_univ_le_pow r (A c) (hA c) (f c)
  have h2 : ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
        (G.filter fun c => ∀ x ∈ A c, o x = f c x).card
      ≤ (Finset.univ : Finset (ι → Bool)).card *
        (G.filter fun c => ∀ x ∈ A c, o x = f c x).card := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (ι → Bool))
      (fun o => (G.filter fun c => ∀ x ∈ A c, o x = f c x).card) _ (fun b hb => ho b hb)
    simpa [smul_eq_mul] using this
  have hpos : 0 < (Finset.univ : Finset (ι → Bool)).card :=
    Finset.card_pos.2 Finset.univ_nonempty
  rw [hsw] at h1
  have h3 : (Finset.univ : Finset (ι → Bool)).card * G.card
      ≤ (Finset.univ : Finset (ι → Bool)).card *
        (2 ^ r * (G.filter fun c => ∀ x ∈ A c, o x = f c x).card) := by
    calc (Finset.univ : Finset (ι → Bool)).card * G.card
        = G.card * (Finset.univ : Finset (ι → Bool)).card := Nat.mul_comm _ _
      _ ≤ 2 ^ r * ∑ o ∈ (Finset.univ : Finset (ι → Bool)),
          (G.filter fun c => ∀ x ∈ A c, o x = f c x).card := h1
      _ ≤ 2 ^ r * ((Finset.univ : Finset (ι → Bool)).card *
          (G.filter fun c => ∀ x ∈ A c, o x = f c x).card) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

open Classical in
/-- **Answers for tame centres.** There is a family of answers `zo o` at `p`, indexed by
`o : ι → Bool`, such that every centre `c ≠ p` of `T` that is neither doubled nor wild names a
set `A` of at most `r` coordinates with: `zo o` is right on all farthest coordinates of `c` as
soon as `o` points from `p` to `c` at every coordinate of `A`. -/
theorem exists_tame_answers [Fintype ι] [DecidableEq ι] (r : ℕ) (ctr : κ → ι → ℝ) (p : ι → ℝ)
    (T : Finset κ) :
    ∃ zo : (ι → Bool) → ι → Bool, ∀ c ∈ T, ¬ Dbl ctr T p c → ¬ Wild r ctr T p c → ctr c ≠ p →
      ∃ A : Finset ι, A.card ≤ r ∧ ∀ o : ι → Bool,
        (∀ x ∈ A, o x = decide (p x < ctr c x)) → Points (ctr c) p (zo o) := by
  obtain ⟨rep, zo, hrep2, hkey⟩ := exists_class_answers ctr p T
  refine ⟨zo, ?_⟩
  intro c hc hdbl hwild hne
  set A := (Finset.univ.filter fun i => Fnc ctr T p c i).image rep with hAdef
  refine ⟨A, ?_, fun o ho i hi => hkey c hc hne o i hi ?_⟩
  · -- more than `r` link classes would make the centre wild
    by_contra hcard
    have hcard' : r + 1 ≤ A.card := by omega
    have hpre : ∀ a : A, ∃ i, Fnc ctr T p c i ∧ rep i = a.1 := by
      intro a
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 a.2
      exact ⟨i, (Finset.mem_filter.1 hi).2, e⟩
    choose g hg using hpre
    obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ A) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact hcard')
    apply hwild
    refine ⟨fun m => g (e m), fun m => (hg (e m)).1, fun m m' hmm hrel => ?_⟩
    have hl : Lnk ctr T p (g (e m)) (g (e m')) := by
      by_contra hl
      exact hdbl ⟨_, _, (hg (e m)).1, (hg (e m')).1, hrel, hl⟩
    have h1 := hrep2 _ _ hl
    rw [(hg (e m)).2, (hg (e m')).2] at h1
    exact hmm (e.injective (Subtype.ext h1))
  · by_cases hcst : Cst ctr T i
    · exact Or.inl hcst
    · exact Or.inr (ho (rep i) (Finset.mem_image_of_mem rep
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, hcst⟩)))

open Classical in
/-- **The tame case.** Some answer at `p` is right, on all farthest coordinates, for a subset
`T'` of `T` that contains at least the fraction `2 ^ (-r)` of the centres of `T` other than `p`
that are neither doubled nor wild. -/
theorem caseTame [Fintype ι] [DecidableEq ι] (r : ℕ) (ctr : κ → ι → ℝ)
    (hinj : Function.Injective ctr) (p : ι → ℝ) (T : Finset κ) :
    ∃ (z : ι → Bool) (T' : Finset κ), T' ⊆ T ∧ (∀ c ∈ T', Points (ctr c) p z) ∧
      (T.filter fun c => ¬ Dbl ctr T p c ∧ ¬ Wild r ctr T p c).card ≤ 2 ^ r * T'.card + 1 := by
  obtain ⟨zo, hzo⟩ := exists_tame_answers r ctr p T
  set G₀ := T.filter fun c => ¬ Dbl ctr T p c ∧ ¬ Wild r ctr T p c with hG₀
  set G := G₀.filter fun c => ctr c ≠ p with hG
  have hone : (G₀.filter fun c => ¬ ctr c ≠ p).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    rw [not_not] at ha' hb'
    exact hinj (ha'.trans hb'.symm)
  have hsplit : G.card + (G₀.filter fun c => ¬ ctr c ≠ p).card = G₀.card :=
    Finset.card_filter_add_card_filter_not (s := G₀) (fun c => ctr c ≠ p)
  have hex : ∀ c, ∃ A : Finset ι, A.card ≤ r ∧ (c ∈ G → ∀ o : ι → Bool,
      (∀ x ∈ A, o x = decide (p x < ctr c x)) → Points (ctr c) p (zo o)) := by
    intro c
    by_cases hc : c ∈ G
    · have hc1 := Finset.mem_filter.1 hc
      have hc2 := Finset.mem_filter.1 hc1.1
      obtain ⟨A, hA, h⟩ := hzo c hc2.1 hc2.2.1 hc2.2.2 hc1.2
      exact ⟨A, hA, fun _ => h⟩
    · exact ⟨∅, by simp, fun h => absurd h hc⟩
  choose A hA hr using hex
  obtain ⟨o, ho⟩ := fraction r G A hA (fun c x => decide (p x < ctr c x))
  have ho' : G.card ≤ 2 ^ r *
      (G.filter fun c => ∀ x ∈ A c, o x = decide (p x < ctr c x)).card := ho
  refine ⟨zo o, G.filter fun c => ∀ x ∈ A c, o x = decide (p x < ctr c x), ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · intro c hc
    have hc1 := Finset.mem_filter.1 hc
    exact hr c hc1.1 o hc1.2
  · omega

open Classical in
/-- **The doubled case.** Let `B` span `T`. The doubled centres of `T` are shared among the
coordinates of `B`: one coordinate holds a subset `T'` with at least the fraction `1 / |B|` of
them, and if `T'` is not empty it has a spanning set with at least one coordinate fewer. -/
theorem caseDbl [DecidableEq ι] [Nonempty ι] (ctr : κ → ι → ℝ) (p : ι → ℝ) (T : Finset κ)
    (B : Finset ι) (hB : Spans ctr T B) :
    ∃ T' : Finset κ, T' ⊆ T ∧ (T.filter fun c => Dbl ctr T p c).card ≤ B.card * T'.card ∧
      (T'.Nonempty → ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + 1 ≤ B.card) := by
  set D := T.filter fun c => Dbl ctr T p c with hD
  have hex : ∀ c : κ, ∃ b : ι, c ∈ D → b ∈ B ∧ ∃ i j, IsMax (ctr c) p i ∧ IsMax (ctr c) p j ∧
      Rel ctr T i b ∧ Rel ctr T j b ∧ ¬ Lnk ctr T p i j := by
    intro c
    by_cases hc : c ∈ D
    · obtain ⟨i, j, hi, hj, hr, hn⟩ := (Finset.mem_filter.1 hc).2
      obtain ⟨b, hb, hrb⟩ := (hB i).resolve_left hi.2
      exact ⟨b, fun _ => ⟨hb, i, j, hi.1, hj.1, hrb, hr.symm.trans hrb, hn⟩⟩
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hc⟩
  choose f hf using hex
  by_cases hBne : B.Nonempty
  · obtain ⟨y, hyB, hy⟩ := Finset.exists_max_image B
      (fun b => (D.filter fun c => f c = b).card) hBne
    set T' := D.filter fun c => f c = y with hT'
    have hsub : T' ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcount : D.card ≤ B.card * T'.card := by
      have h1 : D.card = ∑ b ∈ B, (D.filter fun c => f c = b).card :=
        Finset.card_eq_sum_card_fiberwise (fun c hc => (hf c hc).1)
      have h2 : ∑ b ∈ B, (D.filter fun c => f c = b).card ≤ B.card • T'.card :=
        Finset.sum_le_card_nsmul _ _ _ fun b hb => hy b hb
      rw [h1]
      rw [smul_eq_mul] at h2
      exact h2
    refine ⟨T', hsub, hcount, fun _ => ?_⟩
    have hcst : Cst ctr T' y := by
      intro c hc c' hc'
      have hc1 := Finset.mem_filter.1 hc
      have hc1' := Finset.mem_filter.1 hc'
      obtain ⟨-, i, j, hi, hj, ri, rj, n⟩ := hf c hc1.1
      obtain ⟨-, i', j', hi', hj', ri', rj', n'⟩ := hf c' hc1'.1
      rw [hc1.2] at ri rj
      rw [hc1'.2] at ri' rj'
      exact cst_doubled (hsub hc) (hsub hc') ri rj ri' rj' n n' hi hj hi' hj'
    exact spans_erase_one hsub hB hyB hcst
  · have hDe : D = ∅ :=
      Finset.eq_empty_of_forall_notMem fun c hc => hBne ⟨f c, (hf c hc).1⟩
    refine ⟨∅, Finset.empty_subset _, ?_, fun h => absurd h (by simp)⟩
    rw [hDe]
    simp

open Classical in
/-- **The wild case.** The wild centres of `T` are shared among at most `(2 N) ^ (r + 1)` types
(`r + 1` coordinates, each with the side of the centre): one type holds a subset `T'` with at
least the fraction `(2 N) ^ (-(r + 1))` of them, and if `T'` is not empty every spanning set of
`T` yields a spanning set of `T'` with at least `r` coordinates fewer. -/
theorem caseWild [Fintype ι] [DecidableEq ι] [Nonempty ι] (r : ℕ) (ctr : κ → ι → ℝ)
    (p : ι → ℝ) (T : Finset κ) :
    ∃ T' : Finset κ, T' ⊆ T ∧
      (T.filter fun c => Wild r ctr T p c).card ≤ (2 * Fintype.card ι) ^ (r + 1) * T'.card ∧
      (T'.Nonempty → ∀ B : Finset ι, Spans ctr T B →
        ∃ B' : Finset ι, Spans ctr T' B' ∧ B'.card + r ≤ B.card) := by
  set W := T.filter fun c => Wild r ctr T p c with hW
  have hex : ∀ c : κ, ∃ y : Fin (r + 1) → ι × Bool, c ∈ W →
      (∀ m, IsMax (ctr c) p (y m).1) ∧ (∀ m, ¬ Cst ctr T (y m).1) ∧
      (∀ m m', m ≠ m' → ¬ Rel ctr T (y m).1 (y m').1) ∧
      ∀ m, (y m).2 = decide (p (y m).1 < ctr c (y m).1) := by
    intro c
    by_cases hc : c ∈ W
    · obtain ⟨t, ht, hnr⟩ := (Finset.mem_filter.1 hc).2
      exact ⟨fun m => (t m, decide (p (t m) < ctr c (t m))), fun _ =>
        ⟨fun m => (ht m).1, fun m => (ht m).2, hnr, fun m => rfl⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hc⟩
  choose f hf using hex
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (r + 1) → ι × Bool))
    (fun y => (W.filter fun c => f c = y).card) Finset.univ_nonempty
  set T' := W.filter fun c => f c = y with hT'
  have hcount : W.card ≤ (2 * Fintype.card ι) ^ (r + 1) * T'.card := by
    have h1 : W.card = ∑ b ∈ (Finset.univ : Finset (Fin (r + 1) → ι × Bool)),
        (W.filter fun c => f c = b).card :=
      Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (f c))
    have h2 : ∑ b ∈ (Finset.univ : Finset (Fin (r + 1) → ι × Bool)),
        (W.filter fun c => f c = b).card
        ≤ (Finset.univ : Finset (Fin (r + 1) → ι × Bool)).card • T'.card :=
      Finset.sum_le_card_nsmul _ _ _ fun b hb => hy b hb
    have h3 : (Finset.univ : Finset (Fin (r + 1) → ι × Bool)).card
        = (2 * Fintype.card ι) ^ (r + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, Nat.mul_comm]
    rw [h1]
    rw [h3, smul_eq_mul] at h2
    exact h2
  have hsub : T' ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  refine ⟨T', hsub, hcount, ?_⟩
  rintro ⟨c₀, hc₀⟩ B hB
  have hc₀' := Finset.mem_filter.1 hc₀
  have h0 := hf c₀ hc₀'.1
  rw [hc₀'.2] at h0
  obtain ⟨-, hnc, hnr, -⟩ := h0
  have hl : ∀ m, Rel ctr T' (y m).1 (y 0).1 := by
    intro m
    refine Lnk.rel (p := p) ?_
    by_cases hbit : (y m).2 = (y 0).2
    · left
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      obtain ⟨hmax, -, -, hbits⟩ := hf c hc'.1
      rw [hc'.2] at hmax hbits
      have e : |ctr c (y m).1 - p (y m).1| = |ctr c (y 0).1 - p (y 0).1| :=
        le_antisymm (hmax 0 (y m).1) (hmax m (y 0).1)
      rcases abs_eq_abs.1 e with h | h
      · exact h
      · have b1 := hbits m
        rw [hbit, hbits 0] at b1
        have hiff := decide_eq_decide.1 b1
        by_cases h0 : p (y 0).1 < ctr c (y 0).1
        · have := hiff.1 h0
          linarith
        · have h1 : ¬ p (y m).1 < ctr c (y m).1 := fun h' => h0 (hiff.2 h')
          linarith [not_lt.1 h0, not_lt.1 h1]
    · right
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      obtain ⟨hmax, -, -, hbits⟩ := hf c hc'.1
      rw [hc'.2] at hmax hbits
      have e : |ctr c (y m).1 - p (y m).1| = |ctr c (y 0).1 - p (y 0).1| :=
        le_antisymm (hmax 0 (y m).1) (hmax m (y 0).1)
      rcases abs_eq_abs.1 e with h | h
      · exfalso
        apply hbit
        rw [hbits m, hbits 0]
        exact decide_eq_decide.2 ⟨fun h' => by linarith, fun h' => by linarith⟩
      · exact h
  exact spans_drop_tuple hsub (fun m => (y m).1) hnc hnr hl B hB

end TieMany

end SPLP
