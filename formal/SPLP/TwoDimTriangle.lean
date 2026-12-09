import Mathlib
import SPLP.TwoDimCorner

/-!
# Two coordinates: the recursive strategy for every range

Two coordinates, integer demands at most `R`. `SPLP/TwoDimUniform.lean` proves, by an induction
over regions of centres, that `2i + 2` queries are not enough when `⌊(5·2^i + 5)/3⌋ ≤ 2R` and
that `2i + 3` are not enough when `⌊(7·2^i + 5)/3⌋ ≤ 2R`. Here the matching strategies are
built by the dual induction, with the steps of `SPLP/TwoDimCorner.lean`.

Numbers: `jac j` (`TwoDimSplit.jac`: `0, 1, 1, 3, 5, 11, …`), `kap j = ⌊(2^j - 1)/3⌋`
(`0, 0, 1, 2, 5, 10, …`), `wid j = 2^j - jac j` (`1, 1, 3, 5, 11, …`),
`TB i = 2^(i+1) + kap i` (`2, 4, 9, 18, 37, …`) and `TA i = 2^i + kap i + jac i`
(`1, 3, 6, 13, 26, …`).

* `lev_all`: for every `j`, a corner with `2R - 1 - s₁ - d₁ ≤ TA j` is refuted in `2j` queries
  and one with `≤ TB j` in `2j + 1` (`TriOK`); a strip of width `2^(j+1) - jac j` under the
  diagonal with `2R - 1 - s₁ - d₁ ≤ 2^h + kap j`, `h ≥ j`, in `j + h` queries (`BoxOK`).
* `tr_ok`: a strip of width `wid (m + 2)` with `2R - 1 - s₁ - d₁ ≤ 2^h + kap (m + 2)`,
  `h ≥ m`, in `m + h + 1` queries.
* `ds_all`, `hd_all`: the strips across the axis and the half planes.
* `ref_odd`, `ref_even`: **if `2R - 1 ≤ TB i`, some tree of height at most `2i + 3` refutes
  every infeasible hypothesis with demands at most `R`; if `2R - 1 ≤ TA (i + 1)`, some tree of
  height at most `2i + 4` does.**

The order of the induction: a corner of the second kind for `j` is cut into a corner of the
first kind for `j` and a strip of width `wid j`; a corner of the first kind for `j + 1` into a
corner of the second kind for `j` and a rectangle; a strip of width `wid (j + 2)` into a
rectangle, a strip of width `2^(j+1) - jac j` and, when its height has come down to `2^j`, a
corner of the second kind for `j`; a strip of width `2^(j+1) - jac j` into a strip of width
`wid j`, a rectangle and, at height `2^j`, a corner of the first kind for `j`.
-/

namespace SPLP

namespace TwoDim

open TwoDimSplit (jac jac_three jac_succ jac_nonneg)

variable {R : ℤ}

/-- `kap j = ⌊(2^j - 1)/3⌋`: `0, 0, 1, 2, 5, 10, 21, …`. -/
def kap (j : ℕ) : ℤ := (2 ^ j - 1) / 3

/-- `wid j = 2^j - jac j`: `1, 1, 3, 5, 11, 21, …`. -/
def wid (j : ℕ) : ℤ := 2 ^ j - jac j

/-- `TB i = 2^(i+1) + kap i`: `2, 4, 9, 18, 37, 74, …`. -/
def TB (i : ℕ) : ℤ := 2 ^ (i + 1) + kap i

/-- `TA i = 2^i + kap i + jac i`: `1, 3, 6, 13, 26, 53, …`. -/
def TA (i : ℕ) : ℤ := 2 ^ i + kap i + jac i

/-- The facts about powers of two and the numbers `jac` that the arithmetic below uses. -/
theorem pow_facts (m : ℕ) :
    (0 : ℤ) < 2 ^ m ∧ (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m ∧ (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m ∧
      (2 : ℤ) ^ (m + 3) = 8 * 2 ^ m ∧ (3 * jac m = 2 ^ m - 1 ∨ 3 * jac m = 2 ^ m + 1) ∧
      jac (m + 1) = 2 ^ m - jac m ∧ jac (m + 2) = 2 ^ m + jac m ∧
      jac (m + 3) = 3 * 2 ^ m - jac m := by
  have e1 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have e2 : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by ring
  have ej1 : jac (m + 1) = 2 ^ m - jac m := jac_succ m
  have ej2 : jac (m + 2) = 2 ^ m + jac m := by rw [jac_succ, ej1]; omega
  have ej3 : jac (m + 3) = 3 * 2 ^ m - jac m := by rw [jac_succ, ej2]; omega
  exact ⟨by positivity, e1, e2, by ring, jac_three m, ej1, ej2, ej3⟩

/-! ### Strips of width `2` -/

/-- The strip of width `2` with `2R - 1 - s₁ - d₁ ≤ 2^h`, in `h` queries. -/
theorem box_zero : ∀ h : ℕ, BoxOK R h (2 ^ h) 2 (2 ^ h)
  | 0 => by
    intro F s₁ d₁ δ₁ δ₂ σ₁ h1 h2 h3 h4 h5 h6
    have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
    exfalso
    omega
  | 1 => by
    have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
    exact box_zero_one.mono le_rfl (by omega) rfl (by omega)
  | h + 2 => by
    have ih := box_zero (h + 1)
    obtain ⟨hP, e1, e2, -, -, -, -, -⟩ := pow_facts h
    have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
    have hR : SideOK R (h + 1) (2 ^ (h + 2)) 1 (2 ^ (h + 1)) :=
      side_gap (h + 1) le_rfl (by omega)
    have hL : LeftOK R (h + 1) (2 ^ (h + 2) - 1) (2 - 1) (2 ^ (h + 2)) (2 ^ (h + 1)) :=
      (left_gap (h + 1) (T := 2 ^ (h + 2) - 1) (H := 2 ^ (h + 2)) (by omega) le_rfl).mono le_rfl
        le_rfl (by norm_num) le_rfl rfl
    have hD : BoxOK R (h + 1) (2 ^ (h + 2) - 2 ^ (h + 1)) 2 (2 ^ (h + 1)) :=
      ih.mono le_rfl (by omega) rfl le_rfl
    exact box_step (h + 1) 0 (by omega) le_rfl (by norm_num) (by omega) (by omega) (by omega)
      (by omega) hR hL hD

/-! ### The levels -/

/-- Level `j`: the two corners and the strips of width `2^(j+1) - jac j`. -/
def Lev (R : ℤ) (j : ℕ) : Prop :=
  TriOK R (2 * j) (TA j) ∧ TriOK R (2 * j + 1) (TB j) ∧
    ∀ h, j ≤ h → BoxOK R (j + h) (2 ^ h + kap j) (2 ^ (j + 1) - jac j) (2 ^ h)

/-- The strips of width `wid (m + 2)`. -/
def TrOK (R : ℤ) (m : ℕ) : Prop :=
  ∀ h, m ≤ h → BoxOK R (m + h + 1) (2 ^ h + kap (m + 2)) (wid (m + 2)) (2 ^ h)

/-- A corner of the first kind for `m + 1` from a corner of the second kind for `m`. -/
theorem triA_succ (m : ℕ) (hB : TriOK R (2 * m + 1) (TB m)) :
    TriOK R (2 * (m + 1)) (TA (m + 1)) := by
  obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts m
  have hc : TriOK R (2 * m + 1) (TA (m + 1) - 2 ^ m) :=
    hB.mono le_rfl (by simp only [TA, TB, kap]; omega)
  have hs : SideOK R (2 * m + 1) (TA (m + 1)) (2 ^ m) (2 ^ m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
      have ej0 : jac 0 = 0 := rfl
      exact (side_gap 1 (g := 2 ^ 0) (T := TA (0 + 1)) (by omega)
        (by simp only [TA, kap]; omega)).mono (by omega) le_rfl e0 rfl
    · have hb : BoxOK R (2 * m + 1) (TA (m + 1)) (2 ^ m) (2 ^ (m + 2)) :=
        (box_fast m (m + 2) hm (by omega)).mono (by omega) (by simp only [TA, kap]; omega) rfl
          le_rfl
      exact side_of_box hb (by omega) (by omega)
  exact tri_step (by omega) (by simp only [TA, kap]; omega) hc hs

/-- The strips of width `wid (m + 2)` from level `m`. -/
theorem tr_all (m : ℕ) (hB : TriOK R (2 * m + 1) (TB m))
    (hM : ∀ h, m ≤ h → BoxOK R (m + h) (2 ^ h + kap m) (2 ^ (m + 1) - jac m) (2 ^ h)) :
    TrOK R m := by
  obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts m
  intro h hmh
  induction h, hmh using Nat.le_induction with
  | base =>
    exact (box_of_tri hB).mono (by omega) (by simp only [TB, kap]; omega) rfl le_rfl
  | succ h hmh ih =>
    obtain ⟨hY, f1, f2, -, -, -, -, -⟩ := pow_facts h
    have hPY : (2 : ℤ) ^ m ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hmh
    have hR : SideOK R (m + h + 1) (2 ^ (h + 1) + kap (m + 2)) (2 ^ m) (2 ^ h) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
        exact (side_gap (h + 1) (g := 2 ^ h) (T := 2 ^ (h + 1) + kap (0 + 2)) (by omega)
          (by simp only [kap]; omega)).mono (by omega) le_rfl e0 rfl
      · have hb : BoxOK R (m + h + 1) (2 ^ (h + 1) + kap (m + 2)) (2 ^ m) (2 ^ (h + 2)) :=
          (box_fast m (h + 2) hm (by omega)).mono (by omega) (by simp only [kap]; omega) rfl
            le_rfl
        exact side_of_box hb (by omega) (by omega)
    have hL : LeftOK R (m + h + 1) (2 ^ (h + 1) + kap (m + 2) - 2 ^ m) (wid (m + 2) - 2 ^ m)
        (2 ^ (h + 1)) (2 ^ h) :=
      left_of_box ((hM (h + 1) (by omega)).mono (by omega) (by simp only [kap]; omega)
        (by simp only [wid]; omega) le_rfl) (by omega) (by simp only [kap]; omega)
    have hD : BoxOK R (m + h + 1) (2 ^ (h + 1) + kap (m + 2) - 2 ^ h) (wid (m + 2)) (2 ^ h) :=
      ih.mono le_rfl (by omega) rfl le_rfl
    exact (box_step h (m + 1) (by omega) (by omega) (by simp only [wid]; omega) (by omega)
      (by simp only [wid]; omega) (by simp only [kap]; omega) (by omega) hR hL hD).mono
      (by omega) le_rfl rfl le_rfl

/-- A corner of the second kind for `m + 1` from the corner of the first kind and, for
`m ≥ 1`, the strip of width `wid (m + 1)`. -/
theorem triB_succ (m : ℕ) (hA : TriOK R (2 * (m + 1)) (TA (m + 1)))
    (hTr : 1 ≤ m → BoxOK R (2 * (m + 1)) (TB (m + 1)) (wid (m + 1)) (2 ^ (m + 2))) :
    TriOK R (2 * (m + 1) + 1) (TB (m + 1)) := by
  obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts m
  have hc : TriOK R (2 * (m + 1)) (TB (m + 1) - wid (m + 1)) :=
    hA.mono le_rfl (by simp only [TA, TB, kap, wid]; omega)
  have hs : SideOK R (2 * (m + 1)) (TB (m + 1)) (wid (m + 1)) (wid (m + 1)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
      have ej0 : jac 0 = 0 := rfl
      have ew : wid (0 + 1) = 1 := by simp only [wid]; omega
      exact (side_gap 2 (g := wid (0 + 1)) (T := TB (0 + 1)) (by omega)
        (by simp only [TB, kap]; omega)).mono (by omega) le_rfl ew rfl
    · exact side_of_box (hTr hm) (by simp only [wid]; omega) (by simp only [wid]; omega)
  exact tri_step (by simp only [wid]; omega) (by simp only [TB, kap, wid]; omega) hc hs

/-- The strips of width `2^(j+1) - jac j` for `j ≥ 1`, from the corner of the first kind and
the strips of width `wid j`. -/
theorem box_all (j : ℕ) (hj : 1 ≤ j) (hA : TriOK R (2 * j) (TA j))
    (hS : ∀ h, j ≤ h → SideOK R (j + h) (2 ^ (h + 1) + kap j) (wid j) (2 ^ h)) :
    ∀ h, j ≤ h → BoxOK R (j + h) (2 ^ h + kap j) (2 ^ (j + 1) - jac j) (2 ^ h) := by
  obtain ⟨hP, e1, e2, e3, hjac, ej1, ej2, ej3⟩ := pow_facts j
  have hP2 : (2 : ℤ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have e11 : (2 : ℤ) ^ 1 = 2 := by norm_num
  intro h hjh
  induction h, hjh using Nat.le_induction with
  | base =>
    exact (box_of_tri hA).mono (by omega) (by simp only [TA]; omega) rfl le_rfl
  | succ h hjh ih =>
    obtain ⟨hY, f1, f2, -, -, -, -, -⟩ := pow_facts h
    have hPY : (2 : ℤ) ^ j ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hjh
    have hL : LeftOK R (j + h) (2 ^ (h + 1) + kap j - wid j) (2 ^ (j + 1) - jac j - wid j)
        (2 ^ (h + 1)) (2 ^ h) :=
      left_of_box ((box_fast j (h + 1) hj (by omega)).mono (by omega)
        (by simp only [kap, wid]; omega) (by simp only [wid]; omega) le_rfl) (by omega)
        (by simp only [kap, wid]; omega)
    have hD : BoxOK R (j + h) (2 ^ (h + 1) + kap j - 2 ^ h) (2 ^ (j + 1) - jac j) (2 ^ h) :=
      ih.mono le_rfl (by omega) rfl le_rfl
    exact (box_step h j (by omega) (by simp only [wid]; omega) (by simp only [wid]; omega)
      (by simp only [wid]; omega) (by simp only [wid]; omega) (by simp only [kap, wid]; omega)
      (by omega) (hS h hjh) hL hD).mono (by omega) le_rfl rfl le_rfl

theorem lev_zero : Lev R 0 := by
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
  have ej0 : jac 0 = 0 := rfl
  refine ⟨?_, ?_, fun h _ => ?_⟩
  · intro F s₁ d₁ δ₁ σ₁ h1 h2 h3 h4
    simp only [TA, kap] at h3 h4
    exfalso
    omega
  · exact tri_base.mono (by omega) (by simp only [TB, kap]; omega)
  · exact (box_zero h).mono (by omega) (by simp only [kap]; omega) (by omega) le_rfl

theorem lev_one (h0 : Lev R 0) : Lev R 1 := by
  have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
  have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
  have ej0 : jac 0 = 0 := rfl
  have ej1 : jac 1 = 1 := rfl
  have hA : TriOK R (2 * 1) (TA 1) := triA_succ 0 h0.2.1
  have hB : TriOK R (2 * 1 + 1) (TB 1) := triB_succ 0 hA (fun h => absurd h (by norm_num))
  refine ⟨hA, hB, box_all 1 le_rfl hA fun h _ => ?_⟩
  obtain ⟨hY, f1, -, -, -, -, -, -⟩ := pow_facts h
  exact (side_gap h (g := 2 ^ h) (T := 2 ^ (h + 1) + kap 1) le_rfl
    (by simp only [kap]; omega)).mono (by omega) le_rfl (by simp only [wid]; omega) rfl

theorem lev_add_two (m : ℕ) (h0 : Lev R m) (h1 : Lev R (m + 1)) : Lev R (m + 2) := by
  have hTr : TrOK R m := tr_all m h0.2.1 h0.2.2
  have hA : TriOK R (2 * (m + 2)) (TA (m + 2)) := triA_succ (m + 1) h1.2.1
  have hB : TriOK R (2 * (m + 2) + 1) (TB (m + 2)) :=
    triB_succ (m + 1) hA fun _ => (hTr (m + 3) (by omega)).mono (by omega) le_rfl rfl le_rfl
  refine ⟨hA, hB, box_all (m + 2) (by omega) hA fun h hh => ?_⟩
  obtain ⟨hY, f1, -, -, -, -, -, -⟩ := pow_facts h
  exact side_of_box ((hTr (h + 1) (by omega)).mono (by omega) le_rfl rfl le_rfl) (by omega)
    (by omega)

/-- **Every level.** -/
theorem lev_all : ∀ j : ℕ, Lev R j ∧ Lev R (j + 1)
  | 0 => ⟨lev_zero, lev_one lev_zero⟩
  | j + 1 => ⟨(lev_all j).2, lev_add_two j (lev_all j).1 (lev_all j).2⟩

theorem tr_ok (m : ℕ) : TrOK R m := tr_all m (lev_all m).1.2.1 (lev_all m).1.2.2

/-! ### Strips across the axis and half planes -/

/-- The strip of width `2^(j+1) - jac j` across the axis from the strip of width `wid j`. -/
theorem dm_of (j cc : ℕ) (hcc : j + 1 ≤ cc)
    (hDS : DSOK R (j + cc) (2 ^ cc + kap j) (wid j)) :
    DSOK R (j + 1 + cc) (2 ^ cc + kap j) (2 ^ (j + 1) - jac j) := by
  obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts j
  have hY : (2 : ℤ) ^ (j + 1) ≤ 2 ^ cc := pow_le_pow_right₀ (by norm_num) hcc
  have hL : DSOK R (j + cc) (2 ^ cc + kap j - wid j) (2 ^ (j + 1) - jac j - wid j) :=
    (ds_fast j cc).mono le_rfl (by simp only [kap, wid]; omega) (by simp only [wid]; omega)
  exact (ds_step (H := 2 ^ cc) (by omega) (by simp only [wid]; omega)
    (by simp only [wid]; omega) (by simp only [kap, wid]; omega) hDS hL
    ((lev_all j).1.2.2 cc (by omega))).mono (by omega) le_rfl rfl

/-- **The strips of width `wid j` across the axis**, `2R - 1 - s₁ ≤ 2^cc + kap j`, in
`j + cc` queries. -/
theorem ds_all : ∀ j cc : ℕ, j + 1 ≤ cc → DSOK R (j + cc) (2 ^ cc + kap j) (wid j)
  | 0, cc, _ => by
    have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
    have ej0 : jac 0 = 0 := rfl
    exact (ds_fast 0 cc).mono (by omega) (by simp only [kap]; omega) (by simp only [wid]; omega)
  | 1, cc, _ => by
    have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
    have e1 : (2 : ℤ) ^ 1 = 2 := by norm_num
    have ej1 : jac 1 = 1 := rfl
    exact (ds_fast 0 cc).mono (by omega) (by simp only [kap]; omega) (by simp only [wid]; omega)
  | m + 2, cc, hcc => by
    obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts m
    obtain ⟨hY, f1, -, -, -, -, -, -⟩ := pow_facts cc
    have hPY : (2 : ℤ) ^ (m + 3) ≤ 2 ^ cc := pow_le_pow_right₀ (by norm_num) hcc
    have hDM := dm_of m cc (by omega) (ds_all m cc (by omega))
    have hR : DSOK R (m + 1 + cc) (2 ^ cc + kap (m + 2)) (2 ^ m) :=
      (ds_fast m (cc + 1)).mono (by omega) (by simp only [kap]; omega) rfl
    have hL : DSOK R (m + 1 + cc) (2 ^ cc + kap (m + 2) - 2 ^ m) (wid (m + 2) - 2 ^ m) :=
      hDM.mono le_rfl (by simp only [kap]; omega) (by simp only [wid]; omega)
    exact (ds_step (H := 2 ^ cc) (by omega) (by omega) (by simp only [wid]; omega)
      (by simp only [kap]; omega) hR hL
      ((tr_ok m cc (by omega)).mono (by omega) le_rfl rfl le_rfl)).mono (by omega) le_rfl rfl

/-- **The half planes**: `2R - 1 - s₁ ≤ TA i` in `2i + 1` queries, `≤ TB i` in `2i + 2`. -/
theorem hd_all : ∀ i : ℕ, HDOK R (2 * i + 1) (TA i) ∧ HDOK R (2 * i + 2) (TB i) := by
  have step : ∀ i : ℕ, HDOK R (2 * i + 1) (TA i) → HDOK R (2 * i + 2) (TB i) := by
    intro i hA
    obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts i
    exact hd_step (w := wid i) (by simp only [wid]; omega) (by simp only [TB, kap, wid]; omega)
      (lev_all i).1.2.1 (hA.mono le_rfl (by simp only [TA, TB, kap, wid]; omega))
      ((ds_all i (i + 1) le_rfl).mono (by omega) (by simp only [TB]; omega) rfl)
  intro i
  induction i with
  | zero =>
    have e0 : (2 : ℤ) ^ 0 = 1 := by norm_num
    have ej0 : jac 0 = 0 := rfl
    have hA : HDOK R (2 * 0 + 1) (TA 0) := hd_base.mono le_rfl (by simp only [TA, kap]; omega)
    exact ⟨hA, step 0 hA⟩
  | succ i ih =>
    obtain ⟨hP, e1, e2, e3, hj, ej1, ej2, ej3⟩ := pow_facts i
    have hA : HDOK R (2 * (i + 1) + 1) (TA (i + 1)) :=
      (hd_step (w := 2 ^ i) (by omega) (by simp only [TA, kap]; omega) (lev_all (i + 1)).1.1
        (ih.2.mono (by omega) (by simp only [TA, TB, kap]; omega))
        ((ds_fast i (i + 2)).mono (by omega) (by simp only [TA, kap]; omega) rfl)).mono
        (by omega) le_rfl
    exact ⟨hA, step (i + 1) hA⟩

/-- **`2i + 3` queries when `2R - 1 ≤ 2^(i+1) + ⌊(2^i - 1)/3⌋`.** Some decision tree of height at
most `2i + 3` has no branch that agrees at every query with an infeasible full hypothesis on
two coordinates whose integer demands are at most `R`. -/
theorem ref_odd (i : ℕ) (hR : 2 * R - 1 ≤ TB i) : Ref R (2 * i + 3) (fun _ => True) :=
  diamond_ref (hd_all i).2 hR

/-- **`2i + 4` queries when `2R - 1 ≤ 3·2^i + ⌊(2^i - 1)/3⌋`** (this bound is `TA (i + 1)`). -/
theorem ref_even (i : ℕ) (hR : 2 * R - 1 ≤ TA (i + 1)) : Ref R (2 * i + 4) (fun _ => True) :=
  (diamond_ref (hd_all (i + 1)).1 hR).mono (by omega) (fun _ _ h => h)

end TwoDim

end SPLP
