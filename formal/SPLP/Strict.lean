import SPLP.Defs

/-!
# Consistency with labels constrained only at positive surplus

`Hyp.ConsistentAt` follows the preprint's Theorem 2: a slot of maximum surplus must carry its
own sign as label whenever that maximum is nonnegative. At a point where the maximum surplus
is exactly zero the demands are already met, and the convention then still constrains the
label. One consequence: a hypothesis that pins a coordinate (two demands on it that sum to
zero) is consistent with no label at any point that meets its demands.

`Hyp.ConsistentAtPos` is the weaker requirement that constrains the label only when the
maximum surplus is positive, that is, only while some demand is unmet. Every hypothesis
consistent in the sense of `Hyp.ConsistentAt` is consistent in this sense
(`Hyp.ConsistentAt.pos`), so a theorem assuming `ConsistentAtPos` covers more hypotheses.
-/

namespace SPLP

variable {ι V : Type*}

/-- The hypothesis agrees with the label vector `z` returned at the query `x`, where only a
positive maximum surplus constrains the label: every slot of maximum surplus, when that
maximum is positive, carries its own sign as label. -/
def Hyp.ConsistentAtPos (val : V → ℝ) (H : Hyp ι V) (x : ι → ℝ) (z : ι → Bool) : Prop :=
  ∀ s ∈ H.S, (∀ u ∈ H.S, H.surplus val x u ≤ H.surplus val x s) →
    0 < H.surplus val x s → z s.1 = s.2

/-- The preprint's convention implies the weaker one. -/
theorem Hyp.ConsistentAt.pos {val : V → ℝ} {H : Hyp ι V} {x : ι → ℝ} {z : ι → Bool}
    (h : H.ConsistentAt val x z) : H.ConsistentAtPos val x z :=
  fun s hs hmax hpos => h s hs hmax hpos.le

/-- At a point that meets every demand, the weaker convention constrains nothing. -/
theorem Hyp.consistentAtPos_of_met {val : V → ℝ} {H : Hyp ι V} {x : ι → ℝ}
    (hmet : ∀ s ∈ H.S, H.surplus val x s ≤ 0) (z : ι → Bool) : H.ConsistentAtPos val x z :=
  fun s hs _ hpos => absurd (hmet s hs) (not_le.2 hpos)

end SPLP
