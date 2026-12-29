module

public import TopComb.WheelPartitions.Bisectors

/-!
# Monotonicity under rotation of a bisector

On the positive side of a fixed line, the joint mass decreases as a
second bisector turns. The comparison uses inclusion either on that
side or on the opposite side, according to the offsets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace Topology

namespace TopComb.WheelPartitions.Cobweb

/-- The second bisector in relative coordinates. -/
def other (l : Cut) (z : Angle × ℝ) : Cut := (turn l.1 z.1,z.2)

theorem continuous_other : Continuous (fun p : Cut × Angle × ℝ => other p.1 p.2) :=
  (continuous_turn.comp (show Continuous (fun p : Cut × Angle × ℝ => (p.1.1,p.2.1))
    by fun_prop)).prodMk (by fun_prop)

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {l : Cut}

theorem common_normal (hμ : μ ≪ volume) (l : Cut) {n : Normal} {b d : ℝ}
    (hb : (n,b) ∈ bis μ) (hd : (n,d) ∈ bis μ) :
    joint μ l (n,b) = joint μ l (n,d) := by
  have h (k : Cut) (x y : ℝ) (hxy : x ≤ y) : joint μ k (n,y) ≤ joint μ k (n,x) :=
    measureReal_mono fun _ hp => ⟨hp.1,hxy.trans hp.2⟩
  have s := joint_sum hμ hb l
  have t := joint_sum hμ hd l
  rcases le_total b d with hbd | hbd
  · linarith [h l _ _ hbd, h (revCut l) _ _ hbd]
  · linarith [h l _ _ hbd, h (revCut l) _ _ hbd]

omit [IsProbabilityMeasure μ] in
theorem at_start (hl : l ∈ bis μ) : joint μ l (other l (start,l.2)) = 1/2 := by
  rw [show other l (start,l.2) = l from Prod.ext (Subtype.ext (turn_start _)) rfl,
    joint, inter_self]
  exact hl

theorem at_finish (hμ : μ ≪ volume) (l : Cut) :
    joint μ l (other l (finish,-l.2)) = 0 := by
  rw [show other l (finish,-l.2) = revCut l from Prod.ext (Subtype.ext (turn_finish _)) rfl]
  have h := split_mass hμ (measurable_above l) l
  rw [inter_self] at h
  unfold joint
  linarith

theorem joint_decreasing (hμ : μ ≪ volume) (hl : l ∈ bis μ) {c e : Angle} {b d : ℝ}
    (hc : other l (c,b) ∈ bis μ) (he : other l (e,d) ∈ bis μ) (hle : c ≤ e) :
    joint μ l (other l (e,d)) ≤ joint μ l (other l (c,b)) := by
  rcases lt_or_eq_of_le hle with h | rfl
  case inr => exact (common_normal hμ l he hc).le
  change c.val < e.val at h
  rcases c.property.1.eq_or_lt with hz | hz
  · have hn : turn l.1 c = l.1 := by

      rw [show c = start from Subtype.ext hz.symm]
      exact Subtype.ext (turn_start _)
    unfold other at hc ⊢
    rw [hn] at hc ⊢
    rw [common_normal hμ l hc (show (l.1,l.2) ∈ bis μ from hl), Prod.mk.eta,
      joint, joint, inter_self]
    exact measureReal_mono inter_subset_left
  rcases e.property.2.eq_or_lt with ht | ht
  · have hn : turn l.1 e = (revCut l).1 := by
      rw [show e = finish from Subtype.ext ht]
      exact Subtype.ext (turn_finish _)
    unfold other at he ⊢
    rw [hn] at he ⊢
    rw [common_normal hμ l he (show ((revCut l).1,(revCut l).2) ∈ bis μ from rev_bis hμ hl),
      Prod.mk.eta, ← show other l (finish,-l.2) = revCut l from
        Prod.ext (Subtype.ext (turn_finish _)) rfl, at_finish hμ l]
    exact measureReal_nonneg
  have sc := sin_pos_of_pos_of_lt_pi hz (h.trans ht)
  have se := sin_pos_of_pos_of_lt_pi (hz.trans h) ht
  have sd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.le)
    ((sub_le_self e.val hz.le).trans ht.le)
  rcases le_total (sin e.val * b - sin c.val * d) (sin (e.val - c.val) * l.2) with hk | hk
  · refine measureReal_mono ?_
    rintro p ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    change d ≤ ⟪(turn l.1 e).val,p⟫ at hm
    change b ≤ ⟪(turn l.1 c).val,p⟫
    apply le_of_mul_le_mul_left _ se
    linarith only [hk, compare_turn l.1 (c := c) (e := e) p, mul_le_mul_of_nonneg_left hm sc.le,
      mul_le_mul_of_nonneg_left (show l.2 ≤ ⟪l.1.val,p⟫ from hp) sd]
  · have hi : joint μ (revCut l) (other l (c,b)) ≤ joint μ (revCut l) (other l (e,d)) := by
      refine measureReal_mono ?_
      rintro p ⟨hp,hm⟩
      refine ⟨hp, ?_⟩
      change b ≤ ⟪(turn l.1 c).val,p⟫ at hm
      change d ≤ ⟪(turn l.1 e).val,p⟫
      apply le_of_mul_le_mul_left _ sc
      linarith only [hk, compare_turn l.1 (c := c) (e := e) p, mul_le_mul_of_nonneg_left hm se.le,
        mul_le_mul_of_nonneg_left ((mem_revCut l p).mp hp) sd]
    linarith only [hi, joint_sum hμ hc l, joint_sum hμ he l]

end TopComb.WheelPartitions.Cobweb
