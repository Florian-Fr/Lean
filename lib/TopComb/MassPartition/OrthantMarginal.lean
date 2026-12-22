module

public import TopComb.MassPartition.Bisector
public import TopComb.MassPartition.Reductions

/-!
# Marginals of a hyperplane equipartition

Restrict the mass to each of the two closed half-spaces. The open orthants carry
all of each restriction. Complementing the sign vector pairs the contributions.
-/

@[expose] public section

open MeasureTheory Set TopComb.Products

namespace TopComb.MassPartition

/-- Every hyperplane of an equipartition bisects the mass. -/
theorem IsEquipartitionK.isBisector {d k : ℕ} {μ : Measure (E d)} (hμ : IsMass μ)
    {u : Fin k → E d} {a : Fin k → ℝ} (h : IsEquipartitionK μ u a) (i : Fin k) :
    IsBisector μ (u i) (a i) := by
  suffices μ (upperHalf (u i) (a i)) = μ (lowerHalf (u i) (a i)) by
    simp [IsBisector, halfDiff, measureReal_def, this]
  have side (s : Set (E d)) : ∑ β, μ (affineOrthant u a β ∩ s) = μ s := by
    simpa only [Measure.restrict_apply (measurableSet_affineOrthant _ _ _),
      Measure.restrict_apply_univ] using (hμ.restrict s).sum_measure_affineOrthant h.1 a
  rw [← side, ← side (lowerHalf (u i) (a i))]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ ?_
  intro β
  change μ (affineOrthant u a β ∩ _) = μ (affineOrthant u a (β + 1) ∩ _)
  have hp (x : E d) (hx : x ∈ affineOrthant u a β) :
      0 < walshSign (β i) * (inner ℝ x (u i) - a i) := by
    rw [real_inner_comm]
    exact hx i
  have hn (x : E d) (hx : x ∈ affineOrthant u a (β + 1)) :
      0 < -walshSign (β i) * (inner ℝ x (u i) - a i) := by
    rw [real_inner_comm, ← walshSign_add_one]
    exact hx i
  by_cases hb : β i = 0
  · have h₁ : affineOrthant u a β ⊆ upperHalf (u i) (a i) := by
      intro x hx
      have := hp x hx
      rw [hb, walshSign_zero, one_mul] at this
      exact (sub_pos.mp this).le
    have h₂ : affineOrthant u a (β + 1) ⊆ lowerHalf (u i) (a i) := by
      intro x hx
      have := hn x hx
      rw [hb, walshSign_zero, neg_one_mul] at this
      exact (sub_neg.mp (neg_pos.mp this)).le
    rw [inter_eq_self_of_subset_left h₁, inter_eq_self_of_subset_left h₂, h.2 β (β + 1)]
  · have h₁ : Disjoint (affineOrthant u a β) (upperHalf (u i) (a i)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have := hp x hx
      simp only [walshSign, ite_eq_right hb, neg_one_mul] at this
      exact (not_le.mpr (sub_neg.mp (neg_pos.mp this))) hx'
    have h₂ : Disjoint (affineOrthant u a (β + 1)) (lowerHalf (u i) (a i)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have := hn x hx
      simp only [walshSign, ite_eq_right hb, neg_neg, one_mul] at this
      exact (not_le.mpr (sub_pos.mp this)) hx'
    rw [disjoint_iff_inter_eq_empty.mp h₁, disjoint_iff_inter_eq_empty.mp h₂]

end TopComb.MassPartition
