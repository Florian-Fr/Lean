module

public import ColorfulBU.Basic
public import TopComb.MassPartition.HalfSpace

@[expose] public section

/-!
# Ham sandwich and equal half-space differences

Theorem 5.1 of arXiv:2309.14539 is the ham sandwich theorem for probability measures
that vanish on affine hyperplanes. Theorem 5.3 gives equal half-space differences for
`d + 1` finite measures on `ℝᵈ`, with the poles included among the oriented parameters.
For bounded supports, a pole can be replaced by a sufficiently distant affine hyperplane;
unequal total masses also exclude the poles.
-/

noncomputable section

open Set MeasureTheory TopComb TopComb.Examples TopComb.MassPartition

namespace ColorfulBU

/-- The centered mass of the positive half-space. -/
def centeredMass {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  μ.real (upperHalf z b) - μ.real univ / 2

/-- Theorem 5.1 of arXiv:2309.14539: `d` probability measures on `ℝᵈ`, vanishing on
hyperplanes, have an affine hyperplane bisecting them. -/
theorem theorem_5_1 {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i)) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = 1 / 2 ∧
        (μ i).real (lowerHalf z b) = 1 / 2 := by
  let f : C(Sphere d, Fin d → ℝ) :=
    ⟨fun u i => halfDiff (μ i) (sphereNormal u) (sphereOffset u),
      continuous_pi fun i => continuous_halfDiff (hμ i)⟩
  obtain ⟨u, hu⟩ := theorem_2_1_a f (fun u => by ext i; simp [f])
  have hzero : ∀ i, halfDiff (μ i) (sphereNormal u) (sphereOffset u) = 0 :=
    fun i => congrFun hu i
  have hz : sphereNormal u ≠ 0 := by
    intro hz
    have hb := sphereOffset_ne_zero_of_sphereNormal_eq_zero hz
    have hi := hzero ⟨0, hd⟩
    rw [hz] at hi
    rcases hb.lt_or_gt with hb | hb
    · rw [halfDiff_zero_of_neg _ hb, probReal_univ] at hi
      norm_num at hi
    · rw [halfDiff_zero_of_pos _ hb, probReal_univ] at hi
      norm_num at hi
  refine ⟨sphereNormal u, hz, sphereOffset u, fun i => ?_⟩
  have hsum := measure_upperHalf_add_lowerHalf (hμ i) (b := sphereOffset u) (Or.inl hz)
  rw [probReal_univ] at hsum
  have hi := hzero i
  dsimp [halfDiff] at hi
  constructor <;> linarith

/-- Theorem 5.3 of arXiv:2309.14539, with oriented sphere parameters including the two
poles: the `d + 1` half-space differences have a common value. -/
theorem theorem_5_3 {d : ℕ}
    (μ : Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i)) :
    ∃ u : Sphere d, ∀ i j,
      halfDiff (μ i) (sphereNormal u) (sphereOffset u) =
        halfDiff (μ j) (sphereNormal u) (sphereOffset u) := by
  let f : C(Sphere d, Fin (d + 1) → ℝ) :=
    ⟨fun u i => halfDiff (μ i) (sphereNormal u) (sphereOffset u),
      continuous_pi fun i => continuous_halfDiff (hμ i)⟩
  exact theorem_2_1_c f (fun u => by ext i; simp [f])

/-- Theorem 5.3 of arXiv:2309.14539 for boundedly supported measures, with an affine
hyperplane whose normal is nonzero. -/
theorem theorem_5_3_of_bounded {d : ℕ} (hd : 0 < d)
    (μ : Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i j, halfDiff (μ i) z b = halfDiff (μ j) z b := by
  obtain ⟨u, hu⟩ := theorem_5_3 μ hμ
  obtain ⟨z, hz, b, hb⟩ := exists_hyperplane_ae_eq hd hbounded u
  refine ⟨z, hz, b, fun i j => ?_⟩
  unfold halfDiff
  rw [measureReal_congr (hb i).1, measureReal_congr (hb i).2,
    measureReal_congr (hb j).1, measureReal_congr (hb j).2]
  exact hu i j

/-- Theorem 5.3 of arXiv:2309.14539 with unequal total masses: equal differences cannot
occur at either pole, so the sphere parameter represents an affine hyperplane. -/
theorem theorem_5_3_of_unequal_totals {d : ℕ}
    (μ : Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (htotal : ∃ i j, (μ i).real univ ≠ (μ j).real univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i j, halfDiff (μ i) z b = halfDiff (μ j) z b := by
  obtain ⟨u, hu⟩ := theorem_5_3 μ hμ
  have hz : sphereNormal u ≠ 0 := by
    intro hz
    obtain ⟨i, j, hij⟩ := htotal
    have h := hu i j
    rw [hz] at h
    rcases (sphereOffset_ne_zero_of_sphereNormal_eq_zero hz).lt_or_gt with hb | hb
    · rw [halfDiff_zero_of_neg _ hb, halfDiff_zero_of_neg _ hb] at h
      exact hij h
    · rw [halfDiff_zero_of_pos _ hb, halfDiff_zero_of_pos _ hb] at h
      exact hij (neg_injective h)
  exact ⟨sphereNormal u, hz, sphereOffset u, hu⟩

end ColorfulBU
