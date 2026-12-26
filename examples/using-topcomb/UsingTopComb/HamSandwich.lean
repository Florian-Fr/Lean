import TopComb.MassPartition.HamSandwich

/-!
# The ham sandwich theorem

`TopComb.MassPartition.exists_hyperplane_bisecting`: finite Borel measures `μ₁, …, μ_d` on `ℝ^d` for
which every affine hyperplane is null are bisected by one affine hyperplane; the variant used here
asks for absolute continuity instead. Partitions by several hyperplanes are in
`TopComb.MassPartition.Masses` (`MassEquipartPropK j k d`).
-/

open MeasureTheory TopComb.MassPartition

/-- Bread, ham and cheese are bisected by one plane. -/
example (μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin 3))) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      μ i {y | a < inner ℝ u y} = μ i Set.univ / 2 ∧
        μ i {y | inner ℝ u y < a} = μ i Set.univ / 2 :=
  exists_hyperplane_bisecting_of_absolutelyContinuous (by norm_num) μ hμ
