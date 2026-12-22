module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ComplementaryDimensionSphere

/-!
# Theorem V.2.1

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem V.2.1 (p. 230), the case of fixed point sets of complementary dimension.

Encodings. `G` is a compact Lie group (a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`) acting continuously and locally smoothly
(`TopComb.IsLocallySmooth`) on a compact `n`-manifold `M`: a compact Hausdorff, second countable
space with charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`). "`M` is a cohomology
`n`-sphere" is `TopComb.Cech.IsIntCohomologySphere M n` (integral Čech cohomology, as in
Chapter IV), and "`M^G` is an integral homology `(n − d − 1)`-sphere" is
`TopComb.Cech.IsIntCohomologySphere (fixedPoints G M) (n - d - 1)`. The principal isotropy group
is `H` (`TopComb.IsPrincipalIsotropy G M H`) and `d = dim G/H` is the covering dimension of
`G ⧸ H`. "`dim M^G = n − d − 1`" is read as: some point of `M^G` has a neighbourhood in `M^G`
homeomorphic to `ℝⁿ⁻ᵈ⁻¹` (`TopComb.IsLocallyEuclideanAt`), and the statements take
`n − d − 1 ≥ 1`. "Equivalent to `Sᵈ` with an orthogonal `G`-action" is: for one continuous
homomorphism `ρ : G → O(d + 1)` (acting on `ℝᵈ⁺¹` by `TopComb.orthogonalOp ρ`), each orbit
`G(x)` that is not fixed has a homeomorphism `e` onto the unit sphere `Sᵈ ⊆ ℝᵈ⁺¹` with
`e(g y) = ρ(g) e(y)`.
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff

namespace CompactTransformationGroups

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] (I : ModelWithCorners ℝ E Hm)
  {G : Type u} [TopologicalSpace G] [ChartedSpace Hm G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Theorem V.2.1(a)** (p. 230). Let the compact Lie group `G` act locally smoothly on a compact
`n`-manifold `M` which is a cohomology `n`-sphere, with principal orbits of dimension
`d = dim G/H`, and suppose that `dim M^G = n − d − 1` (some point of `M^G` has a neighbourhood
in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`), where `n − d − 1 ≥ 1`. Then all nonfixed orbits are principal
and are equivalent to `Sᵈ` with an orthogonal `G`-action. -/
theorem theorem_V_2_1_a {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      ∀ x : M, x ∉ fixedPoints G M → IsPrincipalOrbit G x ∧
        ∃ e : orbit G x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∀ (g : G) (y : orbit G x),
            (e (g • y) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e y) := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact complementaryDimension_orbit (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH hd hdn
    hx₀ hloc

include I in
/-- **Theorem V.2.1(b)** (p. 230). Let the compact Lie group `G` act locally smoothly on a compact
`n`-manifold `M` which is a cohomology `n`-sphere, with principal orbits of dimension
`d = dim G/H`, and suppose that `dim M^G = n − d − 1` (some point of `M^G` has a neighbourhood
in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`), where `n − d − 1 ≥ 1`. Then `M^G` is an integral
cohomology `(n − d − 1)`-sphere. -/
theorem theorem_V_2_1_b {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    Cech.IsIntCohomologySphere (fixedPoints G M) (n - d - 1) := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact complementaryDimension_sphere (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH hd hdn
    hx₀ hloc

end CompactTransformationGroups
