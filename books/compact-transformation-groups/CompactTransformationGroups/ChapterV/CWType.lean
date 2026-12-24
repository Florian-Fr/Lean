module

public import TopComb.CompactLie.LieBridge
public import TopComb.Homotopy.ManifoldCWType
public import TopComb.Manifold.WithBoundary
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCorrespondence
public import TopComb.TransformationGroups.ComplementaryDimensionSectionExistence

/-!
# Theorem V.1.6 and Theorem V.2.1(c), (d) with the correspondence

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem V.1.6 (p. 229), the homotopy type of a manifold, and Theorem V.2.1(c), (d) (p. 230),
the orbit space and the cross section of an action with fixed point set of complementary dimension,
with the last paragraph of that theorem: the actions correspond to their orbit spaces, and `M` is
simply connected if and only if `M*` is.

Encodings. A paracompact `n`-manifold without boundary is a paracompact Hausdorff space `M` with
charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`); a paracompact manifold with boundary
of dimension `k + 1` is a paracompact Hausdorff space with `TopComb.IsManifoldWithBoundaryOfDim M
k`. Neither is assumed connected. "`M` has the homotopy type of a CW-complex" is TauCeti's class
`TauCeti.CWType M`: `M` is homotopy equivalent to a CW complex.

In Theorem V.2.1, `G` is a compact Lie group (a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space) acting continuously and locally
smoothly (`TopComb.IsLocallySmooth`) on a compact Hausdorff, second countable space `M` with charts
to `ℝⁿ`. "`M` is a cohomology `n`-sphere" is `TopComb.Cech.IsIntCohomologySphere M n`, the principal
isotropy group is `H` and `d = dim G/H` is the covering dimension of `G ⧸ H`.
"`dim M^G = n − d − 1`" is read as: some point of `M^G` has a neighbourhood in `M^G` homeomorphic to
`ℝⁿ⁻ᵈ⁻¹`, and the statements take `n − d − 1 ≥ 1`. An `(n − d)`-manifold with boundary is
`TopComb.IsManifoldWithBoundaryOfDim M* (n − d − 1)`, its boundary is
`TopComb.manifoldBoundary M* (n − d − 1)`, and "acyclic" is `TopComb.Cech.IsAcyclic`: `M*` has the
integral Čech cohomology of a point. A cross section in `M^H` for the orbit map `π`
is a continuous `s : M* → M` with `π ∘ s = id` and values in `fixedPoints H M`.

In the correspondence the orthogonal action of `G` on `Sᵈ` is a continuous homomorphism
`ρ : G → O(d + 1)` that is transitive on the unit vectors, and `m = n − d − 1 ≥ 1`. "Such an action"
is `TopComb.IsComplementaryAction ρ m M`, for a compact Hausdorff, second countable `M`: `M` is
locally homeomorphic to `ℝⁿ`, `n = m + d + 1`, and is a cohomology `n`-sphere, the action is locally
smooth, every nonfixed orbit is equivalent to `Sᵈ` with the action `ρ`, and some point of `M^G` has
a neighbourhood in `M^G` homeomorphic to `ℝᵐ`. The bijection between equivalence classes and
homeomorphism classes is stated by its three parts: `M*` is a compact acyclic `(n − d)`-manifold
with boundary; `M` and `N` are equivalent exactly when `M*` and `N*` are homeomorphic; every compact
acyclic `(n − d)`-manifold with boundary is homeomorphic to some `M*`.
-/

@[expose] public section

open MulAction TopComb

open scoped ContDiff

namespace CompactTransformationGroups

universe u

/-- **Theorem V.1.6** (p. 229), manifolds without boundary. A paracompact manifold `M` has the
homotopy type of a CW-complex. -/
theorem theorem_V_1_6 {n : ℕ} (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [ParacompactSpace M] :
    TauCeti.CWType M :=
  cwType_of_chartedSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) M

/-- **Theorem V.1.6** (p. 229), manifolds with boundary. A paracompact manifold `M` with boundary
has the homotopy type of a CW-complex. -/
theorem theorem_V_1_6_boundary {k : ℕ} (M : Type u) [TopologicalSpace M] [T2Space M]
    [ParacompactSpace M] (hM : IsManifoldWithBoundaryOfDim M k) : TauCeti.CWType M := by
  let := hM.chartedSpace
  exact cwType_of_chartedSpace (modelWithCornersEuclideanHalfSpace (k + 1)) M

section ComplementaryDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] (I : ModelWithCorners ℝ E Hm)
  {G : Type} [TopologicalSpace G] [ChartedSpace Hm G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Theorem V.2.1(c)** (p. 230). Let the compact Lie group `G` act locally smoothly on a compact
`n`-manifold `M` which is a cohomology `n`-sphere, with principal orbits of dimension
`d = dim G/H`, and suppose that `dim M^G = n − d − 1` (some point of `M^G` has a neighbourhood
in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`), where `n − d − 1 ≥ 1`. Then `M* = M/G` is an
`(n − d)`-manifold with boundary the image of `M^G`, and it is acyclic over the integers. -/
theorem theorem_V_2_1_c {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) (n - d - 1) ∧
      manifoldBoundary (orbitRel.Quotient G M) (n - d - 1) =
        Quotient.mk (orbitRel G M) '' fixedPoints G M ∧
      Cech.IsAcyclic (orbitRel.Quotient G M) := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact complementaryDimension_orbitSpace (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH hd
    hdn hx₀ hloc

include I in
/-- **Theorem V.2.1(d)** (p. 230). Let the compact Lie group `G` act locally smoothly on a compact
`n`-manifold `M` which is a cohomology `n`-sphere, with principal orbits of dimension
`d = dim G/H`, and suppose that `dim M^G = n − d − 1` (some point of `M^G` has a neighbourhood
in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`), where `n − d − 1 ≥ 1`. Then there is a cross section in
`M^H` for the orbit map `M → M*`, where `H` is a principal isotropy group. -/
theorem theorem_V_2_1_d {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ s : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (s q) = q) ∧
      ∀ q, s q ∈ fixedPoints H M := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact complementaryDimension_section (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH hd
    hdn hx₀ hloc

include I in
/-- **Theorem V.2.1, the correspondence** (p. 230). Let the orthogonal action `ρ` of the compact Lie
group `G` on `Sᵈ` be given, transitive on `Sᵈ`, and let `m = n − d − 1 ≥ 1`. The assignment
`M ↦ M* = M/G` induces a one-one correspondence between the equivalence classes of the locally
smooth actions of `G` on compact cohomology `n`-spheres `M` with nonfixed orbits equivalent to `Sᵈ`
with the action `ρ` and `dim M^G = m`, and the homeomorphism classes of the compact acyclic
`(n − d)`-manifolds with boundary: `M*` is such a manifold, two actions are equivalent if and only
if the orbit spaces are homeomorphic, and every such manifold is the orbit space of an action. -/
theorem theorem_V_2_1_correspondence {d m : ℕ} (hm : 1 ≤ m)
    {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} (hρ : Continuous ρ)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v) :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [MulAction G M] [ContinuousSMul G M], IsComplementaryAction ρ m M →
        T2Space (orbitRel.Quotient G M) ∧ CompactSpace (orbitRel.Quotient G M) ∧
          IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) m ∧
          Cech.IsAcyclic (orbitRel.Quotient G M)) ∧
    (∀ (M N : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [MulAction G M] [ContinuousSMul G M] [TopologicalSpace N] [T2Space N]
      [SecondCountableTopology N] [CompactSpace N] [MulAction G N] [ContinuousSMul G N],
      IsComplementaryAction ρ m M → IsComplementaryAction ρ m N →
        ((∃ F : M ≃ₜ N, ∀ (g : G) (x : M), F (g • x) = g • F x) ↔
          Nonempty (orbitRel.Quotient G M ≃ₜ orbitRel.Quotient G N))) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X],
      IsManifoldWithBoundaryOfDim X m → Cech.IsAcyclic X →
        ∃ (M : Type) (_ : TopologicalSpace M) (_ : MulAction G M), T2Space M ∧
          SecondCountableTopology M ∧ CompactSpace M ∧ ContinuousSMul G M ∧
          IsComplementaryAction ρ m M ∧ Nonempty (orbitRel.Quotient G M ≃ₜ X) := by
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hm' : m ≠ 0 := by omega
  refine ⟨fun M => ?_, fun M N => ?_, fun X => ?_⟩
  · intro _ _ _ _ _ _ h
    exact ⟨t2Space_orbitRel_quotient, inferInstanceAs (CompactSpace (Quotient _)),
      (h.isManifoldWithBoundaryOfDim_and_boundary hG hm').1, h.isAcyclic_quotient hG hm'⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h h'
    exact h.exists_equivariant_homeomorph_iff hG hm' h'
  · intro _ _ _ hX hXa
    exact exists_isComplementaryAction hG hρ hρt hX hXa

include I in
/-- **Theorem V.2.1, the actions of the correspondence** (p. 230). Under the hypotheses of Theorem
V.2.1 there is a continuous homomorphism `ρ : G → O(d + 1)`, transitive on `Sᵈ`, such that `M` is
one of the actions in `theorem_V_2_1_correspondence` for `ρ` and `m = n − d − 1`. -/
theorem theorem_V_2_1_isComplementaryAction {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      (∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
        ∃ g, orthogonalOp ρ g u = v) ∧ IsComplementaryAction ρ (n - d - 1) M := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  obtain ⟨ρ, hρ, h⟩ := isComplementaryAction_of_complementaryDimension
    (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH hd hdn hx₀ hloc
  exact ⟨ρ, hρ, fun _ _ => h.exists_orthogonalOp_eq, h⟩

include I in
/-- **Theorem V.2.1, simple connectivity** (p. 230). Let the compact Lie group `G` act locally
smoothly on a compact `n`-manifold `M` which is a cohomology `n`-sphere, with principal orbits of
dimension `d = dim G/H`, and suppose that `dim M^G = n − d − 1` (some point of `M^G` has a
neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`), where `n − d − 1 ≥ 1`. Then `M` is simply
connected if and only if `M* = M/G` is simply connected, and then `M*` is contractible. -/
theorem theorem_V_2_1_simplyConnected {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1)) :
    (SimplyConnectedSpace M ↔ SimplyConnectedSpace (orbitRel.Quotient G M)) ∧
      (SimplyConnectedSpace (orbitRel.Quotient G M) →
        ContractibleSpace (orbitRel.Quotient G M)) := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact complementaryDimension_simplyConnected (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hH
    hd hdn hx₀ hloc

end ComplementaryDimension

end CompactTransformationGroups
