module

public import TopComb.GCW.OrbitComparison
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Topology.Algebra.Group.Connected
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Component group comparison for equivariant cellular cohomology

The projection onto N-orbits induces an isomorphism of complexes of G/N-modules
for an open path-connected normal subgroup. In particular, for a compact locally
path-connected group this applies to the identity component. Equivariant
cohomology agrees with that of the quotient complex with the same coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

attribute [local instance] OrbitProjection.continuousSMul

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (N : Subgroup G) [N.Normal]
  [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  [T2Space (MulAction.orbitRel.Quotient N X)] (R : Type) [CommRing R]

/-- The projection on the n-th relative homology as an isomorphism
of representations of the quotient group. -/
def componentIso (n : ℕ) :
    (K.componentChains R N).X n ≅ ((K.orbitComplex N).cellularChains R).X n := by
  let := (K.orbitComplex N).toRelCWComplex
  have := K.componentMap_isIso N R n
  refine Rep.mkIso (Representation.Equiv.mk (ρ := K.componentAction R N n)
    (σ := (((K.orbitComplex N).cellularChains R).X n).ρ)
    (asIso (K.componentMap N R n)).toLinearEquiv ?_)
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg ModuleCat.Hom.hom (K.componentMap_shift N R n g)

theorem componentIso_hom (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    (K.componentIso N R n).hom.hom.toLinearMap = (K.componentMap N R n).hom := rfl

theorem componentIso_d (j : ℕ) :
    (K.componentIso N R (j + 1)).hom ≫ ((K.orbitComplex N).cellularChains R).d (j + 1) j =
      (K.componentChains R N).d (j + 1) j ≫ (K.componentIso N R j).hom := by
  let := (K.orbitComplex N).toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, K.componentIso_hom N R (j + 1),
    K.componentIso_hom N R j, (K.orbitComplex N).cellularChains_d_hom, K.componentChains_d_eq]
  exact congrArg ModuleCat.Hom.hom (K.componentMap_boundary N R j)

/-- **II(3.4), chains.** The projection is a chain isomorphism. -/
def componentChainsIso :
    K.componentChains R N ≅ (K.orbitComplex N).cellularChains R :=
  HomologicalComplex.Hom.isoOfComponents (K.componentIso N R) fun i j h ↦ by
    obtain rfl : i = j + 1 := h.symm
    exact K.componentIso_d N R j

theorem componentChainsIso_hom (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    ((K.componentChainsIso N R).hom.f n).hom.toLinearMap =
      (TopPair.singularHomologyMap (K.componentProjection N n) (ModuleCat.of R R) n).hom := rfl

variable (M : Rep R (G ⧸ N))

/-- **II(3.4), cochains.** Pullback along the orbit projection. -/
def componentCochainsIso :
    (K.orbitComplex N).cellularCochains R M ≅ K.componentCochains R N M :=
  (TauCeti.ChainComplex.linearYonedaFunctor R M).mapIso (K.componentChainsIso N R).op

theorem componentCochainsIso_apply (n : ℕ) (f : ((K.orbitComplex N).cellularChains R).X n ⟶ M) :
    (K.componentCochainsIso N R M).hom.f n f = (K.componentChainsIso N R).hom.f n ≫ f :=
  rfl

/-- **II(3.4).** An open path-connected normal subgroup can be divided out
without changing equivariant cellular cohomology. -/
def componentCohomologyIso (n : ℕ) :
    K.componentCohomology R N M n ≅ (K.orbitComplex N).cellularCohomology R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (K.componentCochainsIso N R M).symm

theorem componentCohomologyIso_inv (n : ℕ) :
    (K.componentCohomologyIso N R M n).inv =
      HomologicalComplex.homologyMap (K.componentCochainsIso N R M).hom n := rfl

end RelGCWComplex

namespace OrbitProjection

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G]

theorem discrete_components : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
  QuotientGroup.discreteTopology isOpen_connectedComponent

theorem pathConnected_component : PathConnectedSpace (Subgroup.connectedComponentOfOne G) :=
  isPathConnected_iff_pathConnectedSpace.1
    (isOpen_connectedComponent.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)

omit [LocallyPathConnectedSpace G] in
theorem compact_component [CompactSpace G] : CompactSpace (Subgroup.connectedComponentOfOne G) :=
  isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact

variable {G}

omit [LocallyPathConnectedSpace G] in
theorem t2_orbits [CompactSpace G] {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] :
    T2Space (MulAction.orbitRel.Quotient (Subgroup.connectedComponentOfOne G) X) := by
  have := compact_component G
  exact TopComb.t2Space_orbitRel_quotient

end OrbitProjection

end TopComb
