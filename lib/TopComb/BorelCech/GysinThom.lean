module

public import TopComb.BorelCech.GysinCover
public import TopComb.BorelCech.GysinProducts

/-!
# The Euler class of a free action with finitely many slices

Let `G` be a compact path connected group with a Thom class of even degree `d`
(`Cech.EvenThom.IsThomGroup`; for the circle `d = 2`, for the unit quaternions `d = 4`), and let `P`
be a paracompact Hausdorff `G`-space with a finite slice covering (`BorelCech.HasSliceCover`), with
orbit space `B`. The mapping cylinder of the orbit map has a unique class with the given
restrictions to the cones over the orbits, the **Thom class** (`BorelCech.sliceThomClass`). It has
the Thom property for every closed subset of `B` (`BorelCech.isThom_sliceThomClass`), so that the
Gysin sequence of `BorelCech/GysinFree.lean` applies, and it is natural for equivariant maps
(`BorelCech.cohomologyMap_sliceThomClass`). Its Euler class is `BorelCech.sliceEuler`. No condition
is imposed on the covering dimension of `B`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech
  TopComb.Cech.EvenThom

universe u v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d} (hT : IsThomGroup G V)
  {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] [T2Space P]
  [ParacompactSpace P] (h : HasSliceCover G P)

include hT h in
theorem exists_sliceThomClass :
    ∃ u : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
      (Smith.fieldCoeff.{v, u} R) d,
        IsBundleClass V (isFibreBundle_coneMap (G := G) (P := P)) u := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := h.exists_trivializations
  exact exists_isBundleClass _ hF hcov hsec hT.isThomFibre (isFibreInvariant_coneMap V P)

/-- **The Thom class of an action with a finite slice covering.** -/
def sliceThomClass : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
    (Smith.fieldCoeff.{v, u} R) d :=
  (exists_sliceThomClass hT h).choose

theorem isBundleClass_sliceThomClass :
    IsBundleClass V (isFibreBundle_coneMap (G := G) (P := P)) (sliceThomClass hT h) :=
  (exists_sliceThomClass hT h).choose_spec

/-- **The Thom isomorphism of an action with a finite slice covering**: for every closed `K ⊆ B` the
maps `Ȟⁱ(B, K; M) → Ȟᵈ⁺ⁱ(M_π, P ∪ M_π|K; M)`, `a ↦ u ∪ p^*a`, are bijective, and the groups of
`(M_π, P ∪ M_π|K)` of degrees `< d` vanish. -/
theorem isThom_sliceThomClass {K : Set (orbitRel.Quotient G P)} (hK : IsClosed K) :
    EvenThom.IsThom (proj (orbitMk G P)).continuous (sliceThomClass hT h) K := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := h.exists_trivializations
  exact (isBundleClass_sliceThomClass hT h).isThom _ hT.even hT.pos hF hcov hsec
    hT.isThomFibre hK

variable {P' : Type u} [TopologicalSpace P'] [MulAction G P'] [ContinuousSMul G P'] [T2Space P']
  [ParacompactSpace P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x) (h' : HasSliceCover G P')

/-- **Naturality of the Thom class** for equivariant maps. -/
theorem cohomologyMap_sliceThomClass :
    (cohomologyMap .rel _ d (orbitCylMap hf hfe).continuous (punit_equivariant _)
      (orbitCylMap_preimage_bottom hf hfe).ge).hom (sliceThomClass hT h) =
      sliceThomClass hT h' := by
  have : T2Space (orbitRel.Quotient G P') := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P') := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := h'.exists_trivializations
  refine (isBundleClass_sliceThomClass hT h').unique _ hT.even hT.pos hF hcov hsec
    (fun x => ?_) hT.isThomFibre
  refine (cohomologyMap_cohomologyMap_apply _ d
    (isFibreBundle_coneMap.continuous_fibreMap x) (orbitCylMap hf hfe).continuous
    (isFibreBundle_coneMap.continuous_fibreMap (f x)) (fun y => ?_)
    (isFibreBundle_coneMap.fibreMap_subset x) (orbitCylMap_preimage_bottom hf hfe).ge
    (isFibreBundle_coneMap.fibreMap_subset (f x)) _).trans
    (isBundleClass_sliceThomClass hT h (f x))
  obtain ⟨_, z⟩ := y
  obtain ⟨q, rfl⟩ := EvenThom.exists_mkCyl_eq z
  change orbitCylMap hf hfe (coneMap x _) = coneMap (f x) _
  rw [coneMap_mkCyl, orbitCylMap_mkCyl, coneMap_mkCyl, hfe]

/-- **The Euler class** `e ∈ Ȟᵈ(P/G; R)` of an action with a finite slice covering. -/
def sliceEuler :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) ∅ (Smith.fieldCoeff.{v, u} R) d :=
  FreeGysin.euler (sliceThomClass hT h)

/-- **Naturality of the Euler class** for equivariant maps. -/
theorem cohomologyMap_sliceEuler :
    (cohomologyMap .rel _ d (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
      (empty_subset _)).hom (sliceEuler hT h) = sliceEuler hT h' :=
  FreeGysin.cohomologyMap_euler hf hfe (cohomologyMap_sliceThomClass hT h hf hfe h')

end TopComb.BorelCech
