module

public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TopComb.Connectivity.Bridge
public import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitCells
public import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitSimplyConnected

/-!
# Contractibility of orbit spaces of finite groups

Let a finite group `G` act on a contractible space `X` which is a finite-dimensional `G`-complex.
Then `X/G` is contractible (`RelGCWComplex.contractibleSpace_orbitRel_quotient`; T. tom Dieck,
*Transformation Groups*, III (6.15)).

The augmented cellular chain complex of `X` is exact, hence so is the one of `X/G`
(`IncidenceSystem.IsExact.orbit`). So `X/G` is simply connected
(`simplyConnectedSpace_orbitRel_quotient_of_isExact`) and has the integral homology of a point, and
the theorems of Hurewicz and Whitehead apply (`contractibleSpace_of_isExact`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

/-- A simply connected CW complex with exact augmented integral chain complex is contractible, by
the theorems of Hurewicz and Whitehead. -/
theorem contractibleSpace_of_isExact {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [SimplyConnectedSpace X]
    (h : (cellularIncidenceSystem (univ : Set X)).IsExact ℤ) : ContractibleSpace X := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x fun n => ?_
  have hn : IsNConnected (n + 1) X := isNConnected_add_one_of_homology fun j hj _ => by
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact (isZero_singularHomology_of_isExact h j).of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 1)).obj
        (ModuleCat.of ℤ ℤ)).mapIso (TopCat.isoOfHomeo (Homeomorph.Set.univ X).symm))
  exact (isNConnected_iff.1 hn).2 (n + 1) le_rfl x

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Contractible orbit spaces** (T. tom Dieck, *Transformation Groups*, III (6.15)): if a finite
group `G` acts on a contractible space `X` which is a finite-dimensional `G`-complex, then the orbit
space `X/G` is contractible. -/
theorem contractibleSpace_orbitRel_quotient [ContractibleSpace X]
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {d : ℕ} (hd : K.skeletonLT d = univ) :
    ContractibleSpace (orbitRel.Quotient G X) := by
  have : T2Space (orbitRel.Quotient G X) := Cech.t2Space_orbitRel_quotient_of_finite
  have hC : OrbitProjection.full G '' (univ : Set X) = univ :=
    image_univ_of_surjective Quotient.mk_surjective
  have hS := K.isBounded_incidenceSystem hd
  have hex : K.incidenceSystem.IsExact ℤ := by
    let : CWComplex (univ : Set X) := K.toRelCWComplex.toCWComplex
    have : ContractibleSpace (univ : Set X) := (Homeomorph.Set.univ X).contractibleSpace
    exact isExact_cellularIncidenceSystem univ
  have : Nonempty (K.incidenceSystem.cell 0) := ⟨()⟩
  have : Subsingleton (K.incidenceSystem.cell 0) := inferInstanceAs (Subsingleton Unit)
  have := simplyConnectedSpace_orbitRel_quotient_of_isExact K.isEquivariant_incidenceSystem
    (fun a : K.OrdCell 0 => K.ordMap 0 a 0) (fun g a => ((K.cells 0).smul_ordMap g a 0).symm) hS hex
  let := K.orbitCWComplex hC
  exact contractibleSpace_of_isExact
    ((K.isExact_incidenceSystem_orbit_iff hC ℤ).1 (hex.orbit K.isEquivariant_incidenceSystem hS))

end RelGCWComplex

end TopComb
