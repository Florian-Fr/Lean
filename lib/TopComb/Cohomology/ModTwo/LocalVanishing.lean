module

public import TopComb.Cohomology.ModTwo.Basic
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength

@[expose] public section

/-!
# Degree-one mod-2 classes vanish locally

A degree-one mod-2 class restricts to zero on a contractible open set (`Height.res_contractible`);
coboundary identities can be checked on small edges (`Height.local_zero`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/CocycleCover.lean`
(general part).
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Height
open CategoryTheory Limits MonoidalCategory TauCeti
open scoped Simplicial

variable {X : Type} [TopologicalSpace X]

/-- Subdivision lets us verify a coboundary identity on locally small singular edges. -/
theorem local_zero {z : Z (Sing X)} {U : Set X} (b : X → F)
    (h : ∀ x ∈ U, ∃ o : Set X, IsOpen o ∧ x ∈ o ∧ Primitive z o b) :
    res U (cl _ z) = 0 := by
  choose o ho hx hp using (show ∀ x : U, ∃ o : Set X, IsOpen o ∧ x.val ∈ o ∧ Primitive z o b from
    fun x => h x.val x.property)
  let v : U → Set ↥U := fun i => Subtype.val ⁻¹' o i
  have hv : ∀ i, IsOpen (v i) := fun i => (ho i).preimage continuous_subtype_val
  have hc : ⋃ i, v i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hx x⟩
  let S := (TopCat.of ↥U).smallSingularSubcomplex v
  let e := smallSingularCohomologyIso (X := TopCat.of ↥U) R F R v hv hc 1
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zero]
  unfold e
  rw [smallSingularCohomologyIso_hom]
  change HomologicalComplex.homologyMap (mapC S.ι) 1
    (HomologicalComplex.homologyMap (mapC (incl U)) 1 (cl _ z)) = 0
  rw [map_cl,map_cl,cob]
  refine ⟨fun q => b (TopCat.toSSetObj₀Equiv (X := TopCat.of ↥U) q.val).val,fun σ => ?_⟩
  let a : E₁ ↥U := σ.val
  obtain ⟨i,hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of ↥U) v a).mp σ.property
  have sub : range (path (push U a)) ⊆ o i := by
    rintro _ ⟨j,rfl⟩
    rw [path_push]; exact hi (mem_range_self j)
  rw [edge_map,edge_map]
  change edge z (push U a) = b (TopCat.toSSetObj₀Equiv ((Sing ↥U).δ 0 a)).val -
    b (TopCat.toSSetObj₀Equiv ((Sing ↥U).δ 1 a)).val
  rw [hp i _ sub,lst_push,fst_push,TauCeti.TopCat.toSSetObj₀Equiv_δ_zero,TauCeti.TopCat.toSSetObj₀Equiv_δ_one]

theorem res_contractible (U : Set X) [ContractibleSpace U] (a : H X 1) : res U a = 0 := by
  have hn : (ContinuousMap.subtypeVal U).Nullhomotopic :=
    (id_nullhomotopic ↥U).comp_right (ContinuousMap.subtypeVal U)
  have hz : res U = 0 := TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hn one_ne_zero
  simp [hz]

end Height

end TopComb
