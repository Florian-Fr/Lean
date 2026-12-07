module

public import TopologicalFLM.Primitives
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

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

theorem cover {V : Type} [Fintype V] [Nonempty V] (K : AbstractSimplicialComplex V) (a : H K.Realization 1) :
    ∃ U : Fin (D V + 1) → TopologicalSpace.Opens K.Realization, (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, res (U i : Set K.Realization) a = 0 := by
  classical
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (cl (Sing K.Realization))).mp inferInstance a
  have hb (i : V) : ∃ b, Primitive z (Stars.star K i) b :=
    exists_primitive z _ (@res_contractible _ _ _ (Stars.single K i) _)
  choose b hb using hb
  have conn (i j : V) (hh : (Stars.star K i ∩ Stars.star K j).Nonempty) :
      ContractibleSpace ↥(Stars.star K i ∩ Stars.star K j) := by
    have he : Stars.star K i ∩ Stars.star K j = Stars.common K {i,j} := by ext; simp [Stars.star,Stars.common]
    rw [he]; exact Stars.contraction K _ (by simp) (he ▸ hh)
  choose t ht using fun i j => constant_difference (conn i j) (hb i) (hb j)
  obtain ⟨U,hu,hh⟩ := compress K b t (fun i j x hi hj => ht i j x hi hj)
  refine ⟨U,hu,fun i => ?_⟩
  obtain ⟨f,hf⟩ := hh i
  refine local_zero f (fun x hx => ?_)
  obtain ⟨j,c,o,ho,hxo,hs,he⟩ := hf _ hx
  refine ⟨o,ho,hxo,fun σ hσ => ?_⟩
  rw [hb j σ (hσ.trans hs),he (lst σ) (hσ (mem_range_self _)),he (fst σ) (hσ (mem_range_self _))]
  abel

end Height

end TopologicalFLM
