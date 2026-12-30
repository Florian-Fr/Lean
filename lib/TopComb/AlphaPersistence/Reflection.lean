module

public import TopComb.Simplicial.SubcomplexHomology
public import TopComb.HomologyInference.HomologyMaps

/-!
# Reflecting boundaries through a homotopy equivalence

For a subcomplex inclusion, injectivity on singular homology implies
injectivity on the set-indexed reduced groups in positive degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.SetChain TauCeti AlgebraicTopology
open scoped ContinuousMap

namespace TopComb.AlphaPersistence

variable {α : Type} [LinearOrder α] (R : Type) [CommRing R]
  {K L : AbstractSimplicialComplex α}
  (h : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex)

theorem ordered_injective (m : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Injective (HomologicalComplex.homologyMap
      (orderedSimplicialChainComplexMap R (inclusionMap h)) m) := by
  have hi := HomologyInference.isIso_singularHomologyMap (ModuleCat.{0} R)
    (ModuleCat.of R R) m he
  have hnat := AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    (inclusionMap h) (fun n c => strictMonoOn_inclusionMap h n c) R m
  have heq : HomologicalComplex.homologyMap
      (orderedSimplicialChainComplexMap R (inclusionMap h)) m =
      (orderedSimplicialHomologyIsoSingularHomology K R m).hom ≫
      ((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (inclusionMap h).realizationMap) ≫
      (orderedSimplicialHomologyIsoSingularHomology L R m).inv := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  exact (ConcreteCategory.bijective_of_isIso _).1

/-- A set-indexed cycle that bounds in the larger complex already bounds in the smaller. -/
theorem reflects (m : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Injective (redHomInclusion R h (m + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨z, rfl⟩ := homClass_surjective (R := R) (S := cxFaces K) (m + 1) t
  rw [redHomInclusion_homClass, homClass_eq_zero_iff] at ht
  obtain ⟨y, hy⟩ : z.val ∈ LinearMap.range (toSet K R (m + 1)) := by
    rw [range_toSet]; exact z.2.1
  have hy0 : OrderedSimplicialChain.boundary R m y = 0 := by
    apply toSet_injective R m
    rw [toSet_boundary, hy, map_zero]
    exact z.2.2
  have hz : toC K (m + 1) y ∈
      LinearMap.ker ((orderedSimplicialChainComplex K R).d (m + 1) m).hom := by
    rw [LinearMap.mem_ker, orderedD_toC, hy0]
    exact map_zero _
  have hm : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  have hz' : (orderedSimplicialChainComplex K R).moduleCatKerHomologyClass hm
      ⟨_, hz⟩ = 0 := by
    apply ordered_injective R h _ he
    rw [map_zero, HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
      kerClass_eq_zero_iff]
    obtain ⟨c, hc, hc'⟩ := ht
    obtain ⟨u, rfl⟩ : c ∈ LinearMap.range (toSet L R (m + 2)) := by rwa [range_toSet]
    refine ⟨u, ?_⟩
    change _ = ((orderedSimplicialChainComplexMap R (inclusionMap h)).f _).hom (toC K _ y)
    rw [orderedMap_toC]
    congr 1
    apply toSet_injective R (m + 1)
    rw [toSet_boundary, toSet_map_inclusion, hy]
    exact hc'
  obtain ⟨u, hu⟩ := (kerClass_eq_zero_iff K m _).mp hz'
  have hy' : OrderedSimplicialChain.boundary R (m + 1) u = y := toC_injective K (m + 1) hu
  rw [homClass_eq_zero_iff]
  refine ⟨toSet K R (m + 2) u, ?_, ?_⟩
  · rw [← range_toSet]; exact LinearMap.mem_range_self _ _
  · rw [← toSet_boundary, hy', hy]

end TopComb.AlphaPersistence
