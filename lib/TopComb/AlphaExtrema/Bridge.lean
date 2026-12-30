module

public import TopComb.AlphaPersistence.Reflection

/-!
# Reduced homology and ordered chain representatives

The comparison works also in degree zero. A reduced cycle always gives
an ordinary cycle. If two ordinary cycles differ by a boundary, their
augmentations agree, so a reduced class lifts through an ordinary
homology isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.SetChain TauCeti AlgebraicTopology
open TopComb.AlphaPersistence
open scoped ContinuousMap

namespace TopComb.AlphaExtrema

variable {α : Type} [LinearOrder α] (R : Type) [CommRing R]
  {K L : AbstractSimplicialComplex α} (M : AbstractSimplicialComplex α)

theorem ordered_surjective
    (h : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (p : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Surjective (HomologicalComplex.homologyMap
      (orderedSimplicialChainComplexMap R (inclusionMap h)) p) := by
  have hi := HomologyInference.isIso_singularHomologyMap (ModuleCat.{0} R)
    (ModuleCat.of R R) p he
  have hnat := AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    (inclusionMap h) (fun n c => strictMonoOn_inclusionMap h n c) R p
  have heq : HomologicalComplex.homologyMap
      (orderedSimplicialChainComplexMap R (inclusionMap h)) p =
      (orderedSimplicialHomologyIsoSingularHomology K R p).hom ≫
      ((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (inclusionMap h).realizationMap) ≫
      (orderedSimplicialHomologyIsoSingularHomology L R p).inv := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  exact (ConcreteCategory.bijective_of_isIso _).2

/-- Ordinary cycles in all degrees, with zero outgoing differential at zero. -/
abbrev ordinary (p : ℕ) :=
  LinearMap.ker ((orderedSimplicialChainComplex M R).d p ((ComplexShape.down ℕ).next p)).hom

/-- The corresponding ordered homology class. -/
abbrev cls (p : ℕ) :=
  (orderedSimplicialChainComplex M R).moduleCatKerHomologyClass
    (show (ComplexShape.down ℕ).next p = (ComplexShape.down ℕ).next p from rfl)

theorem ordinary_cycle (p : ℕ) (y : OrderedSimplicialChain M R p)
    (hz : bd R (toSet M R p y) = 0) : toC M p y ∈ ordinary R M p := by
  rw [ordinary,LinearMap.mem_ker]
  cases p with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ p =>
    have he : OrderedSimplicialChain.boundary R p y = 0 := by
      apply toSet_injective R p
      rw [toSet_boundary,hz,map_zero]
    rw [show (ComplexShape.down ℕ).next (p+1) = p by simp,orderedD_toC,he]
    exact map_zero _

/-- Vanishing of an ordinary class gives a set-indexed filling. -/
theorem filling (p : ℕ) (z : ordinary R M p) (hz : cls R M p z = 0) :
    toSet M R p (ofC M p z.val) ∈ boundaries R (cxFaces M) p := by
  have hex := (orderedSimplicialChainComplex M R).exact_inclusion_moduleCatKerHomologyClass
    (show (ComplexShape.down ℕ).next p = (ComplexShape.down ℕ).next p from rfl)
    (show (ComplexShape.down ℕ).prev p = p+1 by simp)
  obtain ⟨⟨_,c,rfl⟩,hc⟩ := (hex z).mp hz
  let u := ofC M (p+1) c
  have he : OrderedSimplicialChain.boundary R p u = ofC M p z.val := by
    apply toC_injective M p
    rw [← orderedD_toC,toC_ofC]
    rw [toC_ofC]
    exact congrArg Subtype.val hc
  refine ⟨toSet M R (p+1) u,?_,?_⟩
  · rw [← range_toSet]; exact LinearMap.mem_range_self _ _
  · rw [← toSet_boundary,he]

end TopComb.AlphaExtrema
