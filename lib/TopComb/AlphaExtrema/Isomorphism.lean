module

public import TopComb.AlphaExtrema.Bridge

/-!
# Homotopy equivalences on reduced simplicial homology

For an inclusion on the same vertex labels every reduced target cycle
is homologous to the image of a reduced cycle. The chain difference is
a boundary also in degree zero, where an ordinary cycle need not be reduced.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.SetChain TauCeti AlgebraicTopology
open TopComb.AlphaPersistence
open scoped ContinuousMap

namespace TopComb.AlphaExtrema

variable {α : Type} [LinearOrder α] (R : Type) [CommRing R]
  {K L : AbstractSimplicialComplex α}
  (h : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex)

theorem transport (p : ℕ) (u : ordinary R K p) :
    ∃ w : ordinary R L p, w.val =
      ((orderedSimplicialChainComplexMap R (inclusionMap h)).f p).hom u.val ∧
      cls R L p w = HomologicalComplex.homologyMap
        (orderedSimplicialChainComplexMap R (inclusionMap h)) p (cls R K p u) := by
  unfold cls
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  exact ⟨_,rfl,rfl⟩

theorem realize (p : ℕ) (u : ordinary R K p) (w : ordinary R L p)
    (hw : w.val = ((orderedSimplicialChainComplexMap R (inclusionMap h)).f p).hom u.val) :
    toSet L R p (ofC L p w.val) = toSet K R p (ofC K p u.val) := by
  rw [hw,← toC_ofC K p u.val,orderedMap_toC,ofC_toC,ofC_toC,toSet_map_inclusion]

theorem reflects_all (p : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Injective (redHomInclusion R h p) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨z,rfl⟩ := homClass_surjective (R := R) (S := cxFaces K) p t
  rw [redHomInclusion_homClass,homClass_eq_zero_iff] at ht
  obtain ⟨y,hy⟩ : z.val ∈ LinearMap.range (toSet K R p) := by
    rw [range_toSet]
    exact z.property.1
  let u : ordinary R K p := ⟨toC K p y,ordinary_cycle R K p y (by rw [hy]; exact z.property.2)⟩
  obtain ⟨w,hw,hc⟩ := transport R h p u
  have hz : cls R K p u = 0 := by
    apply ordered_injective R h p he
    rw [map_zero,← hc]
    have hex := (orderedSimplicialChainComplex L R).exact_inclusion_moduleCatKerHomologyClass
      (show (ComplexShape.down ℕ).next p = (ComplexShape.down ℕ).next p from rfl)
      (show (ComplexShape.down ℕ).prev p = p+1 by simp)
    apply (hex w).mpr
    obtain ⟨c,hs,hc⟩ := ht
    obtain ⟨b,rfl⟩ : c ∈ LinearMap.range (toSet L R (p+1)) := by rwa [range_toSet]
    refine ⟨⟨_,toC L (p+1) b,rfl⟩,Subtype.ext ?_⟩
    change ((orderedSimplicialChainComplex L R).d (p+1) p).hom (toC L (p+1) b) = w.val
    rw [orderedD_toC,hw,orderedMap_toC]
    congr 1
    apply toSet_injective R p
    rw [toSet_boundary,toSet_map_inclusion,hy]
    exact hc
  have hf := filling R K p u hz
  dsimp only [u] at hf
  rw [ofC_toC,hy] at hf
  exact homClass_eq_zero_iff.mpr hf

theorem lifts_all (p : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Surjective (redHomInclusion R h p) := by
  intro t
  obtain ⟨z,rfl⟩ := homClass_surjective (R := R) (S := cxFaces L) p t
  obtain ⟨y,hy⟩ : z.val ∈ LinearMap.range (toSet L R p) := by
    rw [range_toSet]
    exact z.property.1
  let v : ordinary R L p := ⟨toC L p y,ordinary_cycle R L p y (by rw [hy]; exact z.property.2)⟩
  obtain ⟨t,ht⟩ := ordered_surjective R h p he (cls R L p v)
  obtain ⟨u,rfl⟩ := (orderedSimplicialChainComplex K R).moduleCatKerHomologyClass_surjective
    (show (ComplexShape.down ℕ).next p = (ComplexShape.down ℕ).next p from rfl) t
  obtain ⟨w,hw,hc⟩ := transport R h p u
  have hf := filling R L p (w - v) (by rw [map_sub,hc,sub_eq_zero]; exact ht)
  have eq : ofC L p (w-v).val = ofC L p w.val - ofC L p v.val := by
    apply toC_injective L p
    rw [toC_sub,toC_ofC,toC_ofC,toC_ofC]
    rfl
  rw [eq,map_sub,realize R h p u w hw] at hf
  dsimp only [v] at hf
  rw [ofC_toC,hy] at hf
  have hz : toSet K R p (ofC K p u.val) ∈ cycles R (cxFaces K) p := by
    refine mem_cycles.mpr ⟨?_,?_⟩
    · change toSet K R p _ ∈ Finsupp.supported R R (faces (cxFaces K) (p+1))
      rw [← range_toSet]
      exact LinearMap.mem_range_self _ _
    obtain ⟨c,_,hc⟩ := hf
    have ha := congrArg (bd R) hc
    rw [map_sub,bd_bd,(mem_cycles.mp z.property).2,sub_zero] at ha
    exact ha.symm
  refine ⟨homClass R (cxFaces K) p ⟨_,hz⟩,?_⟩
  rw [redHomInclusion_homClass,homClass_eq_iff]
  exact hf

theorem reduced_bijective (p : ℕ)
    (he : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = (inclusionMap h).realizationMap) :
    Function.Bijective (redHomInclusion R h p) :=
  ⟨reflects_all R h p he,lifts_all R h p he⟩

end TopComb.AlphaExtrema
