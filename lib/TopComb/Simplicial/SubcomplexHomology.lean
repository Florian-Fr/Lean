module

public import TopComb.Simplicial.OrientedChains
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology of the inclusion of a subcomplex

For abstract simplicial complexes `K ≤ L` on a linearly ordered vertex type, the inclusion of
realizations `|K| ↪ |L|` induces a bijection on singular homology `H_{m+1}(-; R)` as soon as the
inclusion of set-indexed chains induces a bijection
`H̃_{m+1}(cxFaces K; R) → H̃_{m+1}(cxFaces L; R)` of reduced simplicial homology
(`SetChain.RedHom.map`).

* `TopComb.SetChain.toSet_map_inclusion`: on ordered chains, the inclusion followed by the passage
  to set-indexed chains is the passage to set-indexed chains.
* `TopComb.SetChain.bijective_homologyMap_inclusion`: the statement for TauCeti's ordered chain
  complexes, through the homology classes of kernel elements
  (`HomologicalComplex.moduleCatKerHomologyClass`).
* `TopComb.SetChain.bijective_singularHomologyMap_inclusion`: the statement for singular
  homology, by the naturality of the comparison of ordered simplicial with singular homology
  (`AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

namespace TopComb.SetChain

variable {α : Type} [LinearOrder α] (R : Type) [CommRing R] {K L : AbstractSimplicialComplex α}

/-- The inclusion of a subcomplex as a simplicial map. -/
abbrev inclusionMap (hKL : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) :
    PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL

variable (hKL : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex)

theorem strictMonoOn_inclusionMap (n : ℕ) (c : AbstractSimplicialComplex.RealizationCell K n) :
    StrictMonoOn (inclusionMap hKL) (↑c.1.1 : Set α) :=
  fun _ _ _ _ h => by simpa using h

/-- On ordered chains, the inclusion followed by the passage to set-indexed chains is the passage
to set-indexed chains. -/
theorem toSet_map_inclusion (n : ℕ) (y : AbstractSimplicialComplex.RealizationCell K n →₀ R) :
    toSet L R n (TauCeti.OrderedSimplicialChain.map R (inclusionMap hKL) n y) = toSet K R n y := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c r =>
    rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ c
      (strictMonoOn_inclusionMap hKL n c), toSet_single, toSet_single]
    congr 1
    apply Finset.coe_injective
    rw [AbstractSimplicialComplex.RealizationCell.coe_map_face]
    simp

include hKL in
theorem faces_le : ∀ s ∈ cxFaces K, s.image id ∈ cxFaces L := by
  rintro s (rfl | hs)
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [Finset.image_id]; exact hKL hs)

include hKL in
theorem cycles_le (d : ℕ) : cycles R (cxFaces K) d ≤ cycles R (cxFaces L) d := by
  intro z hz
  have := chainMap_mem_cycles (R := R) Function.injective_id (faces_le hKL) hz
  rwa [chainMap_id] at this

/-- The map `H̃_d(cxFaces K) → H̃_d(cxFaces L)` induced by the inclusion. -/
abbrev redHomInclusion (d : ℕ) : RedHom R (cxFaces K) d →ₗ[R] RedHom R (cxFaces L) d :=
  RedHom.map Function.injective_id (faces_le hKL) d

theorem redHomInclusion_homClass {d : ℕ} (z : cycles R (cxFaces K) d) :
    redHomInclusion R hKL d (homClass R _ d z) =
      homClass R _ d ⟨z, cycles_le R hKL d z.2⟩ := by
  rw [RedHom.map_homClass]
  congr 1
  exact Subtype.ext (chainMap_id R _)

section Ordered

variable {R}

/-- An ordered chain as an element of TauCeti's ordered chain complex. -/
def toC (M : AbstractSimplicialComplex α) (n : ℕ)
    (y : AbstractSimplicialComplex.RealizationCell M n →₀ R) :
    (TauCeti.orderedSimplicialChainComplex M R).X n :=
  (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := M) R n).symm).hom y

/-- An element of TauCeti's ordered chain complex as an ordered chain. -/
def ofC (M : AbstractSimplicialComplex α) (n : ℕ)
    (x : (TauCeti.orderedSimplicialChainComplex M R).X n) :
    AbstractSimplicialComplex.RealizationCell M n →₀ R :=
  (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := M) R n)).hom x

theorem ofC_toC (M : AbstractSimplicialComplex α) (n : ℕ)
    (y : AbstractSimplicialComplex.RealizationCell M n →₀ R) : ofC M n (toC M n y) = y := by
  unfold ofC toC
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

theorem toC_ofC (M : AbstractSimplicialComplex α) (n : ℕ)
    (x : (TauCeti.orderedSimplicialChainComplex M R).X n) : toC M n (ofC M n x) = x := by
  unfold ofC toC
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

theorem toC_sub (M : AbstractSimplicialComplex α) (n : ℕ)
    (a b : AbstractSimplicialComplex.RealizationCell M n →₀ R) :
    toC M n (a - b) = toC M n a - toC M n b := by
  unfold toC
  exact map_sub _ _ _

theorem toC_injective (M : AbstractSimplicialComplex α) (n : ℕ) :
    Function.Injective (toC (R := R) M n) :=
  fun a b h => by rw [← ofC_toC M n a, h, ofC_toC]

theorem orderedD_toC (M : AbstractSimplicialComplex α) (m : ℕ)
    (y : AbstractSimplicialComplex.RealizationCell M (m + 1) →₀ R) :
    ((TauCeti.orderedSimplicialChainComplex M R).d (m + 1) m).hom (toC M (m + 1) y) =
      toC M m (TauCeti.OrderedSimplicialChain.boundary R m y) := by
  unfold toC
  rw [TauCeti.orderedSimplicialChainComplex_d]
  simp only [ModuleCat.comp_apply]
  rw [← ModuleCat.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply]
  rfl

theorem orderedMap_toC (n : ℕ) (y : AbstractSimplicialComplex.RealizationCell K n →₀ R) :
    ((TauCeti.orderedSimplicialChainComplexMap R (inclusionMap hKL)).f n).hom (toC K n y) =
      toC L n (TauCeti.OrderedSimplicialChain.map R (inclusionMap hKL) n y) := by
  unfold toC
  rw [TauCeti.orderedSimplicialChainComplexMap_f]
  simp only [ModuleCat.comp_apply]
  rw [← ModuleCat.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply]
  rfl

/-- The class of an element `z` of the kernel of the differential vanishes iff `z` is an ordered
boundary. -/
theorem kerClass_eq_zero_iff (M : AbstractSimplicialComplex α) (m : ℕ)
    (z : LinearMap.ker ((TauCeti.orderedSimplicialChainComplex M R).d (m + 1) m).hom) :
    (TauCeti.orderedSimplicialChainComplex M R).moduleCatKerHomologyClass
        (show (ComplexShape.down ℕ).next (m + 1) = m by simp) z = 0 ↔
      ∃ c, toC M (m + 1) (TauCeti.OrderedSimplicialChain.boundary R (m + 1) c) = (z : _) := by
  have hex := (TauCeti.orderedSimplicialChainComplex M R).exact_inclusion_moduleCatKerHomologyClass
    (show (ComplexShape.down ℕ).next (m + 1) = m by simp)
    (show (ComplexShape.down ℕ).prev (m + 1) = m + 2 by simp)
  rw [hex z]
  constructor
  · rintro ⟨⟨_, c, rfl⟩, hc⟩
    refine ⟨ofC M (m + 2) c, ?_⟩
    rw [← congrArg Subtype.val hc, ← orderedD_toC, toC_ofC]
    rfl
  · rintro ⟨c, hc⟩
    refine ⟨⟨_, toC M (m + 2) c, rfl⟩, Subtype.ext ?_⟩
    rw [← hc, ← orderedD_toC]
    rfl

end Ordered

/-- **Homology of the inclusion of a subcomplex, ordered chains.** If the inclusion induces a
bijection on `H̃_{m+1}` of set-indexed chains, it induces a bijection on the homology of TauCeti's
ordered chain complexes in degree `m + 1`. -/
theorem bijective_homologyMap_inclusion (m : ℕ)
    (h : Function.Bijective (redHomInclusion R hKL (m + 1))) :
    Function.Bijective (HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R (inclusionMap hKL)) (m + 1)) := by
  set CK := TauCeti.orderedSimplicialChainComplex K R
  set CL := TauCeti.orderedSimplicialChainComplex L R
  have hm : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  set φ := TauCeti.orderedSimplicialChainComplexMap R (inclusionMap hKL)
  set mp := TauCeti.OrderedSimplicialChain.map R (inclusionMap hKL)
  -- ordered cycles
  have hkerK : ∀ y, TauCeti.OrderedSimplicialChain.boundary R m y = 0 →
      toC K (m + 1) y ∈ LinearMap.ker (CK.d (m + 1) m).hom := fun y hy => by
    rw [LinearMap.mem_ker, orderedD_toC, hy]; exact map_zero _
  have hkerL : ∀ y, TauCeti.OrderedSimplicialChain.boundary R m y = 0 →
      toC L (m + 1) y ∈ LinearMap.ker (CL.d (m + 1) m).hom := fun y hy => by
    rw [LinearMap.mem_ker, orderedD_toC, hy]; exact map_zero _
  have hbmap : ∀ y, TauCeti.OrderedSimplicialChain.boundary R m y = 0 →
      TauCeti.OrderedSimplicialChain.boundary R m (mp (m + 1) y) = 0 := fun y hy => by
    rw [← LinearMap.comp_apply, TauCeti.OrderedSimplicialChain.boundary_comp_map,
      LinearMap.comp_apply, hy, map_zero]
  have hφ : ∀ y (hy : TauCeti.OrderedSimplicialChain.boundary R m y = 0),
      HomologicalComplex.homologyMap φ (m + 1) (CK.moduleCatKerHomologyClass hm ⟨_, hkerK y hy⟩) =
        CL.moduleCatKerHomologyClass hm ⟨_, hkerL _ (hbmap y hy)⟩ := by
    intro y hy
    rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
    congr 1
    exact Subtype.ext (orderedMap_toC hKL (m + 1) y)
  have hsurjK : ∀ t, ∃ y, ∃ hy : TauCeti.OrderedSimplicialChain.boundary R m y = 0,
      CK.moduleCatKerHomologyClass hm ⟨_, hkerK y hy⟩ = t := by
    intro t
    obtain ⟨w, rfl⟩ := CK.moduleCatKerHomologyClass_surjective hm t
    have hw : TauCeti.OrderedSimplicialChain.boundary R m (ofC K (m + 1) w) = 0 := by
      apply toC_injective K m
      rw [← orderedD_toC, toC_ofC, LinearMap.mem_ker.1 w.2]
      exact (map_zero _).symm
    exact ⟨_, hw, congrArg _ (Subtype.ext (toC_ofC K (m + 1) w.1))⟩
  have hsurjL : ∀ t, ∃ y, ∃ hy : TauCeti.OrderedSimplicialChain.boundary R m y = 0,
      CL.moduleCatKerHomologyClass hm ⟨_, hkerL y hy⟩ = t := by
    intro t
    obtain ⟨w, rfl⟩ := CL.moduleCatKerHomologyClass_surjective hm t
    have hw : TauCeti.OrderedSimplicialChain.boundary R m (ofC L (m + 1) w) = 0 := by
      apply toC_injective L m
      rw [← orderedD_toC, toC_ofC, LinearMap.mem_ker.1 w.2]
      exact (map_zero _).symm
    exact ⟨_, hw, congrArg _ (Subtype.ext (toC_ofC L (m + 1) w.1))⟩
  -- ordered cycles as set-indexed cycles
  have hcyc : ∀ {M : AbstractSimplicialComplex α} (y : AbstractSimplicialComplex.RealizationCell M
      (m + 1) →₀ R), TauCeti.OrderedSimplicialChain.boundary R m y = 0 →
      toSet M R (m + 1) y ∈ cycles R (cxFaces M) (m + 1) := by
    intro M y hy
    refine ⟨?_, ?_⟩
    · change toSet M R (m + 1) y ∈ Finsupp.supported R R (faces (cxFaces M) (m + 2))
      rw [← range_toSet]
      exact LinearMap.mem_range_self _ _
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ← toSet_boundary, hy, map_zero]
  have hbd : ∀ {M : AbstractSimplicialComplex α} (y : AbstractSimplicialComplex.RealizationCell M
      (m + 1) →₀ R), toSet M R (m + 1) y ∈ boundaries R (cxFaces M) (m + 1) →
        ∃ c, TauCeti.OrderedSimplicialChain.boundary R (m + 1) c = y := by
    intro M y ⟨c, hc, hcy⟩
    obtain ⟨c', rfl⟩ : c ∈ LinearMap.range (toSet M R (m + 2)) := by rwa [range_toSet]
    exact ⟨c', toSet_injective R (m + 1) (by rw [toSet_boundary, hcy])⟩
  constructor
  · -- injectivity
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨y, hy, rfl⟩ := hsurjK t
    rw [hφ y hy, kerClass_eq_zero_iff] at ht
    obtain ⟨c, hc⟩ := ht
    have hc' : TauCeti.OrderedSimplicialChain.boundary R (m + 1) c = mp (m + 1) y :=
      toC_injective L (m + 1) hc
    have h1 : homClass R (cxFaces L) (m + 1) ⟨toSet K R (m + 1) y,
        cycles_le R hKL (m + 1) (hcyc y hy)⟩ = 0 := by
      rw [homClass_eq_zero_iff]
      refine ⟨toSet L R (m + 2) c, ?_, ?_⟩
      · rw [← range_toSet]; exact LinearMap.mem_range_self _ _
      · change bd R (toSet L R (m + 2) c) = toSet K R (m + 1) y
        rw [← toSet_boundary, hc', toSet_map_inclusion]
    have h2 : homClass R (cxFaces K) (m + 1) ⟨toSet K R (m + 1) y, hcyc y hy⟩ = 0 := by
      apply h.1
      rw [map_zero, redHomInclusion_homClass]
      exact h1
    rw [homClass_eq_zero_iff] at h2
    obtain ⟨c', hc'⟩ := hbd y h2
    exact (kerClass_eq_zero_iff K m _).2 ⟨c', by rw [hc']⟩
  · -- surjectivity
    intro t
    obtain ⟨w, hw, rfl⟩ := hsurjL t
    obtain ⟨x, hx⟩ := h.2 (homClass R (cxFaces L) (m + 1) ⟨toSet L R (m + 1) w, hcyc w hw⟩)
    obtain ⟨z, rfl⟩ := homClass_surjective (R := R) (S := cxFaces K) (m + 1) x
    obtain ⟨y, hy⟩ : (z : Finset α →₀ R) ∈ LinearMap.range (toSet K R (m + 1)) := by
      rw [range_toSet]; exact z.2.1
    have hy0 : TauCeti.OrderedSimplicialChain.boundary R m y = 0 := by
      apply toSet_injective R m
      rw [toSet_boundary, hy, map_zero]
      exact z.2.2
    refine ⟨CK.moduleCatKerHomologyClass hm ⟨_, hkerK y hy0⟩, ?_⟩
    rw [hφ y hy0]
    rw [redHomInclusion_homClass, homClass_eq_iff] at hx
    obtain ⟨c, hc⟩ := hbd (M := L) (w - mp (m + 1) y) (by
        rw [map_sub, toSet_map_inclusion, hy]
        have := neg_mem hx
        rwa [neg_sub] at this)
    rw [← sub_eq_zero, ← map_sub]
    refine (kerClass_eq_zero_iff L m _).2 ⟨-c, ?_⟩
    rw [map_neg, hc, neg_sub, toC_sub]
    rfl

/-- **Homology of the inclusion of a subcomplex.** If the inclusion `K ≤ L` induces a bijection
`H̃_{m+1}(cxFaces K; R) → H̃_{m+1}(cxFaces L; R)` of reduced simplicial homology, the inclusion of
realizations induces a bijection on singular homology `H_{m+1}(-; R)`. -/
theorem bijective_singularHomologyMap_inclusion (m : ℕ)
    (h : Function.Bijective (redHomInclusion R hKL (m + 1))) :
    Function.Bijective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (inclusionMap hKL).realizationMap)).hom := by
  have hnat := AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    (inclusionMap hKL) (fun n c => strictMonoOn_inclusionMap hKL n c) R (m + 1)
  have heq : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom (inclusionMap hKL).realizationMap) =
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (m + 1)).inv ≫
          HomologicalComplex.homologyMap
            (TauCeti.orderedSimplicialChainComplexMap R (inclusionMap hKL)) (m + 1) ≫
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology L R (m + 1)).hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  rw [heq, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  refine ((ConcreteCategory.bijective_of_isIso _).comp
    ((bijective_homologyMap_inclusion R hKL m h).comp
      (ConcreteCategory.bijective_of_isIso _)))

end TopComb.SetChain
