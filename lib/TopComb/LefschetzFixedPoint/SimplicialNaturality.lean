module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TopComb.Smith.Contiguity
public import TopComb.Smith.ExercisesIIIPairComparison
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber
public import Mathlib.Order.Sum.Order

/-!
# Naturality of the comparison of simplicial with singular homology

Let `K` and `L` be simplicial complexes with linearly ordered vertices. The simplicial homology of
`K`, defined with ordered chains, is isomorphic to the singular homology of the realization `|K|`.
This isomorphism is natural for all simplicial maps `f : K → L`:

* `TopComb.homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom`.

`TopComb.Smith.orderedSimplicialHomologyIsoSingularHomology_naturality` is the case of the maps that
are increasing on every simplex. The general case follows with the simplicial mapping cylinder
`TopComb.simplicialMappingCylinder`, a complex on the vertices of `L` and `K`: the inclusions of `K`
and `L` are increasing, the inclusion of `K` is contiguous to `f` followed by the inclusion of `L`,
and the cylinder retracts to `L`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex

namespace TopComb

section Cylinder

/-- The decidable equality on the vertices of the mapping cylinder is that of the linear
order. -/
local instance (priority := high) cylinderDecidableEq {ι κ : Type*} [LinearOrder ι]
    [LinearOrder κ] : DecidableEq (κ ⊕ₗ ι) := (Sum.Lex.linearOrder).toDecidableEq

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex κ}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- The vertex map of the retraction of the mapping cylinder of `f` to `L`. -/
def cylinderVertexRetraction (x : κ ⊕ₗ ι) : κ := Sum.elim id f (ofLex x)

/-- **The simplicial mapping cylinder** of a simplicial map `f : K → L`. Its vertices are the
vertices of `L` followed by the vertices of `K`. A finite nonempty set `t ∪ s` with `t ⊆ L` and
`s ⊆ K` is a face if `s` is empty or a face of `K` and `t ∪ f(s)` is a face of `L`. -/
def simplicialMappingCylinder : AbstractSimplicialComplex (κ ⊕ₗ ι) where
  faces := {s | (∀ t : Finset ι, t.Nonempty → (∀ v ∈ t, toLex (Sum.inr v) ∈ s) → t ∈ K) ∧
    s.image (cylinderVertexRetraction f) ∈ L}
  isRelLowerSet_faces := fun s hs =>
    ⟨Finset.image_nonempty.1 (L.isRelLowerSet_faces hs.2).1, fun t hts ht =>
      ⟨fun u hu h => hs.1 u hu fun v hv => hts (h v hv),
        (L.isRelLowerSet_faces hs.2).2 (Finset.image_subset_image hts) (ht.image _)⟩⟩
  singleton_mem := by
    intro x
    refine ⟨fun t ht h => ?_, ?_⟩
    swap
    · rw [Finset.image_singleton]
      exact L.singleton_mem _
    obtain ⟨v, hv⟩ := ht
    have : t = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw =>
      Sum.inr_injective (toLex.injective ((Finset.mem_singleton.1 (h w hw)).trans
        (Finset.mem_singleton.1 (h v hv)).symm))⟩
    exact this ▸ K.singleton_mem v

omit [LinearOrder ι] in
variable {f} in
theorem mem_simplicialMappingCylinder {s : Finset (κ ⊕ₗ ι)} :
    s ∈ simplicialMappingCylinder f ↔
      (∀ t : Finset ι, t.Nonempty → (∀ v ∈ t, toLex (Sum.inr v) ∈ s) → t ∈ K) ∧
        s.image (cylinderVertexRetraction f) ∈ L := Iff.rfl

/-- The inclusion of the domain in the mapping cylinder. -/
def cylinderInclusionDomain : SimplicialMap K.toPreAbstractSimplicialComplex
    (simplicialMappingCylinder f).toPreAbstractSimplicialComplex where
  toFun v := toLex (Sum.inr v)
  map_face' := by
    intro σ hσ
    refine ⟨fun t ht h => (K.isRelLowerSet_faces hσ).2 (fun v hv => ?_) ht, ?_⟩
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (h v hv)
      exact Sum.inr_injective (toLex.injective hwv) ▸ hw
    · rw [Finset.image_image]
      exact f.map_face hσ

/-- The inclusion of the codomain in the mapping cylinder. -/
def cylinderInclusionCodomain : SimplicialMap L.toPreAbstractSimplicialComplex
    (simplicialMappingCylinder f).toPreAbstractSimplicialComplex where
  toFun v := toLex (Sum.inl v)
  map_face' := by
    intro σ hσ
    refine ⟨fun t ⟨v, hv⟩ h => ?_, ?_⟩
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (h v hv)
      exact absurd (toLex.injective hwv) Sum.inl_ne_inr
    · rw [Finset.image_image]
      exact (Finset.image_id (s := σ)).symm ▸ hσ

/-- The retraction of the mapping cylinder to the codomain. -/
def cylinderRetractionMap : SimplicialMap
    (simplicialMappingCylinder f).toPreAbstractSimplicialComplex
    L.toPreAbstractSimplicialComplex where
  toFun := cylinderVertexRetraction f
  map_face' := fun _ hσ => hσ.2

theorem cylinderRetractionMap_comp_inclusionCodomain :
    (cylinderRetractionMap f).comp (cylinderInclusionCodomain f) =
      SimplicialMap.id L.toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ => by
    rw [SimplicialMap.coe_comp, SimplicialMap.coe_id]
    rfl

/-- The inclusion of the domain is contiguous to `f` followed by the inclusion of the codomain. -/
theorem areContiguous_comp_cylinderInclusionCodomain :
    AreContiguous ((cylinderInclusionCodomain f).comp f) (cylinderInclusionDomain f) := by
  intro σ hσ
  rw [SimplicialMap.coe_comp]
  refine ⟨fun t ht h => (K.isRelLowerSet_faces hσ).2 (fun v hv => ?_) ht, ?_⟩
  · rcases Finset.mem_union.1 (h v hv) with h' | h'
    · obtain ⟨w, -, hwv⟩ := Finset.mem_image.1 h'
      exact absurd (toLex.injective hwv) Sum.inl_ne_inr
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h'
      exact Sum.inr_injective (toLex.injective hwv) ▸ hw
  · rw [Finset.image_union, Finset.image_image, Finset.image_image]
    change σ.image f ∪ σ.image f ∈ L
    rw [Finset.union_self]
    exact f.map_face hσ

end Cylinder

section Homology

/-- **Contiguous simplicial maps induce the same map on simplicial homology.** -/
theorem homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous {ι κ : Type}
    [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : AreContiguous f g) (R : Type) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) n =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R g) n := by
  have h₁ := Smith.homologyMap_eq_of_areContiguous R (L := ⊥) (L' := ⊥) (fun _ hs => hs.elim) h n
  have key (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
      orderedSimplicialChainComplexMap R φ = (Smith.relChainComplexBotIso K R).inv ≫
        Smith.relChainComplexMap (L := ⊥) (L' := ⊥) R φ (fun _ hs => hs.elim) ≫
          (Smith.relChainComplexBotIso L R).hom := by
    rw [Smith.relChainComplexMap_comp_relChainComplexBotIso_hom L K, Iso.inv_hom_id_assoc]
  rw [key f, key g, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, h₁]

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex κ}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (R : Type) [Ring R]

/-- **The comparison of simplicial with singular homology is natural** for all simplicial maps
`f : K → L`: the map `H_n(K) → H_n(L)` corresponds to the map that is induced by the realization
`|K| → |L|`. -/
theorem homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom (n : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) n ≫
        (orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom f.realizationMap) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)
  let i := cylinderInclusionDomain f
  let j := cylinderInclusionCodomain f
  let r := cylinderRetractionMap f
  have hi := Smith.orderedSimplicialHomologyIsoSingularHomology_naturality _ K i R
    (fun _ _ => (Sum.Lex.inr_strictMono).strictMonoOn _) n
  have hj := Smith.orderedSimplicialHomologyIsoSingularHomology_naturality _ L j R
    (fun _ _ => (Sum.Lex.inl_strictMono).strictMonoOn _) n
  -- the realization of the inclusion of `L` has a left inverse
  have hr : F.map (TopCat.ofHom j.realizationMap) ≫ F.map (TopCat.ofHom r.realizationMap) =
      𝟙 _ := by
    rw [← F.map_comp, ← TopCat.ofHom_comp, ← SimplicialMap.realizationMap_comp,
      cylinderRetractionMap_comp_inclusionCodomain, SimplicialMap.realizationMap_id]
    exact F.map_id _
  have hmono : Mono (F.map (TopCat.ofHom j.realizationMap)) := (SplitMono.mk _ hr).mono
  -- the maps of realizations
  have hfi : F.map (TopCat.ofHom f.realizationMap) ≫ F.map (TopCat.ofHom j.realizationMap) =
      F.map (TopCat.ofHom i.realizationMap) := by
    rw [← F.map_comp, ← TopCat.ofHom_comp, ← SimplicialMap.realizationMap_comp]
    exact ModuleCat.hom_ext (ContinuousMap.singularHomologyMap_eq_of_homotopic R n
      (areContiguous_comp_cylinderInclusionCodomain f).homotopic_realizationMap)
  have hfi' := homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous
    (areContiguous_comp_cylinderInclusionCodomain f) R n
  rw [orderedSimplicialChainComplexMap_comp, HomologicalComplex.homologyMap_comp] at hfi'
  rw [← cancel_mono (F.map (TopCat.ofHom j.realizationMap)), Category.assoc, Category.assoc]
  change _ ≫ _ ≫ F.map _ = _ ≫ F.map _ ≫ F.map _
  rw [hfi, ← hi, ← hfi', Category.assoc]
  exact congrArg _ hj.symm

end Homology

end TopComb
