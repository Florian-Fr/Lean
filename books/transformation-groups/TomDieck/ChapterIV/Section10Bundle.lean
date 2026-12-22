module

public import TopComb.BurnsideRing.BundleRetractPull
public import TopComb.BurnsideRing.BundleRetractVector

/-!
# Chapter IV, Section 10. Equivariant K⁰ from locally trivial bundles

Tom Dieck, *Transformation Groups*, Corollary (10.21), finite groups and
degree zero. The atlas category uses locally trivial complex vector bundles
with continuous action in charts. Its morphisms are tested in charts as well.
We pass between that model and the continuous retract model. For Mathlib
vector bundles we also give the actual equivariant retraction on total spaces.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BurnsideRing CategoryTheory TauCeti
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {X : Type*}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

/-- **Corollary IV (10.21)** for the split Grothendieck ring of locally trivial
equivariant complex bundles on a compact Hausdorff space. -/
def corollary_IV_10_21_local (G : Type) [Group G] [Fintype G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]
    (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) (AtlasK G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (AtlasK G X) :=
  atlasKCartanEquiv G X p

/-- The splitting commutes with pullback along continuous equivariant maps. -/
theorem corollary_IV_10_21_local_natural {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [CompactSpace Y] [T2Space Y]
    {p : ℕ} [Fact p.Prime] (f : X →[G] Y) (hf : Continuous f)
    (a : LocalizedModule (pSubmonoid G p) (AtlasK G Y)) (i : RegularCartanClass G p) :
    atlasKCartanEquiv G X p (LocalizedModule.map _ (pullAtlasKLinear f hf) a) i =
      LocalizedModule.map _ (pullAtlasKLinear f hf) (atlasKCartanEquiv G Y p a i) :=
  atlasKCartanEquiv_natural f hf a i

/-- Homotopy invariance for the local bundle model. -/
theorem homotopy_IV_10_21_local {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [CompactSpace Y] [T2Space Y]
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (a : T → X →[G] Y)
    (ha : Continuous (fun p : T × X => a p.1 p.2)) (s t : T) :
    pullAtlasK (a s) (ContinuousBundle.continuous_slice a ha s) =
      pullAtlasK (a t) (ContinuousBundle.continuous_slice a ha t) :=
  pullAtlasK_homotopy a ha s t

/-- Both presentations of equivariant bundles give the same category up to equivalence. -/
def bundle_equivalence_IV_10_21 (G : Type) [Group G] [Fintype G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] :
    AtlasBundle G X ≌ ContinuousBundle G X :=
  AtlasBundle.equivalence G X

/-- The equivalence preserves sums and tensor products on K⁰. -/
def bundle_ring_IV_10_21 (G : Type) [Group G] [Fintype G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] :
    AtlasK G X ≃+* ContinuousK G X :=
  atlasKEquiv G X

/-- Every atlas, including one of varying rank, admits a continuous equivariant
retract with the given family and with both maps continuous in its charts. -/
theorem atlas_retract_IV_10_21 {B : DiscreteBundle ℂ G X} {ι : Type*} (A : BundleAtlas B ι) :
    ∃ (V : FDRep ℂ G) (a : B ⟶ (fromPointBundle ℂ G X).obj V)
      (q : (fromPointBundle ℂ G X).obj V ⟶ B), A.Realizes a q ∧ Regular (q ≫ a) :=
  ⟨A.equivariant.ambient, A.equivariant.incl, A.equivariant.proj,
    A.realizes_equivariant, A.equivariant.regular⟩

omit [Fintype G] [CompactSpace X] [T2Space X] in
/-- Conversely every continuous equivariant projection determines local trivializations. -/
theorem retract_atlas_IV_10_21 (E : ContinuousBundle G X) :
    ∃ A : BundleAtlas E.family X, A.Realizes E.incl E.proj :=
  ⟨E.atlas, E.realizes_atlas⟩

open Bundle BundleAtlas

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (B : DiscreteBundle ℂ G X) [∀ x, TopologicalSpace (Fibres B x)]
  [TopologicalSpace (TotalSpace F (Fibres B))] [FiberBundle F (Fibres B)]
  [VectorBundle ℂ F (Fibres B)] (hB : ∀ g : G, Continuous (totalAction F B g))

/-- For a vector bundle with continuous action on its total space, the
equivariant product embedding has a continuous equivariant left inverse.
The representation is the space of functions on G with right translation. -/
theorem vector_bundle_retract_IV_10_21 :
    ∃ W : (ofVectorBundle F B hB).Weights,
      Topology.IsEmbedding (insertTotal F B hB W) ∧ Continuous (projectTotal F B hB W) ∧
      Function.LeftInverse (projectTotal F B hB W) (insertTotal F B hB W) ∧
      (∀ g v, insertTotal F B hB W (totalAction F B g v) =
        translate F B hB W g (insertTotal F B hB W v)) ∧
      (∀ g z, projectTotal F B hB W (translate F B hB W g z) =
        totalAction F B g (projectTotal F B hB W z)) :=
  ⟨(ofVectorBundle F B hB).weights, isEmbedding_insert _ _ _ _, continuous_project _ _ _ _,
    project_insert _ _ _ _, insert_action _ _ _ _, project_action _ _ _ _⟩

/-- On ordinary vector bundles the morphisms of the retract category are
exactly the equivariant linear families continuous on the total spaces. -/
theorem vector_bundle_maps_IV_10_21
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (C : DiscreteBundle ℂ G X) [∀ x, TopologicalSpace (Fibres C x)]
    [TopologicalSpace (TotalSpace H (Fibres C))] [FiberBundle H (Fibres C)]
    [VectorBundle ℂ H (Fibres C)] (hC : ∀ g : G, Continuous (totalAction H C g))
    (f : B ⟶ C) :
    Regular ((ofVectorBundle F B hB).equivariant.proj ≫ f ≫
      (ofVectorBundle H C hC).equivariant.incl) ↔ Continuous (totalMap F H f) :=
  regular_iff_continuous F B H C hB hC f

end TomDieck
