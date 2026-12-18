module

public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology

public section

/-!
# Homology sections of Borel projections

An augmentation-preserving equivariant map from the singular chains of the
universal free space to those of its product with a `G`-space gives a section
of the Borel projection on homology. Projective-resolution comparison makes
the composite homotopic to the identity before passing to coinvariants.
-/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace TopComb.Volovikov

/-- The map on equivariant singular chains induced by the projection from the
product with the universal free space onto that free space. -/
def borelProjectionChainMap (k : Type) [CommRing k] (G Y : Type) [Group G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] :
    singularChainsRep k (TopCat.of (universalGSpace G × Y)) G ⟶
      singularChainsRep k (TopCat.of (universalGSpace G)) G :=
  singularChainsRepResMap k (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
    (φ := MonoidHom.id G) (fun _ _ => rfl)

/-- The projection on equivariant chains preserves the augmentation. -/
theorem borelProjectionChainMap_comp_augmentation (k : Type) [CommRing k] (G Y : Type) [Group G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] :
    borelProjectionChainMap k G Y ≫ singularChainsRepAugmentation k (TopCat.of (universalGSpace G)) G =
      singularChainsRepAugmentation k (TopCat.of (universalGSpace G × Y)) G := by
  apply (ChainComplex.toSingle₀Equiv _ (Rep.trivial k G k)).injective
  apply Subtype.ext
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, borelProjectionChainMap]
  exact singularChainsRepResMap_f_zero_comp_augmentation k
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (φ := MonoidHom.id G) (fun _ _ => rfl)

/-- Passing the equivariant chain projection to coinvariants gives the
singular chain map of the Borel projection. -/
def borelProjectionCoinvariantsArrowIso (k : Type) [CommRing k] (G Y : Type) [Group G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] :
    Arrow.mk ((((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (borelProjectionChainMap k G Y)) ≅
    Arrow.mk ((singularChains k).map (TopCat.ofHom (borelBaseProj G Y))) := by
  let E := TopCat.of (universalGSpace G)
  let D := TopCat.of (universalGSpace G × Y)
  let B := TopCat.of (classifyingSpace G)
  let X := TopCat.of (borelSpace G Y)
  let p : E ⟶ B := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let q : D ⟶ X := TopCat.ofHom ⟨fun z => borelMk G z.1 z.2, continuous_quotient_mk'⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have hq : IsQuotientCoveringMap q G := BalancedProduct.isQuotientCoveringMap_mk Y hp
  let f : D ⟶ E := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let b : X ⟶ B := TopCat.ofHom (borelBaseProj G Y)
  have hf (g : G) (x : D) : f (g • x) = (MonoidHom.id G) g • f x := rfl
  have hb : q ≫ b = f ≫ p := ConcreteCategory.hom_ext _ _
    fun x => borelBaseProj_mk x.1 x.2
  let U := Rep.trivial k G k
  let F := ((Rep.coinvariantsTensor k G).obj U).mapHomologicalComplex (ComplexShape.down ℕ)
  let r := borelProjectionChainMap k G Y
  let eD := hq.singularChainsRepCoinvariantsTensorIso k
  let eE := hp.singularChainsRepCoinvariantsTensorIso k
  have h : singularChainsCoinvariantsMap k f hf = F.map r :=
    (singularChainsCoinvariantsMap_eq_coinvariantsTensorChainMap k f hf).trans
      (MonoidHom.coinvariantsTensorChainMap_id (A := U) r)
  refine Arrow.isoMk eD eE ?_
  exact ((congrArg (· ≫ eE.hom) h.symm).trans
    (hq.singularChainsRepCoinvariantsTensorIso_naturality k hp f hf b hb)).symm

/-- A section on homology of the Borel projection, obtained from an
augmentation-preserving equivariant chain map on the total spaces. -/
def splitEpi_borelBaseProj_singularHomologyMap_of_augmented_chainMap
    (k : Type) [CommRing k] (G Y : Type) [Group G] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y]
    (s : singularChainsRep k (TopCat.of (universalGSpace G)) G ⟶
      singularChainsRep k (TopCat.of (universalGSpace G × Y)) G)
    (hs : s ≫ singularChainsRepAugmentation k (TopCat.of (universalGSpace G × Y)) G =
      singularChainsRepAugmentation k (TopCat.of (universalGSpace G)) G)
    (n : ℕ) :
    SplitEpi (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom (borelBaseProj G Y))) := by
  classical
  let E := TopCat.of (universalGSpace G)
  let D := TopCat.of (universalGSpace G × Y)
  let B := TopCat.of (classifyingSpace G)
  let X := TopCat.of (borelSpace G Y)
  let b : X ⟶ B := TopCat.ofHom (borelBaseProj G Y)
  let CE := singularChainsRep k E G
  let CD := singularChainsRep k D G
  let U := Rep.trivial k G k
  let πE := singularChainsRepAugmentation k E G
  let πD := singularChainsRepAugmentation k D G
  let r : CD ⟶ CE := borelProjectionChainMap k G Y
  have hr : r ≫ πE = πD := borelProjectionChainMap_comp_augmentation k G Y
  have hcomp : (s ≫ r) ≫ πE = πE :=
    (Category.assoc s r πE).trans ((congrArg (s ≫ ·) hr).trans hs)
  let P := singularChainsResolution k E G
  let single := ChainComplex.single₀ (Rep k G)
  have hid : πE ≫ single.map (𝟙 U) = πE :=
    (congrArg (πE ≫ ·) (single.map_id U)).trans (Category.comp_id _)
  let H : Homotopy (s ≫ r) (𝟙 CE) :=
    ProjectiveResolution.liftHomotopy (P := P) (Q := P) (𝟙 U) _ _
      (hcomp.trans hid.symm) ((Category.id_comp _).trans hid.symm)
  let C := (Rep.coinvariantsTensor k G).obj U
  let F := C.mapHomologicalComplex (ComplexShape.down ℕ)
  let e := borelProjectionCoinvariantsArrowIso k G Y
  let eD : F.obj CD ≅ (singularChains k).obj X := Arrow.leftFunc.mapIso e
  let eE : F.obj CE ≅ (singularChains k).obj B := Arrow.rightFunc.mapIso e
  have hnat : F.map r ≫ eE.hom = eD.hom ≫ (singularChains k).map b := e.hom.w.symm
  have hH : HomologicalComplex.homologyMap (F.map (s ≫ r)) n = 𝟙 _ := by
    have h : HomologicalComplex.homologyMap (F.map (s ≫ r)) n =
        HomologicalComplex.homologyMap (F.map (𝟙 CE)) n := (C.mapHomotopy H).homologyMap_eq n
    rw [F.map_id, HomologicalComplex.homologyMap_id] at h
    exact h
  let t := eE.inv ≫ F.map s ≫ eD.hom
  have ht : t ≫ (singularChains k).map b = eE.inv ≫ F.map (s ≫ r) ≫ eE.hom := by
    simp only [t, Category.assoc]
    rw [← hnat, ← Category.assoc (F.map s), ← F.map_comp]
  refine ⟨HomologicalComplex.homologyMap t n, ?_⟩
  change HomologicalComplex.homologyMap t n ≫
    HomologicalComplex.homologyMap ((singularChains k).map b) n = 𝟙 _
  rw [← HomologicalComplex.homologyMap_comp, ht, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, hH, Category.id_comp,
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id]

/-- If equivariant singular chains of the product admit a lift of the
universal augmentation, the Borel projection is onto on homology in every
degree. -/
theorem epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap
    (k : Type) [CommRing k] (G Y : Type) [Group G] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y]
    (s : singularChainsRep k (TopCat.of (universalGSpace G)) G ⟶
      singularChainsRep k (TopCat.of (universalGSpace G × Y)) G)
    (hs : s ≫ singularChainsRepAugmentation k (TopCat.of (universalGSpace G × Y)) G =
      singularChainsRepAugmentation k (TopCat.of (universalGSpace G)) G)
    (n : ℕ) :
    Epi (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom (borelBaseProj G Y))) :=
  (splitEpi_borelBaseProj_singularHomologyMap_of_augmented_chainMap k G Y s hs n).epi

end TopComb.Volovikov
