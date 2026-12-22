module

public import TopComb.Cohomology.SpherePeriodForget
public import TopComb.GCW.Obstruction
public import TauCeti.AlgebraicTopology.Cellular.Naturality

/-!
# Equivariant cellular and singular homology

A discrete group's cellular action on an absolute equivariant CW complex
induces the given action on singular homology. This lets the orientation
and the sphere hypotheses be stated directly on the space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Topology TauCeti Set

namespace TopComb.SpherePeriod

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))

local notation "A" => ModuleCat.of ℤ ℤ
local notation "U" => (univ : Set X)

/-- The underlying cellular complex is the ordinary one. -/
def ordinary :
    letI := K.toRelCWComplex
    forgetComplex (K.cellularChains ℤ) ≅ cellularChainComplex U A := by
  let := K.toRelCWComplex
  refine Hom.isoOfComponents (fun i => (eqToIso (cellularChainComplex_X U A i)).symm)
    (fun i j hij => ?_)
  obtain rfl : j + 1 = i := hij
  have hd : (forgetComplex (K.cellularChains ℤ)).d (j + 1) j =
      cellularDifferential U A j := ModuleCat.hom_ext (K.cellularChains_d_hom ℤ j)
  rw [hd]
  change eqToHom (cellularChainComplex_X U A (j + 1)).symm ≫
      (cellularChainComplex U A).d (j + 1) j =
    cellularDifferential U A j ≫ eqToHom (cellularChainComplex_X U A j).symm
  rw [cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem ordinary_natural (g : G) :
    letI := K.toRelCWComplex
    action (K.cellularChains ℤ) g ≫ (ordinary K).hom =
      (ordinary K).hom ≫ cellularChainComplexMap U U (K.isCellular_smulHom g) A := by
  let := K.toRelCWComplex
  ext i : 1
  change cellularChainGroupMap U U (K.isCellular_smulHom g) A i ≫
      eqToHom (cellularChainComplex_X U A i).symm =
    eqToHom (cellularChainComplex_X U A i).symm ≫
      (cellularChainComplexMap U U (K.isCellular_smulHom g) A).f i
  rw [cellularChainComplexMap_f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-- The cellular comparison after forgetting the action. -/
def singular (n : ℕ) :
    (forgetComplex (K.cellularChains ℤ)).homology n ≅ (underlying G).obj (homologyRep G ℤ X n) :=
  letI := K.toRelCWComplex
  letI := RelCWComplex.toCWComplex U
  (homologyFunctor _ _ n).mapIso (ordinary K) ≪≫ cellularSingularHomologyIsoOfCWComplex U A n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X))

theorem singular_natural (n : ℕ) (g : G) :
    homologyMap (action (K.cellularChains ℤ) g) n ≫ (singular K n).hom =
      (singular K n).hom ≫ (act g).app (homologyRep G ℤ X n) := by
  let := K.toRelCWComplex
  let := RelCWComplex.toCWComplex U
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A
  let u : TopCat.of U ≅ TopCat.of X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have hu : F.map (K.smulHom g) ≫ F.map u.hom = F.map u.hom ≫ F.map (smulTop G X g) := by
    rw [← F.map_comp, ← F.map_comp]
    rfl
  let e := cellularSingularHomologyIsoOfCWComplex U A n
  change homologyMap (action (K.cellularChains ℤ) g) n ≫
      homologyMap (ordinary K).hom n ≫ e.hom ≫ F.map u.hom =
    (homologyMap (ordinary K).hom n ≫ e.hom ≫ F.map u.hom) ≫ F.map (smulTop G X g)
  rw [← Category.assoc, ← homologyMap_comp, ordinary_natural, homologyMap_comp,
    Category.assoc, ← Category.assoc (homologyMap (cellularChainComplexMap _ _ _ _) _),
    cellularSingularHomologyIsoOfCWComplex_hom_naturality]
  simp only [Category.assoc, e]
  exact homologyMap (ordinary K).hom n ≫= (e.hom ≫= hu)

/-- Integral cellular homology is singular homology as a representation. -/
def equivariantComparison (n : ℕ) :
    (K.cellularChains ℤ).homology n ≅ homologyRep G ℤ X n :=
  homologyIso _ (singular K n) (singular_natural K n)

end TopComb.SpherePeriod
