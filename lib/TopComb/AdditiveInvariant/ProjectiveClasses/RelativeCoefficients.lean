module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Relative singular chains and functors of coefficients

Let `F` be an exact functor between abelian categories which preserves coproducts. Then the relative
singular chains with coefficients in `F R` are the image under `F` of those with coefficients in
`R`, naturally in the pair (`TopPair.singularChainComplexCompIso`). Hence a map of pairs which
induces a quasi-isomorphism for the coefficients `R` induces one for `F R`, and conversely if `F`
reflects isomorphisms (`TopPair.quasiIso_singularChainComplexMap_iff`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v v' u u'

namespace TopPair

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [PreservesFiniteColimits F] (R : C)

/-- The relative singular chains with coefficients in `F R` as the image under `F` of those with
coefficients in `R`. -/
def singularChainComplexCompIso (P : TopPair.{w}) :
    (F.mapHomologicalComplex _).obj (P.singularChainComplex R) ≅
      P.singularChainComplex (F.obj R) :=
  CokernelCofork.mapIsoOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkSingularChainComplex R)
      (F.mapHomologicalComplex _))
    (P.isColimitCokernelCoforkSingularChainComplex (F.obj R))
    (Arrow.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app (TopCat.toSSet.obj P.snd))
      ((SSet.chainComplexFunctorObjCompMapIso F R).app (TopCat.toSSet.obj P.fst))
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality (TopCat.toSSet.map P.map)).symm)

theorem π_singularChainComplexCompIso_hom (P : TopPair.{w}) :
    (F.mapHomologicalComplex _).map (P.singularChainComplexπ R) ≫
        (singularChainComplexCompIso F R P).hom =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj P.fst) ≫
        P.singularChainComplexπ (F.obj R) :=
  (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkSingularChainComplex R)
    (F.mapHomologicalComplex _)).fac _ WalkingParallelPair.one

theorem singularChainComplexCompIso_naturality {P P' : TopPair.{w}} (f : P ⟶ P') :
    (F.mapHomologicalComplex _).map (singularChainComplexMap f R) ≫
        (singularChainComplexCompIso F R P').hom =
      (singularChainComplexCompIso F R P).hom ≫ singularChainComplexMap f (F.obj R) := by
  have : Epi (P.singularChainComplexπ R) :=
    (P.shortExact_singularChainComplexShortComplex R).epi_g
  have : Epi ((F.mapHomologicalComplex (.down ℕ)).map (P.singularChainComplexπ R)) :=
    inferInstance
  let N := F.mapHomologicalComplex (.down ℕ)
  let e := SSet.chainComplexFunctorObjCompMapIso F R
  refine (cancel_epi (N.map (P.singularChainComplexπ R))).1 ?_
  have h₁ := congrArg N.map (singularChainComplexπ_pair_naturality f R)
  have h₂ := e.hom.naturality (TopCat.toSSet.map (Hom.fst f))
  have h₃ := singularChainComplexπ_pair_naturality f (F.obj R)
  have h₄ := π_singularChainComplexCompIso_hom F R P
  have h₅ := π_singularChainComplexCompIso_hom F R P'
  have h₆ := (N.map_comp _ _).symm.trans (h₁.symm.trans (N.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₆).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₅).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₂).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₃).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₄.symm).trans <| Category.assoc _ _ _

/-- **A map of pairs is a quasi-isomorphism on relative singular chains with coefficients in `R`**
if and only if it is one with coefficients in `F R`, for an exact functor `F` which preserves
coproducts and reflects isomorphisms. -/
theorem quasiIso_singularChainComplexMap_iff [PreservesFiniteLimits F] [F.ReflectsIsomorphisms]
    {P P' : TopPair.{w}} (f : P ⟶ P') :
    QuasiIso (singularChainComplexMap f (F.obj R)) ↔ QuasiIso (singularChainComplexMap f R) := by
  have h : (singularChainComplexCompIso F R P).inv ≫
      (F.mapHomologicalComplex _).map (singularChainComplexMap f R) ≫
        (singularChainComplexCompIso F R P').hom = singularChainComplexMap f (F.obj R) := by
    rw [singularChainComplexCompIso_naturality, Iso.inv_hom_id_assoc]
  rw [← h, quasiIso_iff_comp_left, quasiIso_iff_comp_right,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

end TopPair
