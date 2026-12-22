module

public import TopComb.Algebra.CategoryModules.EIExternalNatural
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The splitting sequence as an exact sequence of coefficient modules

For EI-categories both singular submodules have the endomorphism actions.
Consequently the right-exact sequence of I(11.31) is a sequence of right
modules at the pair of objects. Evaluation there is faithful and exact.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TopComb.EIExternal

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]

section Sum

variable (A B : Γᵒᵖ ⥤ ModuleCat.{u} R)

/-- Binary direct sum, using the pointwise product of modules. -/
def sum : Γᵒᵖ ⥤ ModuleCat.{u} R where
  obj z := ModuleCat.of R (A.obj z × B.obj z)
  map f := ModuleCat.ofHom ((A.map f).hom.prodMap (B.map f).hom)
  map_id z := by
    rw [A.map_id, B.map_id]
    exact ModuleCat.hom_ext LinearMap.prodMap_id
  map_comp f g := by
    rw [A.map_comp, B.map_comp]
    exact ModuleCat.hom_ext (LinearMap.prodMap_comp _ _ _ _).symm

/-- The map from the direct sum specified by its two restrictions. -/
def fromSum {A B D : Γᵒᵖ ⥤ ModuleCat.{u} R} (α : A ⟶ D) (β : B ⟶ D) : sum A B ⟶ D where
  app z := ModuleCat.ofHom ((α.app z).hom.coprod (β.app z).hom)
  naturality := by
    intro z z' f
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    change α.app z' (A.map f p.1) + β.app z' (B.map f p.2) =
      (D.map f).hom (α.app z p.1 + β.app z p.2)
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (α.naturality f) p.1)
      (ConcreteCategory.congr_hom (β.naturality f) p.2)

end Sum

variable [IsEICategory Γ] [IsEICategory Λ]
  (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) (x : Γ) (y : Λ)

/-- The singular part as a right module over the point category. -/
def singularModule : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj _ := ModuleCat.of R (singularPart M x)
  map g := ModuleCat.ofHom ((M.map g.unop.hom.op).hom.restrict
    (fun _ h => singularPart_le_comap M x g.unop.hom h))
  map_id z := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => Subtype.ext ?_
    change M.map (𝟙 _) a.val = a.val
    rw [M.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => Subtype.ext ?_
    change M.map (f.unop.hom.op ≫ g.unop.hom.op) a.val =
      M.map g.unop.hom.op (M.map f.unop.hom.op a.val)
    rw [M.map_comp]
    rfl

/-- Restriction of a module to the endomorphisms at the point. -/
abbrev atPoint := (restrictionFunctor R (pointInclusion x)).obj M

/-- Inclusion of the singular part. -/
def singularInclusion : singularModule M x ⟶ atPoint M x where
  app _ := ModuleCat.ofHom (singularPart M x).subtype
  naturality _ _ _ := rfl

/-- The left-hand term `M(x)ₛ ⊗ N(y) ⊕ M(x) ⊗ N(y)ₛ`. -/
abbrev relationModule := sum (pointTensor x y (singularModule M x) (atPoint N y))
  (pointTensor x y (atPoint M x) (singularModule N y))

/-- The map `j` including both terms, with the action of the pair of endomorphisms. -/
def relationMap : relationModule M N x y ⟶ pointTensor x y (atPoint M x) (atPoint N y) :=
  fromSum (Functor.whiskerLeft (pointFactors x y).op (map (singularInclusion M x) (𝟙 _)))
    (Functor.whiskerLeft (pointFactors x y).op (map (𝟙 _) (singularInclusion N y)))

/-- The tensor product of the two quotient projections as a map of point modules. -/
def projectionMap : pointTensor x y (atPoint M x) (atPoint N y) ⟶
    pointTensor x y ((splitting R x).obj M) ((splitting R y).obj N) :=
  Functor.whiskerLeft (pointFactors x y).op
    (map ((splittingProjection R x).app M) ((splittingProjection R y).app N))

theorem relationMap_projectionMap :
    relationMap M N x y ≫ projectionMap M N x y = 0 := by
  refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  exact ((exact_sequence M N x y).1 _).mpr ⟨z,rfl⟩

/-- The short complex displayed in I(11.31). -/
def sequence := ShortComplex.mk (relationMap M N x y) (projectionMap M N x y)
  (relationMap_projectionMap M N x y)

/-- The sequence is right exact in the category of right modules at `(x,y)`. -/
theorem sequence_exact : (sequence M N x y).Exact ∧ Epi (projectionMap M N x y) := by
  let F := (evaluation (PointCat (x,y))ᵒᵖ (ModuleCat.{u} R)).obj (op (pointObj (x,y)))
  have : F.Faithful := ⟨fun {_ _} {_ _} he => NatTrans.ext (funext fun _ => he)⟩
  constructor
  · apply ((sequence M N x y).exact_map_iff_of_faithful F).mp
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (exact_sequence M N x y).1
  · exact (NatTrans.epi_iff_epi_app _).mpr fun _ =>
      (ModuleCat.epi_iff_surjective _).mpr (exact_sequence M N x y).2

end TopComb.EIExternal
