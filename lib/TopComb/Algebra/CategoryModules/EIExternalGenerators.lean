module

public import TopComb.Algebra.CategoryModules.EIExternal

/-!
# Generators for extension from a point

An element `a` of the coefficient module at `x` gives a generator `[a,f]`
for every arrow `f : i ⟶ x`. A family of linear maps indexed by those
arrows defines a map out of the extension if it respects the action at `x`.
This presentation is used to compare external tensor products in I(11.30).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TopComb.EIExternal

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {x i i' : Γ}
    (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R)

/-- The coefficient module, evaluated at the sole object of the point category. -/
abbrev Coeff := A.obj (op (pointObj x))

/-- The extension of the coefficient module to the ambient category. -/
abbrev extModule := CatTensor.bimodule A (indBimodule R (pointInclusion x))

/-- The right action of an endomorphism on coefficients. -/
abbrev act (h : x ⟶ x) : Coeff A →ₗ[R] Coeff A :=
  (A.map (InducedCategory.homMk h : pointObj x ⟶ pointObj x).op).hom

/-- The generator `[a,f]` is linear in its coefficient. -/
def gen (f : i ⟶ x) : Coeff A →ₗ[R] (extModule A).obj (op i) :=
  (CatTensor.bimoduleMk A (indBimodule R (pointInclusion x)) (op i) (pointObj x)).flip
    (Finsupp.single f 1)

theorem gen_act (f : i ⟶ x) (h : x ⟶ x) (a : Coeff A) :
    gen A f (act A h a) = gen A (f ≫ h) a := by
  let g := (InducedCategory.homMk h : pointObj x ⟶ pointObj x)
  have he := CatTensor.bimoduleMk_balanced A (indBimodule R (pointInclusion x)) (op i)
    g a (Finsupp.single f 1)
  refine he.trans ?_
  apply congrArg (CatTensor.bimoduleMk A (indBimodule R (pointInclusion x)) (op i) (pointObj x) a)
  change Finsupp.lmapDomain R R (fun k => k ≫ h) (Finsupp.single f 1) =
    Finsupp.single (f ≫ h) 1
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem map_gen (t : i' ⟶ i) (f : i ⟶ x) (a : Coeff A) :
    (extModule A).map t.op (gen A f a) = gen A (t ≫ f) a := by
  have he := CatTensor.bimodule_map_mk A (indBimodule R (pointInclusion x)) t.op
    (pointObj x) a (Finsupp.single f 1)
  refine he.trans ?_
  apply congrArg
    (CatTensor.bimoduleMk A (indBimodule R (pointInclusion x)) (op i') (pointObj x) a)
  change Finsupp.lmapDomain R R (fun k => t ≫ k) (Finsupp.single f 1) =
    Finsupp.single (t ≫ f) 1
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem map_coeff_gen {A' : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R} (φ : A ⟶ A')
    (f : i ⟶ x) (a : Coeff A) :
    ((inductionFunctor R (pointInclusion x)).map φ).app (op i) (gen A f a) =
      gen A' f (φ.app (op (pointObj x)) a) :=
  inductionFunctor_map_app_mk (pointInclusion x) φ (op i) (pointObj x) a (Finsupp.single f 1)

variable {V : Type u} [AddCommGroup V] [Module R V]

/-- Linear maps out of an extension are determined by these generators. -/
theorem gen_ext {s t : (extModule A).obj (op i) →ₗ[R] V}
    (h : ∀ (f : i ⟶ x) a, s (gen A f a) = t (gen A f a)) : s = t := by
  refine CatTensor.bimodule_ext fun z a w => ?_
  change (i ⟶ x) →₀ R at w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w v hw hv => simp only [map_add, hw, hv]
  | single f r =>
    have hw : Finsupp.single f r = r • Finsupp.single f (1 : R) := by simp
    rw [hw, map_smul, map_smul, map_smul]
    exact congrArg (r • ·) (h f a)

variable (k : (i ⟶ x) → Coeff A →ₗ[R] V)
  (hk : ∀ (f : i ⟶ x) (g : x ⟶ x) a, k f (act A g a) = k (f ≫ g) a)

/-- Extend the family of maps linearly in the arrow variable. -/
def genBalanced (hk : ∀ (f : i ⟶ x) (g : x ⟶ x) a, k f (act A g a) = k (f ≫ g) a) :
    CatTensor.Balanced A (indBimodule R (pointInclusion x) ⋙ (evaluation _ _).obj (op i)) V where
  toFun _ := (Finsupp.lift (Coeff A →ₗ[R] V) R (i ⟶ x) k).flip
  balanced {z z'} g a w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w v hw hv => simp only [map_add, hw, hv]
    | single f r =>
      have he : (indBimodule R (pointInclusion x) ⋙ (evaluation _ _).obj (op i)).map g
          (Finsupp.single f r) = Finsupp.single (f ≫ g.hom) r := by
        change Finsupp.lmapDomain R R (fun v => v ≫ g.hom) (Finsupp.single f r) = _
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [he]
      simp
      exact congrArg (r • ·) (hk f g.hom a)

/-- A balanced family determines a linear map out of the extension. -/
def genDesc (hk : ∀ (f : i ⟶ x) (g : x ⟶ x) a, k f (act A g a) = k (f ≫ g) a) :
    (extModule A).obj (op i) →ₗ[R] V := CatTensor.lift (genBalanced A k hk)

@[simp]
theorem genDesc_gen (f : i ⟶ x) (a : Coeff A) :
    genDesc A k hk (gen A f a) = k f a := by
  change CatTensor.lift (genBalanced A k hk) (CatTensor.mk A _ (pointObj x) a
    (Finsupp.single f 1)) = _
  rw [CatTensor.lift_mk]
  simp [genBalanced]

end TopComb.EIExternal
