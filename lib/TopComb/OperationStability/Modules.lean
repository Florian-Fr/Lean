module

public import TopComb.OperationStability.Operation
public import TopComb.OperationStability.Interleaving
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The image and kernel persistence modules

Apply the linear operation to obtain a diagram of arrows of vector spaces.
Taking images and kernels then gives the two persistence modules of
Medina-Mardones and Zhou. Arrows in the opposite category record pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

universe u

namespace TopComb.OperationStability

variable {k : Type u} [Field k] {l m : ℕ}

section

variable (k : Type u) [Field k]

/-- The range of a linear map, functorial on commutative squares. -/
def takeImage : Arrow (ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj a := ModuleCat.of k (LinearMap.range a.hom.hom)
  map {a b} f := ModuleCat.ofHom (f.right.hom.restrict (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.left x, ConcreteCategory.congr_hom (Arrow.w f) x⟩))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The null space of a linear map, functorial on commutative squares. -/
def takeKernel : Arrow (ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj a := ModuleCat.of k (LinearMap.ker a.hom.hom)
  map {a b} f := ModuleCat.ofHom (f.left.hom.restrict (by
    intro x hx
    change a.hom x = 0 at hx
    change b.hom (f.left x) = 0
    rw [show b.hom (f.left x) = f.right (a.hom x) from
      ConcreteCategory.congr_hom (Arrow.w f) x, hx, map_zero]))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end

namespace Operation

variable (θ : Operation k l m)

/-- The naturality squares of the extended operation. -/
def arrows : TopCat.{u} ⥤ (Arrow (ModuleCat.{u} k))ᵒᵖ where
  obj X := Opposite.op (Arrow.mk (θ.extend X))
  map f := (Arrow.homMk (pull k l f) (pull k m f) (θ.extend_natural f)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    exact Arrow.hom_ext _ _ (TopCat.singularCohomologyMap_id X l)
      (TopCat.singularCohomologyMap_id X m)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact Arrow.hom_ext _ _ (TopCat.singularCohomologyMap_comp f g l)
      (TopCat.singularCohomologyMap_comp f g m)

/-- The action on a space agrees with the prescribed map on every CW complex. -/
theorem arrows_obj {X : TopCat.{u}} (h : Cellular X) :
    (θ.arrows.obj X).unop.hom = θ.app X h := θ.extend_eq h

/-- Cohomology operations turn weak homotopy equivalences into isomorphisms of arrows. -/
theorem arrows_iso {X Y : TopCat.{u}} {f : X ⟶ Y} (h : f.hom.IsWeakHomotopyEquivalence) :
    IsIso (θ.arrows.map f) := by
  have hl : IsIso (θ.arrows.map f).unop.left := pull_iso k l h
  have hm : IsIso (θ.arrows.map f).unop.right := pull_iso k m h
  have hi := Arrow.isIso_of_isIso_left_of_isIso_right (θ.arrows.map f).unop
  exact inferInstanceAs (IsIso (θ.arrows.map f).unop.op)

theorem invariant_arrows : Invariant θ.arrows := by
  intro X Y f g h
  apply Quiver.Hom.unop_inj
  exact Arrow.hom_ext _ _ (pull_homotopic k l h) (pull_homotopic k m h)

/-- The image functor of the operation. -/
abbrev image : TopCat.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ := θ.arrows ⋙ (takeImage k).op

/-- The kernel functor of the operation. -/
abbrev kernel : TopCat.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ := θ.arrows ⋙ (takeKernel k).op

/-- On a CW complex the image consists of exactly the values of the given operation. -/
theorem image_obj {X : TopCat.{u}} (h : Cellular X) :
    (θ.image.obj X).unop = ModuleCat.of k (LinearMap.range (θ.app X h).hom) := by
  change ModuleCat.of k (LinearMap.range (θ.extend X).hom) = _
  rw [θ.extend_eq h]

/-- On a CW complex the kernel consists of the classes killed by the operation. -/
theorem kernel_obj {X : TopCat.{u}} (h : Cellular X) :
    (θ.kernel.obj X).unop = ModuleCat.of k (LinearMap.ker (θ.app X h).hom) := by
  change ModuleCat.of k (LinearMap.ker (θ.extend X).hom) = _
  rw [θ.extend_eq h]

theorem invariant_image : Invariant θ.image :=
  fun f g h => congrArg (takeImage k).op.map (θ.invariant_arrows f g h)

theorem invariant_kernel : Invariant θ.kernel :=
  fun f g h => congrArg (takeKernel k).op.map (θ.invariant_arrows f g h)

end Operation
end TopComb.OperationStability
