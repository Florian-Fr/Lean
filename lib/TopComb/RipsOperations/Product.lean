module

public import TopComb.RipsOperations.TotalOperation

/-!
# Product formulas for total operations

In §3.5.3 of arXiv:2503.17130 the finite type assumption on one factor
gives a cohomology Künneth isomorphism. The image formula in Theorem B below
retains that assumption on Rips realizations. It is automatic if the first
metric space is finite. The kernel formula holds without this condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open TopComb.OperationStability
open scoped TensorProduct Classical

universe u

namespace TopComb.RipsOperations.TotalOperation

variable {k : Type u} [Field k] (P : TotalOperation k)
  {X Y Z X' Y' Z' : TopCat.{u}}

/-- The two images as a tensor product. -/
abbrev images (X Y : TopCat.{u}) :=
  LinearMap.range (P.app X) ⊗[k] LinearMap.range (P.app Y)

/-- Transfer a linear map on tensor products to the images of a total operation. -/
def transfer (b : (All k X ⊗[k] All k Y) →ₗ[k] All k Z) :
    P.images X Y →ₗ[k] LinearMap.range (P.app Z) :=
  (P.toImage Z).toLinearMap.comp (b.comp
    (TensorProduct.congr (P.toImage X).symm (P.toImage Y).symm).toLinearMap)

theorem transfer_bijective {b : (All k X ⊗[k] All k Y) →ₗ[k] All k Z}
    (hb : Function.Bijective b) : Function.Bijective (P.transfer b) :=
  (P.toImage Z).bijective.comp (hb.comp
    (TensorProduct.congr (P.toImage X).symm (P.toImage Y).symm).bijective)

theorem transfer_natural {b : (All k X ⊗[k] All k Y) →ₗ[k] All k Z}
    {b' : (All k X' ⊗[k] All k Y') →ₗ[k] All k Z'}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (hb : ∀ a, b (TensorProduct.map (pullAll k f) (pullAll k g) a) = pullAll k h (b' a))
    (a : P.images X' Y') :
    P.transfer b (TensorProduct.map (P.imageMap f) (P.imageMap g) a) =
      P.imageMap h (P.transfer b' a) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul x y =>
    simp only [transfer, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      TensorProduct.map_tmul, fromImage_imageMap, imageMap_toImage]
    exact congrArg (P.toImage Z) (hb ((P.toImage X').symm x ⊗ₜ[k] (P.toImage Y').symm y))

/-- Image comparison of §3.5.3 on ordinary products of spaces. -/
theorem cross_image (Y : TopCat.{u}) (hx : FiniteType k X) :
    Function.Bijective (P.transfer (totalCross k X Y)) :=
  P.transfer_bijective (totalCross_bijective k Y hx)

theorem cross_image_natural (f : X ⟶ X') (g : Y ⟶ Y') (a : P.images X' Y') :
    P.transfer (totalCross k X Y) (TensorProduct.map (P.imageMap f) (P.imageMap g) a) =
      P.imageMap (f ⊗ₘ g) (P.transfer (totalCross k X' Y') a) :=
  P.transfer_natural f g _ (totalCross_natural k f g) a

variable (U V : Type u) [MetricSpace U] [MetricSpace V]

/-- The persistent image decomposition from Theorem B. -/
def ImageProduct : Prop :=
  ∃ e : ∀ r, P.images ((openRips U).obj r) ((openRips V).obj r) ≃ₗ[k]
      LinearMap.range (P.app ((openRips (U × V)).obj r)),
    ∀ ⦃r s⦄ (h : r ≤ s) (a : P.images ((openRips U).obj s) ((openRips V).obj s)),
      e r (TensorProduct.map (P.imageMap ((openRips U).map (homOfLE h)))
        (P.imageMap ((openRips V).map (homOfLE h))) a) =
        P.imageMap ((openRips (U × V)).map (homOfLE h)) (e s a)

/-- Theorem B of arXiv:2503.17130, image part, with the finite type condition of §3.5.3. -/
theorem image_product (hu : ∀ r, FiniteType k ((openRips U).obj r)) : P.ImageProduct U V :=
  ⟨fun r => LinearEquiv.ofBijective (P.transfer (vrCross k U V r))
      (P.transfer_bijective (vrCross_bijective k U V r (hu r))),
    fun _ _ h a => P.transfer_natural _ _ _ (vrCross_natural k U V h) a⟩

/-- Theorem B with one finite metric factor. -/
theorem image_product_of_finite [Finite U] : P.ImageProduct U V :=
  P.image_product U V (finiteType_rips k U)

/-- Theorem B of arXiv:2503.17130, kernel formula of §3.5.4 for arbitrary metric spaces. -/
theorem kernel_product :
    ∃ e : ∀ r, (LinearMap.ker (P.app ((openRips U).obj r)) ⊗[k]
        LinearMap.ker (P.app ((openRips V).obj r))) ≃ₗ[k]
        LinearMap.ker (P.app ((openRips (U × V)).obj r)),
      ∀ ⦃r s⦄ (h : r ≤ s)
        (a : LinearMap.ker (P.app ((openRips U).obj s)) ⊗[k]
          LinearMap.ker (P.app ((openRips V).obj s))),
        e r (TensorProduct.map (P.kernelMap ((openRips U).map (homOfLE h)))
          (P.kernelMap ((openRips V).map (homOfLE h))) a) =
          P.kernelMap ((openRips (U × V)).map (homOfLE h)) (e s a) := by
  have h₁ := P.kernel_subsingleton
  have h₂ := P.tensor_kernel_subsingleton
  exact ⟨fun _ => LinearEquiv.ofSubsingleton _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩

end TopComb.RipsOperations.TotalOperation
