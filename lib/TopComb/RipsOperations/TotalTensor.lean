module

public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth

/-!
# Totalizing the graded tensor product

The direct sum over total degree of the graded tensor product is naturally
the ordinary tensor product of the two direct sums. This gives linear maps
on the ungraded spaces carrying total cohomology operations.
-/

@[expose] public section

noncomputable section

open CategoryTheory GradedObject.Monoidal
open scoped TensorProduct DirectSum Classical

universe u

namespace TopComb.RipsOperations

variable {k : Type u} [Field k] (V W : GradedObject ℕ (ModuleCat.{u} k))

/-- The sum of all homogeneous subspaces. -/
abbrev Total := ⨁ i, V i

/-- The tensor summands indexed separately by the two degrees. -/
abbrev Pairs := ⨁ i : ℕ × ℕ, V i.1 ⊗[k] W i.2

/-- Group summands of the same total degree. -/
def group : Pairs V W →ₗ[k] Total (tensorObj V W) :=
  DirectSum.toModule k _ _ fun i =>
    (DirectSum.lof k _ _ (i.1 + i.2)).comp (ιTensorObj V W i.1 i.2 _ rfl).hom

/-- Keep the bidegrees separate. -/
def separate : Total (tensorObj V W) →ₗ[k] Pairs V W :=
  DirectSum.toModule k _ _ fun _ =>
    (tensorObjDesc (X₁ := V) (X₂ := W) (A := ModuleCat.of k (Pairs V W))
      (fun i j _ => ModuleCat.ofHom
        (DirectSum.lof k _ (fun a : ℕ × ℕ => V a.1 ⊗[k] W a.2) (i,j)))).hom

theorem separate_lof (i j : ℕ) (z : V i ⊗[k] W j) :
    separate V W (DirectSum.lof k _ _ (i + j) (ιTensorObj V W i j _ rfl z)) =
      DirectSum.lof k _ _ (i, j) z := by
  rw [separate, DirectSum.toModule_lof]
  exact ConcreteCategory.congr_hom (ι_tensorObjDesc (X₁ := V) (X₂ := W)
    (A := ModuleCat.of k (Pairs V W)) (fun a b _ => ModuleCat.ofHom
      (DirectSum.lof k _ (fun p : ℕ × ℕ => V p.1 ⊗[k] W p.2) (a,b))) i j rfl) z

theorem group_lof (i j : ℕ) (z : V i ⊗[k] W j) :
    group V W (DirectSum.lof k _ _ (i,j) z) =
      DirectSum.lof k _ _ (i + j) (ιTensorObj V W i j _ rfl z) := by
  rw [group, DirectSum.toModule_lof]
  rfl

theorem tensor_ext {n : ℕ} {A : Type u} [AddCommGroup A] [Module k A]
    {f g : ↑(tensorObj V W n) →ₗ[k] A}
    (h : ∀ i j (hi : i + j = n) (z : V i ⊗[k] W j),
      f (ιTensorObj V W i j n hi z) = g (ιTensorObj V W i j n hi z)) : f = g := by
  have hh : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    tensorObj_ext _ _ (fun i j hi => ModuleCat.hom_ext (LinearMap.ext (h i j hi)))
  exact congrArg ModuleCat.Hom.hom hh

/-- Reindex the graded tensor product by bidegrees. -/
def byDegree : Pairs V W ≃ₗ[k] Total (tensorObj V W) :=
  LinearEquiv.ofLinearMap (group V W) (separate V W) (by
    apply DirectSum.linearMap_ext k
    intro n
    apply tensor_ext V W
    intro i j h z
    subst n
    simp only [LinearMap.comp_apply, separate_lof, group_lof, LinearMap.id_apply]) (by
    apply DirectSum.linearMap_ext k
    rintro ⟨i,j⟩
    exact LinearMap.ext fun z => by
      simp only [LinearMap.comp_apply, group_lof, separate_lof, LinearMap.id_apply])

/-- The ordinary tensor product of total spaces as a single direct sum by total degree. -/
def totalTensor : (Total V ⊗[k] Total W) ≃ₗ[k] Total (tensorObj V W) :=
  (TensorProduct.directSum k k (fun i => V i) (fun j => W j)).trans (byDegree V W)

theorem totalTensor_lof (i j : ℕ) (x : V i) (y : W j) :
    totalTensor V W (DirectSum.lof k _ _ i x ⊗ₜ[k] DirectSum.lof k _ _ j y) =
      DirectSum.lof k _ _ (i + j) (ιTensorObj V W i j _ rfl (x ⊗ₜ[k] y)) := by
  rw [totalTensor, LinearEquiv.trans_apply, TensorProduct.directSum_lof_tmul_lof]
  exact group_lof V W i j _

theorem totalTensor_ext {A : Type u} [AddCommGroup A] [Module k A]
    {f g : (Total V ⊗[k] Total W) →ₗ[k] A}
    (h : ∀ i j (x : V i) (y : W j),
      f (DirectSum.lof k _ _ i x ⊗ₜ[k] DirectSum.lof k _ _ j y) =
      g (DirectSum.lof k _ _ i x ⊗ₜ[k] DirectSum.lof k _ _ j y)) : f = g := by
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext k
  intro i
  apply LinearMap.ext
  intro x
  apply DirectSum.linearMap_ext k
  intro j
  exact LinearMap.ext (h i j x)

variable {V W} {V' W' : GradedObject ℕ (ModuleCat.{u} k)}

/-- The total linear map of a graded morphism. -/
def totalMap (f : V ⟶ V') : Total V →ₗ[k] Total V' :=
  DirectSum.lmap fun i => (f i).hom

theorem totalMap_lof (f : V ⟶ V') (i : ℕ) (x : V i) :
    totalMap f (DirectSum.lof k _ _ i x) = DirectSum.lof k _ _ i (f i x) := by
  simp [totalMap]

theorem totalTensor_natural (f : V ⟶ V') (g : W ⟶ W') :
    (totalMap (GradedObject.Monoidal.tensorHom f g)).comp (totalTensor V W).toLinearMap =
      (totalTensor V' W').toLinearMap.comp (TensorProduct.map (totalMap f) (totalMap g)) := by
  apply totalTensor_ext V W
  intro i j x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, totalMap_lof,
    totalTensor_lof]
  exact congrArg (DirectSum.lof k _ _ (i+j))
    (ConcreteCategory.congr_hom (ι_tensorHom f g i j _ rfl) (x ⊗ₜ[k] y))

end TopComb.RipsOperations
