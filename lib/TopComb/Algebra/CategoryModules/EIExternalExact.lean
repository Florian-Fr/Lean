module

public import TopComb.Algebra.CategoryModules.EIExternal

/-!
# The exact sequence for splitting an external tensor product

The two singular submodules give two linear maps into the tensor product.
Their sum has image precisely the singular part at the pair of objects. The
kernel of the tensor of the quotient maps is the same sum, with no flatness
assumption on either module (tom Dieck I(11.31), (11.32)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TopComb.EIExternal

variable {R : Type u} [CommRing R]

section Linear

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
  (S : Submodule R U) (T : Submodule R V)

/-- The sum of the two maps induced by the inclusions of the submodules. -/
def relations : ((S ⊗[R] V) × (U ⊗[R] T)) →ₗ[R] U ⊗[R] V :=
  (TensorProduct.map S.subtype LinearMap.id).coprod (TensorProduct.map LinearMap.id T.subtype)

theorem range_relations :
    LinearMap.range (relations S T) =
      LinearMap.range (TensorProduct.map S.subtype (LinearMap.id : V →ₗ[R] V)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : U →ₗ[R] U) T.subtype) :=
  LinearMap.range_coprod _ _

/-- The quotient by the image of `relations` is the tensor product of the quotients. -/
def quotientEquiv :
    ((U ⊗[R] V) ⧸ LinearMap.range (relations S T)) ≃ₗ[R] (U ⧸ S) ⊗[R] (V ⧸ T) :=
  (Submodule.quotEquivOfEq _ _ (range_relations S T)).trans
    (TensorProduct.quotientTensorQuotientEquiv S T).symm

theorem quotientEquiv_mk (t : U ⊗[R] V) :
    quotientEquiv S T (Submodule.Quotient.mk t) = TensorProduct.map S.mkQ T.mkQ t := by
  have he : (quotientEquiv S T).toLinearMap.comp (LinearMap.range (relations S T)).mkQ =
      TensorProduct.map S.mkQ T.mkQ := TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun he t

/-- The exact sequence with both submodules at once. There is no assertion of
injectivity for its first arrow. -/
theorem exact_relations :
    Function.Exact (relations S T) (TensorProduct.map S.mkQ T.mkQ) ∧
      Function.Surjective (TensorProduct.map S.mkQ T.mkQ) := by
  constructor
  · apply LinearMap.exact_iff.mpr
    ext t
    rw [LinearMap.mem_ker, ← quotientEquiv_mk, map_eq_zero_iff _ (quotientEquiv S T).injective,
      Submodule.Quotient.mk_eq_zero]
  · intro z
    obtain ⟨t, rfl⟩ := (quotientEquiv S T).surjective z
    obtain ⟨w, rfl⟩ := (LinearMap.range (relations S T)).mkQ_surjective t
    exact ⟨w, (quotientEquiv_mk S T w).symm⟩

end Linear

variable {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]
    (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) (x : Γ) (y : Λ)

/-- The first arrow `j` of I(11.31). A binary direct sum of modules is a product. -/
abbrev j := relations (singularPart M x) (singularPart N y)

/-- The last arrow of I(11.31), the tensor product of the two projections. -/
abbrev projection := TensorProduct.map (singularPart M x).mkQ (singularPart N y).mkQ

/-- **I(11.31).** The quotient tensor is the cokernel of the sum of the two
inclusions tensored with the identity. -/
theorem exact_sequence :
    Function.Exact (j M N x y) (projection M N x y) ∧
      Function.Surjective (projection M N x y) :=
  exact_relations _ _

/-- The image of `j` is the singular part at the pair. In particular all the
generators in I(11.32) lie in this image. -/
theorem singularPart_eq_range :
    singularPart (tensor M N) (x,y) = LinearMap.range (j M N x y) := by
  rw [j, range_relations]
  apply le_antisymm
  · rw [singularPart_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,f,g,h,m,n,rfl⟩
    rcases h with hf | hg
    · exact Submodule.mem_sup_left
        ⟨(⟨_, map_mem_singularPart M f hf m⟩ : singularPart M x) ⊗ₜ[R] N.map g.op n, rfl⟩
    · exact Submodule.mem_sup_right
        ⟨M.map f.op m ⊗ₜ[R] (⟨_, map_mem_singularPart N g hg n⟩ : singularPart N y), rfl⟩
  · apply sup_le
    · rw [TensorProduct.range_map_eq_span_tmul]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m,n,rfl⟩
      exact singular_left M N x y m.val m.property n
    · rw [TensorProduct.range_map_eq_span_tmul]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m,n,rfl⟩
      exact singular_right M N x y m n.val n.property

theorem ker_projection :
    LinearMap.ker (projection M N x y) = singularPart (tensor M N) (x,y) :=
  (LinearMap.exact_iff.mp (exact_sequence M N x y).1).trans (singularPart_eq_range M N x y).symm

/-- The splitting comparison in the direction taking a tensor of classes
to the class of the tensor. -/
def splitEquiv :
    ((M.obj (op x) ⧸ singularPart M x) ⊗[R] (N.obj (op y) ⧸ singularPart N y)) ≃ₗ[R]
      ((tensor M N).obj (op (x,y)) ⧸ singularPart (tensor M N) (x,y)) :=
  (quotientEquiv (singularPart M x) (singularPart N y)).symm.trans
    (Submodule.quotEquivOfEq _ _ (singularPart_eq_range M N x y).symm)

theorem splitEquiv_mk (m : M.obj (op x)) (n : N.obj (op y)) :
    splitEquiv M N x y (Submodule.Quotient.mk m ⊗ₜ[R] Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (m ⊗ₜ[R] n) := rfl

variable [IsEICategory Γ] [IsEICategory Λ]

/-- **I(11.31), conclusion.** Splitting the external product agrees with
forming the external product of the two splittings, as a module for the
endomorphisms of the pair. -/
def splittingIso :
    pointTensor x y ((splitting R x).obj M) ((splitting R y).obj N) ≅
      (splitting R (x,y)).obj (tensor M N) :=
  NatIso.ofComponents (fun _ => (splitEquiv M N x y).toModuleIso) (by
    intro a b g
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun m n => ?_
    obtain ⟨m', rfl⟩ := (singularPart M x).mkQ_surjective m
    obtain ⟨n', rfl⟩ := (singularPart N y).mkQ_surjective n
    rfl)

theorem splittingIso_hom_mk (a : (PointCat (x,y))ᵒᵖ) (m : M.obj (op x)) (n : N.obj (op y)) :
    (splittingIso M N x y).hom.app a
      (Submodule.Quotient.mk m ⊗ₜ[R] Submodule.Quotient.mk n) =
        Submodule.Quotient.mk (m ⊗ₜ[R] n) := rfl

end TopComb.EIExternal
