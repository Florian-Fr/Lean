module

public import TopComb.BurnsideRing.CartanContinuousMaps
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous inverses on product bundles

Use a fixed basis on the ambient representation to express regularity as
continuity into a matrix space. Nonvanishing of the determinant gives an
equivariant inverse with continuous entries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

namespace Regular

variable (U : FGModuleCat.{0} ℂ)

abbrev Index := Fin (Module.finrank ℂ U)

def endLinear : (U ⟶ U) ≃ₗ[ℂ] Module.End ℂ U where
  toFun f := f.hom.hom
  invFun f := FGModuleCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Realize endomorphisms as matrices. -/
def matrix : (U ⟶ U) ≃ₗ[ℂ] Matrix (Index U) (Index U) ℂ :=
  (endLinear U).trans (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ U)).toLinearEquiv

theorem matrix_id : matrix U (𝟙 U) = 1 :=
  map_one (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ U))

theorem matrix_comp (f g : U ⟶ U) : matrix U (f ≫ g) = matrix U g * matrix U f :=
  map_mul (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ U)) g.hom.hom f.hom.hom

theorem matrix_continuous_iff (f : X → (U ⟶ U)) :
    MatrixContinuous f ↔ Continuous (fun x => matrix U (f x)) := by
  constructor
  · intro h
    exact continuous_matrix fun i j =>
      h ((Matrix.entryLinearMap ℂ ℂ i j).comp (matrix U).toLinearMap)
  · intro h l
    have e := (l.comp (matrix U).symm.toLinearMap).continuous_of_finiteDimensional.comp h
    simpa only [Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using e

theorem isIso_of_det (f : U ⟶ U) (hf : (matrix U f).det ≠ 0) : IsIso f := by
  refine ⟨⟨(matrix U).symm (matrix U f)⁻¹, ?_, ?_⟩⟩
  · apply (matrix U).injective
    rw [matrix_comp, matrix_id, LinearEquiv.apply_symm_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf)]
  · apply (matrix U).injective
    rw [matrix_comp, matrix_id, LinearEquiv.apply_symm_apply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf)]

theorem inverse_continuous {f g : X → (U ⟶ U)} (hf : MatrixContinuous f)
    (hl : ∀ x, f x ≫ g x = 𝟙 U) (hr : ∀ x, (matrix U (f x)).det ≠ 0) :
    MatrixContinuous g := by
  have he : (fun x => matrix U (g x)) = (fun x => (matrix U (f x))⁻¹) := by
    funext x
    apply Eq.symm
    apply Matrix.inv_eq_left_inv
    rw [← matrix_comp, hl, matrix_id]
  rw [matrix_continuous_iff, he, continuous_iff_continuousAt]
  intro x
  refine (continuousAt_matrix_inv _ ?_).comp
    (((matrix_continuous_iff U f).mp hf).continuousAt (x := x))
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (hr x)

variable {V : FDRep ℂ G}
  (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj V)

def det (x : X) : ℂ := (matrix V.V (f.app x)).det

theorem continuous_det (hf : Regular f) : Continuous (det f) :=
  ((matrix_continuous_iff V.V _).mp hf).matrix_det

omit [TopologicalSpace X] in
theorem isIso (hn : ∀ x, det f x ≠ 0) : IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro y
  obtain ⟨x, rfl⟩ := (ActionCategory.objEquiv G X).surjective y
  exact isIso_of_det V.V _ (hn x)

theorem inverse [IsIso f] (hf : Regular f) (hn : ∀ x, det f x ≠ 0) :
    Regular (inv f) := by
  unfold Regular at *
  refine inverse_continuous V.V hf ?_ hn
  intro x
  exact congrArg (fun u => NatTrans.app u (ActionCategory.objEquiv G X x))
    (IsIso.hom_inv_id f)

end Regular

end TopComb.BurnsideRing
