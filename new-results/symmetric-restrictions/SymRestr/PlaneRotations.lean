module

public import SymRestr.Weights
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.Determinant

/-!
# Rotations in orthogonal planes

Let `V = W₁ ⊕ … ⊕ Wₛ` be an orthogonal decomposition of a Euclidean space into planes. The torus
`SO(W₁) × … × SO(Wₛ)` consists of the linear isometries of `V` that preserve every `Wⱼ` and have the
determinant `1` on it. An isometry `A : ℂˢ → V` gives such a decomposition into the images of the
coordinate lines, and `A` carries the rotations of the coordinates to this torus.

* `SymRestr.IsPlaneDecomposition W`: the subspaces `Wⱼ` are orthogonal planes with the sum `V`;
* `SymRestr.IsPlaneRotation W g`: the isometry `g` lies in `SO(W₁) × … × SO(Wₛ)`;
* `SymRestr.isPlaneDecomposition_coordPlane`, `SymRestr.IsPlaneRotation.exists_torusRotation`: the
  decomposition given by `A : ℂˢ → V` and its rotations.
-/

@[expose] public section

noncomputable section

open Module

namespace SymRestr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s : ℕ}

/-- The subspaces `W₁, …, Wₛ` are orthogonal planes with `V = W₁ ⊕ … ⊕ Wₛ`. -/
structure IsPlaneDecomposition (W : Fin s → Submodule ℝ V) : Prop where
  finrank_eq : ∀ j, finrank ℝ (W j) = 2
  orthogonal : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, inner ℝ x y = 0
  iSup_eq : ⨆ j, W j = ⊤

/-- The linear isometry `g` of `V` lies in `SO(W₁) × … × SO(Wₛ)`: it preserves every `Wⱼ` and its
restriction to `Wⱼ` has the determinant `1`. -/
def IsPlaneRotation (W : Fin s → Submodule ℝ V) (g : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∀ j, ∃ h : ∀ y ∈ W j, (g : V →ₗ[ℝ] V) y ∈ W j,
    LinearMap.det ((g : V →ₗ[ℝ] V).restrict h) = 1

/-- The inclusion of the coordinate line `j` of `ℂˢ`. -/
def coordIsometry (j : Fin s) : ℂ →ₗᵢ[ℝ] CSpace s where
  toFun := coordVec j
  map_add' a b := PiLp.single_add 2 j
  map_smul' c a := by
    ext i
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  norm_map' := norm_coordVec j

@[simp] theorem coordIsometry_apply (j : Fin s) (c : ℂ) : coordIsometry j c = coordVec j c := rfl

/-- The image of the coordinate line `j` under an isometry `A : ℂˢ → V`. -/
def coordPlane (A : CSpace s ≃ₗᵢ[ℝ] V) (j : Fin s) : Submodule ℝ V :=
  LinearMap.range (A.toLinearIsometry.comp (coordIsometry j)).toLinearMap

theorem isPlaneDecomposition_coordPlane (A : CSpace s ≃ₗᵢ[ℝ] V) :
    IsPlaneDecomposition (coordPlane A) where
  finrank_eq j := by
    rw [coordPlane, LinearMap.finrank_range_of_inj (LinearIsometry.injective _),
      Complex.finrank_real_complex]
  orthogonal i j hij := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine (A.inner_map_map _ _).trans ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : l = i
    · subst h
      simp [hij]
    · simp [h]
  iSup_eq := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨z, rfl⟩ := A.surjective y
    rw [← sum_coordVec z, map_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem j ⟨z j, rfl⟩

/-- The rotations of the planes given by an isometry `A : ℂˢ → V` are the rotations of the
coordinates of `ℂˢ`. -/
theorem IsPlaneRotation.exists_torusRotation {A : CSpace s ≃ₗᵢ[ℝ] V} {g : V ≃ₗᵢ[ℝ] V}
    (hg : IsPlaneRotation (coordPlane A) g) :
    ∃ t : Fin s → Circle, ∀ z, g (A z) = A (torusRotation s t z) := by
  have key (j : Fin s) : ∃ a : Circle, ∀ c : ℂ, g (A (coordVec j c)) = A (coordVec j (a * c)) := by
    obtain ⟨hW, hdet⟩ := hg j
    let e : ℂ ≃ₗᵢ[ℝ] coordPlane A j := (A.toLinearIsometry.comp (coordIsometry j)).equivRange
    have he (c : ℂ) : (e c : V) = A (coordVec j c) := rfl
    let f' : ℂ →ₗᵢ[ℝ] ℂ :=
      ⟨(e.symm.toLinearEquiv : coordPlane A j →ₗ[ℝ] ℂ) ∘ₗ (g : V →ₗ[ℝ] V).restrict hW ∘ₗ
        (e.toLinearEquiv : ℂ →ₗ[ℝ] coordPlane A j), fun c => by
          refine (e.symm.norm_map _).trans ?_
          refine Eq.trans ?_ (e.norm_map c)
          exact g.norm_map (e c : V)⟩
    let f : ℂ ≃ₗᵢ[ℝ] ℂ := f'.toLinearIsometryEquiv rfl
    have hf (c : ℂ) : A (coordVec j (f c)) = g (A (coordVec j c)) :=
      congrArg Subtype.val (e.apply_symm_apply ((g : V →ₗ[ℝ] V).restrict hW (e c)))
    have hdf : LinearMap.det (f.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = 1 := by
      rw [← hdet]
      exact LinearMap.det_conj ((g : V →ₗ[ℝ] V).restrict hW) e.symm.toLinearEquiv
    obtain ⟨a, h | h⟩ := linear_isometry_complex f
    · exact ⟨a, fun c => by rw [← hf, h, rotation_apply]⟩
    · exfalso
      have h1 : (f.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
        rw [h]
        rfl
      rw [h1, LinearMap.det_comp, det_rotation, Complex.det_conjLIE] at hdf
      norm_num at hdf
  choose t ht using key
  refine ⟨t, fun z => ?_⟩
  conv_lhs => rw [← sum_coordVec z]
  conv_rhs => rw [← sum_coordVec z]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, torusRotation_coordVec]

end SymRestr
