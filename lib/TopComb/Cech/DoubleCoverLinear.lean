module

public import TopComb.Cech.DoubleCoverDeck
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Linear isometries and the top group

Let `V` be a finite-dimensional inner product space and `Y` a connected orientable space, locally
Euclidean of dimension `d`, with an open continuous surjection `c : Y → V` (for example a product
`X × V`), on which the linear isometries `φ` of `V` act through homeomorphisms `Φ(φ)` over `V`, such
that `Φ(φ)` fixes the points over the fixed points of `φ` (`Cech.IsometryLift`). Then `Φ(φ)` acts on
`Ȟᵈ(Y⁺, ∞; ℤ)` by `det φ` (`Cech.IsometryLift.actsBy_det`): `φ` is a product of reflections, and a
reflection exchanges the preimages of two half-spaces, so that it acts by `-1`. So `Φ(φ)` acts
trivially exactly when `det φ = 1` (`Cech.IsometryLift.actsTrivially_iff`).
-/

noncomputable section

open Set Filter Topology OnePoint CategoryTheory Module

open scoped RealInnerProductSpace

namespace TopComb.Cech

universe u

/-- The homeomorphism `σ` of `Y` acts on `Ȟᵈ(Y⁺, ∞; ℤ)` by the integer `a`. -/
def ActsBy {Y : Type u} [TopologicalSpace Y] (d : ℕ) (a : ℤ) (σ : Y ≃ₜ Y) : Prop :=
  ∀ x : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{0, u} ℤ) d,
    (cohomologyMap .rel _ d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom x = a • x

section ActsBy

variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}

theorem actsBy_one_iff {σ : Y ≃ₜ Y} : ActsBy d 1 σ ↔ ActsTrivially d σ :=
  forall_congr' fun x => by rw [one_smul]

theorem ActsBy.trans {a b : ℤ} {σ τ : Y ≃ₜ Y} (hσ : ActsBy d a σ) (hτ : ActsBy d b τ) :
    ActsBy d (a * b) (σ.trans τ) := fun x => by
  rw [cohomologyMap_onePointCongr_trans, hτ, map_zsmul, hσ, smul_smul, mul_comm]

/-- The integer is determined by the homeomorphism. -/
theorem ActsBy.eq_one [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y] [Nonempty Y]
    (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y) {a : ℤ} {σ : Y ≃ₜ Y}
    (h : ActsBy d a σ) (h1 : ActsTrivially d σ) : a = 1 := by
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hY
  have h2 := congrArg L ((h (L.symm 1)).symm.trans (h1 (L.symm 1)))
  rw [map_zsmul, L.apply_symm_apply] at h2
  simpa using h2

end ActsBy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type u} [TopologicalSpace Y]

/-- **Lifts of linear isometries**: `Φ(φ)` is a homeomorphism of `Y` over the linear isometry `φ` of
`V`, compatible with composites, that fixes the points over fixed points of `φ`. -/
structure IsometryLift (c : Y → V) (Φ : (V ≃ₗᵢ[ℝ] V) → (Y ≃ₜ Y)) : Prop where
  continuous : Continuous c
  surjective : Function.Surjective c
  mul : ∀ φ ψ y, Φ (φ * ψ) y = Φ φ (Φ ψ y)
  apply : ∀ φ y, c (Φ φ y) = φ (c y)
  fix : ∀ φ y, φ (c y) = c y → Φ φ y = y

namespace IsometryLift

variable {c : Y → V} {Φ : (V ≃ₗᵢ[ℝ] V) → (Y ≃ₜ Y)} {d : ℕ}

theorem actsBy_reflection (h : IsometryLift c Φ) [T2Space Y] [SecondCountableTopology Y]
    [PreconnectedSpace Y] (hY : IsLocallyEuclidean d Y) {v : V} (hv : v ≠ 0) :
    ActsBy d (-1) (Φ (ℝ ∙ v)ᗮ.reflection) := fun x => by
  have hr : ∀ w, ⟪v, (ℝ ∙ v)ᗮ.reflection w⟫ = -⟪v, w⟫ := fun w => by
    rw [← (ℝ ∙ v)ᗮ.reflection.inner_map_map, (ℝ ∙ v)ᗮ.reflection_reflection,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left]
  have hcv : Continuous fun y => ⟪v, c y⟫ := continuous_const.inner h.continuous
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  obtain ⟨y₁, hy₁⟩ := h.surjective v
  obtain ⟨y₂, hy₂⟩ := h.surjective (-v)
  rw [neg_one_zsmul, cohomologyMap_onePointCongr_eq_neg _ hY _ (P := {y | 0 < ⟪v, c y⟫})
    (N := {y | ⟪v, c y⟫ < 0})
    (isOpen_lt continuous_const hcv) (isOpen_lt hcv continuous_const)
    (disjoint_left.2 fun p (h1 : 0 < _) (h2 : _ < 0) => lt_asymm h1 h2)
    ⟨y₁, by rw [mem_ofPred_eq, hy₁]; exact hvv⟩
    ⟨y₂, by rw [mem_ofPred_eq, hy₂, inner_neg_right]; linarith⟩
    (fun y hy => by
      rw [mem_preimage, mem_ofPred_eq, h.apply, hr] at hy
      rw [mem_ofPred_eq]
      linarith)
    (fun y hy => by
      rw [mem_preimage, mem_ofPred_eq, h.apply, hr] at hy
      rw [mem_ofPred_eq]
      linarith)
    fun y hP hN => h.fix _ _ ?_]
  rw [mem_ofPred_eq, not_lt] at hP hN
  exact Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (le_antisymm hP hN))

variable [FiniteDimensional ℝ V]

/-- **Lifts of linear isometries act by the determinant.** -/
theorem actsBy_det (h : IsometryLift c Φ) [T2Space Y] [SecondCountableTopology Y]
    [PreconnectedSpace Y] (hY : IsLocallyEuclidean d Y) (φ : V ≃ₗᵢ[ℝ] V) :
    ∃ a : ℤ, (a : ℝ) = LinearMap.det (φ.toLinearEquiv : V →ₗ[ℝ] V) ∧ ActsBy d a (Φ φ) := by
  have h1 : Φ 1 = Homeomorph.refl Y := Homeomorph.ext fun y => h.fix 1 y rfl
  have hone : ActsBy d 1 (Φ 1) := by
    rw [h1, actsBy_one_iff]
    exact actsTrivially_refl d
  obtain ⟨l, -, rfl⟩ := φ.reflections_generate_dim
  induction l with
  | nil =>
    refine ⟨1, ?_, hone⟩
    rw [Int.cast_one]
    exact (LinearMap.det_id (M := V) (A := ℝ)).symm
  | cons v l ih =>
    obtain ⟨a, ha, haΦ⟩ := ih
    rw [List.map_cons, List.prod_cons]
    set ψ := (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    have hdet : ∀ φ₁ φ₂ : V ≃ₗᵢ[ℝ] V,
        LinearMap.det ((φ₁ * φ₂).toLinearEquiv : V →ₗ[ℝ] V) =
          LinearMap.det (φ₁.toLinearEquiv : V →ₗ[ℝ] V) *
            LinearMap.det (φ₂.toLinearEquiv : V →ₗ[ℝ] V) := fun φ₁ φ₂ => by
      rw [← LinearMap.det_comp]
      rfl
    obtain rfl | hv := eq_or_ne v 0
    · have hr : (ℝ ∙ (0 : V))ᗮ.reflection = 1 := by
        ext w
        exact Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [hr, one_mul]
      exact ⟨a, ha, haΦ⟩
    · refine ⟨a * (-1), ?_, ?_⟩
      · rw [hdet, ← ha, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton hv]
        push_cast
        ring
      · have h2 : Φ ((ℝ ∙ v)ᗮ.reflection * ψ) = (Φ ψ).trans (Φ (ℝ ∙ v)ᗮ.reflection) :=
          Homeomorph.ext fun y => h.mul _ _ y
        rw [h2]
        exact haΦ.trans (h.actsBy_reflection hY hv)

/-- **Lifts of linear isometries act trivially exactly when the determinant is `1`.** -/
theorem actsTrivially_iff (h : IsometryLift c Φ) [T2Space Y] [SecondCountableTopology Y]
    [PreconnectedSpace Y] (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y)
    (φ : V ≃ₗᵢ[ℝ] V) :
    ActsTrivially d (Φ φ) ↔ LinearMap.det (φ.toLinearEquiv : V →ₗ[ℝ] V) = 1 := by
  obtain ⟨a, ha, haΦ⟩ := h.actsBy_det hY φ
  obtain ⟨y, -⟩ := h.surjective 0
  have : Nonempty Y := ⟨y⟩
  rw [← ha]
  refine ⟨fun h1 => by exact_mod_cast haΦ.eq_one hY hYo h1, fun h1 => ?_⟩
  obtain rfl : a = 1 := by exact_mod_cast h1
  exact actsBy_one_iff.1 haΦ

end IsometryLift

end TopComb.Cech
