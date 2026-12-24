module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Maps from the sphere of `U ⊕ W` to the sphere of `W`

Let `U ≠ 0` and `W` be finite-dimensional real vector spaces with one-point compactifications
`S^{U ⊕ W}` and `S^W`. The inclusion `S^W ⊆ S^{U ⊕ W}` is not surjective, hence null-homotopic. So
the restriction `S^W → S^W` of any map `S^{U ⊕ W} → S^W` has degree zero. If the group of order two
acts on `U` by the antipodal map and trivially on `W`, then this restriction is the map of the fixed
point sets (T. tom Dieck, *Transformation Groups*, II(5.12)).
-/

@[expose] public section

noncomputable section

open Metric Module Topology

namespace TopComb

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
  [T2Space W]

/-- The inclusion `S^W → S^{U ⊕ W}` of one-point compactifications, `w ↦ (0, w)`. -/
def onePointInr (U W : Type*) [AddCommGroup U] [TopologicalSpace U] [T2Space U]
    [TopologicalSpace W] [T2Space W] : C(OnePoint W, OnePoint (U × W)) where
  toFun := OnePoint.map fun w ↦ (0, w)
  continuous_toFun := OnePoint.continuous_map (Continuous.prodMk_right 0) (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (Continuous.prodMk_right 0) (Prod.mk_right_injective 0) (by
          intro s hs
          rw [show (fun w : W ↦ ((0 : U), w)) '' s = {0} ×ˢ s by
            ext ⟨u, w⟩
            simp [eq_comm, and_comm]]
          exact isClosed_singleton.prod hs)).tendsto_cocompact)

/-- For `U ≠ 0` the inclusion `S^W → S^{U ⊕ W}` is null-homotopic. -/
theorem nullhomotopic_onePointInr [Nontrivial U] : (onePointInr U W).Nullhomotopic := by
  let e : OnePoint (U × W) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (U × W) + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (Fintype.card_fin _).symm
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  let p := e ((u, 0) : U × W)
  let g : C(OnePoint W, ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ _) 1))) :=
    ⟨fun x ↦ ⟨e (onePointInr U W x), fun hx ↦ by
      have h := e.injective hx
      induction x using OnePoint.rec with
      | infty => exact OnePoint.infty_ne_coe _ h
      | coe w => exact hu (congrArg Prod.fst (OnePoint.coe_injective h)).symm⟩,
      (e.continuous.comp (onePointInr U W).continuous).subtype_mk _⟩
  have h := ((TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p).comp_left g).comp_right
    ⟨e.symm, e.symm.continuous⟩
  have h2 : (⟨e.symm, e.symm.continuous⟩ : C(sphere (0 : EuclideanSpace ℝ
      (Fin (finrank ℝ (U × W) + 1))) 1, OnePoint (U × W))).comp
      ((ContinuousMap.mk (Subtype.val : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ _) 1)) → _)
        continuous_subtype_val).comp g) = onePointInr U W :=
    ContinuousMap.ext fun x ↦ e.symm_apply_apply _
  exact h2 ▸ h

/-- **Maps `S^{U ⊕ W} → S^W`.** For `U ≠ 0` the restriction `S^W → S^W` of a map
`f : S^{U ⊕ W} → S^W` has degree zero. The degree is taken after an identification `h` of `S^W` with
the unit sphere of a Euclidean space. -/
theorem sphereDegree_comp_onePointInr_eq_zero [Nontrivial U] {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (h : OnePoint W ≃ₜ sphere (0 : X) 1) (f : C(OnePoint (U × W), OnePoint W)) :
    (((h : C(OnePoint W, sphere (0 : X) 1)).comp (f.comp (onePointInr U W))).comp
      (h.symm : C(sphere (0 : X) 1, OnePoint W))).sphereDegree = 0 :=
  (((nullhomotopic_onePointInr.comp_right f).comp_right
    (h : C(OnePoint W, sphere (0 : X) 1))).comp_left
      (h.symm : C(sphere (0 : X) 1, OnePoint W))).sphereDegree_eq_zero

end TopComb
