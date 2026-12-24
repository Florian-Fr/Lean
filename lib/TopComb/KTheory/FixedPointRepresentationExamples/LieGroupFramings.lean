module

public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

/-!
# The tangent bundle of a Lie group

* `TopComb.hasFraming_lieGroup`: the differentials of the left translations are a framing
  `T_x M ≅ T_1 M` of a Lie group `M`.
-/

noncomputable section

open Bundle Set Topology Function Module
open scoped Manifold ContDiff

namespace TopComb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [Group M] [LieGroup I ∞ M]
  [IsManifold I 1 M]

/-- The differential of the left translation by `x⁻¹` at `x`, as a map to the model space. -/
def leftFraming (x : M) : TangentSpace I x →ₗ[ℝ] E :=
  (mfderiv I I (fun y : M => x⁻¹ * y) x).toLinearMap

omit [IsManifold I 1 M] in
theorem bijective_leftFraming (x : M) : Bijective (leftFraming (I := I) x) := by
  have h : ∀ (a y : M), MDifferentiableAt I I (fun y : M => a * y) y := fun a y =>
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp) y
  refine bijective_iff_has_inverse.2 ⟨mfderiv I I (fun y : M => x * y) (x⁻¹ * x), fun v => ?_,
    fun v => ?_⟩
  · have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I) x (g := fun y : M => x * y)
      (f := fun y : M => x⁻¹ * y) (h _ _) (h _ _)
    have h2 : (fun y : M => x * y) ∘ (fun y : M => x⁻¹ * y) = id := funext fun y => by simp
    rw [h2, mfderiv_id] at h1
    exact (congrArg (fun L => L v) h1).symm
  · have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I) (x⁻¹ * x) (g := fun y : M => x⁻¹ * y)
      (f := fun y : M => x * y) (h _ _) (h _ _)
    have h2 : (fun y : M => x⁻¹ * y) ∘ (fun y : M => x * y) = id := funext fun y => by simp
    have h3 : x * (x⁻¹ * x) = x := by simp
    rw [h2, mfderiv_id, h3] at h1
    exact (congrArg (fun L => L v) h1).symm

theorem continuous_leftFraming :
    Continuous fun q : TangentBundle I M => (leftFraming q.1 q.2 : E) := by
  have hm : Continuous (tangentMap (I.prod I) I fun p : M × M => p.1 * p.2) :=
    (contMDiff_mul I ∞).continuous_tangentMap (by simp)
  have : ContinuousInv M := (topologicalGroup_of_lieGroup I ∞ (G := M)).toContinuousInv
  have h0 : Continuous fun q : TangentBundle I M => ((⟨q.1⁻¹, 0⟩, q) :
      TangentBundle I M × TangentBundle I M) :=
    ((Trivialization.continuous_zeroSection (F := E) (E := (TangentSpace I : M → Type)) ℝ).comp
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type)).inv).prodMk continuous_id
  have h1 := hm.comp ((contMDiff_equivTangentBundleProd_symm (I := I) (I' := I) (M := M) (M' := M)
    (n := 0)).continuous.comp h0)
  refine (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I : M → Type) 1).continuous_iff.2 ?_
  refine h1.congr fun q => ?_
  obtain ⟨x, v⟩ := q
  have h2 : mfderiv (I.prod I) I (fun p : M × M => p.1 * p.2) (x⁻¹, x)
      ((0, v) : E × E) = leftFraming (I := I) x v := by
    have h3 := mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I)
      (f := fun p : M × M => p.1 * p.2) (p := (x⁻¹, x)) (v := ((0, v) : E × E))
      ((contMDiff_mul I ∞).mdifferentiable (by simp) _)
    exact h3.trans ((congrArg₂ (fun a b : E => a + b)
      (map_zero (mfderiv I I (fun z : M => z * x) x⁻¹)) rfl).trans (zero_add _))
  have h3 : ∀ (a b : M) (w w' : E), a = b → w = w' →
      (TotalSpace.mk (F := E) (E := (TangentSpace I : M → Type)) a w) =
        TotalSpace.mk (F := E) (E := (TangentSpace I : M → Type)) b w' := by
    rintro a b w w' rfl rfl; rfl
  exact h3 _ _ _ _ (inv_mul_cancel x) h2

/-- **The tangent bundle of a Lie group is trivial**: the differentials of the left translations are
a framing `T_x M ≅ T_1 M`. -/
theorem hasFraming_lieGroup : HasFraming I M (Fin 0 → ℝ) E := by
  refine ⟨fun x => (leftFraming x).comp (LinearMap.fst ℝ (TangentSpace I x) (Fin 0 → ℝ)),
    fun x => ?_, continuous_leftFraming.comp continuous_fst⟩
  exact (bijective_leftFraming x).comp ⟨fun p q h => Prod.ext h (Subsingleton.elim _ _),
    fun v => ⟨(v, 0), rfl⟩⟩

end TopComb
