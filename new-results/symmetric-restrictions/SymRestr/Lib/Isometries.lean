module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The space of linear isometries

For finite-dimensional Euclidean spaces `U` and `E` the set `U →ₗᵢ[ℝ] E` of linear isometries is the
Stiefel manifold of orthonormal frames of `E`, indexed by an orthonormal basis of `U`. It carries
the topology induced from the space of continuous linear maps.

* `SymRestr.continuous_comp_isometry`, `SymRestr.continuous_isometry_apply`: continuity of the basic
  operations;
* `SymRestr.compactSpace_isometry`: the space is compact.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace SymRestr

variable {U E F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The topology on linear isometries induced from the operator norm. -/
instance isometryTopology : TopologicalSpace (U →ₗᵢ[ℝ] E) :=
  .induced (fun X => X.toContinuousLinearMap) inferInstance

theorem isEmbedding_toContinuousLinearMap :
    IsEmbedding fun X : U →ₗᵢ[ℝ] E => X.toContinuousLinearMap :=
  ⟨⟨rfl⟩, fun _ _ h => LinearIsometry.toContinuousLinearMap_injective h⟩

theorem continuous_toContinuousLinearMap :
    Continuous fun X : U →ₗᵢ[ℝ] E => X.toContinuousLinearMap :=
  isEmbedding_toContinuousLinearMap.continuous

instance : T2Space (U →ₗᵢ[ℝ] E) := isEmbedding_toContinuousLinearMap.t2Space

theorem continuous_isometry_apply :
    Continuous fun p : (U →ₗᵢ[ℝ] E) × U => p.1 p.2 :=
  isBoundedBilinearMap_apply.continuous.comp
    (continuous_toContinuousLinearMap.prodMap continuous_id)

theorem continuous_isometry_apply_const (y : U) : Continuous fun X : U →ₗᵢ[ℝ] E => X y :=
  continuous_isometry_apply.comp (.prodMk_left y)

/-- Composition with a fixed isometry on the right. -/
theorem continuous_comp_isometry (g : F →ₗᵢ[ℝ] U) :
    Continuous fun X : U →ₗᵢ[ℝ] E => X.comp g :=
  isEmbedding_toContinuousLinearMap.continuous_iff.2
    ((ContinuousLinearMap.compL ℝ F U E).flip g.toContinuousLinearMap |>.continuous.comp
      continuous_toContinuousLinearMap)

/-- A map into the space of isometries is continuous if its values at each vector are. -/
theorem continuous_isometry_of_apply [FiniteDimensional ℝ U] {Z : Type*} [TopologicalSpace Z]
    {f : Z → U →ₗᵢ[ℝ] E} (h : ∀ y, Continuous fun z => f z y) : Continuous f :=
  isEmbedding_toContinuousLinearMap.continuous_iff.2 (continuous_clm_apply.2 h)

theorem isClosed_range_isometry :
    IsClosed (range fun X : U →ₗᵢ[ℝ] E => X.toContinuousLinearMap) := by
  have h : (range fun X : U →ₗᵢ[ℝ] E => X.toContinuousLinearMap) =
      ⋂ y : U, {A : U →L[ℝ] E | ‖A y‖ = ‖y‖} := by
    ext A
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hA => ⟨⟨A.toLinearMap, hA⟩, by ext; rfl⟩⟩
    rintro ⟨X, rfl⟩ y
    exact X.norm_map y
  rw [h]
  exact isClosed_iInter fun y =>
    isClosed_eq (ContinuousLinearMap.apply ℝ E y).continuous.norm continuous_const

/-- The space of linear isometries between finite-dimensional Euclidean spaces is compact. -/
instance compactSpace_isometry [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] :
    CompactSpace (U →ₗᵢ[ℝ] E) := by
  have : ProperSpace (U →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hc : IsCompact (range fun X : U →ₗᵢ[ℝ] E => X.toContinuousLinearMap) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_range_isometry
      ((Metric.isBounded_closedBall (x := (0 : U →L[ℝ] E)) (r := 1)).subset ?_)
    rintro _ ⟨X, rfl⟩
    simpa using X.norm_toContinuousLinearMap_le
  exact isCompact_univ_iff.1
    (isEmbedding_toContinuousLinearMap.isCompact_iff.2 (by rwa [image_univ]))

end SymRestr
