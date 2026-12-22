module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.RegularValue.Level

/-!
# Dimension of a regular zero locus in an open set

For the rectangular difference in Remark 3.2 of Frick and Harrison (arXiv:2107.09816),
we only require regularity on the open configuration space.
We construct the smooth structure directly on the subtype of ambient points satisfying
both the configuration and zero conditions. We also compute its tangent spaces and rule
out zeros when the target dimension exceeds the source dimension.
-/

@[expose] public section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace TopComb.Multijet

variable {L G W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace G]
  {K : ModelWithCorners ℝ L G} [TopologicalSpace W] [ChartedSpace G W]

variable (K) in
/-- The subspace topology admits a smooth atlas of dimension `n` for which the inclusion
is a smooth embedding. This allows the empty submanifold. -/
def IsEmbeddedOfDimension (A : Set W) (n : ℕ) : Prop :=
  ∃ a : ChartedSpace (Fin n → ℝ) A, letI := a
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ A ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) K ∞ (Subtype.val : A → W)

/-- A submanifold in an open part of `W` is also a submanifold in `W`. -/
theorem IsEmbeddedOfDimension.of_open [IsManifold K ∞ W]
    {D : TopologicalSpace.Opens W} {A : Set W} {n : ℕ}
    (h : IsEmbeddedOfDimension K {x : D | (x : W) ∈ A} n) :
    IsEmbeddedOfDimension K {x | x ∈ D ∧ x ∈ A} n := by
  obtain ⟨a, ha, he⟩ := h
  let e : {x : W // x ∈ D ∧ x ∈ A} ≃ₜ {x : D // (x : W) ∈ A} :=
    { toFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let := e.pullbackChartedSpace (H := Fin n → ℝ)
  have := e.pullback_isManifold 𝓘(ℝ, Fin n → ℝ) ∞
  refine ⟨inferInstance, inferInstance, ?_, Topology.IsEmbedding.subtypeVal⟩
  have hi := isImmersion_comp_diffeomorph (e.pullbackDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞)
    he.isImmersion
  rw [Homeomorph.coe_pullbackDiffeomorph] at hi
  exact isImmersion_subtypeVal_comp_iff.mpr hi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ L] {U : Set W} {F : W → V}

/-- An onto differential at a zero would force the target dimension to be no larger
than the dimension of the source. -/
theorem regular_zero_eq_empty_of_finrank_lt
    (hreg : ∀ x ∈ U, F x = 0 → Surjective (mfderiv K 𝓘(ℝ, V) F x))
    (hlt : finrank ℝ L < finrank ℝ V) : {x | x ∈ U ∧ F x = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hzero⟩
  have hr : IsRegularPoint K 𝓘(ℝ, V) F x := isRegularPoint_iff.2 (hreg x hx hzero)
  have := hr.finrank_ker_mfderiv_add_finrank
  omega

/-- Regular zeros inside an open set form a smooth embedded submanifold of the expected
dimension. No condition is imposed on the derivative outside `U`. -/
theorem isEmbeddedOfDimension_regular_zero [K.Boundaryless] [IsManifold K ∞ W]
    [FiniteDimensional ℝ V] (hU : IsOpen U) (hF : ContMDiff K 𝓘(ℝ, V) ∞ F)
    (hreg : ∀ x ∈ U, F x = 0 → Surjective (mfderiv K 𝓘(ℝ, V) F x)) :
    IsEmbeddedOfDimension K {x | x ∈ U ∧ F x = 0} (finrank ℝ L - finrank ℝ V) := by
  let D : TopologicalSpace.Opens W := ⟨U, hU⟩
  let f : D → V := fun x => F x
  have hf : ContMDiff K 𝓘(ℝ, V) ∞ f := hF.comp contMDiff_subtype_val
  have hr : IsRegularValue K 𝓘(ℝ, V) f 0 := by
    rw [isRegularValue_iff]
    intro x hx
    have hp : IsRegularPoint K 𝓘(ℝ, V) F x := isRegularPoint_iff.2 (hreg x x.property hx)
    exact hp.comp (isRegularPoint_subtype_val x)
  have hm : (1 : ℕ∞ω) ≤ ∞ := by simp
  apply IsEmbeddedOfDimension.of_open (D := D) (A := {x | F x = 0})
  exact ⟨regularLevelChartedSpace (fun x _ => (hf x).of_le hm) hr rfl,
    isManifold_regularLevel hm (fun x _ => hf x) hr rfl,
    isSmoothEmbedding_coe_regularLevel hm (fun x _ => hf x) hr rfl⟩

/-- For any smooth embedding atlas of the expected dimension on the regular zero locus,
its tangent image at `x` is the kernel of the original differential at `x`. -/
theorem range_mfderiv_regular_zero {n : ℕ}
    (hreg : ∀ x ∈ U, F x = 0 → Surjective (mfderiv K 𝓘(ℝ, V) F x))
    (hn : n = finrank ℝ L - finrank ℝ V)
    [ChartedSpace (Fin n → ℝ) {x : W // x ∈ U ∧ F x = 0}]
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) K ∞
      (Subtype.val : {x : W // x ∈ U ∧ F x = 0} → W))
    (x : {x : W // x ∈ U ∧ F x = 0}) :
    (mfderiv 𝓘(ℝ, Fin n → ℝ) K Subtype.val x).range = (mfderiv K 𝓘(ℝ, V) F x.val).ker := by
  have hr : IsRegularPoint K 𝓘(ℝ, V) F x :=
    isRegularPoint_iff.2 (hreg x x.property.1 x.property.2)
  refine hr.range_mfderiv_eq_ker_mfderiv (g := Subtype.val)
    (.of_forall fun z => z.property.2) (he.isImmersion.mfderiv_injective (by simp) x) ?_
  rw [finrank_fin_fun]
  have := hr.finrank_ker_mfderiv_add_finrank
  omega

end TopComb.Multijet
