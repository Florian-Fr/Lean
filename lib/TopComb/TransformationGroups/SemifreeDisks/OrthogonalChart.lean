module

public import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
public import TopComb.CompactLie.Orthogonal
public import TopComb.TransformationGroups.SemifreeDisks.FixedSubspace
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Orthogonal charts at the fixed points of a smooth circle action

A smooth circle action on a boundaryless manifold is orthogonal in a chart at a fixed point
(`exists_orthogonal_chart`). A smooth invariant function without critical point at a fixed point
increases along a curve of fixed points through it (`exists_fixed_direction`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module
open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.SemifreeDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

/-- **An orthogonal chart** at the point `x`: a smooth equivariant chart with invariant domain and
with values in a representation of the circle that carries `x` to `0`. -/
structure IsOrthogonalChart (J : ModelWithCorners ℝ E H) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction Circle V] (χ : OpenPartialHomeomorph N V)
    (x : N) : Prop where
  mem_source : x ∈ χ.source
  map_eq : χ x = 0
  smooth : ContMDiffOn J 𝓘(ℝ, V) ∞ χ χ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, V) J ∞ χ.symm χ.target
  smul_mem : ∀ (g : Circle), ∀ y ∈ χ.source, g • y ∈ χ.source
  map_smul : ∀ (g : Circle), ∀ y ∈ χ.source, χ (g • y) = g • χ y

namespace IsOrthogonalChart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
  {χ : OpenPartialHomeomorph N V} {x : N} (h : IsOrthogonalChart J χ x)

include h

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [ContMDiffSMul (𝓡 1) J ∞ Circle N]

theorem zero_mem : (0 : V) ∈ χ.target := h.map_eq ▸ χ.map_source h.mem_source

theorem symm_zero : χ.symm 0 = x := by rw [← h.map_eq, χ.left_inv h.mem_source]

theorem smul_symm (g : Circle) {v : V} (hv : v ∈ χ.target) :
    g • v ∈ χ.target ∧ g • χ.symm v = χ.symm (g • v) := by
  have h1 := h.map_smul g _ (χ.map_target hv)
  rw [χ.right_inv hv] at h1
  have h2 := h.smul_mem g _ (χ.map_target hv)
  exact ⟨h1 ▸ χ.map_source h2, by rw [← h1, χ.left_inv h2]⟩

/-- The fixed points in the domain of the chart are the fixed vectors. -/
theorem fixed_iff {y : N} (hy : y ∈ χ.source) :
    (∀ g : Circle, g • χ y = χ y) ↔ ∀ g : Circle, g • y = y :=
  forall_congr' fun g ↦ by
    rw [← h.map_smul g y hy]
    exact ⟨fun h1 ↦ χ.injOn (h.smul_mem g y hy) hy h1, fun h1 ↦ by rw [h1]⟩

end IsOrthogonalChart

omit [T2Space N] in
variable (J) in
/-- **Orthogonal charts exist** at every fixed point. -/
theorem exists_orthogonal_chart {x : N} (hx : ∀ g : Circle, g • x = x) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V), finrank ℝ V = finrank ℝ E ∧
      (∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      ∃ χ : OpenPartialHomeomorph N V, IsOrthogonalChart J χ x := by
  obtain ⟨σ, e, hσ, hxe, hex, he, hes, hequiv, -, -⟩ :=
    TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace (I := J) (𝓡 1) (n := ⊤) le_top hx
  obtain ⟨A, hA⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace σ hσ
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let act : DistribMulAction Circle V :=
    { smul := fun g v ↦ A (σ g (A.symm v))
      one_smul := fun v ↦ by
        change A (σ 1 (A.symm v)) = v
        rw [map_one]
        exact A.apply_symm_apply v
      mul_smul := fun g c v ↦ by
        change A (σ (g * c) (A.symm v)) = A (σ g (A.symm (A (σ c (A.symm v)))))
        rw [map_mul, A.symm_apply_apply]
        rfl
      smul_zero := fun g ↦ by
        change A (σ g (A.symm 0)) = 0
        simp
      smul_add := fun g v w ↦ by
        change A (σ g (A.symm (v + w))) = A (σ g (A.symm v)) + A (σ g (A.symm w))
        simp }
  have hsmul (g : Circle) (v : V) : g • v = A (σ g (A.symm v)) := rfl
  have hcomm : SMulCommClass Circle ℝ V := ⟨fun g c v ↦ by simp [hsmul]⟩
  have hcont : ContinuousSMul Circle V := ⟨by
    change Continuous fun p : Circle × V ↦ A (σ p.1 (A.symm p.2))
    exact A.continuous.comp ((hσ.comp continuous_fst).clm_apply
      (A.symm.continuous.comp continuous_snd))⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, act, hcomm, hcont, by simp [V],
    fun g v ↦ ?_, e.trans A.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  · have h1 := (ContRepresentation.isUnitary_iff_norm_map _).1 hA g v
    rwa [ContinuousLinearEquiv.congr_apply] at h1
  · have hsrc : (e.trans A.toHomeomorph.toOpenPartialHomeomorph).source = e.source := by simp
    refine ⟨by rwa [hsrc], ?_, ?_, ?_, fun g y hy ↦ ?_, fun g y hy ↦ ?_⟩
    · change A (e x) = 0
      rw [hex, map_zero]
    · rw [hsrc]
      exact A.contDiff.contMDiff.comp_contMDiffOn he
    · refine hes.comp (t := e.target) A.symm.contDiff.contMDiff.contMDiffOn fun v hv ↦ ?_
      simpa using hv
    · rw [hsrc] at hy ⊢
      exact (hequiv g y hy).1
    · rw [hsrc] at hy
      change A (e (g • y)) = A (σ g (A.symm (A (e y))))
      rw [A.symm_apply_apply, (hequiv g y hy).2]

/-- A linear form that is invariant under an orthogonal circle action and not zero is positive on a
fixed vector. -/
theorem exists_fixed_vector {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction Circle V] [SMulCommClass Circle ℝ V]
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (A : V →L[ℝ] ℝ)
    (hA : ∀ (g : Circle) v, A (g • v) = A v) (h0 : A ≠ 0) :
    ∃ a ∈ fixedSubspace V, 0 < A a := by
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℝ V).surjective A
  have ha : a ≠ 0 := fun h ↦ h0 (by rw [h, map_zero])
  refine ⟨a, fun g ↦ ?_, ?_⟩
  · refine ext_inner_right ℝ fun v ↦ ?_
    have h1 := hA g⁻¹ v
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_smul_smul_of_norm hiso g, smul_inv_smul] at h1
    exact h1
  · rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    positivity

end TopComb.SemifreeDisks
