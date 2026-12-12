module

public import Youden.OrthogonalSampling
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry

/-! # Rotation-invariant events on the Euclidean unit sphere

We average a measurable event over the orthogonal group with normalized right Haar measure.
Transitivity makes the average independent of the starting point. Thus even invariance for a
single event suffices to identify its probability with its normalized surface area.
-/

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal Pointwise

/-- Orthogonal transformations give measurable self-maps of the Euclidean sphere. -/
theorem measurable_isometry_sphere {n : ℕ} (Q : Pt n ≃ₗᵢ[ℝ] Pt n) :
    Measurable (fun u : sphere (0 : Pt n) 1 => Q • u) := by
  simp only [← LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul]
  exact Q.unitSphereIsometryEquiv.continuous.measurable

/-- Eventwise uniqueness of the normalized rotation-invariant law. -/
theorem measure_eq_uniformSphere_of_rotations (d : ℕ) (μ : Measure (sphere (0 : Pt (d+1)) 1))
    [IsProbabilityMeasure μ] {S : Set (sphere (0 : Pt (d+1)) 1)} (hs : MeasurableSet S)
    (hinv : ∀ Q : Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1), μ ((fun u => Q • u) ⁻¹' S) = μ S) :
    μ S = uniformSphereMeasure (Pt (d+1)) S := by
  let H := rotationLaw (d+1)
  let q := Matrix.UnitaryGroup.toLinearIsometryEquiv (ι := Fin (d+1)) (𝕜 := ℝ)
  let T : Set (OrthogonalMatrix (d+1) × sphere (0 : Pt (d+1)) 1) := {p | q p.1 • p.2 ∈ S}
  have hT : MeasurableSet T := Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.measurable hs
  let orbit (u : sphere (0 : Pt (d+1)) 1) := H {g | q g • u ∈ S}
  have orbit_eq (u v : sphere (0 : Pt (d+1)) 1) : orbit u = orbit v := by
    obtain ⟨L, hL⟩ := MulAction.exists_smul_eq (Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1)) u v
    obtain ⟨g, hg⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective L
    have hgu : q g • u = v := by simpa only [q, hg] using hL
    rw [← hgu]
    have hset : {h : OrthogonalMatrix (d+1) | q h • (q g • u) ∈ S} = (· * g) ⁻¹' {h | q h • u ∈ S} := by
      ext h
      simp only [mem_ofPred_eq, mem_preimage, map_mul, mul_smul]
    change H {h | q h • u ∈ S} = H {h | q h • (q g • u) ∈ S}
    rw [hset, measure_preimage_mul_right]
  let e : sphere (0 : Pt (d+1)) 1 := ⟨EuclideanSpace.single (Fin.last d) 1, by simp⟩
  have average (ν : Measure (sphere (0 : Pt (d+1)) 1)) [IsProbabilityMeasure ν]
      (hr : ∀ g : OrthogonalMatrix (d+1), ν ((fun u => q g • u) ⁻¹' S) = ν S) : ν S = orbit e := by
    have by_group : (H.prod ν) T = ν S := by
      rw [Measure.prod_apply hT]
      change (∫⁻ g, ν ((fun u => q g • u) ⁻¹' S) ∂H) = ν S
      simp_rw [hr]
      simp
    have by_point : (H.prod ν) T = orbit e := by
      rw [Measure.prod_apply_symm hT]
      change (∫⁻ u, orbit u ∂ν) = orbit e
      simp_rw [fun u => orbit_eq u e]
      simp
    exact by_group.symm.trans by_point
  apply (average μ fun g => hinv (q g)).trans
  symm
  apply average
  intro g
  have act : (fun u : sphere (0 : Pt (d+1)) 1 => q g • u) =
      Subtype.map (q g) (fun x hx => by simpa using hx) :=
    funext fun u => Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere _ u)
  rw [act]
  have eq := (q g).map_uniformSphereMeasure
  exact (Measure.map_apply ((q g).continuous.measurable.subtype_map _) hs).symm.trans
    (congrArg (fun ν : Measure (sphere (0 : Pt (d+1)) 1) => ν S) eq)

/-- The unique probability measure on the sphere invariant under all orthogonal maps is surface
measure normalized to total mass one. -/
theorem isUniform_of_invariant (d : ℕ) (μ : Measure (sphere (0 : Pt (d+1)) 1))
    [IsProbabilityMeasure μ]
    (hinv : ∀ Q : Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1), μ.map (fun u => Q • u) = μ) :
    μ = uniformSphereMeasure (Pt (d+1)) := by
  ext S hs
  apply measure_eq_uniformSphere_of_rotations d μ hs
  intro Q
  rw [← Measure.map_apply (measurable_isometry_sphere Q) hs, hinv]

end Youden
