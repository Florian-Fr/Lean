module

public import TopComb.MassPartition.GaussCriterion
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Monotonicity of Gaussian equipartitions in the dimension

If every `m` nondegenerate Gaussians on `ℝ^d` have a common equipartition, so do every `m` on
`ℝ^D` for `D ≥ d`: project to the first `d` coordinates and lift the cutting hyperplanes. The same
holds for absolutely continuous probability measures (`EquipartProp.mono_dimension`), since the
projection of an absolutely continuous measure is absolutely continuous.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`), the proof of Theorem 3.3 and
Corollary 1.2.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition

open ProbabilityTheory Matrix

variable {m d k D : ℕ}

private def appendZero (k : ℕ) (u : E d) : E (d + k) :=
  WithLp.toLp 2 (Fin.append u.ofLp (fun _ : Fin k => (0 : ℝ)))

private def firstCoordinates (d k : ℕ) (x : E (d + k)) : E d :=
  WithLp.toLp 2 (fun i : Fin d => x (Fin.castAdd k i))

private theorem appendZero_ne_zero {u : E d} (hu : u ≠ 0) : appendZero k u ≠ 0 := by
  intro h
  apply hu
  ext i
  have hi := congrArg (fun x : E (d + k) => x (Fin.castAdd k i)) h
  simpa [appendZero] using hi

private theorem inner_appendZero (u : E d) (x : E (d + k)) :
    inner ℝ (appendZero k u) x = inner ℝ u (firstCoordinates d k x) := by
  simp [appendZero, firstCoordinates, PiLp.inner_apply, Fin.sum_univ_add]

private theorem covariance_appendZero (S : Matrix (Fin (d + k)) (Fin (d + k)) ℝ)
    (u v : E d) :
    (appendZero k u).ofLp ⬝ᵥ S *ᵥ (appendZero k v).ofLp =
      u.ofLp ⬝ᵥ S.submatrix (Fin.castAdd k) (Fin.castAdd k) *ᵥ v.ofLp := by
  simp [appendZero, dotProduct, Matrix.mulVec, Fin.sum_univ_add, Matrix.submatrix_apply]

/-- Increasing the ambient dimension preserves the universal Gaussian equipartition property.
The proof takes principal covariance submatrices and extends the resulting normals by zero. -/
theorem GaussEquipartProp.mono_dimension (h : GaussEquipartProp m d) (hdD : d ≤ D) :
    GaussEquipartProp m D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdD
  intro c S hS
  let c' : Fin m → E d := fun i => firstCoordinates d k (c i)
  let S' : Fin m → Matrix (Fin d) (Fin d) ℝ :=
    fun i => (S i).submatrix (Fin.castAdd k) (Fin.castAdd k)
  have hS' : ∀ i, (S' i).PosDef := fun i => (hS i).submatrix (Fin.castAdd_injective d k)
  obtain ⟨u, a, v, b, huv⟩ := h c' S' hS'
  refine ⟨appendZero k u, a, appendZero k v, b, fun i => ?_⟩
  have hu := (huv i).normal_left_ne_zero
  have hv := (huv i).normal_right_ne_zero
  have hi := (isEquipartition_multivariateGaussian_iff (hS' i) hu hv).mp (huv i)
  apply (isEquipartition_multivariateGaussian_iff (hS i)
    (appendZero_ne_zero hu) (appendZero_ne_zero hv)).mpr
  simpa only [inner_appendZero, covariance_appendZero, c', S'] using hi

/-- A Gaussian obstruction in one dimension also rules out the universal property in every
smaller dimension. -/
theorem not_gaussEquipartProp_of_le (h : ¬ GaussEquipartProp m D) (hdD : d ≤ D) :
    ¬ GaussEquipartProp m d := fun hd => h (hd.mono_dimension hdD)

section Measures

open MeasureTheory

/-- The projection to the first `d` coordinates, as a linear map. -/
private def firstCoordinatesₗ (d k : ℕ) : E (d + k) →ₗ[ℝ] E d where
  toFun := firstCoordinates d k
  map_add' x y := by ext i; simp [firstCoordinates]
  map_smul' c x := by ext i; simp [firstCoordinates]

private theorem firstCoordinates_appendZero (u : E d) :
    firstCoordinates d k (appendZero k u) = u := by
  ext i
  simp [firstCoordinates, appendZero]

/-- The projection of an absolutely continuous measure to the first `d` coordinates is absolutely
continuous. -/
private theorem map_firstCoordinates_absolutelyContinuous {μ : Measure (E (d + k))}
    (hμ : μ ≪ volume) :
    μ.map (firstCoordinates d k) ≪ volume := by
  have hL : Function.Surjective (firstCoordinatesₗ d k) := fun u =>
    ⟨appendZero k u, firstCoordinates_appendZero u⟩
  obtain ⟨c, -, hc⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar
    (firstCoordinatesₗ d k) volume volume hL
  have hmeas : Measurable (firstCoordinates d k) := by
    unfold firstCoordinates; fun_prop
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply hmeas hA]
  apply hμ
  have h := congrArg (fun ν : Measure (E d) => ν A) hc
  have hLm : Measurable (firstCoordinatesₗ d k) :=
    (firstCoordinatesₗ d k).continuous_of_finiteDimensional.measurable
  simp only [Measure.map_apply hLm hA, smul_apply, h0, smul_eq_mul, mul_zero] at h
  exact h

/-- Increasing the ambient dimension preserves the universal equipartition property for absolutely
continuous probability measures: project to the first `d` coordinates and lift the hyperplanes. -/
theorem EquipartProp.mono_dimension (h : EquipartProp m d) (hdD : d ≤ D) : EquipartProp m D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdD
  intro μ hμ
  have := fun i => (hμ i).1
  have hmeas : Measurable (firstCoordinates d k) := by
    unfold firstCoordinates; fun_prop
  obtain ⟨u, a, v, b, huv⟩ := h (fun i => (μ i).map (firstCoordinates d k)) fun i =>
    ⟨inferInstance, map_firstCoordinates_absolutelyContinuous (hμ i).2⟩
  refine ⟨appendZero k u, a, appendZero k v, b, fun i s t hs ht => ?_⟩
  have hR : MeasurableSet {x : E d | 0 < (s : ℝ) * (inner ℝ u x - a) ∧
      0 < (t : ℝ) * (inner ℝ v x - b)} :=
    (measurableSet_lt measurable_const (by fun_prop :
      Measurable fun x : E d => (s : ℝ) * (inner ℝ u x - a))).inter
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun x : E d => (t : ℝ) * (inner ℝ v x - b)))
  have hi := huv i s t hs ht
  rw [Measure.map_apply hmeas hR] at hi
  simpa only [Set.preimage, Set.mem_ofPred_eq, inner_appendZero] using hi

/-- An obstruction for absolutely continuous measures in one dimension also rules out the universal
property in every smaller dimension. -/
theorem not_equipartProp_of_le (h : ¬ EquipartProp m D) (hdD : d ≤ D) :
    ¬ EquipartProp m d := fun hd => h (hd.mono_dimension hdD)

end Measures

end TopComb.MassPartition
