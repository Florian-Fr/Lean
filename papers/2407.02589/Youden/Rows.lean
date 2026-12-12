module

public import Youden.Defs
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.Projection

/-! # Coordinate rows, centering and affine dependence

Transposing Gaussian coordinates gives independent standard Gaussian rows. Their projections
to the hyperplane perpendicular to the constant vector encode all affine dependence vectors.
-/

@[expose] public section

noncomputable section

namespace Youden

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- The coordinate rows of a family of points, with the point index now indexing coordinates. -/
def coordinateRows {n d : ℕ} (x : Fin n → Pt d) (j : Fin d) : Pt n :=
  WithLp.toLp 2 fun i => x i j

@[simp] theorem coordinateRows_apply {n d : ℕ} (x : Fin n → Pt d) (j : Fin d) (i : Fin n) :
    coordinateRows x j i = x i j := rfl

@[fun_prop] theorem continuous_coordinateRows (n d : ℕ) :
    Continuous (coordinateRows (n := n) (d := d)) := by
  unfold coordinateRows
  fun_prop

/-- The all-ones vector in the space of real samples. -/
def ones (n : ℕ) : Pt n := WithLp.toLp 2 fun _ => 1

@[simp] theorem ones_apply (n : ℕ) (i : Fin n) : ones n i = 1 := rfl

@[simp] theorem inner_ones {n : ℕ} (z : Pt n) : inner ℝ (ones n) z = ∑ i, z i := by
  simp [PiLp.inner_apply]

/-- The subspace of sample vectors whose coordinates sum to zero. -/
def sumZero (n : ℕ) : Submodule ℝ (Pt n) := (ℝ ∙ ones n)ᗮ

@[simp] theorem mem_sumZero {n : ℕ} (z : Pt n) : z ∈ sumZero n ↔ ∑ i, z i = 0 := by
  rw [sumZero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_ones]

/-- Euclidean coordinates on the zero-sum hyperplane in the sample space of size `d+2`. -/
def sumZeroIso (d : ℕ) : sumZero (d+2) ≃ₗᵢ[ℝ] Pt (d+1) := by
  letI : Fact (Module.finrank ℝ (Pt (d+2)) = (d+1)+1) := ⟨by simp⟩
  have h : ones (d+2) ≠ 0 := by
    intro he
    have hi := congrArg (fun v : Pt (d+2) => v 0) he
    simp at hi
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (d+1) h).repr

/-- Project to the zero-sum hyperplane and take its Euclidean coordinates. -/
def projectRow (d : ℕ) (z : Pt (d+2)) : Pt (d+1) :=
  sumZeroIso d ((sumZero (d+2)).orthogonalProjectionOnto z)

/-- Include a vector from the zero-sum hyperplane back in the ambient sample coordinates. -/
def liftRow (d : ℕ) (v : Pt (d+1)) : Pt (d+2) := (sumZeroIso d).symm v

@[fun_prop] theorem continuous_projectRow (d : ℕ) : Continuous (projectRow d) :=
  (sumZeroIso d).continuous.comp (sumZero (d+2)).orthogonalProjectionOnto.continuous

@[fun_prop] theorem continuous_liftRow (d : ℕ) : Continuous (liftRow d) :=
  continuous_subtype_val.comp (sumZeroIso d).symm.continuous

@[simp] theorem liftRow_smul (d : ℕ) (c : ℝ) (v : Pt (d+1)) :
    liftRow d (c • v) = c • liftRow d v := by
  simp [liftRow]

@[simp] theorem sum_liftRow (d : ℕ) (v : Pt (d+1)) : ∑ i, liftRow d v i = 0 :=
  (mem_sumZero _).1 ((sumZeroIso d).symm v).2

/-- Projecting to the hyperplane subtracts precisely the sample mean in every coordinate. -/
theorem liftRow_projectRow_apply (d : ℕ) (z : Pt (d+2)) (i : Fin (d+2)) :
    liftRow d (projectRow d z) i = z i - (∑ j, z j) / (d+2 : ℕ) := by
  have hn : ‖ones (d+2)‖ ^ 2 = ((d+2 : ℕ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_ones]
    simp
  have he : liftRow d (projectRow d z) = (sumZero (d+2)).starProjection z :=
    congrArg Subtype.val ((sumZeroIso d).symm_apply_apply _)
  rw [he, sumZero, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, inner_ones, hn]
  simp

theorem liftRow_projectRow_of_sum_eq_zero {d : ℕ} (z : Pt (d+2)) (h : ∑ i, z i = 0) :
    liftRow d (projectRow d z) = z := by
  ext i
  simp [liftRow_projectRow_apply, h]

theorem exists_liftRow_of_sum_eq_zero {d : ℕ} (l : Fin (d+2) → ℝ) (h : ∑ i, l i=0) :
    ∃ v : Pt (d+1), ∀ i, liftRow d v i = l i := by
  refine ⟨projectRow d (WithLp.toLp 2 l), fun i => ?_⟩
  simp [liftRow_projectRow_apply, h]

/-- Rows of the sample matrix after projection to the centered sample space. -/
def centeredRows (d : ℕ) (x : Fin (d+2) → Pt d) (j : Fin d) : Pt (d+1) :=
  projectRow d (coordinateRows x j)

@[fun_prop] theorem continuous_centeredRows (d : ℕ) : Continuous (centeredRows d) := by
  unfold centeredRows
  fun_prop

/-- The component in coordinate `j` of a weighted vector sum is the inner product
with its coordinate row. -/
private theorem weighted_sum_apply {n d : ℕ} (x : Fin n → Pt d) (l : Pt n) (j : Fin d) :
    (∑ i, l i • x i) j = inner ℝ l (coordinateRows x j) := by
  change EuclideanSpace.proj j (∑ i, l i • x i) = _
  rw [map_sum]
  simp [PiLp.inner_apply, mul_comm]

theorem inner_projectRow (d : ℕ) (v : Pt (d+1)) (z : Pt (d+2)) :
    inner ℝ v (projectRow d z) = inner ℝ (liftRow d v) z := by
  calc
    _ = inner ℝ ((sumZeroIso d).symm v) ((sumZero (d+2)).orthogonalProjectionOnto z) := by
      rw [← (sumZeroIso d).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rfl
    _ = _ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

/-- All affine dependences are precisely the lifts of vectors perpendicular to every
centered coordinate row. The zero sum condition is automatic for a lift. -/
theorem liftRow_affineRel_iff (d : ℕ) (x : Fin (d+2) → Pt d) (v : Pt (d+1)) :
    ((∑ i, liftRow d v i) = 0 ∧ (∑ i, liftRow d v i • x i) = 0) ↔
      ∀ j, inner ℝ v (centeredRows d x j) = 0 := by
  simp only [sum_liftRow, true_and, centeredRows, inner_projectRow, ← weighted_sum_apply]
  exact ⟨fun h j => congrArg (fun z : Pt d => z j) h, fun h => by ext j; exact h j⟩

/-- Scalar independent Gaussians in Euclidean coordinates are standard multivariate Gaussian. -/
theorem map_toLp_gaussSamples (n : ℕ) :
    (gaussSamples n).map (WithLp.toLp 2) = stdGaussian (Pt n) :=
  map_pi_eq_stdGaussian

private theorem measurePreserving_toLp_gaussSamples (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (gaussSamples n) (stdGaussian (Pt n)) :=
  ⟨(MeasurableEquiv.toLp 2 _).measurable, map_toLp_gaussSamples n⟩

/-- Swapping sample and coordinate indices preserves the entrywise Gaussian product law. -/
theorem map_coordinateRows (n d : ℕ) :
    (gaussPts n d).map coordinateRows = gaussPts d n := by
  let : IsProbabilityMeasure (gaussSamples d) := by unfold gaussSamples; infer_instance
  let μ := gaussianReal 0 1
  have flatten := (TauCeti.measurePreserving_curry (fun _ : Fin n => fun _ : Fin d => μ)).symm
  have swap := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d => μ)
    (Equiv.prodComm (Fin d) (Fin n))).symm
  have regroup := TauCeti.measurePreserving_curry (fun _ : Fin d => fun _ : Fin n => μ)
  have fromPoints := measurePreserving_pi (fun _ : Fin n => stdGaussian (Pt d))
    (fun _ => gaussSamples d) (fun _ => (measurePreserving_toLp_gaussSamples d).symm)
  have toPoints := measurePreserving_pi (fun _ : Fin d => gaussSamples n)
    (fun _ => stdGaussian (Pt n)) (fun _ => measurePreserving_toLp_gaussSamples n)
  have h := toPoints.comp (regroup.comp (swap.comp (flatten.comp fromPoints)))
  unfold gaussPts
  convert h.map_eq using 2
  funext x j
  ext i
  simp [coordinateRows, Function.comp_def, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply,
    MeasurableEquiv.coe_curry, Function.curry, Function.uncurry]

/-- The coordinates of a projected standard Gaussian have standard Gaussian law on
the hyperplane. -/
theorem map_projectRow (d : ℕ) :
    (stdGaussian (Pt (d+2))).map (projectRow d) = stdGaussian (Pt (d+1)) := by
  change (stdGaussian _).map ((sumZeroIso d) ∘ (sumZero (d+2)).orthogonalProjectionOnto) = _
  rw [← Measure.map_map (sumZeroIso d).continuous.measurable
    (sumZero (d+2)).orthogonalProjectionOnto.continuous.measurable,
    Submodule.map_orthogonalProjectionOnto_stdGaussian, stdGaussian_map]

/-- Centered rows in hyperplane coordinates are independent standard Gaussian vectors. -/
theorem map_centeredRows (d : ℕ) :
    (gaussPts (d+2) d).map (centeredRows d) = gaussPts d (d+1) := by
  have hp := measurePreserving_pi (fun _ : Fin d => stdGaussian (Pt (d+2)))
    (fun _ => stdGaussian (Pt (d+1)))
    (fun _ => (show MeasurePreserving (projectRow d) _ _ from
      ⟨(continuous_projectRow d).measurable, map_projectRow d⟩))
  exact (hp.comp ⟨(continuous_coordinateRows (d+2) d).measurable, map_coordinateRows (d+2) d⟩).map_eq

end Youden
