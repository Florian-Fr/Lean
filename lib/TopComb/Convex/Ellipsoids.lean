module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-!
# Ellipsoids

An ellipsoid in a finite-dimensional Euclidean space is the image of the closed unit ball under an
invertible affine map `x ↦ c + T x`. The set `affineEllipsoid c T` is defined for every continuous
linear map `T`, also between different spaces, so that sections, projections and degenerate
ellipsoids are covered; `IsEllipsoid S` says that `S` is such an image with `T` invertible.

An ellipsoid determines its centre. After a rotation it has the equation `∑ xᵢ² / aᵢ² ≤ 1` with
semiaxes `aᵢ > 0`, and its volume is `a₁ ⋯ aₙ` times the volume of the unit ball. The proof
compares support functions: the largest value of `⟪u, ·⟫` on `affineEllipsoid c T` is
`⟪u, c⟫ + ‖T† u‖`, and the operator `T T†` has an orthonormal basis of eigenvectors.

## Main definitions

* `TopComb.affineEllipsoid c T`: the image of the closed unit ball under `x ↦ c + T x`.
* `TopComb.IsEllipsoid S`: the set `S` is an ellipsoid.
* `TopComb.diagonalMap b a`: the linear map with the eigenvalues `aᵢ` at the vectors `bᵢ` of an
  orthonormal basis.

## Main results

* `TopComb.isEllipsoid_iff_exists_affineEquiv`: ellipsoids are the images of the unit ball under
  invertible affine maps.
* `TopComb.affineEllipsoid_subset_halfSpace_iff`: the support function.
* `TopComb.affineEllipsoid_center_eq`: the centre is determined by the ellipsoid.
* `TopComb.image_homothety_affineEllipsoid`: the homothety with ratio `t` and the centre `c`
  replaces `T` by `t T`.
* `TopComb.volume_affineEllipsoid`: the volume is `|det T|` times the volume of the unit ball.
* `TopComb.exists_affineEllipsoid_eq_diagonalMap`, `TopComb.isEllipsoid_iff_exists_semiaxes`: the
  semiaxes.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.4
-/

@[expose] public section

open Module Set Metric MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace InnerProduct

namespace TopComb

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Definition -/

/-- The image of the closed unit ball under the affine map `x ↦ c + T x`. It is an ellipsoid with
centre `c` if `T` is invertible, and a degenerate ellipsoid in general. -/
def affineEllipsoid (c : E) (T : V →L[ℝ] E) : Set E := (fun x ↦ c + T x) '' closedBall 0 1

/-- A set is an **ellipsoid** if it is the image of the closed unit ball under an invertible affine
map `x ↦ c + T x`. -/
def IsEllipsoid (S : Set E) : Prop :=
  ∃ (c : E) (T : E ≃L[ℝ] E), S = affineEllipsoid c (T : E →L[ℝ] E)

theorem mem_affineEllipsoid {c : E} {T : V →L[ℝ] E} {y : E} :
    y ∈ affineEllipsoid c T ↔ ∃ x, ‖x‖ ≤ 1 ∧ c + T x = y := by
  simp [affineEllipsoid]

theorem center_mem_affineEllipsoid (c : E) (T : V →L[ℝ] E) : c ∈ affineEllipsoid c T :=
  mem_affineEllipsoid.2 ⟨0, by simp, by simp⟩

theorem affineEllipsoid_subset_iff {c : E} {T : V →L[ℝ] E} {K : Set E} :
    affineEllipsoid c T ⊆ K ↔ ∀ x, ‖x‖ ≤ 1 → c + T x ∈ K := by
  simp [affineEllipsoid, subset_def]

/-- An ellipsoid is described by the inequality `‖T⁻¹ (y - c)‖ ≤ 1`. -/
theorem mem_affineEllipsoid_equiv {c : E} {T : V ≃L[ℝ] E} {y : E} :
    y ∈ affineEllipsoid c (T : V →L[ℝ] E) ↔ ‖T.symm (y - c)‖ ≤ 1 := by
  rw [mem_affineEllipsoid]
  refine ⟨?_, fun h ↦ ⟨_, h, by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

@[simp]
theorem affineEllipsoid_id (c : E) :
    affineEllipsoid c (ContinuousLinearMap.id ℝ E) = closedBall c 1 := by
  simp [affineEllipsoid]

theorem affineEllipsoid_smul_id (c : E) {r : ℝ} (hr : 0 ≤ r) :
    affineEllipsoid c (r • ContinuousLinearMap.id ℝ E) = closedBall c r := by
  have h := image_comp (fun x : E ↦ c + x) (fun x : E ↦ r • x) (closedBall 0 1)
  have h1 : (fun x : E ↦ r • x) '' closedBall 0 1 = closedBall 0 r := by
    simpa [Set.image_smul] using smul_unitClosedBall_of_nonneg (E := E) hr
  rw [h1] at h
  simpa [affineEllipsoid, Function.comp_def] using h

theorem convex_affineEllipsoid (c : E) (T : V →L[ℝ] E) : Convex ℝ (affineEllipsoid c T) := by
  have h := ((convex_closedBall (0 : V) 1).linear_image (T : V →ₗ[ℝ] E)).translate c
  rwa [image_image] at h

theorem isCompact_affineEllipsoid [FiniteDimensional ℝ V] (c : E) (T : V →L[ℝ] E) :
    IsCompact (affineEllipsoid c T) :=
  (isCompact_closedBall 0 1).image (by fun_prop)

/-- The image of an ellipsoid under an affine map `x ↦ d + S x`. -/
theorem image_affineEllipsoid (d : F) (S : E →L[ℝ] F) (c : E) (T : V →L[ℝ] E) :
    (fun x ↦ d + S x) '' affineEllipsoid c T = affineEllipsoid (d + S c) (S.comp T) := by
  rw [affineEllipsoid, image_image, affineEllipsoid]
  simp [add_assoc]

/-- An ellipsoid is mapped into itself by the reflection in its centre. -/
theorem two_smul_sub_mem_affineEllipsoid {c : E} {T : V →L[ℝ] E} {y : E}
    (hy : y ∈ affineEllipsoid c T) : (2 : ℝ) • c - y ∈ affineEllipsoid c T := by
  obtain ⟨x, hx, rfl⟩ := mem_affineEllipsoid.1 hy
  exact mem_affineEllipsoid.2 ⟨-x, by simpa using hx, by rw [map_neg]; module⟩

/-- Expanding `c + T(B)` from its centre by the factor `t` gives `c + t T(B)`. -/
theorem image_homothety_affineEllipsoid (c : E) (T : V →L[ℝ] E) (t : ℝ) :
    AffineMap.homothety c t '' affineEllipsoid c T = affineEllipsoid c (t • T) := by
  rw [affineEllipsoid, image_image, affineEllipsoid]
  refine image_congr fun x _ ↦ ?_
  simp [AffineMap.homothety_apply, add_comm]

/-- Ellipsoids are the images of the unit ball under invertible affine maps. -/
theorem isEllipsoid_iff_exists_affineEquiv [FiniteDimensional ℝ E] {S : Set E} :
    IsEllipsoid S ↔ ∃ f : E ≃ᵃ[ℝ] E, S = f '' closedBall 0 1 := by
  constructor
  · rintro ⟨c, T, rfl⟩
    refine ⟨T.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c), ?_⟩
    simp [affineEllipsoid]
  · rintro ⟨f, rfl⟩
    refine ⟨f 0, f.linear.toContinuousLinearEquiv, image_congr fun x _ ↦ ?_⟩
    have h := f.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    simp [h, add_comm]

theorem isEllipsoid_affineEllipsoid_equiv (c : E) (T : E ≃L[ℝ] E) :
    IsEllipsoid (affineEllipsoid c (T : E →L[ℝ] E)) := ⟨c, T, rfl⟩

theorem isEllipsoid_affineEllipsoid [FiniteDimensional ℝ E] (c : E) {T : E →L[ℝ] E}
    (hT : T.det ≠ 0) : IsEllipsoid (affineEllipsoid c T) :=
  ⟨c, T.toContinuousLinearEquivOfDetNeZero hT, by congr 1⟩

theorem isEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) : IsEllipsoid (closedBall c r) := by
  refine ⟨c, ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne'), ?_⟩
  rw [← affineEllipsoid_smul_id c hr.le]
  congr 1

/-- The image of an ellipsoid under an invertible affine map is an ellipsoid. -/
theorem IsEllipsoid.image {S : Set E} (hS : IsEllipsoid S) (d : E) (A : E ≃L[ℝ] E) :
    IsEllipsoid ((fun x ↦ d + A x) '' S) := by
  obtain ⟨c, T, rfl⟩ := hS
  exact ⟨d + A c, T.trans A, image_affineEllipsoid d (A : E →L[ℝ] E) c (T : E →L[ℝ] E)⟩

/-! ### Support functions and centres -/

/-- The largest value of `⟪u, ·⟫` on `affineEllipsoid c T` is `⟪u, c⟫ + ‖T† u‖`. -/
theorem affineEllipsoid_subset_halfSpace_iff [CompleteSpace V] [CompleteSpace E] {c : E}
    {T : V →L[ℝ] E} {u : E} {a : ℝ} :
    affineEllipsoid c T ⊆ {x | ⟪u, x⟫ ≤ a} ↔ ⟪u, c⟫ + ‖(T†) u‖ ≤ a := by
  rw [affineEllipsoid_subset_iff]
  have h (x : V) : ⟪u, c + T x⟫ = ⟪u, c⟫ + ⟪(T†) u, x⟫ := by
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  simp only [mem_ofPred_eq, h]
  constructor
  · intro H
    rcases eq_or_ne ((T†) u) 0 with h0 | h0
    · simpa [h0] using H 0 (by simp)
    · have h1 := H ((‖(T†) u‖⁻¹ : ℝ) • (T†) u) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
      rwa [real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h0)] at h1
  · intro H x hx
    have h1 := real_inner_le_norm ((T†) u) x
    have h2 := mul_le_of_le_one_right (norm_nonneg ((T†) u)) hx
    linarith

/-- Inclusion of ellipsoids with the same centre in terms of their support functions. -/
theorem affineEllipsoid_subset_affineEllipsoid [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [CompleteSpace E] {c : E} {T : V →L[ℝ] E} {S : F →L[ℝ] E}
    (h : ∀ u, ‖(T†) u‖ ≤ ‖(S†) u‖) : affineEllipsoid c T ⊆ affineEllipsoid c S := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  intro y hy
  by_contra hyS
  obtain ⟨f, s, hf, hs⟩ := geometric_hahn_banach_closed_point (convex_affineEllipsoid c S)
    (isCompact_affineEllipsoid c S).isClosed hyS
  set u := (toDual ℝ E).symm f
  have hu (x : E) : f x = ⟪u, x⟫ := (toDual_symm_apply).symm
  have h1 : affineEllipsoid c S ⊆ {x | ⟪u, x⟫ ≤ s} := fun x hx ↦ (hu x ▸ hf x hx).le
  have h2 : affineEllipsoid c T ⊆ {x | ⟪u, x⟫ ≤ s} := by
    rw [affineEllipsoid_subset_halfSpace_iff] at h1 ⊢
    linarith [h u]
  have h3 : ⟪u, y⟫ ≤ s := h2 hy
  rw [hu] at hs
  linarith

theorem affineEllipsoid_congr [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [CompleteSpace E]
    {c : E} {T : V →L[ℝ] E} {S : F →L[ℝ] E} (h : ∀ u, ‖(T†) u‖ = ‖(S†) u‖) :
    affineEllipsoid c T = affineEllipsoid c S :=
  Subset.antisymm (affineEllipsoid_subset_affineEllipsoid fun u ↦ (h u).le)
    (affineEllipsoid_subset_affineEllipsoid fun u ↦ (h u).ge)

/-- The centre of an ellipsoid is determined by the ellipsoid. -/
theorem affineEllipsoid_center_eq [CompleteSpace V] [CompleteSpace E] [CompleteSpace F] {c d : E}
    {T : V →L[ℝ] E} {S : F →L[ℝ] E} (h : affineEllipsoid c T = affineEllipsoid d S) : c = d := by
  have key (u : E) : ⟪u, c⟫ + ‖(T†) u‖ = ⟪u, d⟫ + ‖(S†) u‖ :=
    eq_of_forall_ge_iff fun a ↦ by
      rw [← affineEllipsoid_subset_halfSpace_iff, h, affineEllipsoid_subset_halfSpace_iff]
  have h1 := key (c - d)
  have h2 := key (-(c - d))
  simp only [map_neg, norm_neg, inner_neg_left] at h2
  have h3 : ⟪c - d, c - d⟫ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-! ### Volume -/

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The volume of `affineEllipsoid c T` is `|det T|` times the volume of the unit ball. -/
theorem volume_affineEllipsoid (c : E) (T : E →L[ℝ] E) :
    volume (affineEllipsoid c T) =
      ENNReal.ofReal |T.det| * volume (closedBall (0 : E) 1) := by
  have h := image_comp (fun x : E ↦ c + x) T (closedBall 0 1)
  simp only [Function.comp_def] at h
  rw [affineEllipsoid, h, image_add_left, measure_preimage_add,
    Measure.addHaar_image_continuousLinearMap]

theorem volume_affineEllipsoid_le_iff {c d : E} {T S : E →L[ℝ] E} :
    volume (affineEllipsoid c T) ≤ volume (affineEllipsoid d S) ↔ |T.det| ≤ |S.det| := by
  rw [volume_affineEllipsoid, volume_affineEllipsoid,
    ENNReal.mul_le_mul_iff_left (measure_closedBall_pos volume _ one_pos).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

theorem abs_det_eq_of_affineEllipsoid_eq {c d : E} {T S : E →L[ℝ] E}
    (h : affineEllipsoid c T = affineEllipsoid d S) : |T.det| = |S.det| :=
  le_antisymm (volume_affineEllipsoid_le_iff.1 (congrArg volume h).le)
    (volume_affineEllipsoid_le_iff.1 (congrArg volume h).ge)

end Volume

/-! ### Semiaxes -/

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The linear map with the eigenvalues `aᵢ` at the vectors `bᵢ` of an orthonormal basis. -/
noncomputable def diagonalMap (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, a i • rankOne ℝ (b i) (b i)

theorem diagonalMap_apply (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) :
    diagonalMap b a x = ∑ i, (a i * ⟪b i, x⟫) • b i := by
  simp [diagonalMap, _root_.sum_apply, smul_smul]

theorem inner_diagonalMap (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) (i : ι) :
    ⟪b i, diagonalMap b a x⟫ = a i * ⟪b i, x⟫ := by
  classical
  simp [diagonalMap_apply, inner_sum, inner_smul_right, b.inner_eq_ite]

theorem diagonalMap_basis (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (i : ι) :
    diagonalMap b a (b i) = a i • b i := by
  classical
  simp [diagonalMap_apply, b.inner_eq_ite]

theorem norm_sq_eq_sum_inner (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := by
  simpa using (b.sum_sq_norm_inner_right x).symm

theorem norm_sq_diagonalMap (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) :
    ‖diagonalMap b a x‖ ^ 2 = ∑ i, a i ^ 2 * ⟪b i, x⟫ ^ 2 := by
  simp [norm_sq_eq_sum_inner b, inner_diagonalMap, mul_pow]

theorem inner_diagonalMap_self (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) :
    ⟪x, diagonalMap b a x⟫ = ∑ i, a i * ⟪b i, x⟫ ^ 2 := by
  simp [diagonalMap_apply, inner_sum, inner_smul_right, real_inner_comm x, pow_two, mul_assoc]

theorem diagonalMap_one (b : OrthonormalBasis ι ℝ E) :
    diagonalMap b (fun _ ↦ 1) = ContinuousLinearMap.id ℝ E := by
  ext x
  simpa [diagonalMap_apply, b.repr_apply_apply] using b.sum_repr x

theorem diagonalMap_comp (b : OrthonormalBasis ι ℝ E) (a a' : ι → ℝ) :
    (diagonalMap b a).comp (diagonalMap b a') = diagonalMap b fun i ↦ a i * a' i := by
  ext x
  simp [diagonalMap_apply b a, diagonalMap_apply b (fun i ↦ a i * a' i), inner_diagonalMap,
    mul_assoc]

theorem adjoint_diagonalMap [CompleteSpace E] (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    (diagonalMap b a)† = diagonalMap b a := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [diagonalMap_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x]; ring

theorem det_diagonalMap (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    (diagonalMap b a).det = ∏ i, a i := by
  classical
  have h : LinearMap.toMatrix b.toBasis b.toBasis (diagonalMap b a : E →ₗ[ℝ] E) =
      Matrix.diagonal a := by
    ext i j
    simp [LinearMap.toMatrix_apply, diagonalMap_basis, Matrix.diagonal_apply]
    grind
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, h, Matrix.det_diagonal]

theorem trace_diagonalMap (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    LinearMap.trace ℝ E (diagonalMap b a) = ∑ i, a i := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp [diagonalMap_basis, inner_smul_right]

/-- The norm of a linear map in terms of an orthonormal basis of eigenvectors of `T† T`: there are
numbers `aᵢ ≥ 0` with `‖T x‖² = ∑ aᵢ² ⟪bᵢ, x⟫²`. -/
theorem exists_norm_apply_eq_diagonalMap [FiniteDimensional ℝ E] [CompleteSpace F]
    (T : E →L[ℝ] F) : ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
      (a : Fin (finrank ℝ E) → ℝ), (∀ i, 0 ≤ a i) ∧ Antitone a ∧
        ∀ x, ‖T x‖ = ‖diagonalMap b a x‖ := by
  have hP := ContinuousLinearMap.isPositive_adjoint_comp_self T
  have hs : ((T† ∘L T : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := hP.isSymmetric
  have hnn (i) : 0 ≤ hs.eigenvalues rfl i :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hP).nonneg_eigenvalues rfl i
  refine ⟨hs.eigenvectorBasis rfl, fun i ↦ √(hs.eigenvalues rfl i), fun i ↦ Real.sqrt_nonneg _,
    fun i j hij ↦ Real.sqrt_le_sqrt (hs.eigenvalues_antitone rfl hij), fun x ↦ ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_diagonalMap]
  have h1 : ‖T x‖ ^ 2 = ⟪x, (T† ∘L T) x⟫ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [h1, ← (hs.eigenvectorBasis rfl).sum_inner_mul_inner x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 := hs.eigenvectorBasis_apply_self_apply rfl x i
  simp only [OrthonormalBasis.repr_apply_apply] at h2
  rw [Real.sq_sqrt (hnn i)]
  change ⟪x, _⟫ * ⟪_, ((T† ∘L T : E →L[ℝ] E) : E →ₗ[ℝ] E) x⟫ = _
  rw [h2, real_inner_comm]
  simp
  ring

/-- **Normal form of an ellipsoid.** Every ellipsoid is `c + D(B)` with a diagonal map `D` with
respect to an orthonormal basis; the entries are the semiaxes, and their product is `|det T|`. -/
theorem exists_affineEllipsoid_eq_diagonalMap [FiniteDimensional ℝ E] (c : E) (T : E →L[ℝ] E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (a : Fin (finrank ℝ E) → ℝ),
      (∀ i, 0 ≤ a i) ∧ Antitone a ∧ affineEllipsoid c T = affineEllipsoid c (diagonalMap b a) ∧
        ∏ i, a i = |T.det| := by
  borelize E
  obtain ⟨b, a, ha, ham, h⟩ := exists_norm_apply_eq_diagonalMap (T†)
  have h1 : affineEllipsoid c T = affineEllipsoid c (diagonalMap b a) :=
    affineEllipsoid_congr fun u ↦ by rw [h, adjoint_diagonalMap]
  refine ⟨b, a, ha, ham, h1, ?_⟩
  rw [abs_det_eq_of_affineEllipsoid_eq h1, det_diagonalMap,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ ha i)]

/-- For positive `aᵢ` the ellipsoid with the centre `c` and the semiaxes `aᵢ` in the directions
`bᵢ` has the equation `∑ ⟪bᵢ, x - c⟫² / aᵢ² ≤ 1`. -/
theorem affineEllipsoid_diagonalMap (c : E) (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) :
    affineEllipsoid c (diagonalMap b a) = {x | ∑ i, ⟪b i, x - c⟫ ^ 2 / a i ^ 2 ≤ 1} := by
  have h1 (x : E) : diagonalMap b a (diagonalMap b (fun i ↦ (a i)⁻¹) x) = x := by
    rw [← ContinuousLinearMap.comp_apply, diagonalMap_comp]
    simp [(ha _).ne', diagonalMap_one]
  have h2 (x : E) : diagonalMap b (fun i ↦ (a i)⁻¹) (diagonalMap b a x) = x := by
    rw [← ContinuousLinearMap.comp_apply, diagonalMap_comp]
    simp [(ha _).ne', diagonalMap_one]
  have h3 (x : E) : ∑ i, ⟪b i, x⟫ ^ 2 / a i ^ 2 = ‖diagonalMap b (fun i ↦ (a i)⁻¹) x‖ ^ 2 := by
    rw [norm_sq_diagonalMap]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow]; ring
  ext y
  rw [mem_affineEllipsoid, mem_ofPred_eq, h3, sq_le_one_iff₀ (norm_nonneg _)]
  refine ⟨?_, fun h ↦ ⟨_, h, by rw [h1]; abel⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [add_sub_cancel_left, h2]

/-- A set is an ellipsoid if and only if it is given by the inequality
`∑ ⟪bᵢ, x - c⟫² / aᵢ² ≤ 1` for a point `c`, an orthonormal basis `bᵢ` and positive numbers `aᵢ`. -/
theorem isEllipsoid_iff_exists_semiaxes [FiniteDimensional ℝ E] {S : Set E} :
    IsEllipsoid S ↔ ∃ (c : E) (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
      (a : Fin (finrank ℝ E) → ℝ), (∀ i, 0 < a i) ∧
        S = {x | ∑ i, ⟪b i, x - c⟫ ^ 2 / a i ^ 2 ≤ 1} := by
  constructor
  · rintro ⟨c, T, rfl⟩
    obtain ⟨b, a, ha, -, h, hdet⟩ := exists_affineEllipsoid_eq_diagonalMap c (T : E →L[ℝ] E)
    have h0 : ∏ i, a i ≠ 0 := by
      rw [hdet]
      exact abs_ne_zero.2 (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
    have ha' (i) : 0 < a i :=
      (ha i).lt_of_ne' (Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i))
    exact ⟨c, b, a, ha', h.trans (affineEllipsoid_diagonalMap c b ha')⟩
  · rintro ⟨c, b, a, ha, rfl⟩
    rw [← affineEllipsoid_diagonalMap c b ha]
    exact isEllipsoid_affineEllipsoid c (by
      rw [det_diagonalMap]
      exact (Finset.prod_pos fun i _ ↦ ha i).ne')

/-- The volume of an ellipsoid is the product of its semiaxes times the volume of the unit
ball. -/
theorem volume_semiaxes [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : E)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    volume {x | ∑ i, ⟪b i, x - c⟫ ^ 2 / a i ^ 2 ≤ 1} =
      ENNReal.ofReal (∏ i, a i) * volume (closedBall (0 : E) 1) := by
  rw [← affineEllipsoid_diagonalMap c b ha, volume_affineEllipsoid, det_diagonalMap,
    abs_of_pos (Finset.prod_pos fun i _ ↦ ha i)]

end Diagonal

end TopComb
