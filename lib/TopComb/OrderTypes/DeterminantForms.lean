module

public import TopComb.Incidences.KSets
public import TopComb.KSets.OrientationForms
public import TopComb.OrderTypes.Orientation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Orientations, sides of hyperplanes and signed areas

The orientation of `d + 1` points of `ℝ^d` is compared with two other determinants of the library:
with the affine form `TopComb.KSets.orientationForm a`, whose sign tells on which side of the
hyperplane through the points `a 0, …, a (d - 1)` a point lies, and with the signed area of a
triangle in the plane.

## Main results

* `TopComb.OrderTypes.orientationDet_snoc`: the determinants differ by the factor `(-1)^d`.
* `TopComb.OrderTypes.orientation_snoc_eq_iff`: **two points have the same orientation with respect
  to `a 0, …, a (d - 1)` if and only if they lie on the same side** of the hyperplane.
* `TopComb.OrderTypes.orientation_snoc_eq_iff_of_affineMap`: the same for any equation of the
  hyperplane.
* `TopComb.OrderTypes.sign_orientationForm_eq_of_orderType_eq`: **the order type determines the side
  on which each point lies** with respect to the hyperplane through `d` of the points.
* `TopComb.OrderTypes.orientationDet_plane`: the determinant of three points in the plane is the
  signed area.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 9.3.
-/

public section

noncomputable section

open Finset Function

namespace TopComb.OrderTypes

variable {ι : Type*} {d : ℕ}

/-- The determinant of the points `a 0, …, a (d - 1), x` is `(-1)^d` times the value at `x` of the
affine form of the hyperplane through the points `a i`. -/
theorem orientationDet_snoc (a : Fin d → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    orientationDet (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) =
      (-1) ^ d * KSets.orientationForm a x := by
  have h1 : KSets.bordered a (KSets.appendOne x) = (Matrix.of fun i => homogeneous
      (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x i)).submatrix id
        (finRotate (d + 1)) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [KSets.bordered, KSets.appendOne, homogeneous]
  rw [KSets.orientationForm_apply, h1, Matrix.det_permute', orientationDet_eq_det_homogeneous,
    sign_finRotate]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- **Sides of a hyperplane.** Two points `x` and `y` have the same orientation with respect to the
points `a 0, …, a (d - 1)` if and only if the affine form of the hyperplane through these points has
the same sign at `x` and at `y`. -/
theorem orientation_snoc_eq_iff {a : Fin d → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin d)} :
    orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) =
        orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a y) ↔
      SignType.sign (KSets.orientationForm a x) = SignType.sign (KSets.orientationForm a y) := by
  simp only [orientation, orientationDet_snoc, sign_mul]
  refine mul_right_inj' ?_
  rw [Ne, sign_eq_zero_iff]
  exact pow_ne_zero _ (by norm_num)

/-- **Sides of a hyperplane by a linear equation.** Let `a 0, …, a (d - 1)` be affinely independent
points of the hyperplane `f = 0`. Two points `x` and `y` have the same orientation with respect to
these points if and only if `f x` and `f y` have the same sign. -/
theorem orientation_snoc_eq_iff_of_affineMap {a : Fin d → EuclideanSpace ℝ (Fin d)}
    (ha : AffineIndependent ℝ a) {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0)
    (hfa : ∀ i, f (a i) = 0) {x y : EuclideanSpace ℝ (Fin d)} :
    orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) =
        orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a y) ↔
      SignType.sign (f x) = SignType.sign (f y) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]) hf
    · exact h
  have hp : EuclideanSpace.InGeneralPosition a := fun s _ =>
    ha.comp_embedding (Function.Embedding.subtype _)
  obtain ⟨c, hc, h⟩ := KSets.exists_eq_smul hp (T := univ) (by simp) hf (fun i _ => hfa i)
    ((KSets.linear_orientationForm_ne_zero_iff hd).2 ha)
    fun i _ => KSets.orientationForm_apply_self a i
  rw [orientation_snoc_eq_iff, h]
  simp only [smul_apply, smul_eq_mul, sign_mul]
  exact mul_right_inj' (by rwa [Ne, sign_eq_zero_iff])

/-- **The order type determines the sides of hyperplanes**: if the families `p` and `q` have the
same order type, then the point `p i` lies on the same side of the hyperplane through the points
`p (t j)`, `j < d`, as the point `q i` with respect to the points `q (t j)`. -/
theorem sign_orientationForm_eq_of_orderType_eq {p q : ι → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (t : Fin d → ι) (i : ι) :
    SignType.sign (KSets.orientationForm (p ∘ t) (p i)) =
      SignType.sign (KSets.orientationForm (q ∘ t) (q i)) := by
  have key : ∀ r : ι → EuclideanSpace ℝ (Fin d), orderType r (Fin.snoc (α := fun _ => ι) t i) =
      SignType.sign ((-1 : ℝ) ^ d) * SignType.sign (KSets.orientationForm (r ∘ t) (r i)) := by
    intro r
    rw [← sign_mul, ← orientationDet_snoc, orderType, orientation]
    congr 2
    ext1 j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  refine mul_left_cancel₀ (a := SignType.sign ((-1 : ℝ) ^ d)) ?_ ?_
  · rw [Ne, sign_eq_zero_iff]
    exact pow_ne_zero _ (by norm_num)
  · rw [← key, ← key, h]

/-- In the plane the determinant of three points is the signed area `signedArea p q r`. The
orientation is positive if and only if `r` lies to the left of the directed line from `p` to `q`. -/
theorem orientationDet_plane (p q r : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p, q, r] = Incidences.signedArea p q r := by
  rw [orientationDet, Matrix.det_fin_two, Incidences.signedArea]
  simp only [Matrix.of_apply]
  change (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = _
  ring

end TopComb.OrderTypes
