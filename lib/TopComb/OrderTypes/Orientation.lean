module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Arrangement.ChirotopeCovectors
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# Orientations and order types

The orientation of `d + 1` points `p 0, …, p d` of `ℝ^d` is the sign of the determinant with the
columns `p i - p 0`, `i = 1, …, d`. The order type of a family of points `p i`, `i ∈ ι`, assigns to
each `(d + 1)`-tuple of indices the orientation of the points with these indices. All tuples of
indices are admitted. For a linearly ordered index set the increasing tuples are enough, since a
permutation of the points multiplies the orientation by its sign, and tuples with a repeated index
have orientation `0`.

## Main definitions

* `TopComb.OrderTypes.orientationDet p`, `TopComb.OrderTypes.orientation p`: the determinant and its
  sign.
* `TopComb.OrderTypes.orderType p`: **the order type** of a family of points.

## Main results

* `TopComb.OrderTypes.orientationDet_eq_det_homogeneous`: the determinant is that of the vectors
  `(1, p i)`; hence `TopComb.OrderTypes.orderType_eq_chirotope`: the order type is the chirotope of
  these vectors.
* `TopComb.OrderTypes.orientation_ne_zero_iff`: the orientation is not `0` if and only if the points
  are affinely independent.
* `TopComb.OrderTypes.affineIndependent_iff_forall_hyperplane`: `d + 1` points of `ℝ^d` are affinely
  independent if and only if no hyperplane contains all of them.
* `TopComb.OrderTypes.orientationDet_comp_perm`, `TopComb.OrderTypes.orientationDet_comp_affineMap`:
  permutations of the points and affine maps.
* `TopComb.OrderTypes.orientationDet_update`: Cramer's rule for barycentric coordinates.
* `TopComb.OrderTypes.orderType_eq_iff_strictMono`: the increasing tuples determine the order type.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 9.3.
-/

@[expose] public section

noncomputable section

open Finset Function Module
open scoped RealInnerProductSpace

namespace TopComb.OrderTypes

variable {ι : Type*} {d : ℕ}

/-! ### The orientation of `d + 1` points -/

/-- The determinant of the matrix with the columns `p i - p 0`, `i = 1, …, d`, for `d + 1` points
`p 0, …, p d` of `ℝ^d`. -/
def orientationDet (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Matrix.of fun i j : Fin d => p j.succ i - p 0 i).det

/-- **The orientation** of `d + 1` points `p 0, …, p d` of `ℝ^d`: the sign of the determinant with
the columns `p i - p 0`. -/
def orientation (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : SignType :=
  SignType.sign (orientationDet p)

/-- The vector `(1, x)` of `ℝ^(d+1)`. -/
def homogeneous (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 fun j => x j

/-- The determinant of the points is that of the matrix with the rows `(1, p i)`. -/
theorem orientationDet_eq_det_homogeneous (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet p = (Matrix.of fun i => homogeneous (p i)).det := by
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := .of fun i =>
    if i = 0 then homogeneous (p 0) else homogeneous (p i) - homogeneous (p 0)
  have h1 : (Matrix.of fun i => homogeneous (p i)).det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0
      (by simp) fun i j => ?_
    by_cases hi : i = 0
    · subst hi
      simp [B]
    · simp [B, hi]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [orientationDet, ← Matrix.det_transpose]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have h2 : B 0 0 = 1 := by simp [B, homogeneous]
    rw [h2, one_mul]
    simp [B, homogeneous, Matrix.transpose, Matrix.submatrix]
  · intro i _
    have h2 : B i.succ 0 = 0 := by simp [B, homogeneous]
    rw [h2, mul_zero, zero_mul]

/-- The determinant of the points is the determinant of the vectors `p i - p 0` in the standard
basis. -/
theorem orientationDet_eq_basis_det (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet p =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det fun j => p j.succ - p 0 := by
  rw [Basis.det_apply, orientationDet]
  congr 1

/-- **The determinant does not vanish if and only if the points are affinely independent.** -/
theorem orientationDet_ne_zero_iff {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    orientationDet p ≠ 0 ↔ AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, orientationDet_eq_basis_det,
    ← isUnit_iff_ne_zero, ← Basis.is_basis_iff_det]
  have h1 : (fun i : {x // x ≠ (0 : Fin (d + 1))} => p i -ᵥ p 0) ∘ finSuccAboveEquiv 0 =
      fun j => p j.succ - p 0 := by
    ext j
    simp [finSuccAboveEquiv_apply]
  rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (d + 1))), h1]
  exact ⟨And.left, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp)⟩⟩

theorem orientation_ne_zero_iff {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    orientation p ≠ 0 ↔ AffineIndependent ℝ p := by
  rw [← orientationDet_ne_zero_iff, orientation, Ne, sign_eq_zero_iff]

theorem orientation_eq_zero_iff {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    orientation p = 0 ↔ ¬ AffineIndependent ℝ p := by
  rw [← orientation_ne_zero_iff, not_not]

/-- The first coordinate splits off in the scalar product with a vector `(1, x)`. -/
private theorem sum_homogeneous_mul (x : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → ℝ) :
    ∑ j, homogeneous x j * v j = v 0 + ⟪WithLp.toLp 2 fun j => v j.succ, x⟫ := by
  rw [Fin.sum_univ_succ]
  simp [homogeneous, PiLp.inner_apply]

/-- **`d + 1` points of `ℝ^d` are affinely independent if and only if no hyperplane contains all of
them.** -/
theorem affineIndependent_iff_forall_hyperplane {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    AffineIndependent ℝ p ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c : ℝ, ¬ ∀ i, ⟪u, p i⟫ = c := by
  rw [← orientationDet_ne_zero_iff, not_iff_comm, orientationDet_eq_det_homogeneous,
    ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨u, hu, c, h⟩
    refine ⟨Fin.cons (α := fun _ => ℝ) (-c) fun j => u j, fun h0 => hu ?_, ?_⟩
    · ext j
      simpa using congrFun h0 j.succ
    · ext i
      refine (sum_homogeneous_mul (p i) _).trans ?_
      simp only [Fin.cons_zero, Fin.cons_succ, WithLp.toLp_ofLp, h i, Pi.zero_apply]
      ring
  · rintro ⟨v, hv, h⟩
    have h1 : ∀ i, v 0 + ⟪WithLp.toLp 2 fun j => v j.succ, p i⟫ = 0 := fun i =>
      (sum_homogeneous_mul (p i) v).symm.trans (congrFun h i)
    refine ⟨WithLp.toLp 2 fun j => v j.succ, fun h0 => hv ?_, -v 0, fun i => ?_⟩
    · have h2 := h1 0
      rw [h0, inner_zero_left, add_zero] at h2
      ext j
      refine Fin.cases h2 (fun j => ?_) j
      exact congrFun (congrArg WithLp.ofLp h0) j
    · linarith [h1 i]

/-- **A permutation of the points** multiplies the determinant by its sign. -/
theorem orientationDet_comp_perm (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) :
    orientationDet (p ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * orientationDet p := by
  rw [orientationDet_eq_det_homogeneous, orientationDet_eq_det_homogeneous, ← Matrix.det_permute]
  rfl

/-- The exchange of two points changes the orientation. -/
theorem orientation_comp_swap (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) {i j : Fin (d + 1)}
    (hij : i ≠ j) : orientation (p ∘ Equiv.swap i j) = -orientation p := by
  rw [orientation, orientationDet_comp_perm, Equiv.Perm.sign_swap hij, orientation]
  simp [Left.sign_neg]

/-- If two tuples of points have the same orientation, the same holds after a permutation. -/
theorem orientation_comp_perm_congr {p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h : orientation p = orientation q) (σ : Equiv.Perm (Fin (d + 1))) :
    orientation (p ∘ σ) = orientation (q ∘ σ) := by
  unfold orientation at h ⊢
  rw [orientationDet_comp_perm, orientationDet_comp_perm, sign_mul, sign_mul, h]

/-- **An affine map** multiplies the determinant of the points by the determinant of its linear
part. -/
theorem orientationDet_comp_affineMap
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet (f ∘ p) = LinearMap.det f.linear * orientationDet p := by
  rw [orientationDet_eq_basis_det, orientationDet_eq_basis_det, ← Basis.det_comp]
  congr 1
  ext1 j
  exact (f.linear_apply_vsub (p j.succ) (p 0)).symm

/-- **Cramer's rule for barycentric coordinates**: if a point of the affine hull of `p 0, …, p d`,
with the coordinates `c`, replaces the point `p i`, then the determinant is multiplied by `c i`. -/
theorem orientationDet_update (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) {c : Fin (d + 1) → ℝ}
    (hc : ∑ k, c k = 1) (i : Fin (d + 1)) :
    orientationDet (update p i (∑ k, c k • p k)) = c i * orientationDet p := by
  rw [orientationDet_eq_det_homogeneous, orientationDet_eq_det_homogeneous, ← smul_eq_mul,
    ← Matrix.det_updateRow_sum]
  congr 1
  ext k j
  by_cases hk : k = i
  · subst hk
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [homogeneous, hc]
  · simp [hk]

/-- The determinant depends continuously on the points. -/
theorem continuous_orientationDet :
    Continuous (orientationDet : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  unfold orientationDet
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [Matrix.of_apply]
  fun_prop

/-! ### Order types -/

/-- **The order type** of a family of points `p i` of `ℝ^d`: the map that assigns to a
`(d + 1)`-tuple of indices the orientation of the points with these indices. -/
def orderType (p : ι → EuclideanSpace ℝ (Fin d)) (t : Fin (d + 1) → ι) : SignType :=
  orientation (p ∘ t)

theorem orderType_apply (p : ι → EuclideanSpace ℝ (Fin d)) (t : Fin (d + 1) → ι) :
    orderType p t = orientation (p ∘ t) := rfl

/-- The order type of a subfamily. -/
theorem orderType_comp {κ : Type*} (p : ι → EuclideanSpace ℝ (Fin d)) (g : κ → ι)
    (t : Fin (d + 1) → κ) : orderType (p ∘ g) t = orderType p (g ∘ t) := rfl

/-- Subfamilies of families with the same order type have the same order type. -/
theorem orderType_comp_congr {κ : Type*} {p q : ι → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (g : κ → ι) : orderType (p ∘ g) = orderType (q ∘ g) :=
  funext fun t => congrFun h (g ∘ t)

/-- The order type is the chirotope of the vectors `(1, p i)` of `ℝ^(d+1)`. -/
theorem orderType_eq_chirotope (p : ι → EuclideanSpace ℝ (Fin d)) :
    orderType p = chirotope fun i => homogeneous (p i) := by
  ext1 t
  rw [orderType, orientation, orientationDet_eq_det_homogeneous]
  rfl

/-- A tuple of indices with a repetition has orientation `0`. -/
theorem orderType_eq_zero (p : ι → EuclideanSpace ℝ (Fin d)) {t : Fin (d + 1) → ι}
    (ht : ¬ Injective t) : orderType p t = 0 :=
  orientation_eq_zero_iff.2 fun h => ht (Injective.of_comp h.injective)

theorem orderType_ne_zero_iff {p : ι → EuclideanSpace ℝ (Fin d)} {t : Fin (d + 1) → ι} :
    orderType p t ≠ 0 ↔ AffineIndependent ℝ (p ∘ t) := orientation_ne_zero_iff

/-- An affine automorphism of positive determinant preserves the order type. -/
theorem orderType_comp_affineMap {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hf : 0 < LinearMap.det f.linear) (p : ι → EuclideanSpace ℝ (Fin d)) :
    orderType (f ∘ p) = orderType p := by
  ext1 t
  rw [orderType, orderType, comp_assoc, orientation, orientationDet_comp_affineMap, sign_mul,
    sign_pos hf, one_mul, orientation]

/-- The orientation for one enumeration of a set of `d + 1` indices determines those for all
enumerations. -/
theorem orderType_apply_congr_of_range_eq {p q : ι → EuclideanSpace ℝ (Fin d)}
    {t t' : Fin (d + 1) → ι} (ht' : Injective t')
    (hr : Set.range t = Set.range t') (h : orderType p t = orderType q t) :
    orderType p t' = orderType q t' := by
  choose f hf using fun i => (hr.symm ▸ Set.mem_range_self i : t' i ∈ Set.range t)
  have hfi : Injective f := fun i j hij => ht' (by rw [← hf i, ← hf j, hij])
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have hσ : t' = t ∘ σ := funext fun i => (hf i).symm
  rw [hσ]
  exact orientation_comp_perm_congr h σ

/-- **The increasing tuples determine the order type.** For a linearly ordered set of indices, two
families of points have the same order type if and only if the orientations of the points with the
indices `i 0 < ⋯ < i d` agree. -/
theorem orderType_eq_iff_strictMono [LinearOrder ι] {p q : ι → EuclideanSpace ℝ (Fin d)} :
    orderType p = orderType q ↔
      ∀ t : Fin (d + 1) → ι, StrictMono t → orientation (p ∘ t) = orientation (q ∘ t) := by
  classical
  refine ⟨fun h t _ => congrFun h t, fun h => funext fun t => ?_⟩
  by_cases ht : Injective t
  · have hcard : #(univ.image t) = d + 1 := by
      rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
    refine orderType_apply_congr_of_range_eq ht (t := (univ.image t).orderEmbOfFin hcard) ?_
      (h _ ((univ.image t).orderEmbOfFin hcard).strictMono)
    rw [range_orderEmbOfFin, coe_image, coe_univ, Set.image_univ]
  · rw [orderType_eq_zero p ht, orderType_eq_zero q ht]

end TopComb.OrderTypes
