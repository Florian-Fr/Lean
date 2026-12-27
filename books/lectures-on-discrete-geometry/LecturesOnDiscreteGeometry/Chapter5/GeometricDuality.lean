module

public import TopComb.Polytopes.DualPoints

/-!
# Chapter 5: The duality of points and hyperplanes

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.1, pp. 78–80.

The hyperplane `{x | ⟨a, x⟩ = 1}` of a point `a` is `TopComb.dualHyperplane a`, the point of a
hyperplane `h` that does not contain `0` is `TopComb.dualPoint h`, and the closed half-space
`{x | ⟨a, x⟩ ≤ 1}`, which is bounded by the hyperplane of `a` and contains `0`, is
`TopComb.dualHalfspace a`. `TopComb.IsHyperplaneMissingZero h` says that `h` is a hyperplane that
does not contain `0`. The dual of a flat `f` is `TopComb.dualFlat f`, the set of all `y` with
`⟨x, y⟩ = 1` for all `x ∈ f`.
-/

public section

open Module Set Convex TopComb TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Definition 5.1.1** (p. 78). The duality transform assigns to a point `a ≠ 0` the hyperplane
`{x | ⟨a, x⟩ = 1}`. Every hyperplane that does not contain `0` is the hyperplane of exactly one
point, and the transform assigns this point to it. In this way the points different from `0`
correspond to the hyperplanes that do not contain `0`. -/
theorem definition_5_1_1 :
    (∀ a x : EuclideanSpace ℝ (Fin d), x ∈ dualHyperplane a ↔ inner ℝ a x = 1) ∧
      (∀ h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsHyperplaneMissingZero h →
        ∃! a, dualHyperplane a = h) ∧
      (∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
        IsHyperplaneMissingZero (dualHyperplane a) ∧ dualPoint (dualHyperplane a) = a) ∧
      ∀ h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsHyperplaneMissingZero h →
        dualPoint h ≠ 0 ∧ dualHyperplane (dualPoint h) = h :=
  ⟨fun _ _ => mem_dualHyperplane, fun _ hh => hh.existsUnique,
    fun a ha => ⟨isHyperplaneMissingZero_dualHyperplane ha, dualPoint_dualHyperplane a⟩,
    fun _ hh => ⟨dualPoint_ne_zero hh, dualHyperplane_dualPoint hh⟩⟩

/-- **The position of the dual hyperplane** (p. 79). Let `a` have the distance `δ > 0` from `0`. The
hyperplane of `a` is perpendicular to the line through `0` and `a`, it contains the point of the ray
from `0` through `a` at distance `1/δ` from `0`, and `1/δ` is its distance from `0`. -/
theorem page_79_distance {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    (dualHyperplane a).direction = (Submodule.span ℝ {a})ᗮ ∧
      ‖a‖⁻¹ • (‖a‖⁻¹ • a) ∈ dualHyperplane a ∧ ‖‖a‖⁻¹ • (‖a‖⁻¹ • a)‖ = ‖a‖⁻¹ ∧
      Metric.infDist 0 (dualHyperplane a : Set (EuclideanSpace ℝ (Fin d))) = ‖a‖⁻¹ := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  refine ⟨direction_dualHyperplane ha, ?_, ?_, infDist_zero_dualHyperplane ha⟩
  · rw [mem_dualHyperplane, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha', mul_one]

/-- **The duals of flats** (p. 79). The dual of a flat of dimension `k ≥ 0` that does not contain
`0` is a flat of dimension `d - k - 1` that does not contain `0`. The dual of the dual is the flat
itself, and inclusions are reversed. The dual of a hyperplane consists of its dual point, and the
dual of a point is its dual hyperplane. -/
theorem page_79_flats {f g : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hf : (0 : EuclideanSpace ℝ (Fin d)) ∉ f) (hg : (0 : EuclideanSpace ℝ (Fin d)) ∉ g) :
    ((f : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
      (dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∉ dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) ∧
      finrank ℝ (dualFlat (f : Set (EuclideanSpace ℝ (Fin d)))).direction +
        finrank ℝ f.direction + 1 = d) ∧
      dualFlat (dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = f ∧
      (dualFlat (g : Set (EuclideanSpace ℝ (Fin d))) ≤
        dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) ↔ f ≤ g) ∧
      (IsHyperplaneMissingZero f →
        (dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
          {dualPoint f}) ∧
      ∀ a : EuclideanSpace ℝ (Fin d), dualFlat {a} = dualHyperplane a := by
  refine ⟨fun hne => ⟨exists_mem_dualFlat hf, zero_notMem_dualFlat hne, ?_⟩, dualFlat_dualFlat hf,
    dualFlat_le_dualFlat_iff hf hg, coe_dualFlat_eq_singleton, fun a => ?_⟩
  · rw [finrank_direction_dualFlat_add hne hf, finrank_euclideanSpace_fin]
  · ext y
    rw [mem_dualFlat, mem_dualHyperplane, forall_mem_singleton]

/-- **Duality by orthogonal complements in `ℝ^(d+1)`** (p. 79). Let a flat `f` of `ℝ^d` be placed in
the hyperplane `x_(d+1) = 1` of `ℝ^(d+1)`, and let `F` be the linear subspace spanned by it. A point
`y` is in the dual of `f` if and only if the point `(y, -1)` of the hyperplane `x_(d+1) = -1` is in
the orthogonal complement of `F`. -/
theorem page_79_lifting (f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ dualFlat (f : Set (EuclideanSpace ℝ (Fin d))) ↔
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) y (-1)) : EuclideanSpace ℝ (Fin (d + 1))) ∈
        (Submodule.span ℝ ((fun x : EuclideanSpace ℝ (Fin d) =>
          (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x 1) : EuclideanSpace ℝ (Fin (d + 1)))) ''
            (f : Set (EuclideanSpace ℝ (Fin d)))))ᗮ := by
  have key : ∀ x : EuclideanSpace ℝ (Fin d),
      inner ℝ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x 1) : EuclideanSpace ℝ (Fin (d + 1)))
        (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) y (-1))) = inner ℝ x y - 1 := fun x => by
    simp [PiLp.inner_apply, Fin.sum_univ_castSucc, sub_eq_add_neg]
  rw [mem_dualFlat, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      rw [key, h x hx, sub_self]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  · intro h x hx
    have := h _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    rwa [key, sub_eq_zero] at this

/-- **The hyperplanes that meet a convex body** (pp. 79–80). Let `P` be a compact convex set that
contains `0`. The points dual to the hyperplanes that meet `P` and do not contain `0` are the points
outside the interior of the dual set of `P`. -/
theorem page_79_hyperplanes_meeting {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsCompact P)
    (hPc : Convex ℝ P) (h0 : 0 ∈ P) :
    dualPoint '' {h | IsHyperplaneMissingZero h ∧
      ((h : Set (EuclideanSpace ℝ (Fin d))) ∩ P).Nonempty} =
        (interior (InnerProductSpace.oneSidedPolar P))ᶜ :=
  image_dualPoint_setOf_inter_nonempty hP hPc h0

/-- **The dual polytope** (pp. 79–80). Let `P` be a polytope of dimension `d ≥ 1` in `ℝ^d` with `0`
in its interior, for example a pentagon in the plane. The dual set of `P` is the convex hull of the
points dual to the hyperplanes spanned by the facets of `P`, and these points are its vertices. -/
theorem page_79_dual_polytope (hd : 1 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    (∀ F, IsFacet P F → IsHyperplaneMissingZero (affineSpan ℝ F)) ∧
      InnerProductSpace.oneSidedPolar P =
        convexHull ℝ ((fun F => dualPoint (affineSpan ℝ F)) '' {F | IsFacet P F}) ∧
      (InnerProductSpace.oneSidedPolar P).extremePoints ℝ =
        (fun F => dualPoint (affineSpan ℝ F)) '' {F | IsFacet P F} := by
  have hE : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rwa [finrank_euclideanSpace_fin]
  exact ⟨fun F hF => (dualPoint_affineSpan_eq hP h0 hF).1,
    oneSidedPolar_eq_convexHull_dualPoint hP h0 hE, extremePoints_oneSidedPolar_eq hP h0 hE⟩

/-- **Lemma 5.1.2** (p. 80). Let `p` be a point and `h` a hyperplane that does not contain `0`. Then
`p` is in `h` if and only if the point of `h` is in the hyperplane of `p`, and `p` is in the closed
half-space bounded by `h` that contains `0` if and only if the point of `h` is in the closed
half-space that is bounded by the hyperplane of `p` and contains `0`. -/
theorem lemma_5_1_2 (p : EuclideanSpace ℝ (Fin d))
    {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hh : IsHyperplaneMissingZero h) :
    (p ∈ h ↔ dualPoint h ∈ dualHyperplane p) ∧
      (p ∈ dualHalfspace (dualPoint h) ↔ dualPoint h ∈ dualHalfspace p) :=
  ⟨mem_iff_dualPoint_mem hh, mem_dualHalfspace_comm⟩

/-- **The dual set by half-spaces** (p. 80). The dual set of `X` is the intersection of the
half-spaces `{y | ⟨x, y⟩ ≤ 1}`, `x ∈ X`, and it consists of all points `y` such that `X` is
contained in the half-space `{x | ⟨y, x⟩ ≤ 1}`. -/
theorem page_80_half_spaces (X : Set (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace.oneSidedPolar X = ⋂ x ∈ X, dualHalfspace x ∧
      InnerProductSpace.oneSidedPolar X = {y | X ⊆ dualHalfspace y} := by
  have h := oneSidedPolar_eq_iInter_dualHalfspace X
  refine ⟨h, ?_⟩
  rw [h]
  ext y
  rw [mem_iInter₂]
  exact forall₂_congr fun x _ => mem_dualHalfspace_comm

end LecturesOnDiscreteGeometry
