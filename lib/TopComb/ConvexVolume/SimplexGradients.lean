module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Gradients of the barycentric coordinates of a simplex

Let `λᵢ` be the barycentric coordinates of an `n`-dimensional simplex with the vertices `bᵢ` in a
Euclidean space and let `gᵢ` be the gradient of `λᵢ`. Then `∑ gᵢ = 0` and `∑ ⟪gᵢ, bᵢ - c⟫ = n` for
every point `c`. If the vertices lie in the ball of radius `R` around `c`, this gives
`n ≤ R ∑ ‖gᵢ‖`. A ball of radius `r` lies in the simplex if and only if `λᵢ ≥ r ‖gᵢ‖` at its centre,
and then `r ∑ ‖gᵢ‖ ≤ 1`. Hence `n r ≤ R`: the circumradius is at least `n` times the inradius.

In the same way each point `x` of the simplex has a distance at most `R / n` to some facet. For the
facet with the smallest distance `λᵢ(x) / ‖gᵢ‖` the foot of the perpendicular lies in the facet.

## Main results

* `TopComb.coordGradient`: the gradient of a barycentric coordinate.
* `TopComb.closedBall_subset_convexHull_range_iff`: the balls in a simplex.
* `TopComb.mul_le_of_closedBall_subset_simplex_subset`: `n r ≤ R`.
* `TopComb.exists_mem_facet_orthogonal`: the short perpendicular to a facet.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, Lemma 13.2.2
* L. Fejes Tóth, *Regular Figures*, 1964
-/

@[expose] public section

open Module Set Metric Affine
open scoped RealInnerProductSpace

namespace TopComb

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Gradient

variable [FiniteDimensional ℝ E] (b : AffineBasis ι ℝ E)

/-- The gradient of the barycentric coordinate `b.coord i`. -/
noncomputable def coordGradient (i : ι) : E :=
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i).linear)

omit [Fintype ι] in
/-- The gradient represents the linear part of the barycentric coordinate. -/
theorem inner_coordGradient (i : ι) (v : E) : ⟪coordGradient b i, v⟫ = (b.coord i).linear v := by
  simp [coordGradient]

omit [Fintype ι] in
/-- The difference of a barycentric coordinate at two points in terms of the gradient. -/
theorem inner_coordGradient_sub (i : ι) (x y : E) :
    ⟪coordGradient b i, x - y⟫ = b.coord i x - b.coord i y := by
  rw [inner_coordGradient]
  exact (b.coord i).linear_apply_vsub x y

omit [Fintype ι] in
/-- The inner products of the gradients with the vectors to the vertices. -/
theorem inner_coordGradient_vertex_sub [DecidableEq ι] (i j : ι) (x : E) :
    ⟪coordGradient b i, b j - x⟫ = (if i = j then 1 else 0) - b.coord i x := by
  rw [inner_coordGradient_sub, b.coord_apply]

/-- The gradients of the barycentric coordinates have the sum zero. -/
theorem sum_coordGradient : ∑ i, coordGradient b i = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have h : ∑ i, ⟪coordGradient b i, v - 0⟫ = 0 := by
    simp only [inner_coordGradient_sub, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]
  rw [sum_inner, inner_zero_left, ← h, sub_zero]

/-- `∑ᵢ ⟪∇λᵢ, bᵢ - x⟫ = n` for the vertices `bᵢ` of an `n`-dimensional simplex. -/
theorem sum_inner_coordGradient (x : E) :
    ∑ i, ⟪coordGradient b i, b i - x⟫ = Fintype.card ι - 1 := by
  classical
  simp [inner_coordGradient_vertex_sub, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one]

/-- If the vertices of an `n`-dimensional simplex lie in a ball of radius `R`, then
`n ≤ R ∑ᵢ ‖∇λᵢ‖`. -/
theorem card_sub_one_le_mul_sum_norm_coordGradient {c : E} {R : ℝ} (h : ∀ i, ‖b i - c‖ ≤ R) :
    (Fintype.card ι : ℝ) - 1 ≤ R * ∑ i, ‖coordGradient b i‖ := by
  rw [← sum_inner_coordGradient b c, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (real_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  gcongr
  exact h i

omit [Fintype ι] in
/-- A ball lies in a simplex if and only if at its centre each barycentric coordinate is at least
the radius times the norm of the gradient. -/
theorem closedBall_subset_convexHull_range_iff {y : E} {r : ℝ} (hr : 0 ≤ r) :
    closedBall y r ⊆ convexHull ℝ (range b) ↔ ∀ i, r * ‖coordGradient b i‖ ≤ b.coord i y := by
  rw [b.convexHull_eq_nonneg_coord]
  refine ⟨fun h i ↦ ?_, fun h x hx i ↦ ?_⟩
  · set g := coordGradient b i with hg
    rcases eq_or_ne g 0 with h0 | h0
    · simpa [h0] using h (mem_closedBall_self hr) i
    have h1 : 0 < ‖g‖ := norm_pos_iff.2 h0
    have h2 : y - (r / ‖g‖) • g ∈ closedBall y r := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
    have h3 : 0 ≤ b.coord i (y - (r / ‖g‖) • g) := h h2 i
    have h4 := inner_coordGradient_sub b i (y - (r / ‖g‖) • g) y
    rw [sub_sub_cancel_left, ← hg, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h4
    have h5 : r / ‖g‖ * ‖g‖ ^ 2 = r * ‖g‖ := by field_simp
    linarith
  · have h1 := inner_coordGradient_sub b i x y
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (coordGradient b i) (x - y))
    have h3 : ‖coordGradient b i‖ * ‖x - y‖ ≤ r * ‖coordGradient b i‖ := by
      rw [mul_comm r]
      gcongr
      simpa [dist_eq_norm] using hx
    have h4 := h i
    change 0 ≤ b.coord i x
    linarith

omit [Fintype ι] in
/-- The gradients are not zero if the simplex has at least two vertices. -/
theorem coordGradient_ne_zero [Nontrivial ι] (i : ι) : coordGradient b i ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  intro h
  have h1 := inner_coordGradient_sub b i (b i) (b j)
  rw [h, inner_zero_left, b.coord_apply_eq, b.coord_apply_ne hj.symm] at h1
  norm_num at h1

end Gradient

/-- **Circumradius and inradius of a simplex.** If an `n`-dimensional simplex contains a ball of
radius `r` and lies in a ball of radius `R`, then `n r ≤ R`. See J. Matoušek, *Lectures on Discrete
Geometry*, Lemma 13.2.2. -/
theorem mul_le_of_closedBall_subset_simplex_subset {n : ℕ} {v : Fin (n + 1) → E}
    (hv : AffineIndependent ℝ v) {c y : E} {r R : ℝ}
    (h1 : closedBall y r ⊆ convexHull ℝ (range v))
    (h2 : convexHull ℝ (range v) ⊆ closedBall c R) : n * r ≤ R := by
  have h3 (i) : ‖v i - c‖ ≤ R := by
    simpa [dist_eq_norm] using h2 (subset_convexHull ℝ _ (mem_range_self i))
  have hR : 0 ≤ R := (norm_nonneg _).trans (h3 0)
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hr).trans hR
  have hspan : affineSpan ℝ (range v) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      ⟨y, interior_mono h1 (ball_subset_interior_closedBall (mem_ball_self hr))⟩
  have : FiniteDimensional ℝ E := by
    have h := finiteDimensional_vectorSpan_range ℝ v
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top] at h
    exact Module.Finite.of_surjective _ (Submodule.topEquiv (R := ℝ) (M := E)).surjective
  let b : AffineBasis (Fin (n + 1)) ℝ E := ⟨v, hv, hspan⟩
  have h4 := card_sub_one_le_mul_sum_norm_coordGradient b h3
  have h5 := (closedBall_subset_convexHull_range_iff b hr.le).1 h1
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h5 i
  rw [← Finset.mul_sum, b.sum_coord_apply_eq_one] at h6
  rw [Fintype.card_fin] at h4
  push_cast at h4
  nlinarith

/-- Each point `x` of an `n`-dimensional simplex with vertices in a ball of radius `R` has a point
`y` in a facet such that `x - y` is orthogonal to this facet and `n ‖x - y‖ ≤ R`. The simplex is
given by an affine basis of the space. See `exists_mem_facet_orthogonal` for simplices of any
dimension. -/
theorem exists_foot_of_affineBasis [Nontrivial ι] [FiniteDimensional ℝ E] (b : AffineBasis ι ℝ E)
    {c x : E} {R : ℝ} (hR : ∀ i, ‖b i - c‖ ≤ R) (hx : x ∈ convexHull ℝ (range b)) :
    ∃ i, ∃ y ∈ convexHull ℝ (b '' {i}ᶜ), (∀ j k, j ≠ i → k ≠ i → ⟪x - y, b j - b k⟫ = 0) ∧
      (Fintype.card ι - 1) * ‖x - y‖ ≤ R := by
  classical
  have hx' (i) : 0 ≤ b.coord i x := by
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx i
  have hg (i) : 0 < ‖coordGradient b i‖ := norm_pos_iff.2 (coordGradient_ne_zero b i)
  obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦ b.coord i x / ‖coordGradient b i‖
  set g := coordGradient b with hgdef
  set d := b.coord i x / ‖g i‖ with hd
  have hd0 : 0 ≤ d := div_nonneg (hx' i) (hg i).le
  have hdi : d * ‖g i‖ = b.coord i x := div_mul_cancel₀ _ (hg i).ne'
  set y := x - (d / ‖g i‖) • g i with hy
  have hxy : x - y = (d / ‖g i‖) • g i := by rw [hy, sub_sub_cancel]
  have hnorm : ‖x - y‖ = d := by
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 (hg i).le),
      div_mul_cancel₀ _ (hg i).ne']
  have hyc (j) : b.coord j y = b.coord j x - ⟪g j, x - y⟫ := by
    rw [inner_coordGradient_sub]
    ring
  have hyi : b.coord i y = 0 := by
    rw [hyc, hxy, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hdi]
    have := (hg i).ne'
    field_simp
    ring
  have hy0 (j) : 0 ≤ b.coord j y := by
    rw [hyc]
    have h1 := (real_inner_le_norm (g j) (x - y))
    rw [hnorm] at h1
    have h2 := (le_div_iff₀ (hg j)).1 (hi j)
    change d * ‖g j‖ ≤ _ at h2
    linarith
  refine ⟨i, y, ?_, fun j k hj hk ↦ ?_, ?_⟩
  · rw [← b.linear_combination_coord_eq_self y, ← Finset.sum_erase Finset.univ (a := i)
      (by rw [hyi, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hy0 j) ?_ fun j hj ↦
      subset_convexHull ℝ _ (mem_image_of_mem _ (Finset.ne_of_mem_erase hj))
    rw [Finset.sum_erase (f := fun j ↦ b.coord j y) _ hyi, b.sum_coord_apply_eq_one]
  · rw [hxy, real_inner_smul_left, inner_coordGradient_sub, b.coord_apply_ne hj.symm,
      b.coord_apply_ne hk.symm, sub_zero, mul_zero]
  · have h1 := card_sub_one_le_mul_sum_norm_coordGradient b hR
    have h2 : d * ∑ j, ‖g j‖ ≤ 1 := by
      rw [← b.sum_coord_apply_eq_one x, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (le_div_iff₀ (hg j)).1 (hi j)
    have h3 : 0 ≤ R := (norm_nonneg _).trans (hR i)
    rw [hnorm]
    calc (Fintype.card ι - 1) * d ≤ (R * ∑ j, ‖g j‖) * d := by gcongr
      _ = R * (d * ∑ j, ‖g j‖) := by ring
      _ ≤ R * 1 := by gcongr
      _ = R := mul_one R

/-- A family of `n + 1` affinely independent points is the image of a basis of `ℝⁿ` under an affine
isometry. -/
theorem exists_affineBasis_comp_eq {n : ℕ} (hι : Fintype.card ι = n + 1) {v : ι → E}
    (hv : AffineIndependent ℝ v) : ∃ (b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) →ᵃⁱ[ℝ] E), v = f ∘ b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let i0 := Classical.arbitrary ι
  set W := vectorSpan ℝ (range v) with hW
  have : FiniteDimensional ℝ W := finiteDimensional_vectorSpan_range ℝ v
  have hfin : finrank ℝ W = n := hv.finrank_vectorSpan hι
  let L : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hfin)).repr
  let f : EuclideanSpace ℝ (Fin n) →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.vaddConst ℝ (v i0)).toAffineIsometry.comp
      ((W.subtypeₗᵢ).comp L.symm.toLinearIsometry).toAffineIsometry
  let w (i : ι) : EuclideanSpace ℝ (Fin n) :=
    L ⟨v i - v i0, vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self i0)⟩
  have hw : v = f ∘ w := by
    ext i
    simp [f, w]
  have hwi : AffineIndependent ℝ w := by
    rw [hw] at hv
    exact hv.of_comp f.toAffineMap
  exact ⟨⟨w, hwi, hwi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hι])⟩, f, hw⟩

/-- An affine isometry from a Euclidean space followed by the projection onto its range: each point
`c` has a point `c'` whose distance to `z` is at most the distance of `c` to `f z`, for all `z`. -/
theorem exists_norm_sub_le_of_affineIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : F →ᵃⁱ[ℝ] E) (c : E) :
    ∃ c' : F, ∀ z, ‖z - c'‖ ≤ ‖f z - c‖ := by
  set W := LinearMap.range f.linearIsometry.toLinearMap with hW
  obtain ⟨c', hc'⟩ : W.starProjection (c - f 0) ∈ W := Submodule.starProjection_apply_mem _ _
  change f.linearIsometry c' = _ at hc'
  refine ⟨c', fun z ↦ ?_⟩
  have h1 : W.starProjection (f.linearIsometry z) = f.linearIsometry z :=
    Submodule.starProjection_eq_self_iff.2 ⟨z, rfl⟩
  have h2 : f z - f 0 = f.linearIsometry z := by
    have := f.map_vsub z 0
    simpa using this.symm
  rw [← f.linearIsometry.norm_map, map_sub, hc', ← h1, ← map_sub]
  refine (Submodule.norm_starProjection_apply_le _ _).trans_eq ?_
  rw [← h2]
  congr 1
  abel

/-- **The foot of a short perpendicular on a facet.** Let `T` be an affinely independent set of
`n + 1 ≥ 2` points in a ball of radius `R`. Each point `x` of the simplex `conv T` has a point `y`
in a facet such that `x - y` is orthogonal to this facet and `n ‖x - y‖ ≤ R`. -/
theorem exists_mem_facet_orthogonal {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {n : ℕ} (hn : n ≠ 0) (hcard : T.card = n + 1) {c x : E} {R : ℝ} (hR : ∀ p ∈ T, ‖p - c‖ ≤ R)
    (hx : x ∈ convexHull ℝ (T : Set E)) :
    ∃ p ∈ T, ∃ y ∈ convexHull ℝ ((T : Set E) \ {p}),
      (∀ a ∈ T, ∀ b ∈ T, a ≠ p → b ≠ p → ⟪x - y, a - b⟫ = 0) ∧ n * ‖x - y‖ ≤ R := by
  have hc : Fintype.card T = n + 1 := by rw [Fintype.card_coe, hcard]
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨b, f, hf⟩ := exists_affineBasis_comp_eq hc hT
  obtain ⟨c', hc'⟩ := exists_norm_sub_le_of_affineIsometry f c
  have hf' (i : T) : f (b i) = i := (congrFun hf i).symm
  have hT' : (T : Set E) = f '' range b := by
    rw [← range_comp, ← hf, Subtype.range_coe]
  rw [hT', ← f.coe_toAffineMap, ← f.toAffineMap.image_convexHull] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨i, y', hy', h1, h2⟩ := exists_foot_of_affineBasis b (c := c') (R := R)
    (fun i ↦ (hc' _).trans (by rw [hf']; exact hR i i.2)) hx'
  have hfs (u w) : f u - f w = f.linearIsometry (u - w) := (f.map_vsub u w).symm
  refine ⟨i, i.2, f y', ?_, fun p hp q hq hpi hqi ↦ ?_, ?_⟩
  · have h3 : (T : Set E) \ {(i : E)} = f '' (b '' {i}ᶜ) := by
      rw [← image_comp, ← hf]
      ext z
      constructor
      · rintro ⟨hz, hzi⟩
        exact ⟨⟨z, hz⟩, fun h ↦ hzi (congrArg Subtype.val h), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun h ↦ hw (Subtype.ext h)⟩
    rw [h3, ← f.coe_toAffineMap, ← f.toAffineMap.image_convexHull]
    exact mem_image_of_mem _ hy'
  · have h3 := h1 ⟨p, hp⟩ ⟨q, hq⟩ (fun h ↦ hpi (congrArg Subtype.val h))
      fun h ↦ hqi (congrArg Subtype.val h)
    rw [show p = f (b ⟨p, hp⟩) from (hf' ⟨p, hp⟩).symm,
      show q = f (b ⟨q, hq⟩) from (hf' ⟨q, hq⟩).symm, f.coe_toAffineMap, hfs,
      hfs, LinearIsometry.inner_map_map, h3]
  · rw [f.coe_toAffineMap, hfs, LinearIsometry.norm_map]
    rwa [hc, Nat.cast_succ, add_sub_cancel_right] at h2

end TopComb
