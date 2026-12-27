module

public import TopComb.Polytopes.GaleConvexPosition
public import TopComb.Subdivisions.Representation

/-!
# Faces and vertex figures in the oriented matroid of the vertices

Let `x i` be a finite family of points with the convex hull `P`.

* The points on a face `F` of `P` have the oriented matroid that arises by the *deletion* of the
  other points.
* Let `x i₀` be a vertex of `P` and let `l` be an affine function with `l (x i₀) > c > l (x j)` for
  all `j ≠ i₀`. The hyperplane `l = c` cuts the segments from `x i₀` to the points `x j` in points
  `vertexFigurePoint x i₀ l c j`. Their convex hull is the vertex figure `P ∩ {l = c}`, and their
  oriented matroid is the *contraction* of the element `i₀`. Some of these points can be in the
  interior of the vertex figure.

## Main definitions

* `vertexFigurePoint x i₀ l c j`: the point of the segment from `x i₀` to `x j` with `l = c`.

## Main results

* `pointMatroid_restrict_face`: the oriented matroid and the convex hull of the points on a face.
* `exists_affineMap_separating_vertex`: a hyperplane that separates a vertex from the other points.
* `convexHull_range_vertexFigurePoint`: the vertex figure as a convex hull.
* `pointMatroid_vertexFigurePoint`: the oriented matroid of the vertex figure is the contraction.
* `isFaceSet_vertexFigurePoint_iff`: the faces of the vertex figure are given by the faces of `P`
  that contain the vertex.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.3, Examples 6.13.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.OrientedMatroid

namespace TopComb.Polytopes

variable {ι : Type*}

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ι → E}

/-- **Faces are deletions** (G. M. Ziegler, *Lectures on Polytopes*, Examples 6.13): the points on a
face `F` of the convex hull have the convex hull `F`, and their oriented matroid is the deletion of
the points that are not on `F`. -/
theorem pointMatroid_restrict_face [Finite ι] {F : Set E}
    (hF : IsFace (convexHull ℝ (range x)) F) :
    convexHull ℝ (range fun i : ↥({i | x i ∉ F}ᶜ : Set ι) => x i) = F ∧
      pointMatroid (fun i : ↥({i | x i ∉ F}ᶜ : Set ι) => x i) =
        (pointMatroid x).delete {i | x i ∉ F} := by
  refine ⟨?_, (restrict_pointMatroid x _).symm⟩
  have h : (range fun i : ↥({i | x i ∉ F}ᶜ : Set ι) => x i) = x '' (x ⁻¹' F) := by
    ext y
    simp
  rw [h, convexHull_image_preimage_of_isFace hF]

/-- For every vertex there is an affine function that separates it from the other points. -/
theorem exists_affineMap_separating_vertex [Finite ι] {i₀ : ι}
    (h : (pointMatroid x).IsFaceSet {i₀}) :
    ∃ (l : E →ᵃ[ℝ] ℝ) (c : ℝ), c < l (x i₀) ∧ ∀ j, j ≠ i₀ → l (x j) < c := by
  obtain ⟨X, hX, h0, h1⟩ := h
  obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 hX
  have hi : f (x i₀) = 0 := by
    have : X i₀ = 0 := h1.ge rfl
    rwa [← hf, sign_eq_zero_iff] at this
  have hj : ∀ j, j ≠ i₀ → 0 < f (x j) := fun j hj => by
    have h2 : 0 ≤ f (x j) := sign_nonneg_iff.1 (hf j ▸ h0 j)
    refine h2.lt_of_ne fun h3 => hj (h1.le (show X j = 0 by rw [← hf, ← h3, sign_zero]))
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ ∀ j, j ≠ i₀ → c < f (x j) := by
    by_cases hne : ({i₀}ᶜ : Set ι).Nonempty
    · obtain ⟨m, hm, hmin⟩ := Set.exists_min_image ({i₀}ᶜ : Set ι) (fun j => f (x j))
        (Set.toFinite _) hne
      exact ⟨f (x m) / 2, half_pos (hj m hm), fun j hj' =>
        (half_lt_self (hj m hm)).trans_le (hmin j hj')⟩
    · exact ⟨1, one_pos, fun j hj' => absurd ⟨j, hj'⟩ hne⟩
  refine ⟨-f, -c, ?_, fun j hj' => ?_⟩
  · change -c < -f (x i₀)
    rw [hi, neg_zero]
    exact neg_neg_of_pos hc
  · exact neg_lt_neg (hc' j hj')

end Faces

section Figure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {x : ι → E} {i₀ : ι} {l : E →ᵃ[ℝ] ℝ} {c : ℝ}

/-- The point of the segment from `x i₀` to `x j` in which the affine function `l` has the value
`c`. -/
def vertexFigurePoint (x : ι → E) (i₀ : ι) (l : E →ᵃ[ℝ] ℝ) (c : ℝ) (j : ↥({i₀}ᶜ : Set ι)) : E :=
  AffineMap.lineMap (x i₀) (x j) ((l (x i₀) - c) / (l (x i₀) - l (x j)))

variable (h0 : c < l (x i₀)) (hj : ∀ j, j ≠ i₀ → l (x j) < c)

include h0 hj

private theorem coeff_pos (j : ↥({i₀}ᶜ : Set ι)) :
    0 < (l (x i₀) - c) / (l (x i₀) - l (x j)) :=
  div_pos (sub_pos.2 h0) (sub_pos.2 ((hj j j.2).trans h0))

theorem apply_vertexFigurePoint (j : ↥({i₀}ᶜ : Set ι)) : l (vertexFigurePoint x i₀ l c j) = c := by
  have h : l (x i₀) - l (x j) ≠ 0 := (sub_pos.2 ((hj j j.2).trans h0)).ne'
  rw [vertexFigurePoint, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
  field_simp
  ring

theorem vertexFigurePoint_mem_segment (j : ↥({i₀}ᶜ : Set ι)) :
    vertexFigurePoint x i₀ l c j ∈ segment ℝ (x i₀) (x j) := by
  rw [segment_eq_image_lineMap]
  refine ⟨_, ⟨(coeff_pos h0 hj j).le, ?_⟩, rfl⟩
  rw [div_le_one (sub_pos.2 ((hj j j.2).trans h0))]
  exact sub_le_sub_left (hj j j.2).le _

/-- **The oriented matroid of the vertex figure is a contraction** (G. M. Ziegler, *Lectures on
Polytopes*, Examples 6.13). -/
theorem pointMatroid_vertexFigurePoint [Finite ι] :
    pointMatroid (vertexFigurePoint x i₀ l c) = (pointMatroid x).contract {i₀} := by
  -- an affine function that vanishes at `x i₀` has the same signs at both points
  have key : ∀ f : E →ᵃ[ℝ] ℝ, f (x i₀) = 0 → ∀ j,
      SignType.sign (f (vertexFigurePoint x i₀ l c j)) = SignType.sign (f (x j)) := by
    intro f hf j
    rw [vertexFigurePoint, AffineMap.apply_lineMap, hf, AffineMap.lineMap_apply_ring', sub_zero,
      add_zero, sign_mul, sign_pos (coeff_pos h0 hj j), one_mul]
  refine OrientedMatroid.ext (Set.ext fun X => ?_)
  rw [mem_covectors_contract, mem_covectors_pointMatroid]
  constructor
  · rintro ⟨f, hf⟩
    have hne : l (x i₀) - c ≠ 0 := (sub_pos.2 h0).ne'
    let f' : E →ᵃ[ℝ] ℝ := f - (f (x i₀) / (l (x i₀) - c)) • (l - AffineMap.const ℝ E c)
    have hf' : ∀ y, f' y = f y - f (x i₀) / (l (x i₀) - c) * (l y - c) := fun y => rfl
    have h1 : f' (x i₀) = 0 := by rw [hf', div_mul_cancel₀ _ hne, sub_self]
    refine ⟨fun i => SignType.sign (f' (x i)), mem_covectors_pointMatroid.2 ⟨f', fun _ => rfl⟩,
      ?_, funext fun j => ?_⟩
    · intro i hi
      rw [mem_singleton_iff.1 hi]
      exact (congrArg _ h1).trans sign_zero
    · rw [← hf, Function.comp_apply, ← key f' h1, hf', apply_vertexFigurePoint h0 hj, sub_self,
        mul_zero, sub_zero]
  · rintro ⟨Y, hY, hY0, rfl⟩
    obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 hY
    have h1 : f (x i₀) = 0 := by
      have := hY0 i₀ rfl
      rwa [← hf, sign_eq_zero_iff] at this
    exact ⟨f, fun j => by rw [key f h1, hf, Function.comp_apply]⟩

/-- **The faces of the vertex figure** are given by the faces that contain the vertex. -/
theorem isFaceSet_vertexFigurePoint_iff [Finite ι] {J : Set ↥({i₀}ᶜ : Set ι)} :
    (pointMatroid (vertexFigurePoint x i₀ l c)).IsFaceSet J ↔
      (pointMatroid x).IsFaceSet (insert i₀ ((↑) '' J)) := by
  rw [pointMatroid_vertexFigurePoint h0 hj, isFaceSet_contract, singleton_union]

end Figure

/-- **The vertex figure**: the intersection of the polytope with the hyperplane `l = c` is the
convex hull of the intersection points of the segments from the vertex to the other points. -/
theorem convexHull_range_vertexFigurePoint [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ι → E} {i₀ : ι} {l : E →ᵃ[ℝ] ℝ} {c : ℝ} (h0 : c < l (x i₀))
    (hj : ∀ j, j ≠ i₀ → l (x j) < c) :
    convexHull ℝ (range (vertexFigurePoint x i₀ l c)) =
      convexHull ℝ (range x) ∩ {y | l y = c} := by
  classical
  have := Fintype.ofFinite ι
  refine Subset.antisymm (subset_inter (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ ((convex_singleton c).affine_preimage l))) ?_
  · rintro _ ⟨j, rfl⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i₀))
      (subset_convexHull ℝ _ (mem_range_self _)) (vertexFigurePoint_mem_segment h0 hj j)
  · rintro _ ⟨j, rfl⟩
    exact apply_vertexFigurePoint h0 hj j
  · rintro y ⟨hy, hly⟩
    obtain ⟨w, hw⟩ := Subdivisions.mem_convexHull_range_iff.1 hy
    -- the coefficients of the points of the vertex figure
    let t : ↥({i₀}ᶜ : Set ι) → ℝ := fun j => (l (x i₀) - c) / (l (x i₀) - l (x j))
    have ht : ∀ j, 0 < t j := coeff_pos h0 hj
    let q := vertexFigurePoint x i₀ l c
    have hq : ∀ j, q j = (1 - t j) • x i₀ + t j • x j :=
      fun j => AffineMap.lineMap_apply_module _ _ _
    let S : ℝ := ∑ j : ↥({i₀}ᶜ : Set ι), w j / t j
    have hs1 : ∑ i, w i = w i₀ + ∑ j : ↥({i₀}ᶜ : Set ι), w j := by
      rw [Fintype.sum_eq_add_sum_compl i₀, ← Finset.sum_subtype ({i₀}ᶜ : Finset ι) (by simp)]
    have hs2 : ∑ i, w i • x i = w i₀ • x i₀ + ∑ j : ↥({i₀}ᶜ : Set ι), w j • x j := by
      rw [Fintype.sum_eq_add_sum_compl i₀,
        ← Finset.sum_subtype ({i₀}ᶜ : Finset ι) (by simp) fun i => w i • x i]
    rw [hw.sum_eq] at hs1
    rw [hw.sum_smul] at hs2
    have h1 : ∑ j : ↥({i₀}ᶜ : Set ι), (w j / t j) • q j = y + (S - 1) • x i₀ := by
      have h2 : ∀ j : ↥({i₀}ᶜ : Set ι), (w j / t j) • q j =
          (w j / t j) • x i₀ - w j • x i₀ + w j • x j := fun j => by
        rw [hq, smul_add, smul_smul, smul_smul, mul_sub, mul_one, div_mul_cancel₀ _ (ht j).ne',
          sub_smul]
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [hs2, sub_smul, hs1, add_smul]
      abel
    -- the value of `l` shows that the coefficients have the sum one
    have hS : S = 1 := by
      have hlin : ∀ v, l.linear v = l v - l 0 := fun v => by
        have := l.map_vadd 0 v
        rw [vadd_eq_add, add_zero, vadd_eq_add] at this
        rw [this, add_sub_cancel_right]
      have h2 := congrArg l.linear h1
      have h3 : ∀ j, l (q j) = c := apply_vertexFigurePoint h0 hj
      simp only [map_sum, map_add, map_smul] at h2
      simp only [hlin, h3, smul_eq_mul, ← Finset.sum_mul] at h2
      have h4 : (S - 1) * (l (x i₀) - c) = 0 := by
        have h5 : S * (c - l 0) = l y - l 0 + (S - 1) * (l (x i₀) - l 0) := h2
        rw [show l y = c from hly] at h5
        linear_combination -h5
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (sub_pos.2 h0).ne')
    rw [hS, sub_self, zero_smul, add_zero] at h1
    rw [← h1]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => div_nonneg (hw.nonneg _) (ht j).le) hS
      fun j _ => subset_convexHull ℝ _ (mem_range_self j)

end TopComb.Polytopes
