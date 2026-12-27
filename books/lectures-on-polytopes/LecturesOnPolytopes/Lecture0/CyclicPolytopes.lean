module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.PolytopeTverberg.Neighborly

/-!
# Lecture 0: cyclic polytopes

G. M. Ziegler, *Lectures on Polytopes*, 0.6–0.8, pp. 11–15.

`TopComb.Polytope.cyclicPts d t i` is the point `(s, s², …, s^d)` of the moment curve with
`s = t i`, and `cyclicPolytope d t` is the convex hull of these points. The `n = N + 1` parameters
`t 0 < ⋯ < t N` are numbered from `0` on. The condition `n > d` of the book is `d ≤ N`.
-/

public section

open Set Convex TopComb.Polytope TopComb.FaceNumbers TopComb.PolytopeTverberg

namespace LecturesOnPolytopes

variable {N d : ℕ} {t : Fin (N + 1) → ℝ}

/-- **Example 0.6** (p. 11). The vertices of a cyclic polytope of dimension at least two are the
chosen points of the moment curve, and there are as many vertices as parameters. -/
theorem example_0_6 (ht : StrictMono t) (hd : 2 ≤ d) :
    cyclicPolytope d t = convexHull ℝ (range (cyclicPts d t)) ∧
      (cyclicPolytope d t).extremePoints ℝ = range (cyclicPts d t) ∧
      ((cyclicPolytope d t).extremePoints ℝ).ncard = N + 1 :=
  ⟨rfl, extremePoints_cyclicPolytope ht hd, ncard_extremePoints_cyclicPolytope ht hd⟩

/-- **The Vandermonde determinant** (proof of Theorem 0.7, p. 14). -/
theorem page_14_vandermonde (t : Fin (d + 1) → ℝ) :
    (Matrix.of fun i j : Fin (d + 1) => t j ^ (i : ℕ)).det =
      ∏ i, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose]
  rfl

/-- **General position on the moment curve** (proof of Theorem 0.7, p. 14). Any `d + 1` or fewer
different points on the moment curve in `ℝ^d` are affinely independent. -/
theorem page_14_generalPosition (ht : StrictMono t) {S : Finset (Fin (N + 1))}
    (hS : S.card ≤ d + 1) : AffineIndependent ℝ fun i : S => cyclicPts d t i := by
  classical
  have h := affIndepOn_cyclicPts ht.injective hS
  rw [affineIndependent_iff]
  intro s w hw0 hwp i hi
  have := h (fun v => if hv : v ∈ S then (if ⟨v, hv⟩ ∈ s then w ⟨v, hv⟩ else 0) else 0)
    (fun v hv => by simp [hv]) ?_ ?_
  · simpa [hi] using congrFun this i
  · rw [← Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by simp [hv],
      ← Finset.sum_coe_sort S]
    refine Eq.trans ?_ hw0
    rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by simp [hv]]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · rw [← Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by simp [hv],
      ← Finset.sum_coe_sort S]
    refine Eq.trans ?_ hwp
    rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by simp [hv]]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]

/-- **Theorem 0.7, first part** (p. 14). For `n > d ≥ 2` the cyclic polytope is a simplicial
polytope of dimension `d`. -/
theorem theorem_0_7_simplicial (ht : StrictMono t) (hd : d ≤ N) :
    IsPolytope (cyclicPolytope d t) ∧ affineDim (cyclicPolytope d t) = d ∧
      IsSimplicial (cyclicPolytope d t) :=
  ⟨isPolytope_cyclicPolytope d t, finrank_vectorSpan_hull_cyclicPts ht hd,
    isSimplicial_hull_cyclicPts ht⟩

/-- **Theorem 0.7, Gale's evenness condition** (p. 14). Let `n > d ≥ 2`. The points with the
parameters `t i`, `i ∈ S`, for a set `S` with `d` elements span a facet of the cyclic polytope if
and only if between any two indices outside `S` there is an even number of elements of `S`. -/
theorem theorem_0_7 (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N) {S : Finset (Fin (N + 1))}
    (hS : S.card = d) :
    IsFacet (cyclicPolytope d t) (convexHull ℝ (cyclicPts d t '' S)) ↔
      ∀ i j, i ∉ S → j ∉ S → i < j → Even (S.filter fun k => i < k ∧ k < j).card := by
  classical
  rw [← gale_evenness ht (by omega) hd hS]
  have hP : IsPolytope (cyclicPolytope d t) := isPolytope_cyclicPolytope d t
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hext := extremePoints_cyclicPolytope ht h2
  have hiff := image_mem_boundaryComplex_iff (σ := S)
    (interior_hull_cyclicPts_nonempty (D := d) ht.injective hd)
  constructor
  · rintro ⟨hF, -, hFP, -⟩
    refine (hiff.1 ⟨hne.image _, ?_, _, hF, hFP, ?_⟩).1
    · change _ ⊆ (cyclicPolytope d t).extremePoints ℝ
      rw [hext, Finset.coe_image]
      exact image_subset_range _ _
    · rw [Finset.coe_image]
      exact subset_convexHull ℝ _
  · intro h
    obtain ⟨hF, hFP, hind⟩ := isFace_convexHull hP (isSimplicial_hull_cyclicPts ht)
      (hiff.2 ⟨h, fun v _ => hext.ge ⟨v, rfl⟩⟩)
    have hcard : (S.image (cyclicPts d t)).card = (d - 1) + 1 := by
      rw [Finset.card_image_of_injective _ (cyclicPts_injective (by omega) ht), hS]
      omega
    have hdim := finrank_vectorSpan_convexHull hind hcard
    rw [Finset.coe_image] at hF hFP hdim
    refine ⟨hF, ((hne.to_set).image _).convexHull, hFP, ?_⟩
    rw [show affineDim (cyclicPolytope d t) = d from finrank_vectorSpan_hull_cyclicPts ht hd,
      show affineDim (convexHull ℝ (cyclicPts d t '' S)) = d - 1 from hdim]
    omega

/-- **Corollary 0.8** (p. 15). Any set of at most `d / 2` vertices of a cyclic polytope of
dimension `d` spans a face, so cyclic polytopes are neighborly. -/
theorem corollary_0_8 (ht : StrictMono t) {S : Finset (Fin (N + 1))} (hS : 2 * S.card ≤ d) :
    IsFace (cyclicPolytope d t) (convexHull ℝ (cyclicPts d t '' S)) :=
  isFace_convexHull_cyclicPts ht hS le_rfl

end LecturesOnPolytopes
