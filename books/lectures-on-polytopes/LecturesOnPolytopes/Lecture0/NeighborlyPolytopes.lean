module

public import TopComb.Polytopes.NeighborlyPolytopes

/-!
# Lecture 0: neighborly polytopes

G. M. Ziegler, *Lectures on Polytopes*, pp. 15–16, Exercises 0.0 and 0.10.

`TopComb.PolytopeTverberg.IsNeighborly P k` says that the convex hull of every set of at most `k`
vertices of `P` is a face of `P`. `TopComb.Polytopes.IsSimplex P` says that `P` is a polytope with
affinely independent vertices.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes TopComb.PolytopeTverberg

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- **`k`-neighborly polytopes** (p. 16). A polytope is `k`-neighborly if and only if every set of
at most `k` vertices is the vertex set of a face. -/
theorem page_16_neighborly (hP : IsPolytope P) (k : ℕ) :
    IsNeighborly P k ↔ ∀ S ⊆ P.extremePoints ℝ, S.ncard ≤ k →
      ∃ F, IsFace P F ∧ F.extremePoints ℝ = S := by
  classical
  constructor
  · intro h S hS hk
    have hfin : S.Finite := hP.extremePoints_finite.subset hS
    have hF := h hfin.toFinset (by rwa [hfin.coe_toFinset])
      (by rwa [← ncard_eq_toFinset_card S hfin])
    rw [hfin.coe_toFinset] at hF
    refine ⟨_, hF, Subset.antisymm extremePoints_convexHull_subset fun v hv => ?_⟩
    exact (mem_extremePoints_face hF).2 ⟨hS hv, subset_convexHull ℝ S hv⟩
  · intro h S hS hk
    obtain ⟨F, hF, hFS⟩ := h S hS (by rwa [ncard_coe_finset])
    have h1 := IsFace.eq_convexHull_extremePoints (hP.of_isFace hF) (isFace_self F)
    rw [inter_eq_left.2 extremePoints_subset, hFS] at h1
    rwa [← h1]

/-- **Cyclic polytopes are neighborly** (Corollary 0.8, pp. 15–16): the cyclic polytope of dimension
`d` is `⌊d / 2⌋`-neighborly. For `d ≥ 4` any two of its vertices are adjacent. -/
theorem page_16_cyclic {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    IsNeighborly (cyclicPolytope d t) (d / 2) ∧ (4 ≤ d → ∀ i j,
      IsFace (cyclicPolytope d t) (segment ℝ (cyclicPts d t i) (cyclicPts d t j))) := by
  classical
  refine ⟨isNeighborly_cyclicPolytope ht (Nat.mul_div_le d 2), fun hd i j => ?_⟩
  have h := isFace_convexHull_cyclicPts (D := d) (k := 2) ht (by omega)
    (Finset.card_le_two (a := i) (b := j))
  rwa [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair] at h

variable [FiniteDimensional ℝ E]

/-- **The bound for neighborliness** (p. 16 and Exercise 0.10). A polytope of dimension `d` that is
`(⌊d / 2⌋ + 1)`-neighborly is a simplex. So no polytope except the simplices is more than
`⌊d / 2⌋`-neighborly. -/
theorem page_16_neighborly_bound (hP : IsPolytope P)
    (h : IsNeighborly P (affineDim P / 2 + 1)) : IsSimplex P :=
  isSimplex_of_isNeighborly hP h (by omega)

/-- **Exercise 0.10** (p. 25). Every face of dimension `2 k - 1` of a `k`-neighborly polytope is a
simplex; the same holds for the faces of smaller dimension. -/
theorem exercise_0_10 (hP : IsPolytope P) {k : ℕ} (h : IsNeighborly P k) {F : Set E}
    (hF : IsFace P F) (hk : affineDim F + 1 ≤ 2 * k) : IsSimplex F :=
  isSimplex_of_isFace_of_isNeighborly hP h hF hk

/-- **Exercise 0.0** (p. 23). A polytope of dimension `3` in which any two vertices are adjacent is
a simplex. -/
theorem exercise_0_0 (hP : IsPolytope P) (hd : affineDim P = 3)
    (h : ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, IsFace P (segment ℝ v w)) :
    IsSimplex P := by
  classical
  refine isSimplex_of_isNeighborly (k := 2) hP (fun S hS hk => ?_) (by omega)
  obtain hS0 | hS1 | hS2 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero.1 hS0, Finset.coe_empty, convexHull_empty]
    exact isFace_empty P
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hS1
    have hv := hS (Finset.mem_coe.2 (Finset.mem_singleton_self v))
    rw [Finset.coe_singleton, convexHull_singleton, ← segment_same ℝ v]
    exact h v hv v hv
  · obtain ⟨v, w, -, rfl⟩ := Finset.card_eq_two.1 hS2
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    exact h v (hS (by simp)) w (hS (by simp))

end LecturesOnPolytopes
