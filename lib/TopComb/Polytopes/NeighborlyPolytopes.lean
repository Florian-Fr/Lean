module

public import Mathlib.Analysis.Convex.Radon
public import TopComb.PolytopeTverberg.Neighborly
public import TopComb.Polytopes.SimplexFaces

/-!
# The bound for the neighborliness of a polytope

A polytope is `k`-neighborly if the convex hull of every set of at most `k` vertices is a face
(`TopComb.PolytopeTverberg.IsNeighborly`).

* `TopComb.Polytopes.disjoint_convexHull_of_isFace_left`: if the hull of a set of points is a face,
  then it does not meet the hull of a set of other vertices.
* `TopComb.Polytopes.isSimplex_of_isNeighborly`: **a polytope of dimension `d` that is
  `(⌊d / 2⌋ + 1)`-neighborly is a simplex**.
* `TopComb.Polytopes.isSimplex_of_isFace_of_isNeighborly`: every face of dimension at most `2 k - 1`
  of a `k`-neighborly polytope is a simplex.

If the vertices are affinely dependent, then `d + 2` of them have a Radon partition. One of its two
parts has at most `⌊d / 2⌋ + 1` elements and spans a face, but the hull of the other part meets this
face.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 16 and Exercise 0.10.
-/

public section

open Set Convex TopComb.PolytopeTverberg

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E} {k : ℕ}

/-- If the convex hull of a set `A` of points is a face, then it is disjoint from the convex hull
of every set `B` of vertices that is disjoint from `A`. -/
theorem disjoint_convexHull_of_isFace_left {A B : Set E} (hB : B ⊆ P.extremePoints ℝ)
    (hAB : Disjoint A B) (hF : IsFace P (convexHull ℝ A)) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  rcases (convexHull ℝ A).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; exact empty_disjoint _
  obtain ⟨l, hl⟩ := hF hne
  rw [disjoint_left]
  intro x hxA hxB
  have hx := hxA
  rw [hl] at hx
  obtain ⟨hxP, hmax⟩ := hx
  have hex : ∃ b ∈ B, l x ≤ l b := by
    by_contra! hcon
    have h1 : convexHull ℝ B ⊆ {y | l y < l x} :=
      convexHull_min hcon (convex_halfSpace_lt l.toLinearMap.isLinear _)
    exact (lt_self_iff_false (l x)).1 (h1 hxB)
  obtain ⟨b, hb, hlb⟩ := hex
  have hbF : b ∈ convexHull ℝ A := by
    rw [hl]
    exact ⟨(hB hb).1, fun y hy => (hmax y hy).trans hlb⟩
  have hbA : b ∈ (convexHull ℝ A).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset hF.subset ⟨hbF, hB hb⟩
  exact disjoint_left.1 hAB (extremePoints_convexHull_subset hbA) hb

/-- **The bound for neighborliness** (G. M. Ziegler, *Lectures on Polytopes*, p. 16 and Exercise
0.10). A `k`-neighborly polytope with `dim P < 2 k` is a simplex; in particular a polytope of
dimension `d` that is `(⌊d / 2⌋ + 1)`-neighborly is a simplex. -/
theorem isSimplex_of_isNeighborly [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (h : IsNeighborly P k) (hk : affineDim P < 2 * k) : IsSimplex P := by
  classical
  refine ⟨hP, ?_⟩
  by_contra hdep
  have := hP.extremePoints_finite.fintype
  -- at most `d + 2` vertices that are affinely dependent
  obtain ⟨T, hTd, hTc⟩ : ∃ T : Finset (P.extremePoints ℝ),
      ¬AffineIndependent ℝ (fun v : T => ((v : P.extremePoints ℝ) : E)) ∧
        T.card ≤ affineDim P + 2 := by
    rcases le_total (Fintype.card (P.extremePoints ℝ)) (affineDim P + 2) with h1 | h1
    · refine ⟨Finset.univ, fun hi => hdep ?_, h1⟩
      let f : P.extremePoints ℝ ↪ (Finset.univ : Finset (P.extremePoints ℝ)) :=
        ⟨fun v => ⟨v, Finset.mem_univ v⟩, fun v w hvw => congrArg Subtype.val hvw⟩
      exact hi.comp_embedding f
    · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (P.extremePoints ℝ))) (n := affineDim P + 2)
        (by rwa [Finset.card_univ])
      refine ⟨T, ?_, hT.le⟩
      rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ
        (fun v : T => ((v : P.extremePoints ℝ) : E)) (n := affineDim P)
        (by rw [Fintype.card_coe, hT])]
      refine Submodule.finrank_mono (vectorSpan_mono ℝ ?_)
      rintro _ ⟨v, rfl⟩
      exact v.1.2.1
  obtain ⟨I, x, hxI, hxJ⟩ := radon_partition hTd
  have hinj : Function.Injective fun v : T => ((v : P.extremePoints ℝ) : E) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hV : ∀ J : Set T, (fun v : T => ((v : P.extremePoints ℝ) : E)) '' J ⊆
      P.extremePoints ℝ := by
    rintro J _ ⟨v, -, rfl⟩
    exact v.1.2
  have hcard : I.ncard + Iᶜ.ncard = T.card := by
    rw [ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_coe]
  -- a set of at most `k` of these vertices does not meet the hull of the others
  have key : ∀ J : Set T, J.ncard ≤ k → x ∈ convexHull ℝ ((fun v : T => (v.1 : E)) '' J) →
      x ∈ convexHull ℝ ((fun v : T => (v.1 : E)) '' Jᶜ) → False := by
    intro J hJ hx hx'
    have hF := h (J.toFinite.image fun v : T => (v.1 : E)).toFinset
      (by rw [Finite.coe_toFinset]; exact hV J)
      (by
        rw [← ncard_eq_toFinset_card _ (J.toFinite.image fun v : T => (v.1 : E))]
        exact (ncard_image_le J.toFinite).trans hJ)
    rw [Finite.coe_toFinset] at hF
    refine disjoint_left.1 (disjoint_convexHull_of_isFace_left (hV Jᶜ) ?_ hF) hx hx'
    exact (disjoint_image_iff hinj).2 disjoint_compl_right
  rcases le_total I.ncard Iᶜ.ncard with h1 | h1
  · exact key I (by omega) hxI hxJ
  · exact key Iᶜ (by omega) hxJ (by rwa [compl_compl])

/-- A face of a `k`-neighborly polytope is `k`-neighborly. -/
theorem isNeighborly_of_isFace (hP : IsPolytope P) (hF : IsFace P F) (h : IsNeighborly P k) :
    IsNeighborly F k := by
  intro S hS hk
  have hS' : (S : Set E) ⊆ P.extremePoints ℝ := fun v hv =>
    ((mem_extremePoints_face hF).1 (hS hv)).1
  have hF' := h S hS' hk
  refine isFace_of_subset hF' hF
    (convexHull_min (fun v hv => (hS hv).1) (hF.convex hP.convex))

/-- **The small faces of a neighborly polytope** (G. M. Ziegler, *Lectures on Polytopes*, Exercise
0.10). Every face of dimension less than `2 k` of a `k`-neighborly polytope is a simplex. -/
theorem isSimplex_of_isFace_of_isNeighborly [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (h : IsNeighborly P k) (hF : IsFace P F) (hk : affineDim F < 2 * k) : IsSimplex F :=
  isSimplex_of_isNeighborly (hP.of_isFace hF) (isNeighborly_of_isFace hP hF h) hk

end TopComb.Polytopes
