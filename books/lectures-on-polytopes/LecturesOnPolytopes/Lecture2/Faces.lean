module

public import TopComb.Polytopes.FaceLattice
public import TopComb.Polytope.HalfspaceDescription

/-!
# Lecture 2: vertices and faces

G. M. Ziegler, *Lectures on Polytopes*, Sections 2.1, 2.3 and 2.4, pp. 51–65.

A face of `P` (`Convex.IsFace P F`) is an exposed subset, that is, the set of the maximizers of a
linear functional on `P`, or the empty set; `P` itself is a face. The vertices of `P` are its
extreme points. The relative interior is `intrinsicInterior ℝ P`.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition 2.2(i)** (p. 52). Every polytope is the convex hull of its vertices. -/
theorem proposition_2_2_i {P : Set E} (hP : IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) :=
  hP.convexHull_extremePoints

/-- **Proposition 2.2(ii)** (p. 52). If a polytope is the convex hull of a finite set, then the set
contains all vertices. -/
theorem proposition_2_2_ii {P : Set E} {V : Finset E} (h : P = convexHull ℝ (V : Set E)) :
    P.extremePoints ℝ ⊆ V :=
  h ▸ extremePoints_convexHull_subset

/-- **Theorem 2.15, parts (2) and (3)** (p. 65). A set is a polytope if and only if it is the convex
hull of a finite set, and if and only if it has finitely many extreme points and is their convex
hull. -/
theorem theorem_2_15_ii_iii {P : Set E} :
    (IsPolytope P ↔ ∃ V : Finset E, P = convexHull ℝ (V : Set E)) ∧
      (IsPolytope P ↔ (P.extremePoints ℝ).Finite ∧ P = convexHull ℝ (P.extremePoints ℝ)) := by
  refine ⟨exists_congr fun V => eq_comm,
    fun hP => ⟨hP.extremePoints_finite, hP.convexHull_extremePoints⟩, fun ⟨h, h'⟩ => ?_⟩
  exact ⟨h.toFinset, by rw [h.coe_toFinset, ← h']⟩

variable [FiniteDimensional ℝ E]

/-- **Theorem 2.15, part (6)** (p. 65). A set is a polytope if and only if it is a bounded
intersection of finitely many closed half-spaces. -/
theorem theorem_2_15_vi {P : Set E} :
    IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (z : Fin m → ℝ), P = {x | ∀ i, a i x ≤ z i} :=
  TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces

omit [FiniteDimensional ℝ E] in
/-- **Proposition 2.3(i)** (p. 53). A face of a polytope is a polytope, and its vertices are the
vertices of the polytope that lie in the face. -/
theorem proposition_2_3_i {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F) :
    IsPolytope F ∧ F.extremePoints ℝ = F ∩ P.extremePoints ℝ :=
  ⟨hP.of_isFace hF, hF.extremePoints_eq.trans (inter_comm _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- **Proposition 2.3(ii)** (p. 53). Every intersection of faces of a polytope is a face. The
intersection of the empty family is the polytope. -/
theorem proposition_2_3_ii {P : Set E} (hP : IsPolytope P) {S : Set (Set E)}
    (hS : ∀ F ∈ S, IsFace P F) : IsFace P (P ∩ ⋂₀ S) :=
  isFace_sInter hP hS

/-- **Proposition 2.3(iii)** (p. 53). The faces of a face `F` of a polytope `P` are the faces of `P`
that are contained in `F`. -/
theorem proposition_2_3_iii {P F G : Set E} (hP : IsPolytope P) (hF : IsFace P F) :
    IsFace F G ↔ IsFace P G ∧ G ⊆ F :=
  ⟨fun h => ⟨hF.trans hP h, h.subset⟩, fun h => isFace_of_subset h.1 hF h.2⟩

/-- **Relative interiors** (after Lemma 2.9, p. 60). The relative interior of a nonempty polytope is
nonempty. -/
theorem page_60_relint_nonempty {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (intrinsicInterior ℝ P).Nonempty :=
  hne.intrinsicInterior hP.convex

/-- **The decomposition of a polytope** (p. 61). A polytope is the disjoint union of the relative
interiors of its faces. -/
theorem page_61_decomposition {P : Set E} (hP : IsPolytope P) :
    P = ⋃ F ∈ {F | IsFace P F}, intrinsicInterior ℝ F ∧
      {F | IsFace P F}.PairwiseDisjoint (intrinsicInterior ℝ) := by
  refine ⟨?_, fun F hF G hG hFG => disjoint_intrinsicInterior_of_isFace_ne hF hG hFG⟩
  refine Subset.antisymm (fun x hx => ?_)
    (iUnion₂_subset fun F hF => intrinsicInterior_subset.trans (IsExposed.subset hF))
  rw [eq_biUnion_intrinsicInterior_nonemptyFaces hP] at hx
  obtain ⟨F, hF, hx⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨F, hF.1, hx⟩

/-- **The origin as an interior point** (p. 61). For every nonempty polytope `P` of dimension `k`
there is an affine map to `ℝ^k` that is injective on the affine hull of `P` and maps `P` to a
polytope with `0` in its interior. -/
theorem page_61_origin {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ g : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin (affineDim P)), InjOn g (affineSpan ℝ P) ∧
      IsPolytope (g '' P) ∧ 0 ∈ interior (g '' P) := by
  classical
  let L : vectorSpan ℝ P ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (affineDim P)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, affineDim])
  obtain ⟨π, hπ⟩ := (vectorSpan ℝ P).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hπ' : ∀ v (hv : v ∈ vectorSpan ℝ P), π v = ⟨v, hv⟩ := fun v hv =>
    LinearMap.congr_fun hπ ⟨v, hv⟩
  let f : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin (affineDim P)) := (L.toLinearMap ∘ₗ π).toAffineMap
  have hfP : IsPolytope (f '' P) := by
    obtain ⟨S, rfl⟩ := hP
    exact ⟨S.image f, by rw [Finset.coe_image, AffineMap.image_convexHull]⟩
  have hspan : affineSpan ℝ (f '' P) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (hne.image f),
      ← AffineMap.map_vectorSpan, eq_top_iff]
    rintro y -
    refine ⟨L.symm y, (L.symm y).2, ?_⟩
    change L (π (L.symm y)) = y
    rw [hπ' _ (L.symm y).2, L.apply_symm_apply]
  obtain ⟨y, hy⟩ := (hfP.convex.interior_nonempty_iff_affineSpan_eq_top).2 hspan
  have hg : ∀ x, (f - AffineMap.const ℝ E y) x = -y + f x := fun x => by simp [neg_add_eq_sub]
  have himg : (f - AffineMap.const ℝ E y : E →ᵃ[ℝ] _) '' P = (-y + ·) '' (f '' P) := by
    rw [image_image]
    exact image_congr fun x _ => hg x
  refine ⟨f - AffineMap.const ℝ E y, fun a ha b hb hab => ?_, ?_, ?_⟩
  · rw [hg, hg, add_right_inj] at hab
    have h1 : a - b ∈ vectorSpan ℝ P := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction ha hb
    have h2 : π (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact L.injective hab
    rw [hπ' _ h1] at h2
    exact sub_eq_zero.1 (congrArg Subtype.val h2)
  · obtain ⟨S, rfl⟩ := hP
    exact ⟨S.image _, by rw [Finset.coe_image, AffineMap.image_convexHull]⟩
  · rw [himg]
    have := (Homeomorph.addLeft (-y)).image_interior (f '' P)
    rw [Homeomorph.coe_addLeft] at this
    rw [← this]
    exact ⟨y, hy, neg_add_cancel y⟩

end LecturesOnPolytopes
