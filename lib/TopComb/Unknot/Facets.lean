module

public import TopComb.Unknot.Prism

@[expose] public section

/-!
# Faces of a simplex in barycentric coordinates

For an affinely independent `p : Fin (k+1) → F`:
* `convexHull_image_eq`: the face spanned by `p '' S` is the image of the barycentric
  coordinates vanishing off `S`;
* `not_mem_convexHull_image_of_pos`: a point with all barycentric coordinates positive lies in
  no proper face.

These identify the walls of the prisms of `TopComb.Unknot.Prism` and give the disjointness of
open simplices used in the prismwise collapses.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

theorem simplexBaryMap_single (p : Fin (k + 1) → F) (j : Fin (k + 1)) :
    simplexBaryMap p (Pi.single j 1) = p j := by
  rw [simplexBaryMap_apply]
  simp [Pi.single_apply]

theorem single_mem_modelSimplex (j : Fin (k + 1)) : (Pi.single j 1 : Fin (k + 1) → ℝ) ∈ modelSimplex k :=
  ⟨fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

theorem convex_modelSimplex_support (S : Finset (Fin (k + 1))) :
    Convex ℝ {x ∈ modelSimplex k | ∀ j ∉ S, x j = 0} := by
  intro x ⟨⟨hx0, hx1⟩, hxS⟩ y ⟨⟨hy0, hy1⟩, hyS⟩ a b ha hb hab
  refine ⟨⟨fun i => ?_, ?_⟩, fun j hj => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1, hy1, mul_one, hab]
  · simp [hxS j hj, hyS j hj]

/-- The face spanned by `p '' S` is the image of the barycentric coordinates vanishing off
`S`. -/
theorem convexHull_image_eq (p : Fin (k + 1) → F) (S : Finset (Fin (k + 1))) :
    convexHull ℝ (p '' S) = simplexBaryMap p '' {x ∈ modelSimplex k | ∀ j ∉ S, x j = 0} := by
  classical
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((convex_modelSimplex_support S).affine_image (simplexBaryMap p))
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨Pi.single j 1, ⟨single_mem_modelSimplex j, fun i hi => ?_⟩, simplexBaryMap_single p j⟩
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hij]
  · rintro _ ⟨x, ⟨⟨hx0, hx1⟩, hxS⟩, rfl⟩
    have hsum : ∑ j ∈ S, x j = 1 := by
      rw [← hx1, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hxS j hj]
    have hrepr : simplexBaryMap p x = ∑ j ∈ S, x j • p j := by
      rw [simplexBaryMap_apply, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
        simp [hxS j hj]]
    rw [hrepr]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hx0 j) hsum
      fun j hj => subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- Barycentric coordinates are unique on the closed simplex. -/
theorem eq_of_simplexBaryMap_eq {p : Fin (k + 1) → F} (hp : AffineIndependent ℝ p)
    {x y : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k) (hy : y ∈ modelSimplex k)
    (h : simplexBaryMap p x = simplexBaryMap p y) : x = y :=
  injOn_simplexBaryMap hp hx hy h

/-- A point with all barycentric coordinates positive lies in no proper face. -/
theorem not_mem_convexHull_image_of_pos {p : Fin (k + 1) → F} (hp : AffineIndependent ℝ p)
    {x : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k) (hpos : ∀ i, 0 < x i)
    {S : Finset (Fin (k + 1))} (hS : S ≠ Finset.univ) :
    simplexBaryMap p x ∉ convexHull ℝ (p '' S) := by
  rw [convexHull_image_eq]
  rintro ⟨y, ⟨hy, hyS⟩, hyx⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2 hS)
  have := congrFun (eq_of_simplexBaryMap_eq hp hy hx hyx) j
  rw [hyS j hj] at this
  exact (hpos j).ne this

/-- The open simplex: points of the hull with all barycentric coordinates positive. -/
def openSimplex (p : Fin (k + 1) → F) : Set F :=
  simplexBaryMap p '' {x ∈ modelSimplex k | ∀ i, 0 < x i}

theorem openSimplex_subset_convexHull (p : Fin (k + 1) → F) :
    openSimplex p ⊆ convexHull ℝ (range p) := by
  rw [← simplexBaryMap_image_modelSimplex]
  exact image_mono fun x hx => hx.1

/-- A point of the hull lies in the open simplex or in a facet. -/
theorem mem_openSimplex_or_mem_facet (p : Fin (k + 1) → F) {y : F}
    (hy : y ∈ convexHull ℝ (range p)) :
    y ∈ openSimplex p ∨ ∃ i, y ∈ simplexBaryMap p '' {x ∈ modelSimplex k | x i = 0} := by
  rw [← simplexBaryMap_image_modelSimplex] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  by_cases h : ∀ i, 0 < x i
  · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨i, x, ⟨hx, le_antisymm hi (hx.1 i)⟩, rfl⟩

end TopComb
