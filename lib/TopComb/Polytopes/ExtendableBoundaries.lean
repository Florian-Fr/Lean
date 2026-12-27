module

public import TopComb.Polytopes.CubeFaceLattice
public import TopComb.Shelling.ExtendableShellings

/-!
# Boundaries of simplices and cubes are extendably shellable

* `TopComb.Polytopes.isExtendablyShellable_boundary_congr`: extendable shellability of the boundary
  of a polytope depends on the face lattice only.
* `TopComb.Polytopes.IsSimplex.isExtendablyShellable_boundary`: **the boundary of a simplex is
  extendably shellable.**
* `TopComb.Polytopes.isExtendablyShellable_boundary_cube`: **the boundary of the cube `[-1, 1]ⁿ` is
  extendably shellable.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 8.5 and Exercise 8.1(i).
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytope

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Set E} {Q : Set F}

/-- **Extendable shellability of the boundary is a combinatorial property**: it depends on the
isomorphism type of the face lattice only. -/
theorem isExtendablyShellable_boundary_congr (e : FaceLattice P ≃o FaceLattice Q) :
    IsExtendablyShellable (Iio (⊤ : FaceLattice Q)) ↔
      IsExtendablyShellable (Iio (⊤ : FaceLattice P)) :=
  isExtendablyShellable_congr_of_image e.toOrderEmbedding (IsLowerSet.Iio _)
    ((e.image_Iio ⊤).trans (by rw [e.map_top])) (IsLowerSet.Iio _)

variable [FiniteDimensional ℝ E]

/-- **The boundary of a simplex is extendably shellable**: every order of the facets is a shelling
(G. M. Ziegler, *Lectures on Polytopes*, Example 8.2(iii) and Definition 8.5). -/
theorem IsSimplex.isExtendablyShellable_boundary (h : IsSimplex P) :
    IsExtendablyShellable (Iio (⊤ : FaceLattice P)) := by
  classical
  have := Fact.mk h.isPolytope
  have := Fintype.ofFinite (FaceLattice P)
  intro u hu hs
  let w := (Finset.univ.filter fun F : FaceLattice P => F ⋖ ⊤ ∧ F ∉ u).toList
  have hw (F : FaceLattice P) : F ∈ w ↔ F ⋖ ⊤ ∧ F ∉ u := by simp [w]
  refine ⟨w, h.isShelling_boundary (List.nodup_append.2 ⟨(isShelling_iff_step.1 hs).1,
    Finset.nodup_toList _, ?_⟩) fun F => ?_⟩
  · rintro a ha _ hb rfl
    exact ((hw a).1 hb).2 ha
  · rw [List.mem_append, hw]
    by_cases hF : F ∈ u
    · simpa [hF] using maximal_mem_Iio_iff.1 (hu F hF)
    · simp [hF]

/-- **The boundary of the cube `[-1, 1]ⁿ` is extendably shellable** (G. M. Ziegler, *Lectures on
Polytopes*, Definition 8.5 and Exercise 8.1(i)). -/
theorem isExtendablyShellable_boundary_cube (n : ℕ) :
    IsExtendablyShellable (Iio (⊤ : FaceLattice (cube n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact IsSimplex.isExtendablyShellable_boundary
      ⟨isPolytope_cube 0, affineIndependent_of_subsingleton ℝ _⟩
  · exact fun u hu hs =>
      exists_isShelling_boundary_cube_append hn (fun A hA => maximal_mem_Iio_iff.1 (hu A hA)) hs

end TopComb.Polytopes
