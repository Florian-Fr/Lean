module

public import TopComb.ManifoldFaceNumbers.Examples
public import TopComb.TriangulatedSurfaces.OrientationType

/-!
# Small triangulated surfaces

* `TopComb.TriangulatedSurfaces.isTriangulatedSurface_of_cycles`: a criterion for complexes that are
  given by a list of facets; it is a finite calculation.
* The boundary of the tetrahedron is a sphere, the complex
  `TopComb.MonomialIdeals.projectivePlaneSix` with 6 vertices is the nonorientable surface with one
  crosscap, and the complex `TopComb.ManifoldFaceNumbers.torusSeven` with 7 vertices is the
  orientable surface of genus one. All three are neighbourly.

## References

* W. Kühnel, *Tight Polyhedral Submanifolds and Tight Triangulations*, Lecture Notes in Mathematics
  1612, Springer, 1995.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Embedding
  TopComb.Pseudomanifold TopComb.MonomialIdeals TopComb.ManifoldFaceNumbers

namespace TopComb.TriangulatedSurfaces

/-! ### Criteria -/

section Criteria

variable {n m : ℕ} {𝓕 : Finset (Finset (Fin n))} {K : PreAbstractSimplicialComplex (Fin n)}
  (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ facetFace 𝓕 s)

include hK

/-- **A criterion for triangulated surfaces.** Let `K` be the complex with the facets `𝓕`. If the
cycle `c v 0, c v 1, …` is the link of the vertex `v`, for each `v`, then `K` is a triangulated
closed surface. -/
theorem isTriangulatedSurface_of_cycles (c : Fin n → Fin (m + 3) → Fin n)
    (hc : ∀ v i j, c v i = c v j → i = j) (hv : ∀ v j, c v j ≠ v)
    (h : ∀ v σ, v ∉ σ → (facetFace 𝓕 (insert v σ) ↔ σ = ∅ ∨ ∃ j, σ ⊆ {c v j, c v (j + 1)})) :
    IsTriangulatedSurface K := by
  refine ⟨Set.toFinite _, fun v _ => ⟨m, c v, fun i j => hc v i j, fun σ => ?_⟩⟩
  by_cases hσ : σ.Nonempty
  swap
  · exact iff_of_false (fun h' => hσ (mem_link_nonempty.1 h').1) fun h' => hσ h'.1
  rw [mem_link_singleton hσ, hK, and_iff_right (insert_nonempty _ _), and_iff_right hσ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ((h v σ h1).1 h2).resolve_left hσ.ne_empty
  · rintro ⟨j, hj⟩
    have h1 : v ∉ σ := fun h' => by
      have := hj h'
      rw [mem_insert, mem_singleton] at this
      rcases this with h2 | h2
      · exact hv v _ h2.symm
      · exact hv v _ h2.symm
    exact ⟨h1, (h v σ h1).2 (.inr ⟨j, hj⟩)⟩

/-- A complex on a finite set in which any two elements are joined by an edge is neighbourly, and it
is connected. -/
theorem isNeighborly_of_facets (h : ∀ x y : Fin n, facetFace 𝓕 {x, y}) : IsNeighborly K :=
  fun x y _ _ => (hK _).2 ⟨insert_nonempty _ _, h x y⟩

theorem isConnectedComplex_of_facets [NeZero n] (h : ∀ x y : Fin n, facetFace 𝓕 {x, y}) :
    IsConnectedComplex K := by
  refine ⟨⟨0, (hK _).2 ⟨singleton_nonempty _, by simpa using h 0 0⟩⟩, fun x y _ _ => .single ?_⟩
  exact (hK _).2 ⟨insert_nonempty _ _, h x y⟩

/-- A criterion for coherent orientations of a complex with a given list of facets. -/
theorem isCoherentOrientation_of_facets (o : Fin n → Fin n → Fin n → Bool)
    (h1 : ∀ a b c, o a b c = o b c a)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → facetFace 𝓕 {a, b, c} → o a b c = !o b a c)
    (h3 : ∀ a b c d, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → facetFace 𝓕 {a, b, c} →
      facetFace 𝓕 {a, b, d} → o a b c = !o a b d) :
    IsCoherentOrientation K fun a b c => o a b c = true := by
  intro a b c habc hab hbc hac
  beta_reduce
  refine ⟨by rw [h1 a b c], ?_, fun d hd hda hdb hdc => ?_⟩
  · rw [h2 a b c hab hbc hac ((hK _).1 habc).2]
    simp
  · rw [h3 a b c d hab hbc hac hda hdb hdc ((hK _).1 habc).2 ((hK _).1 hd).2]
    simp

end Criteria

/-! ### The boundary of the tetrahedron -/

/-- The boundary of the tetrahedron. -/
abbrev tetrahedronBoundary : PreAbstractSimplicialComplex (Fin 4) := 
  _root_.PreAbstractSimplicialComplex.simplexBoundary univ

theorem mem_tetrahedronBoundary (s : Finset (Fin 4)) :
    s ∈ tetrahedronBoundary ↔ s.Nonempty ∧ facetFace (univ.powersetCard 3) s := by
  rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
  revert s
  decide +kernel

theorem isTriangulatedSurface_tetrahedronBoundary : IsTriangulatedSurface tetrahedronBoundary :=
  isTriangulatedSurface_of_cycles mem_tetrahedronBoundary (m := 0)
    ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] (by decide) (by decide) (by decide +kernel)

theorem isNeighborly_tetrahedronBoundary : IsNeighborly tetrahedronBoundary :=
  isNeighborly_of_facets mem_tetrahedronBoundary (by decide +kernel)

theorem isConnectedComplex_tetrahedronBoundary : IsConnectedComplex tetrahedronBoundary :=
  isConnectedComplex_of_facets mem_tetrahedronBoundary (by decide +kernel)

theorem eulerChar_tetrahedronBoundary : tetrahedronBoundary.eulerChar = 2 := by
  have h : ∀ i, tetrahedronBoundary.faceCount i =
      facetFaceCount ((univ : Finset (Fin 4)).powersetCard 3) (i + 1) :=
    fun i => faceCount_eq mem_tetrahedronBoundary
  rw [isTriangulatedSurface_tetrahedronBoundary.eulerChar_eq, h, h, h]
  decide +kernel

/-- The boundary of the tetrahedron is a sphere. -/
theorem nonempty_tetrahedronBoundary_homeomorph_sphere : Nonempty
    (Nerve.Poly tetrahedronBoundary ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (isTriangulatedSurface_tetrahedronBoundary.nonempty_homeomorph_sphere_iff
    isConnectedComplex_tetrahedronBoundary).2 eulerChar_tetrahedronBoundary

/-! ### The projective plane with six vertices -/

theorem isTriangulatedSurface_projectivePlaneSix : IsTriangulatedSurface projectivePlaneSix :=
  isTriangulatedSurface_of_cycles (fun _ => mem_projectivePlaneSix) (m := 2)
    ![![1, 2, 3, 4, 5], ![0, 2, 4, 3, 5], ![0, 1, 4, 5, 3], ![0, 2, 5, 1, 4], ![0, 3, 1, 2, 5],
      ![0, 1, 3, 2, 4]] (by decide) (by decide) (by decide +kernel)

theorem isNeighborly_projectivePlaneSix : IsNeighborly projectivePlaneSix :=
  isNeighborly_of_facets (fun _ => mem_projectivePlaneSix) (by decide +kernel)

theorem isConnectedComplex_projectivePlaneSix : IsConnectedComplex projectivePlaneSix :=
  isConnectedComplex_of_facets (fun _ => mem_projectivePlaneSix) (by decide +kernel)

/-- The projective plane with six vertices has no coherent orientation, since its Euler
characteristic is odd. -/
theorem not_isOrientable_projectivePlaneSix : ¬ IsOrientable projectivePlaneSix := fun h => by
  have := isTriangulatedSurface_projectivePlaneSix.even_eulerChar
    isConnectedComplex_projectivePlaneSix h
  rw [eulerChar_projectivePlaneSix] at this
  exact absurd this (by decide)

/-- The complex `projectivePlaneSix` triangulates the polygon with two sides and the word `a a`. -/
theorem nonempty_projectivePlaneSix_homeomorph : Nonempty
    (Nerve.Poly projectivePlaneSix ≃ₜ WordSpace (SurfaceType.nonorientable 0).word) := by
  obtain ⟨t, ⟨e⟩, -⟩ := isTriangulatedSurface_projectivePlaneSix.existsUnique_surfaceType
    isConnectedComplex_projectivePlaneSix
  have h1 := isTriangulatedSurface_projectivePlaneSix.eulerChar_surfaceType e
  have h2 := isTriangulatedSurface_projectivePlaneSix.isOrientable_iff_surfaceType
    isConnectedComplex_projectivePlaneSix e
  rw [eulerChar_projectivePlaneSix] at h1
  obtain rfl : t = .nonorientable 0 := SurfaceType.ext_of_eulerChar
    (iff_of_false (fun h => not_isOrientable_projectivePlaneSix (h2.2 h)) id) (h1.trans rfl)
  exact ⟨e⟩

/-! ### The torus with seven vertices -/

theorem isTriangulatedSurface_torusSeven : IsTriangulatedSurface torusSeven :=
  isTriangulatedSurface_of_cycles (fun _ => mem_torusSeven) (m := 3)
    (fun v => ![v + 1, v + 3, v + 2, v + 6, v + 4, v + 5]) (by decide) (by decide)
    (by decide +kernel)

theorem isNeighborly_torusSeven : IsNeighborly torusSeven :=
  isNeighborly_of_facets (fun _ => mem_torusSeven) (by decide +kernel)

theorem isConnectedComplex_torusSeven : IsConnectedComplex torusSeven :=
  isConnectedComplex_of_facets (fun _ => mem_torusSeven) (by decide +kernel)

/-- The torus with seven vertices has a coherent orientation that is invariant under the cyclic
symmetry of order seven: the triangles carry the cyclic orders `i, i + 1, i + 3` and
`i, i + 3, i + 2`. -/
theorem isOrientable_torusSeven : IsOrientable torusSeven :=
  ⟨_, isCoherentOrientation_of_facets (fun _ => mem_torusSeven)
    (fun a b c => decide ((b - a, c - b) ∈
      ({(1, 2), (2, 4), (4, 1), (3, 6), (6, 5), (5, 3)} : Finset (Fin 7 × Fin 7))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The complex `torusSeven` triangulates the polygon with the word `a b a⁻¹ b⁻¹`. -/
theorem nonempty_torusSeven_homeomorph : Nonempty
    (Nerve.Poly torusSeven ≃ₜ WordSpace (SurfaceType.orientable 1).word) := by
  obtain ⟨t, ⟨e⟩, -⟩ := isTriangulatedSurface_torusSeven.existsUnique_surfaceType
    isConnectedComplex_torusSeven
  have h1 := isTriangulatedSurface_torusSeven.eulerChar_surfaceType e
  have h2 := isTriangulatedSurface_torusSeven.isOrientable_iff_surfaceType
    isConnectedComplex_torusSeven e
  rw [eulerChar_torusSeven] at h1
  obtain rfl : t = .orientable 1 := SurfaceType.ext_of_eulerChar
    (iff_of_true (h2.1 isOrientable_torusSeven) trivial) (h1.trans rfl)
  exact ⟨e⟩

end TopComb.TriangulatedSurfaces
