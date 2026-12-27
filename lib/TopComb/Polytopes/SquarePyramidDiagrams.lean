module

public import TopComb.Polytopes.SquarePyramidPrism
public import TopComb.Polytopes.SimplicialDiagrams

/-!
# Diagrams of the prism over a square pyramid

* `TopComb.GeometricPolyhedralComplex.DiagramLattice.carrier`: the set of an element of the face
  lattice of a diagram, and `IsDiagram.facetsRealize_carrier`: it realizes the facets.
* `TopComb.Polytopes.nonempty_orderIso_cube_skewCube`: the cubical facet of the prism over a square
  pyramid and the skew cube have isomorphic face lattices.
* `TopComb.Polytopes.exists_isSchlegel_squarePyramidPrism`: the prism over a square pyramid has a
  Schlegel diagram in space that is based on the cubical facet.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.11.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}
  {d : ℕ}

/-- **The set of an element of the face lattice of a diagram**: the cell or the empty set, the
underlying polytope for the base, and the whole space for the greatest element. -/
def DiagramLattice.carrier : DiagramLattice Γ → Set E
  | ofFace G => G.1
  | base => ⋃₀ Γ.cells
  | top => univ

@[simp] theorem DiagramLattice.carrier_ofFace (G : Γ.FacePoset) : (ofFace G).carrier = G.1 := rfl

@[simp] theorem DiagramLattice.carrier_base : (base : DiagramLattice Γ).carrier = ⋃₀ Γ.cells := rfl

/-- **The cells and the underlying polytope of a diagram realize the facets of its face
lattice.** -/
theorem IsDiagram.facetsRealize_carrier [FiniteDimensional ℝ E] (h : Γ.IsDiagram d) (hd : 1 ≤ d) :
    FacetsRealize (DiagramLattice.carrier (Γ := Γ)) := by
  intro x hx
  cases x with
  | ofFace G =>
    refine ⟨?_, iicOfFaceIso G, fun y => ?_⟩
    · rcases G.2 with hG | hG
      · rw [carrier_ofFace, hG]
        exact isPolytope_empty
      · exact Γ.isPolytope hG
    · obtain ⟨y, hy⟩ := y
      cases y with
      | ofFace H => rfl
      | base => exact (hy : False).elim
      | top => exact (hy : False).elim
  | base =>
    obtain ⟨e, he⟩ := h.nonempty_iicBaseIso hd
    refine ⟨h.isPolytope, e, fun y => ?_⟩
    obtain ⟨y, hy⟩ := y
    cases y with
    | ofFace H => exact he H hy
    | base =>
      have h1 : e ⟨base, hy⟩ = ⊤ := by
        rw [← e.map_top]
        rfl
      exact congrArg Subtype.val h1
    | top => exact (hy : False).elim
  | top => exact (hx.1 rfl).elim

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

open GeometricPolyhedralComplex

/-- The point `(x₀, x₁, t)` for a pair `(t, x)`. -/
noncomputable def replaceLast : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.2 0, p.2 1, p.1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' a p := by ext i; fin_cases i <;> simp

/-- The pair `(x₂, (x₀, x₁, 0))` for a point `x`. -/
noncomputable def splitLast : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 2, !₂[x 0, x 1, 0])
  map_add' p q := by ext i <;> [skip; fin_cases i] <;> simp
  map_smul' a p := by ext i <;> [skip; fin_cases i] <;> simp

/-- The prism `[-1, 1] × square` is affinely isomorphic to the regular cube. -/
theorem affinelyIsomorphic_prism_regularCube :
    AffinelyIsomorphic (Icc (-1 : ℝ) 1 ×ˢ pyramidSquare) regularCube := by
  have hI : Icc (-1 : ℝ) 1 = convexHull ℝ {-1, 1} := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  rw [hI, pyramidSquare, latticeHull, ← convexHull_prod, regularCube, latticeHull]
  -- the vertices
  have hsq : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (squarePyramidCoords i).2.2 = 0 ∧
      ∃ a b : Fin 8, regularCubeCoords a = ((squarePyramidCoords i).1,
        (squarePyramidCoords i).2.1, -1) ∧ regularCubeCoords b = ((squarePyramidCoords i).1,
          (squarePyramidCoords i).2.1, 1) := by decide +kernel
  have hcube : ∀ a : Fin 8, ∃ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      squarePyramidCoords i = ((regularCubeCoords a).1, (regularCubeCoords a).2.1, 0) ∧
      ((regularCubeCoords a).2.2 = -1 ∨ (regularCubeCoords a).2.2 = 1) := by decide +kernel
  refine affinelyIsomorphic_convexHull_of_invOn replaceLast.toAffineMap splitLast.toAffineMap
    ?_ ?_ ?_ ?_
  · rintro ⟨t, _⟩ ⟨ht, i, hi, rfl⟩
    obtain ⟨-, a, b, ha, hb⟩ := hsq i hi
    rcases ht with ht | ht
    · refine ⟨a, by simp, ?_⟩
      ext k
      fin_cases k <;> simp_all [replaceLast]
    · refine ⟨b, by simp, ?_⟩
      ext k
      fin_cases k <;> simp_all [replaceLast]
  · rintro _ ⟨a, -, rfl⟩
    obtain ⟨i, hi, h1, h2⟩ := hcube a
    refine ⟨?_, i, hi, ?_⟩
    · have h3 : (splitLast.toAffineMap (latticePoint regularCubeCoords a)).1 =
          (regularCubeCoords a).2.2 := rfl
      rw [h3]
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp
    · ext k
      fin_cases k <;> simp [splitLast, h1]
  · rintro ⟨t, _⟩ ⟨-, i, hi, rfl⟩
    have h1 := (hsq i hi).1
    refine Prod.ext rfl ?_
    ext k
    fin_cases k <;> simp [splitLast, replaceLast, h1]
  · intro x _
    ext k
    fin_cases k <;> simp [splitLast, replaceLast]

/-- **The cubical facet `[-1, 1] × square` of the prism over a square pyramid and the skew cube are
combinatorially equivalent.** -/
theorem nonempty_orderIso_cube_skewCube :
    Nonempty (FaceLattice squarePyramidPrismCube.1 ≃o FaceLattice skewCube) := by
  obtain ⟨e⟩ := affinelyIsomorphic_prism_regularCube.nonempty_orderIso
    ((isPolytope_prod isPolytope_interval (isPolytope_latticeHull _)).convex)
  obtain ⟨e'⟩ := nonempty_orderIso_regularCube_skewCube
  exact ⟨e.trans e'⟩

/-- **The prism over a square pyramid has a Schlegel diagram in space** that is based on the cubical
facet. -/
theorem exists_isSchlegel_squarePyramidPrism :
    ∃ Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)), Γ.IsSchlegel ∧ Γ.IsDiagram 3 ∧
      ∃ φ : DiagramLattice Γ ≃o FaceLattice squarePyramidPrism,
        φ DiagramLattice.base = squarePyramidPrismCube := by
  obtain ⟨Γ, h1, h2, φ, hφ⟩ := exists_isSchlegel_of_isFacet (E := EuclideanSpace ℝ (Fin 3))
    isPolytope_squarePyramidPrism isFacet_squarePyramidPrismCube
    (by rw [affineDim_squarePyramidPrism, finrank_euclideanSpace_fin])
  rw [affineDim_squarePyramidPrism] at h2
  have h3 : affineDim (⋃₀ Γ.cells) = 3 := by omega
  have h4 := h1.isDiagram
  rw [h3] at h4
  exact ⟨Γ, h1, h4, φ, Subtype.ext hφ⟩

end TopComb.Polytopes
