module

public import TopComb.Polytope.RainbowFacets
public import TopComb.Combinatorics.Pseudomanifold.RainbowDegree

/-!
# Rainbow facets and the edges of a simplicial polytope

Let `P` be a simplicial polytope whose affine span has dimension `d = n + 1 ≥ 2`, `T` a finite
triangulation of `P`, and `c` a Sperner coloring of `T`: every vertex of `T` gets the color of a
vertex of each face of `P` containing it. If every vertex of `P` lies on at least `δ` edges of
`P`, the rainbow facets of `T` have at least `f₀(P) + ⌈δ / d⌉ - d - 1` pairwise distinct color sets
(`ncard_extremePoints_add_le_rainbowColorSets`). This refines the bound `f₀(P) - d` of De Loera,
Peterson and Su and is due to F. Meunier, *Sperner labellings: a combinatorial approach*,
J. Combin. Theory Ser. A 113 (2006). It is the case `B = ∂P` of
`TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets`.
-/

@[expose] public section

noncomputable section

open Set TopComb.Pseudomanifold PreAbstractSimplicialComplex

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The vertices of the boundary complex of a polytope of positive dimension are its extreme
points. -/
theorem singleton_mem_boundaryComplex {P : Set E} (hP : Convex.IsPolytope P)
    (hd : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) {x : E} :
    {x} ∈ boundaryComplex P ↔ x ∈ P.extremePoints ℝ := by
  constructor
  · exact fun h => h.2.1 (by simp)
  · intro hx
    refine ⟨Finset.singleton_nonempty x, by simpa using hx, {x}, ?_, ?_, by simp⟩
    · exact (hP.isFace_iff_convex_and_isExtreme).mpr
        ⟨convex_singleton x, isExtreme_singleton.mpr hx⟩
    · intro h
      rw [← h, vectorSpan_singleton, finrank_bot] at hd
      omega

/-- **Meunier's lower bound for simplicial polytopes.** Let `P` be a simplicial polytope whose
affine span has dimension `n + 1 ≥ 2`, `T` a finite triangulation of `P` and `c` a Sperner coloring
of `T`. If every vertex of `P` lies on at least `δ` edges of `P`, the rainbow facets of `T` have at
least `f₀(P) + ⌈δ / (n + 1)⌉ - (n + 2)` pairwise distinct color sets
(F. Meunier, *Sperner labellings: a combinatorial approach*, J. Combin. Theory Ser. A 113
(2006)). -/
theorem ncard_extremePoints_add_le_rainbowColorSets [DecidableEq E] {P : Set E}
    {T : Geometry.SimplicialComplex ℝ E} {n : ℕ} (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hfin : T.faces.Finite) (hspace : T.space = P) (hn : 1 ≤ n)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) {c : E → E}
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ) {δ : ℕ}
    (hδ : ∀ v ∈ P.extremePoints ℝ, δ ≤ degree (boundaryComplex P) v) :
    (P.extremePoints ℝ).ncard + δ ⌈/⌉ (n + 1) ≤
      (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard + (n + 2) := by
  have hB := isClosedPseudomanifold_boundaryComplex hP hsimp (by omega) hd
  rw [Nat.add_sub_cancel] at hB
  have hvert : ∀ x : E, {x} ∈ boundaryComplex P ↔ x ∈ P.extremePoints ℝ := fun x =>
    singleton_mem_boundaryComplex hP (by omega)
  have hPne : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  obtain ⟨x, hx⟩ : (P.extremePoints ℝ).Nonempty := by
    rw [hP.convexHull_extremePoints] at hPne
    exact convexHull_nonempty_iff.mp hPne
  have h := numVertices_add_le_rainbowColorSets hn
    (isWeakPseudomanifold_of_space hP hfin hspace hd) hfin hB ⟨{x}, (hvert x).mpr hx⟩
    (isCarriedSubdivision_boundaryComplex hP hsimp hfin hspace hd)
    (isSpernerColoringWrt_of_faces hP hfin hspace hd hc)
    (fun v hv => (hvert _).mpr (hc v hv P (Convex.isFace_self P)
      (hspace ▸ T.subset_space hv (Finset.mem_coe.mpr (Finset.mem_singleton_self v)))))
    (δ := δ) (fun v hv => hδ v ((hvert v).mp hv))
  have hset : {x | ({x} : Finset E) ∈ boundaryComplex P} = P.extremePoints ℝ := Set.ext hvert
  rwa [hset] at h

end TopComb.Polytope
