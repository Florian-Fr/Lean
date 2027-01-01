module

public import TopComb.HomologicalConnectivity.ConvexTriangulations
public import TopComb.HomologicalConnectivity.FreeFaces

/-!
# Geometric triangulations of spheres

Let `T` be a finite geometric simplicial complex whose space is homeomorphic to the sphere of
dimension `d`.

* `TopComb.isGorensteinStar_toCx_of_space`: the complex `T`, on its set of vertices, is a homology
  sphere over every field;
* `TopComb.card_le_of_space_homeomorph_sphere`, `TopComb.exists_card_eq_of_space_homeomorph_sphere`:
  the faces have at most `d + 1` vertices, and every face lies in a face with `d + 1` vertices;
* `TopComb.isAcyclicBelow_of_free_facets_of_space`: the homology of the subcomplex of the faces
  without vertices in a set `B`, when the faces with `c` vertices in `B` have free facets. This is
  `TopComb.IsGorensteinStar.isAcyclicBelow_of_free_facets` for geometric complexes.

These statements are used for the triangulation of the join `(∂P)^{*r}` of the boundary of a
simplicial ball in Section 6 of arXiv:2609.12483.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Geometry.SimplicialComplex ℝ E}
  {d : ℕ}

/-- **Geometric triangulations of spheres are homology spheres**, as complexes on their vertices. -/
theorem isGorensteinStar_toCx_of_space (k : Type*) [Field k] (hT : T.faces.Finite)
    (e : T.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    [Finite {a : E // ({a} : Finset E) ∈ T.toPreAbstractSimplicialComplex}]
    [DecidableEq {a : E // ({a} : Finset E) ∈ T.toPreAbstractSimplicialComplex}] :
    IsGorensteinStar k (PreCx.toCx T.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      d := by
  classical
  obtain ⟨e₀⟩ := SimplicialPolytopes.nonempty_poly_homeomorph_space T hT
  exact LocalHomology.isGorensteinStar_of_homeomorph_sphere
    ((Nerve.relabelHomeomorph _ (Function.Embedding.subtype _)).trans
      ((Nerve.congrHomeomorph (PreCx.toCx_map T.toPreAbstractSimplicialComplex)).trans
        (e₀.trans e)))

theorem finite_toCx_vertices (hT : T.faces.Finite) :
    Finite {a : E // ({a} : Finset E) ∈ T.toPreAbstractSimplicialComplex} :=
  (hT.preimage Finset.singleton_injective.injOn).to_subtype

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every face is the image of a face of the complex on the vertices. -/
theorem exists_map_eq_of_mem_faces {K : PreAbstractSimplicialComplex E} {s : Finset E}
    (hs : s ∈ K) : ∃ t ∈ PreCx.toCx K, t.map (Function.Embedding.subtype _) = s := by
  classical
  rw [← PreCx.toCx_map K, mem_map_iff] at hs
  obtain ⟨t, ht, hts⟩ := hs
  exact ⟨t, ht, (map_eq_image _ _).trans hts⟩

/-- The faces of a triangulated sphere of dimension `d` have at most `d + 1` vertices. -/
theorem card_le_of_space_homeomorph_sphere (hT : T.faces.Finite)
    (e : T.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {s : Finset E}
    (hs : s ∈ T.faces) : s.card ≤ d + 1 := by
  classical
  have := finite_toCx_vertices hT
  obtain ⟨t, ht, rfl⟩ := exists_map_eq_of_mem_faces (K := T.toPreAbstractSimplicialComplex) hs
  rw [card_map]
  exact (isGorensteinStar_toCx_of_space ℚ hT e).1 t ht

/-- **Triangulated spheres are pure**: every face of a triangulated sphere of dimension `d` lies in
a face with `d + 1` vertices. -/
theorem exists_card_eq_of_space_homeomorph_sphere (hT : T.faces.Finite)
    (e : T.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {s : Finset E}
    (hs : s ∈ T.faces) : ∃ t ∈ T.faces, s ⊆ t ∧ t.card = d + 1 := by
  classical
  have := finite_toCx_vertices hT
  obtain ⟨t, ht, rfl⟩ := exists_map_eq_of_mem_faces (K := T.toPreAbstractSimplicialComplex) hs
  obtain ⟨u, hu, htu, hc⟩ := isPure_iff.1 (isGorensteinStar_toCx_of_space ℚ hT e).isPure t ht
  exact ⟨u.map (Function.Embedding.subtype _), hu, map_subset_map.2 htu, (card_map _).trans hc⟩

/-- **Removal of vertices from a triangulated sphere, with free facets.** Let the space of `T` be
homeomorphic to the sphere of dimension `n`, let `B` be a set of points and `c ≥ 2` a number such
that the faces of `T` with all vertices in `B` have at most `c` vertices. Suppose that every face
`τ` with `c` vertices in `B` has a vertex `v` such that `τ` is the only face with `c` vertices in
`B` that contains `τ ∖ {v}`. Then the reduced homology of the subcomplex of the faces without
vertices in `B` vanishes in the degrees at most `n - c`. -/
theorem isAcyclicBelow_of_free_facets_of_space {k : Type} [Field k] {n c : ℕ} (hT : T.faces.Finite)
    (e : T.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {B : Set E} (hc : 2 ≤ c)
    (hcard : ∀ τ ∈ T.faces, (τ : Set E) ⊆ B → τ.card ≤ c)
    (hfree : ∀ τ ∈ T.faces, (τ : Set E) ⊆ B → τ.card = c → ∃ v ∈ τ, ∀ τ' ∈ T.faces,
      (τ' : Set E) ⊆ B → τ'.card = c → (∀ x ∈ τ, x ≠ v → x ∈ τ') → τ' = τ)
    {L : PreAbstractSimplicialComplex E}
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ T.faces ∧ Disjoint (τ : Set E) B) : IsAcyclicBelow k L (n + 2 - c) := by
  classical
  have := finite_toCx_vertices hT
  set K := T.toPreAbstractSimplicialComplex with hK
  have hG := isGorensteinStar_toCx_of_space k hT e
  let j : {a : E // ({a} : Finset E) ∈ K} ↪ E := Function.Embedding.subtype _
  have hsub : ∀ τ : Finset {a : E // ({a} : Finset E) ∈ K},
      (τ : Set {a : E // ({a} : Finset E) ∈ K}) ⊆ j ⁻¹' B ↔ ((τ.map j : Finset E) : Set E) ⊆ B :=
    fun τ => by rw [coe_map, Set.image_subset_iff]
  let L' : PreAbstractSimplicialComplex {a : E // ({a} : Finset E) ∈ K} :=
    { faces := {τ | τ.map j ∈ L}
      isRelLowerSet_faces := fun τ hτ => ⟨map_nonempty.1 (L.isRelLowerSet_faces hτ).1,
        fun σ hσ hne => (L.isRelLowerSet_faces hτ).2 (map_subset_map.2 hσ) hne.map⟩ }
  have h1 : IsAcyclicBelow k L' (n + 2 - c) := by
    refine hG.isAcyclicBelow_of_free_facets (W := j ⁻¹' B) hc (fun τ hτ hτB => ?_)
      (fun τ hτ hτB hτc => ?_) fun τ => ?_
    · rw [← card_map j]
      exact hcard _ hτ ((hsub τ).1 hτB)
    · obtain ⟨v, hv, h2⟩ := hfree _ hτ ((hsub τ).1 hτB) ((card_map j).trans hτc)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
      refine ⟨w, hw, fun τ' hτ' hτB' hτc' hle => map_injective j
        (h2 _ hτ' ((hsub τ').1 hτB') ((card_map j).trans hτc') fun x hx hxw => ?_)⟩
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact mem_map_of_mem j (hle (mem_erase.2 ⟨fun h => hxw (h ▸ rfl), hy⟩))
    · change τ.map j ∈ L ↔ τ.map j ∈ T.faces ∧ _
      rw [hL, coe_map, Set.disjoint_image_left]
  have h2 : L'.map j = L := by
    refine SetLike.ext fun τ => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rw [← map_eq_image]
      exact hσ
    · intro hτ
      obtain ⟨σ, hσ, rfl⟩ := exists_map_eq_of_mem_faces (K := K) ((hL τ).1 hτ).1
      exact ⟨σ, hτ, (map_eq_image _ _).symm⟩
  rw [← h2]
  exact (isAcyclicBelow_map_iff j.injective).2 h1

end TopComb
