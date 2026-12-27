module

public import TopComb.Polytopes.ComplexConstructions
public import TopComb.Polytopes.CellwiseAffineMaps
public import TopComb.Polytopes.SubdivisionComplexes
public import TopComb.Convex.VPolyhedron

/-!
# Lecture 5: polytopal complexes

G. M. Ziegler, *Lectures on Polytopes*, Section 5.1, pp. 127–129.

A polytopal complex is a `TopComb.GeometricPolyhedralComplex`; its cells are the nonempty polytopes
of the complex, and the empty polytope is added in the face poset
`TopComb.GeometricPolyhedralComplex.FacePoset`. Finiteness of the set of cells is a hypothesis where
it is used. The complexes `C(P)` and `C(∂P)` are `TopComb.Polytopes.faceComplex` and
`TopComb.Polytopes.properFaceComplex`.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.Subdivisions

namespace LecturesOnPolytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Polytopal complexes** (Definition 5.1, p. 127). A finite set `C` of bounded polyhedra
satisfies the conditions (i) `∅ ∈ C`, (ii) the faces of the members of `C` belong to `C`, (iii) the
intersection of two members of `C` is a face of both, if and only if it consists of the empty set
and the cells of a finite geometric polyhedral complex. -/
theorem definition_5_1 (C : Set (Set E)) :
    (C.Finite ∧ (∀ P ∈ C, TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P) ∧ ∅ ∈ C ∧
      (∀ P ∈ C, ∀ G, IsFace P G → G ∈ C) ∧
      ∀ P ∈ C, ∀ Q ∈ C, IsFace P (P ∩ Q) ∧ IsFace Q (P ∩ Q)) ↔
    ∃ Γ : GeometricPolyhedralComplex E, Γ.cells.Finite ∧ C = insert ∅ Γ.cells := by
  constructor
  · rintro ⟨hfin, hP, h0, hF, hI⟩
    refine ⟨⟨C \ {∅}, fun h => nonempty_iff_ne_empty.2 h.2,
      fun h => isPolytope_iff_isConvexPolyhedron_and_isBounded.2 (hP _ h.1),
      fun h hG hne => ⟨hF _ h.1 _ hG, hne.ne_empty⟩, fun h h' => (hI _ h.1 _ h'.1).1⟩,
      hfin.sdiff, ?_⟩
    change C = insert ∅ (C \ {∅})
    rw [insert_sdiff_singleton, insert_eq_of_mem h0]
  · rintro ⟨Γ, hfin, rfl⟩
    refine ⟨hfin.insert _, fun P hP => isPolytope_iff_isConvexPolyhedron_and_isBounded.1
      (GeometricPolyhedralComplex.FacePoset.isPolytope ⟨P, hP⟩), mem_insert _ _,
      fun P hP G hG => GeometricPolyhedralComplex.FacePoset.mem_of_isFace ⟨P, hP⟩ hG,
      fun P hP Q hQ => ⟨GeometricPolyhedralComplex.FacePoset.isFace_inter ⟨P, hP⟩ ⟨Q, hQ⟩, ?_⟩⟩
    rw [inter_comm]
    exact GeometricPolyhedralComplex.FacePoset.isFace_inter ⟨Q, hQ⟩ ⟨P, hP⟩

variable {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex F}

/-- **The dimension** (Definition 5.1, p. 127) of a complex with at least one nonempty cell is the
largest dimension of a cell. -/
theorem definition_5_1_dim (h : Γ.cells.Nonempty) :
    (∃ P ∈ Γ.cells, affineDim P = Γ.dim) ∧ ∀ P ∈ Γ.cells, affineDim P ≤ Γ.dim :=
  ⟨Γ.exists_affineDim_eq_dim h, fun _ => GeometricPolyhedralComplex.affineDim_le_dim⟩

omit [FiniteDimensional ℝ E] in
/-- **The face poset is a finite meet-semilattice** (p. 128): the empty polytope is the least
element, and the meet of two cells is their intersection. -/
theorem page_128_meet (hfin : Γ.cells.Finite) : Finite Γ.FacePoset ∧
    ((⊥ : Γ.FacePoset) : Set E) = ∅ ∧ ∀ G H : Γ.FacePoset, (G ⊓ H).1 = G.1 ∩ H.1 :=
  ⟨GeometricPolyhedralComplex.FacePoset.finite hfin, rfl, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **The face poset with an additional maximal element is a lattice** (p. 128); all joins and meets
exist. -/
theorem page_128_lattice (S : Set (WithTop Γ.FacePoset)) :
    (∃ x, IsLUB S x) ∧ ∃ x, IsGLB S x := by
  obtain ⟨x, hx⟩ := GeometricPolyhedralComplex.FacePoset.exists_isLUB (lowerBounds S)
  exact ⟨GeometricPolyhedralComplex.FacePoset.exists_isLUB S, x, isLUB_lowerBounds.1 hx⟩

/-- **The rank function determines the dimension** (p. 128): `dim G = r(G) - 1` for a nonempty cell.
The rank `grade ℕ G` is the rank function of the face poset, that is, it is zero at the empty
polytope and increases by one along covering relations. -/
theorem page_128_rank (G : Γ.FacePoset) (hG : G ≠ ⊥) :
    affineDim G.1 + 1 = grade ℕ G ∧ grade ℕ (⊥ : Γ.FacePoset) = 0 ∧
      ∀ A B : Γ.FacePoset, A ⋖ B → grade ℕ B = grade ℕ A + 1 := by
  refine ⟨?_, ?_, fun A B h => ?_⟩
  · rw [GeometricPolyhedralComplex.FacePoset.grade_eq, faceRank_of_nonempty
      (GeometricPolyhedralComplex.FacePoset.nonempty_iff.2
        (GeometricPolyhedralComplex.FacePoset.ne_bot_iff.1 hG))]
  · rw [GeometricPolyhedralComplex.FacePoset.grade_eq]
    exact faceRank_eq_zero_iff.2 rfl
  · exact GeometricPolyhedralComplex.FacePoset.faceRank_covBy h

/-- **The face poset has a greatest element only for the complex of all faces of one polytope**
(p. 128). -/
theorem page_128_greatest :
    (∃ G : Γ.FacePoset, IsTop G) ↔ ∃ (P : Set E) (hP : IsPolytope P), Γ = faceComplex hP :=
  GeometricPolyhedralComplex.exists_isTop_facePoset_iff

/-- **Combinatorial equivalence** (p. 128) of two complexes is the existence of an isomorphism of
the face posets. It is equivalent to an isomorphism of the posets of the nonempty cells, and it
preserves dimensions. -/
theorem page_128_combinatorially_equivalent :
    (Γ.CombinatoriallyEquivalent Δ ↔ Nonempty (Γ.FacePoset ≃o Δ.FacePoset)) ∧
      (Γ.CombinatoriallyEquivalent Δ ↔ Nonempty (Γ.cells ≃o Δ.cells)) ∧
      ∀ (e : Γ.cells ≃o Δ.cells) (P : Γ.cells), affineDim (e P).1 = affineDim P.1 :=
  ⟨Iff.rfl, GeometricPolyhedralComplex.combinatoriallyEquivalent_iff,
    GeometricPolyhedralComplex.affineDim_orderIso⟩

/-- **The two descriptions of affine isomorphisms** (p. 128). Let `f` be affine on every cell of
`Γ`. The images of the cells define a bijection between `Γ` and `Δ` if and only if `f` is a
bijection of the underlying sets and maps every cell of `Γ` to a cell of `Δ`. -/
theorem page_128_affine_isomorphism {f : E → F}
    (hf : ∀ P ∈ Γ.cells, ∃ A : E →ᵃ[ℝ] F, EqOn f A P) :
    BijOn (f '' ·) Γ.cells Δ.cells ↔
      BijOn f (⋃₀ Γ.cells) (⋃₀ Δ.cells) ∧ ∀ P ∈ Γ.cells, f '' P ∈ Δ.cells :=
  GeometricPolyhedralComplex.IsCellwiseAffine.bijOn_cells_iff hf

/-- **Affinely isomorphic complexes are combinatorially equivalent** (p. 128). -/
theorem page_128_affinely_isomorphic (h : Γ.AffinelyIsomorphic Δ) :
    Γ.CombinatoriallyEquivalent Δ :=
  h.combinatoriallyEquivalent

omit [FiniteDimensional ℝ E] in
/-- **Subcomplexes** (p. 129): a set of cells is a complex if and only if it contains the nonempty
faces of its members. -/
theorem page_129_subcomplex {S : Set (Set E)} (hS : S ⊆ Γ.cells) :
    (∃ Δ : GeometricPolyhedralComplex E, Δ.cells = S) ↔
      ∀ P ∈ S, ∀ G, IsFace P G → G.Nonempty → G ∈ S :=
  GeometricPolyhedralComplex.exists_cells_eq_iff hS

/-- **The complex of a polytope** (Example 5.2(i), p. 129): the cells are the nonempty faces, the
underlying set is `P`, and the face poset is the face lattice. -/
theorem example_5_2_i {P : Set E} (hP : IsPolytope P) :
    (faceComplex hP).cells = {G | IsFace P G ∧ G.Nonempty} ∧ ⋃₀ (faceComplex hP).cells = P ∧
      ∃ e : (faceComplex hP).FacePoset ≃o FaceLattice P, ∀ G, (e G).1 = G.1 :=
  ⟨Set.ext fun _ => mem_cells_faceComplex hP, sUnion_cells_faceComplex hP, faceComplexOrderIso hP,
    fun _ => rfl⟩

/-- **The boundary complex** (Example 5.2(ii), p. 129): the subcomplex of the proper faces. The
underlying set is `P` without its relative interior, and the face poset is `L(P)` without `P`. -/
theorem example_5_2_ii {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (properFaceComplex hP).cells = {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P} ∧
      ⋃₀ (properFaceComplex hP).cells = P \ intrinsicInterior ℝ P ∧
      ∃ e : (properFaceComplex hP).FacePoset ≃o Iio (⊤ : FaceLattice P), ∀ G, (e G).1.1 = G.1 :=
  ⟨Set.ext fun _ => mem_cells_properFaceComplex hP, sUnion_cells_properFaceComplex hP,
    properFaceComplexOrderIso hP hne, fun _ => rfl⟩

/-- **Subdivisions of a polytope and subdivisions of point configurations** (Example 5.2(iii),
p. 129). The finite complexes with the underlying set `P = conv (a i)` whose vertices are among the
points `a i` are the complexes of the subdivisions of the configuration `a`, given by sets of
labels. -/
theorem example_5_2_iii {ι : Type*} [Fintype ι] (a : ι → E) (Γ : GeometricPolyhedralComplex E) :
    (⋃₀ Γ.cells = convexHull ℝ (range a) ∧ Γ.vertices ⊆ range a) ↔
      ∃ S : Subdivision a, S.toComplex = Γ := by
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨Subdivision.ofComplex Γ a hv h.symm.subset, Subdivision.toComplex_ofComplex⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S.sUnion_cells_toComplex, S.vertices_toComplex_subset⟩

/-- **Triangulations** (Example 5.2(iii), p. 129). For a complex whose vertices are the pairwise
different points `a i`, all cells are simplices if and only if the subdivision by sets of labels is
a triangulation. -/
theorem example_5_2_iii_triangulation {ι : Type*} [Fintype ι] {a : ι → E}
    (ha : Function.Injective a) (hv : Γ.vertices = range a)
    (hs : ⋃₀ Γ.cells = convexHull ℝ (range a)) :
    (Subdivision.ofComplex Γ a hv.subset hs.symm.subset).IsTriangulation ↔
      ∀ P ∈ Γ.cells, IsSimplex P :=
  Subdivision.isTriangulation_ofComplex_iff ha hv.symm.subset

omit [FiniteDimensional ℝ E] in
/-- **Subdivisions without additional vertices** (Example 5.2(iii), p. 129): the vertices of `P` are
vertices of every subdivision of `P`; hence there are no further vertices if and only if all
vertices of the complex are vertices of `P`. -/
theorem example_5_2_iii_vertices {P : Set E} (hΓ : ⋃₀ Γ.cells = P) :
    P.extremePoints ℝ ⊆ Γ.vertices ∧
      (Γ.vertices = P.extremePoints ℝ ↔ Γ.vertices ⊆ P.extremePoints ℝ) := by
  have h : P.extremePoints ℝ ⊆ Γ.vertices :=
    hΓ ▸ GeometricPolyhedralComplex.extremePoints_sUnion_subset
  exact ⟨h, fun h' => h'.subset, fun h' => h'.antisymm h⟩

end LecturesOnPolytopes
