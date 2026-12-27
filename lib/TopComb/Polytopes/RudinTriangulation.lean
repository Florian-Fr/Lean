module

public import TopComb.Polytopes.ConvexRudinCoordinates
public import TopComb.Polytopes.RudinCoordinates
public import TopComb.Polytopes.ShellableSubdivisions

/-!
# Triangulations of polytopes that are not shellable

Rudin's ball with 14 vertices and 41 tetrahedra is realized with straight simplices in
three-dimensional space in two ways, by integral coordinates.

* `TopComb.Polytopes.rudinTriangulation`: **a triangulation of a tetrahedron that is not shellable**
  (`TopComb.Polytopes.not_isShellable_rudinTriangulation`). All vertices lie on the boundary of the
  tetrahedron (`TopComb.Polytopes.vertices_rudinTriangulation_subset_frontier`).
* `TopComb.Polytopes.exists_triangulation_isSimplex_not_isShellable`: every three-dimensional
  simplex has such a triangulation.
* `TopComb.Polytopes.convexRudinTriangulation`: **a triangulation of a three-dimensional polytope
  that is not shellable and has no other vertices than those of the polytope**
  (`TopComb.Polytopes.not_isShellable_convexRudinTriangulation`,
  `TopComb.Polytopes.vertices_convexRudinTriangulation`).

Regular subdivisions are shellable, so these triangulations are not regular.

## References

* M. E. Rudin, *An unshellable triangulation of a tetrahedron*, Bull. Amer. Math. Soc. 64 (1958),
  90–91.
* G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.8 and the notes to Lecture 8.
-/

@[expose] public section

open Set Convex TopComb.StrictImplications TopComb.CellShelling
open TauCeti.PreAbstractSimplicialComplex (maskFace mem_maskFace mem_ofMasks)

namespace TopComb.GeometricPolyhedralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex F}

/-- Combinatorially equivalent complexes have the same number of cells of each dimension. -/
theorem CombinatoriallyEquivalent.ncard_cells_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Γ.CombinatoriallyEquivalent Δ) (k : ℕ) :
    {C ∈ Γ.cells | affineDim C = k}.ncard = {C ∈ Δ.cells | affineDim C = k}.ncard := by
  obtain ⟨e⟩ := combinatoriallyEquivalent_iff.1 h
  refine Set.ncard_congr (fun C hC => (e ⟨C, hC.1⟩).1) (fun C hC => ⟨(e _).2, ?_⟩)
    (fun C D hC hD he => ?_) fun D hD => ⟨(e.symm ⟨D, hD.1⟩).1, ⟨(e.symm _).2, ?_⟩, ?_⟩
  · exact (affineDim_orderIso e ⟨C, hC.1⟩).trans hC.2
  · exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · exact (affineDim_orderIso e.symm ⟨D, hD.1⟩).trans hD.2
  · simp

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {c : Fin 15 → ℤ × ℤ × ℤ}

/-! ### Realizations of the ball -/

/-- The sets of vertices of the tetrahedra of Rudin's ball, given by masks. -/
abbrev rudinVertexSet (s : Fin rudinMasks.length) : Finset (Fin 15) :=
  maskFace 15 (rudinMasks.get s)

theorem injective_rudinVertexSet : Function.Injective rudinVertexSet := by
  have h1 : ∀ g ∈ rudinMasks, g < 2 ^ 15 := by decide +kernel
  have h2 : rudinMasks.Nodup := by decide +kernel
  exact fun s t h => h2.injective_get
    (maskFace_injOn (h1 _ (List.get_mem _ s)) (h1 _ (List.get_mem _ t)) h)

/-- The indices of the vertices are `1, …, 14`. -/
theorem exists_mem_rudinVertexSet {i : Fin 15} : (∃ s, i ∈ rudinVertexSet s) ↔ i ≠ 0 := by
  have h : ∀ i : Fin 15, (∃ g ∈ rudinMasks, g.testBit i = true) ↔ i ≠ 0 := by decide +kernel
  rw [← h]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, List.get_mem _ s, mem_maskFace.1 hs⟩
  · rintro ⟨g, hg, hi⟩
    obtain ⟨s, rfl⟩ := List.get_of_mem hg
    exact ⟨s, mem_maskFace.2 hi⟩

theorem biUnion_rudinVertexSet : Finset.univ.biUnion rudinVertexSet = {0}ᶜ := by
  ext i
  rw [Finset.mem_biUnion, Finset.mem_compl, Finset.mem_singleton, ← ne_eq,
    ← exists_mem_rudinVertexSet]
  simp only [Finset.mem_univ, true_and]

theorem mem_rudinBall_iff_masks (U : Finset (Fin 15)) :
    U ∈ rudinBall ↔ U.Nonempty ∧ ∃ s, U ⊆ rudinVertexSet s := by
  rw [rudinBall_eq_ofMasks, mem_ofMasks]
  refine and_congr_right fun _ => ⟨fun ⟨g, hg, hU⟩ => ?_, fun ⟨s, hU⟩ =>
    ⟨_, List.get_mem _ s, hU⟩⟩
  obtain ⟨s, rfl⟩ := List.get_of_mem hg
  exact ⟨s, hU⟩

theorem rudinBall_ne_bot : rudinBall ≠ ⊥ := fun h => by
  have h1 : rudinTetrahedra 0 ∈ rudinBall :=
    mem_rudinBall.2 ⟨by decide, 0, Finset.Subset.rfl⟩
  rw [h] at h1
  exact h1.elim

/-- Rudin's ball is not shellable in the nonpure sense either. -/
theorem not_isNonpureShellable_rudinBall : ¬ IsNonpureShellable rudinBall := fun h =>
  not_isShellable_rudinBall
    (isShellable_iff_isNonpureShellable.2 ⟨h, isCombinatorialBall_rudinBall.isPure⟩)

/-- **No realization of Rudin's ball with straight simplices is shellable.** -/
theorem IsLatticeTriangulation.not_isShellable_of_rudin
    (h : IsLatticeTriangulation c rudinVertexSet) :
    ¬ IsShellable (univ : Set (latticeTriangulation h).FacePoset) := by
  rw [h.isShellable_iff mem_rudinBall_iff_masks rudinBall_ne_bot]
  exact not_isNonpureShellable_rudinBall

theorem IsLatticeTriangulation.ncard_vertices_of_rudin
    (h : IsLatticeTriangulation c rudinVertexSet) :
    (latticeTriangulation h).vertices.ncard = 14 := by
  have h1 : {i : Fin 15 | ∃ s, i ∈ rudinVertexSet s} = (({0}ᶜ : Finset (Fin 15)) : Set _) := by
    ext i
    rw [mem_ofPred_eq, exists_mem_rudinVertexSet]
    simp
  rw [h.ncard_vertices, h1, Set.ncard_coe_finset]
  rfl

/-! ### The triangulation of a tetrahedron -/

theorem isLatticeTriangulation_rudinPoint : IsLatticeTriangulation rudinPoint rudinVertexSet :=
  isLatticeTriangulation_of_check checkTriangulation_rudinPoint

/-- **Rudin's triangulation of a tetrahedron**: the complex of the 41 tetrahedra with the vertices
`rudinPoint 1, …, rudinPoint 14` and of their faces. -/
noncomputable def rudinTriangulation : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)) :=
  latticeTriangulation isLatticeTriangulation_rudinPoint

/-- The tetrahedron with the vertices `(9, 0, -9)`, `(0, 9, 9)`, `(-9, 0, -9)`, `(0, -9, 9)`. -/
noncomputable def rudinTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull rudinPoint {3, 4, 5, 6}

theorem affineDim_rudinTetrahedron : affineDim rudinTetrahedron = 3 := by
  have h : IsFacetTriple rudinPoint {3, 4, 5, 6} 3 4 5 := by decide +kernel
  exact (h.affineDim_eq (by decide) (by decide) (by decide)).1

theorem isSimplex_rudinTetrahedron : IsSimplex rudinTetrahedron :=
  isSimplex_latticeHull affineDim_rudinTetrahedron Finset.card_le_four

/-- **The 41 tetrahedra subdivide the large tetrahedron.** -/
theorem sUnion_cells_rudinTriangulation : ⋃₀ rudinTriangulation.cells = rudinTetrahedron := by
  have : NeZero rudinMasks.length := ⟨by decide⟩
  rw [rudinTriangulation, isLatticeTriangulation_rudinPoint.sUnion_cells, biUnion_rudinVertexSet]
  refine Subset.antisymm ?_ (latticeHull_mono (by decide))
  refine latticeHull_subset (isPolytope_latticeHull _).convex fun l _ => ?_
  refine (mem_latticeHull_iff affineDim_rudinTetrahedron).2 fun i hi j hj k hk h => ?_
  rw [planeMap_latticePoint]
  have key : ∀ i ∈ ({3, 4, 5, 6} : Finset (Fin 15)), ∀ j ∈ ({3, 4, 5, 6} : Finset (Fin 15)),
      ∀ k ∈ ({3, 4, 5, 6} : Finset (Fin 15)), IsFacetTriple rudinPoint {3, 4, 5, 6} i j k →
        ∀ l, 0 ≤ tripleDet rudinPoint i j k l := by decide +kernel
  exact_mod_cast key i hi j hj k hk h l

theorem finite_cells_rudinTriangulation : rudinTriangulation.cells.Finite :=
  isLatticeTriangulation_rudinPoint.finite_cells

/-- All cells are simplices. -/
theorem isSimplex_of_mem_rudinTriangulation {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : F ∈ rudinTriangulation.cells) : IsSimplex F :=
  isLatticeTriangulation_rudinPoint.isSimplex_of_mem hF

theorem ncard_vertices_rudinTriangulation : rudinTriangulation.vertices.ncard = 14 :=
  isLatticeTriangulation_rudinPoint.ncard_vertices_of_rudin

theorem ncard_tetrahedra_rudinTriangulation :
    {F ∈ rudinTriangulation.cells | affineDim F = 3}.ncard = 41 :=
  isLatticeTriangulation_rudinPoint.ncard_cells injective_rudinVertexSet

/-- **All vertices lie on the boundary** of the large tetrahedron. -/
theorem vertices_rudinTriangulation_subset_frontier :
    rudinTriangulation.vertices ⊆ frontier rudinTetrahedron := by
  have : NeZero rudinMasks.length := ⟨by decide⟩
  have h1 : rudinTetrahedron = latticeHull rudinPoint {0}ᶜ := by
    rw [← sUnion_cells_rudinTriangulation, rudinTriangulation,
      isLatticeTriangulation_rudinPoint.sUnion_cells, biUnion_rudinVertexSet]
  have key : ∀ i ∈ ({0}ᶜ : Finset (Fin 15)), ∃ p ∈ rudinPlanes.take 4,
      (∀ k ∈ ({0}ᶜ : Finset (Fin 15)), 0 ≤ latticeValue rudinPoint p.coeff k) ∧
        (∃ j ∈ ({0}ᶜ : Finset (Fin 15)), 0 < latticeValue rudinPoint p.coeff j) ∧
          latticeValue rudinPoint p.coeff i = 0 := by decide +kernel
  rw [rudinTriangulation, isLatticeTriangulation_rudinPoint.vertices_eq]
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i ∈ ({0}ᶜ : Finset (Fin 15)) := by simpa using exists_mem_rudinVertexSet.1 hi
  obtain ⟨p, -, h0, ⟨j, hj, hj'⟩, hp⟩ := key i hi'
  rw [h1]
  exact (latticePoint_mem_frontier (h1 ▸ affineDim_rudinTetrahedron) p.coeff h0 hj hj' hi' hp).1

/-- **Rudin's triangulation realizes the ball** `TopComb.StrictImplications.rudinBall`: the face
posets are isomorphic. -/
theorem nonempty_facePosetIso_rudinTriangulation :
    Nonempty (LexShelling.FaceOrEmpty rudinBall ≃o rudinTriangulation.FacePoset) :=
  ⟨isLatticeTriangulation_rudinPoint.facePosetIso mem_rudinBall_iff_masks⟩

/-- **Rudin's triangulation of a tetrahedron is not shellable** (M. E. Rudin; G. M. Ziegler,
*Lectures on Polytopes*, Theorem 8.8). -/
theorem not_isShellable_rudinTriangulation :
    ¬ IsShellable (univ : Set rudinTriangulation.FacePoset) :=
  isLatticeTriangulation_rudinPoint.not_isShellable_of_rudin

/-- Rudin's triangulation is not a regular subdivision of the tetrahedron. -/
theorem not_isRegular_rudinTriangulation : ¬ rudinTriangulation.IsRegular := fun h =>
  not_isShellable_rudinTriangulation h.isShellable

/-- **Every three-dimensional simplex has a triangulation that is not shellable** (M. E. Rudin;
G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.8), namely an affine image of Rudin's
triangulation. -/
theorem exists_triangulation_isSimplex_not_isShellable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : IsSimplex P)
    (hd : affineDim P = 3) :
    ∃ Γ : GeometricPolyhedralComplex E, rudinTriangulation.AffinelyIsomorphic Γ ∧
      Γ.cells.Finite ∧ ⋃₀ Γ.cells = P ∧ (∀ F ∈ Γ.cells, IsSimplex F) ∧
      Γ.vertices ⊆ intrinsicFrontier ℝ P ∧
      ¬ IsShellable (univ : Set Γ.FacePoset) ∧ ¬ Γ.IsRegular := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have hne' : rudinTetrahedron.Nonempty := latticeHull_nonempty ⟨3, by decide⟩
  obtain ⟨f, hf⟩ := isSimplex_rudinTetrahedron.affinelyIsomorphic hP (by
    rw [faceRank_of_nonempty hne, faceRank_of_nonempty hne', hd, affineDim_rudinTetrahedron])
  have hinj : InjOn f (⋃₀ rudinTriangulation.cells) :=
    sUnion_cells_rudinTriangulation.symm ▸ hf.injOn
  have haff := GeometricPolyhedralComplex.isCellwiseAffine_affineMap rudinTriangulation f
  have hpres := haff.preservesFaces hinj
  have hiso : rudinTriangulation.AffinelyIsomorphic (rudinTriangulation.map f hpres) :=
    ⟨f, haff, GeometricPolyhedralComplex.bijOn_cells_map hpres⟩
  have hsh : ¬ IsShellable (univ : Set (rudinTriangulation.map f hpres).FacePoset) := fun h =>
    not_isShellable_rudinTriangulation (hiso.combinatoriallyEquivalent.isShellable_iff.2 h)
  refine ⟨_, hiso, GeometricPolyhedralComplex.finite_cells_map hpres
    finite_cells_rudinTriangulation, ?_, ?_, ?_, hsh, fun h => hsh h.isShellable⟩
  · rw [GeometricPolyhedralComplex.sUnion_cells_map, sUnion_cells_rudinTriangulation, hf.image_eq]
  · rintro _ ⟨F, hF, rfl⟩
    have h1 := isSimplex_of_mem_rudinTriangulation hF
    have h2 : AffinelyIsomorphic F (f '' F) :=
      affinelyIsomorphic_image (hinj.mono (subset_sUnion_of_mem hF))
    exact (isSimplex_iff_of_orderIso h1.isPolytope (h2.isPolytope h1.isPolytope)
      (h2.nonempty_orderIso h1.isPolytope.convex).some).1 h1
  · intro x hx
    obtain ⟨F, hF, hFx⟩ := GeometricPolyhedralComplex.mem_vertices_iff.1 hx
    have hFx' : f '' F = {x} := hFx
    obtain ⟨y, hy⟩ := rudinTriangulation.nonempty hF
    obtain rfl : f y = x := hFx'.subset (mem_image_of_mem f hy)
    have hsub : F ⊆ rudinTetrahedron :=
      sUnion_cells_rudinTriangulation ▸ subset_sUnion_of_mem hF
    obtain rfl : F = {y} := by
      refine (Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 hy))
      exact hf.injOn (hsub hz) (hsub hy) (hFx'.subset (mem_image_of_mem f hz))
    have h1 := vertices_rudinTriangulation_subset_frontier
      (GeometricPolyhedralComplex.mem_vertices_iff.2 hF)
    rw [frontier_eq_sUnion_facets isSimplex_rudinTetrahedron.isPolytope
      (interior_nonempty_of_affineDim affineDim_rudinTetrahedron)] at h1
    obtain ⟨G, hG, hyG⟩ := h1
    have hconv := isSimplex_rudinTetrahedron.isPolytope.convex
    have hinj' := injOn_affineSpan_of_convex hconv hf.injOn
    have hG' : IsFace P (f '' G) :=
      hf.image_eq ▸ (isFace_image_iff_of_injOn hinj' hG.1.subset).2 hG.1
    have hdim : affineDim (f '' G) = affineDim G :=
      affineDim_image_of_injOn (hinj'.mono (affineSpan_mono ℝ hG.1.subset))
    have h2 := hG.2.2.2
    rw [affineDim_rudinTetrahedron] at h2
    rw [intrinsicFrontier_eq_sUnion_facets hP.isPolytope]
    refine ⟨f '' G, ⟨hG', ⟨_, mem_image_of_mem f hyG⟩, fun he => ?_, by omega⟩,
      mem_image_of_mem f hyG⟩
    rw [he] at hdim
    omega

/-! ### Convex position -/

theorem isLatticeTriangulation_convexRudinPoint :
    IsLatticeTriangulation convexRudinPoint rudinVertexSet :=
  isLatticeTriangulation_of_check checkTriangulation_convexRudinPoint

/-- **Rudin's ball in convex position**: the complex of the 41 tetrahedra with the vertices
`convexRudinPoint 1, …, convexRudinPoint 14` and of their faces. -/
noncomputable def convexRudinTriangulation :
    GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)) :=
  latticeTriangulation isLatticeTriangulation_convexRudinPoint

/-- The convex hull of the 14 points `convexRudinPoint 1, …, convexRudinPoint 14`. -/
noncomputable def convexRudinPolytope : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull convexRudinPoint {0}ᶜ

theorem isPolytope_convexRudinPolytope : IsPolytope convexRudinPolytope := isPolytope_latticeHull _

/-- The 41 tetrahedra subdivide the polytope. -/
theorem sUnion_cells_convexRudinTriangulation :
    ⋃₀ convexRudinTriangulation.cells = convexRudinPolytope := by
  have : NeZero rudinMasks.length := ⟨by decide⟩
  rw [convexRudinTriangulation, isLatticeTriangulation_convexRudinPoint.sUnion_cells,
    biUnion_rudinVertexSet, convexRudinPolytope]

theorem affineDim_convexRudinPolytope : affineDim convexRudinPolytope = 3 := by
  have : NeZero rudinMasks.length := ⟨by decide⟩
  rw [convexRudinPolytope, ← biUnion_rudinVertexSet]
  exact isLatticeTriangulation_convexRudinPoint.affineDim_hull

/-- **The triangulation has no other vertices than those of the polytope.** -/
theorem vertices_convexRudinTriangulation :
    convexRudinTriangulation.vertices = convexRudinPolytope.extremePoints ℝ := by
  rw [convexRudinTriangulation, isLatticeTriangulation_convexRudinPoint.vertices_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    have hi' := exists_mem_rudinVertexSet.1 hi
    have h1 : IsFace convexRudinPolytope (latticeHull convexRudinPoint {i}) := by
      refine isFace_latticeHull (convexRudinSupport i) (fun j hj => ?_) fun j => ?_
      · exact (convexRudinSupport_spec i j hi' (by simpa using hj)).1
      · rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨by simpa using hi', (convexRudinSupport_spec j j hi' hi').2.2 rfl⟩
        · rintro ⟨hj, hj'⟩
          exact (convexRudinSupport_spec i j hi' (by simpa using hj)).2.1 hj'
    rw [latticeHull, Finset.coe_singleton, image_singleton, convexHull_singleton] at h1
    exact (isFace_singleton_iff isPolytope_convexRudinPolytope).1 h1
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨i, exists_mem_rudinVertexSet.2 (by simpa using hi), rfl⟩

theorem finite_cells_convexRudinTriangulation : convexRudinTriangulation.cells.Finite :=
  isLatticeTriangulation_convexRudinPoint.finite_cells

theorem isSimplex_of_mem_convexRudinTriangulation {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : F ∈ convexRudinTriangulation.cells) : IsSimplex F :=
  isLatticeTriangulation_convexRudinPoint.isSimplex_of_mem hF

theorem ncard_vertices_convexRudinTriangulation : convexRudinTriangulation.vertices.ncard = 14 :=
  isLatticeTriangulation_convexRudinPoint.ncard_vertices_of_rudin

theorem ncard_tetrahedra_convexRudinTriangulation :
    {F ∈ convexRudinTriangulation.cells | affineDim F = 3}.ncard = 41 :=
  isLatticeTriangulation_convexRudinPoint.ncard_cells injective_rudinVertexSet

/-- The two realizations of Rudin's ball are combinatorially equivalent. -/
theorem combinatoriallyEquivalent_convexRudinTriangulation :
    rudinTriangulation.CombinatoriallyEquivalent convexRudinTriangulation :=
  ⟨(isLatticeTriangulation_rudinPoint.facePosetIso mem_rudinBall_iff_masks).symm.trans
    (isLatticeTriangulation_convexRudinPoint.facePosetIso mem_rudinBall_iff_masks)⟩

/-- **A triangulation of a three-dimensional polytope without additional vertices that is not
shellable** (G. M. Ziegler, *Lectures on Polytopes*, notes to Lecture 8). -/
theorem not_isShellable_convexRudinTriangulation :
    ¬ IsShellable (univ : Set convexRudinTriangulation.FacePoset) :=
  isLatticeTriangulation_convexRudinPoint.not_isShellable_of_rudin

/-- Rudin's ball in convex position is not a regular subdivision of the polytope. -/
theorem not_isRegular_convexRudinTriangulation : ¬ convexRudinTriangulation.IsRegular := fun h =>
  not_isShellable_convexRudinTriangulation h.isShellable

end TopComb.Polytopes
