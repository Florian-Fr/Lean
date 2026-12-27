module

public import TopComb.Polytopes.SkewCubes
public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.FaceDictionary

/-!
# The prism over a square pyramid and the shapes of its cubical facet

Let `Q = [-1, 1] × (square pyramid)`, a polytope of dimension four with the facet
`[-1, 1] × square`, a cube.

* `TopComb.Polytopes.squarePyramidPrism`: the polytope `Q`; `squarePyramidPrismLine`: the five edges
  `[-1, 1] × v`, where `v` is the apex or a vertex of the square.
* `TopComb.Polytopes.FacetsRealize s`: a map `s` from a lattice to sets that identifies the interval
  below each coatom with the face lattice of a polytope. Examples are the faces of a polytope and
  the cells of a diagram (`facetsRealize_faceLattice`, `IsDiagram.facetsRealize_carrier`).
* `TopComb.Polytopes.FacetsRealize.isPencil`: **in every polytope, and in every diagram, with the
  face lattice of `Q` the lines of the five edges that correspond to `[-1, 1] × v` form a pencil**:
  they have a common point or are parallel.
* `TopComb.Polytopes.FacetsRealize.not_affinelyIsomorphic_skewCube`: **no facet of such a polytope,
  and neither a cell nor the base of such a diagram, is affinely isomorphic to the skew cube**
  (`TopComb.Polytopes.skewCube`), although the skew cube is combinatorially a cube. So the shape of
  a facet of a polytope of dimension four cannot be prescribed.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.11.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

/-! ### The polytope -/

/-- The vertices of a square, in cyclic order, and an apex above its center. -/
def squarePyramidCoords : Fin 5 → ℤ × ℤ × ℤ :=
  ![(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0), (0, 0, 1)]

/-- The square pyramid. -/
noncomputable def squarePyramid : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull squarePyramidCoords Finset.univ

/-- The square, the base of the square pyramid. -/
noncomputable def pyramidSquare : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull squarePyramidCoords {0, 1, 2, 3}

/-- The triangle over the edge of the square between the vertices `i` and `i + 1`. -/
noncomputable def pyramidTriangle (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull squarePyramidCoords {i.castSucc, (i + 1).castSucc, 4}

/-- The facets of the square pyramid as sets of indices. -/
def squarePyramidFacets : Finset (Finset (Fin 5)) :=
  insert {0, 1, 2, 3} (Finset.univ.image fun i : Fin 4 => {i.castSucc, (i + 1).castSucc, 4})

theorem isFacetList_squarePyramid :
    IsFacetList squarePyramidCoords Finset.univ squarePyramidFacets := by
  decide +kernel

theorem isPolytope_squarePyramid : IsPolytope squarePyramid := isPolytope_latticeHull _

theorem affineDim_squarePyramid : affineDim squarePyramid = 3 :=
  isFacetList_squarePyramid.affineDim_eq

theorem isFacet_squarePyramid_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    IsFacet squarePyramid F ↔ F = pyramidSquare ∨ ∃ i, F = pyramidTriangle i := by
  rw [squarePyramid, isFacetList_squarePyramid.isFacet_iff]
  simp [squarePyramidFacets, pyramidSquare, pyramidTriangle]

/-- The vertices of the square pyramid: `none` is the apex. -/
noncomputable def pyramidVertex (i : Option (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  latticePoint squarePyramidCoords (i.elim 4 Fin.castSucc)

theorem pyramidVertex_injective : Function.Injective pyramidVertex := by
  refine (latticePoint_injective _ (by decide +kernel)).comp ?_
  decide +kernel

/-- Supporting functions of the vertices. -/
def pyramidVertexSupport : Fin 5 → ℤ × ℤ × ℤ × ℤ :=
  ![(-1, -1, 0, 2), (1, -1, 0, 2), (1, 1, 0, 2), (-1, 1, 0, 2), (0, 0, -1, 1)]

theorem isFace_pyramidVertex (i : Option (Fin 4)) : IsFace squarePyramid {pyramidVertex i} :=
  have h : ∀ i : Fin 5, ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      0 ≤ latticeValue squarePyramidCoords (pyramidVertexSupport i) j := by decide +kernel
  have h' : ∀ i j : Fin 5, j ∈ ({i} : Finset (Fin 5)) ↔
      j ∈ (Finset.univ : Finset (Fin 5)) ∧
        latticeValue squarePyramidCoords (pyramidVertexSupport i) j = 0 := by decide +kernel
  isFace_singleton_latticePoint _ (h _) (h' _)

/-- The edge from the apex to a vertex of the square. -/
theorem isFace_segment_apex (i : Fin 4) :
    IsFace squarePyramid (segment ℝ (pyramidVertex none) (pyramidVertex (some i))) := by
  have h : ∀ i : Fin 4, ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ latticeValue squarePyramidCoords
      (pyramidVertexSupport i.castSucc + (0, 0, -2, 0)) j := by decide +kernel
  have h' : ∀ i : Fin 4, ∀ j : Fin 5, j ∈ ({4, i.castSucc} : Finset (Fin 5)) ↔
      j ∈ (Finset.univ : Finset (Fin 5)) ∧ latticeValue squarePyramidCoords
        (pyramidVertexSupport i.castSucc + (0, 0, -2, 0)) j = 0 := by decide +kernel
  have h1 := isFace_latticeHull _ (h i) (h' i)
  rwa [latticeHull_pair] at h1

/-- Supporting functions of the edges of the square. -/
def pyramidEdgeSupport : Fin 4 → ℤ × ℤ × ℤ × ℤ :=
  ![(0, -1, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (-1, 0, 0, 1)]

/-- The edge of the square between the vertices `i` and `i + 1`. -/
noncomputable def pyramidEdge (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  segment ℝ (pyramidVertex (some i)) (pyramidVertex (some (i + 1)))

theorem pyramidEdge_eq (i : Fin 4) :
    pyramidEdge i = latticeHull squarePyramidCoords {i.castSucc, (i + 1).castSucc} :=
  (latticeHull_pair _ _).symm

theorem isFace_pyramidEdge (i : Fin 4) : IsFace pyramidSquare (pyramidEdge i) := by
  have h : ∀ i : Fin 4, ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      0 ≤ latticeValue squarePyramidCoords (pyramidEdgeSupport i) j := by decide +kernel
  have h' : ∀ i : Fin 4, ∀ j : Fin 5, j ∈ ({i.castSucc, (i + 1).castSucc} : Finset (Fin 5)) ↔
      j ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧
        latticeValue squarePyramidCoords (pyramidEdgeSupport i) j = 0 := by
    decide +kernel
  rw [pyramidEdge_eq]
  exact isFace_latticeHull _ (h i) (h' i)

/-- Opposite edges of the square are disjoint. -/
theorem disjoint_pyramidEdge (i : Fin 4) : Disjoint (pyramidEdge i) (pyramidEdge (i + 2)) := by
  have h : ∀ i : Fin 4, ∀ j ∈ ({i.castSucc, (i + 1).castSucc} : Finset (Fin 5)),
      0 ≤ latticeValue squarePyramidCoords (-pyramidEdgeSupport i) j := by decide +kernel
  have h' : ∀ i : Fin 4, ∀ j ∈ ({(i + 2).castSucc, (i + 2 + 1).castSucc} : Finset (Fin 5)),
      0 ≤ latticeValue squarePyramidCoords (pyramidEdgeSupport i + (0, 0, 0, -1)) j := by
    decide +kernel
  rw [disjoint_left]
  intro x hx hx'
  rw [pyramidEdge_eq] at hx hx'
  have h1 := value_nonneg_of_mem _ (h i) hx
  have h2 := value_nonneg_of_mem _ (h' i) hx'
  simp only [spaceAffineMap_apply, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Int.cast_add, Int.cast_neg, Int.cast_zero, Int.cast_one] at h1 h2
  linarith

/-- **The prism over a square pyramid**, a polytope of dimension four. -/
noncomputable def squarePyramidPrism : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  Icc (-1) 1 ×ˢ squarePyramid

theorem isPolytope_interval : IsPolytope (Icc (-1 : ℝ) 1) := by
  rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
  exact ⟨{-1, 1}, by simp⟩

theorem interval_nonempty : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.2 (by norm_num)

theorem affineDim_interval : affineDim (Icc (-1 : ℝ) 1) = 1 := by
  rw [← segment_eq_Icc (by norm_num), affineDim_segment (by norm_num)]

theorem isPolytope_squarePyramidPrism : IsPolytope squarePyramidPrism :=
  isPolytope_prod isPolytope_interval isPolytope_squarePyramid

theorem squarePyramid_nonempty : squarePyramid.Nonempty :=
  (singleton_nonempty _).mono (isFace_pyramidVertex none).subset

theorem affineDim_squarePyramidPrism : affineDim squarePyramidPrism = 4 := by
  rw [squarePyramidPrism, affineDim_prod interval_nonempty squarePyramid_nonempty,
    affineDim_interval, affineDim_squarePyramid]

/-- The face `[-1, 1] × F` of the prism, for a face `F` of the pyramid. -/
noncomputable def squarePyramidPrismFace {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsFace squarePyramid F) : FaceLattice squarePyramidPrism :=
  ⟨Icc (-1) 1 ×ˢ F, isFace_prod (isFace_self _) hF⟩

/-- **The five edges `[-1, 1] × v`** of the prism, for the apex `v` (`none`) and the vertices `v` of
the square in cyclic order. -/
noncomputable def squarePyramidPrismLine (i : Option (Fin 4)) : FaceLattice squarePyramidPrism :=
  squarePyramidPrismFace (isFace_pyramidVertex i)

theorem isFacet_pyramidSquare : IsFacet squarePyramid pyramidSquare :=
  isFacet_squarePyramid_iff.2 (.inl rfl)

/-- An edge of the square is a face of the pyramid. -/
theorem isFace_pyramidEdge' (i : Fin 4) : IsFace squarePyramid (pyramidEdge i) :=
  isFacet_pyramidSquare.1.trans isPolytope_squarePyramid (isFace_pyramidEdge i)

theorem affineDim_pyramidSquare : affineDim pyramidSquare = 2 := by
  have := isFacet_pyramidSquare.2.2.2
  rw [affineDim_squarePyramid] at this
  omega

theorem affineDim_pyramidEdge (i : Fin 4) : affineDim (pyramidEdge i) = 1 :=
  affineDim_segment fun h => by
    have h1 : ∀ i : Fin 4, some i ≠ some (i + 1) := by decide
    exact h1 i (pyramidVertex_injective h)

theorem isFacet_pyramidEdge (i : Fin 4) : IsFacet pyramidSquare (pyramidEdge i) :=
  ⟨isFace_pyramidEdge i, ⟨_, left_mem_segment ℝ _ _⟩, fun h => by
    have := affineDim_pyramidEdge i
    rw [h, affineDim_pyramidSquare] at this
    omega, by rw [affineDim_pyramidEdge, affineDim_pyramidSquare]⟩

theorem isFacet_pyramidTriangle (i : Fin 4) : IsFacet squarePyramid (pyramidTriangle i) :=
  isFacet_squarePyramid_iff.2 (.inr ⟨i, rfl⟩)

/-- **The cubical facet** `[-1, 1] × square` of the prism. -/
noncomputable def squarePyramidPrismCube : FaceLattice squarePyramidPrism :=
  squarePyramidPrismFace isFacet_pyramidSquare.1

theorem isFacet_squarePyramidPrismFace {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsFacet squarePyramid F) :
    IsFacet squarePyramidPrism (squarePyramidPrismFace hF.1).1 :=
  (isFacet_prod_iff isPolytope_interval isPolytope_squarePyramid interval_nonempty
    squarePyramid_nonempty).2 (.inr ⟨F, hF, rfl⟩)

theorem isFacet_squarePyramidPrismCube : IsFacet squarePyramidPrism squarePyramidPrismCube.1 :=
  isFacet_squarePyramidPrismFace isFacet_pyramidSquare

theorem ncard_extremePoints_interval : ((Icc (-1 : ℝ) 1).extremePoints ℝ).ncard ≤ 2 := by
  rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
  exact (ncard_le_ncard extremePoints_convexHull_subset (by simp)).trans
    ((ncard_insert_le _ _).trans (by rw [ncard_singleton]))

/-- The cubical facet is the only facet with eight vertices. -/
theorem eq_squarePyramidPrismCube {K : FaceLattice squarePyramidPrism}
    (hK : IsFacet squarePyramidPrism K.1) (h8 : (K.1.extremePoints ℝ).ncard = 8) :
    K = squarePyramidPrismCube := by
  rcases (isFacet_prod_iff isPolytope_interval isPolytope_squarePyramid interval_nonempty
    squarePyramid_nonempty).1 hK with ⟨H, hH, hKH⟩ | ⟨H, hH, hKH⟩
  · exfalso
    have h1 : affineDim H = 0 := by
      have := hH.2.2.2
      rw [affineDim_interval] at this
      omega
    obtain ⟨x, rfl⟩ := exists_eq_singleton_of_affineDim_eq_zero hH.2.1 h1
    have h2 : (squarePyramid.extremePoints ℝ).ncard ≤ 5 := ncard_extremePoints_latticeHull_le
    rw [hKH, ncard_extremePoints_prod, extremePoints_singleton, ncard_singleton] at h8
    omega
  · rcases isFacet_squarePyramid_iff.1 hH with rfl | ⟨i, rfl⟩
    · exact Subtype.ext hKH
    · exfalso
      have h2 : ((pyramidTriangle i).extremePoints ℝ).ncard ≤ 3 :=
        ncard_extremePoints_latticeHull_le.trans Finset.card_le_three
      rw [hKH, ncard_extremePoints_prod] at h8
      have := Nat.mul_le_mul ncard_extremePoints_interval h2
      omega

theorem pyramidEdge_ne_succ (i : Fin 4) : pyramidEdge i ≠ pyramidEdge (i + 1) := by
  intro h
  have h1 : pyramidVertex (some i) ∈ pyramidEdge (i + 1) := h ▸ left_mem_segment ℝ _ _
  have h2 : ∀ i : Fin 4, i + 3 + 2 = i + 1 ∧ i + 3 + 1 = i := by decide
  have h3 := disjoint_pyramidEdge (i + 3)
  rw [(h2 i).1] at h3
  refine (disjoint_left.1 h3 (?_ : pyramidVertex (some i) ∈ _) h1).elim
  have h4 : pyramidVertex (some (i + 3 + 1)) ∈ pyramidEdge (i + 3) := right_mem_segment ℝ _ _
  rwa [(h2 i).2] at h4

theorem isFace_pyramidVertex_square (i : Fin 4) :
    IsFace pyramidSquare {pyramidVertex (some i)} := by
  refine isFace_of_subset (isFace_pyramidVertex _) isFacet_pyramidSquare.1
    (singleton_subset_iff.2 (latticePoint_mem ?_))
  revert i
  decide

/-- For every isomorphism from the face lattice of `[-1, 1] × square` to the face lattice of the
skew cube the lines of the images of the four edges `[-1, 1] × v` do not form a pencil. -/
theorem not_isPencil_of_orderIso_skewCube
    (ψ' : FaceLattice (Icc (-1 : ℝ) 1 ×ˢ pyramidSquare) ≃o FaceLattice skewCube) :
    ¬ IsPencil fun i => affineSpan ℝ (prismFace ψ' (isFace_pyramidVertex_square i)) := by
  have hSq : IsPolytope pyramidSquare := isPolytope_latticeHull _
  have hB : ∀ i, IsFacet skewCube (prismFace ψ' (isFace_pyramidEdge i)) := fun i =>
    isFacet_prismFace isPolytope_skewCube isPolytope_interval interval_nonempty hSq ψ'
      (isFacet_pyramidEdge i)
  have hne' : ∀ i j : Fin 4, pyramidEdge i ≠ pyramidEdge j →
      prismFace ψ' (isFace_pyramidEdge i) ≠ prismFace ψ' (isFace_pyramidEdge j) := fun i j h h' =>
    h (Subset.antisymm ((prismFace_subset_iff ψ' interval_nonempty _ _).1 h'.subset)
      ((prismFace_subset_iff ψ' interval_nonempty _ _).1 h'.symm.subset))
  have hsub : ∀ i, prismFace ψ' (isFace_pyramidVertex_square i) ⊆
      prismFace ψ' (isFace_pyramidEdge i) := fun i =>
    (prismFace_subset_iff ψ' interval_nonempty _ _).2
      (singleton_subset_iff.2 (left_mem_segment ℝ _ _))
  have hdim : affineDim (prismFace ψ' (isFace_pyramidVertex_square 0)) ≠ 0 := by
    rw [(affineDim_prismFace isPolytope_skewCube isPolytope_interval interval_nonempty
      affineDim_interval hSq ψ' (isFace_pyramidVertex_square 0) (singleton_nonempty _)).2]
    exact Nat.succ_ne_zero _
  exact not_isPencil_skewCube hB (hne' 0 1 (pyramidEdge_ne_succ 0))
    (hne' 1 2 (pyramidEdge_ne_succ 1)) (disjoint_prismFace ψ' _ _ (disjoint_pyramidEdge 0))
    (disjoint_prismFace ψ' _ _ (disjoint_pyramidEdge 1)) hsub hdim

/-! ### Realizations of the facets of a lattice -/

section Realization

variable {X : Type*} [PartialOrder X] [OrderTop X] {E V : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A map `s` from a lattice to sets realizes the facets** if for every coatom `x` the set `s x`
is a polytope and `s` identifies the elements below `x` with the faces of `s x`. -/
def FacetsRealize (s : X → Set E) : Prop :=
  ∀ x, IsCoatom x → IsPolytope (s x) ∧
    ∃ e : Set.Iic x ≃o FaceLattice (s x), ∀ y, (e y).1 = s y.1

/-- The faces of a polytope realize the facets of its face lattice. -/
theorem facetsRealize_faceLattice [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) :
    FacetsRealize fun F : FaceLattice P => F.1 :=
  fun F _ => ⟨hP.of_isFace F.2, iicFaceOrderIso hP F, fun _ => rfl⟩

variable [FiniteDimensional ℝ V] {s : X → Set E}

/-- The face lattice of the realization of a facet, for an isomorphism to the face lattice of a
polytope. -/
theorem FacetsRealize.exists_orderIso (hs : FacetsRealize s) {P : Set V} (hP : IsPolytope P)
    (φ : X ≃o FaceLattice P) {K : FaceLattice P} (hK : IsCoatom K) :
    IsPolytope (s (φ.symm K)) ∧ ∃ ψ : FaceLattice K.1 ≃o FaceLattice (s (φ.symm K)),
      ∀ (F : FaceLattice P) (hF : IsFace K.1 F.1), (ψ ⟨F.1, hF⟩).1 = s (φ.symm F) := by
  obtain ⟨h1, e, he⟩ := hs (φ.symm K) ((φ.symm.isCoatom_iff K).2 hK)
  exact ⟨h1, (iicFaceOrderIso hP K).symm.trans ((orderIsoIic φ.symm K).trans e), fun F hF => he _⟩

variable [FiniteDimensional ℝ E]

/-- **The five lines form a pencil.** Let `φ` be an isomorphism from a lattice to the face lattice
of the prism over a square pyramid, and let `s` realize the facets. The affine hulls of the sets
that correspond to the edges `[-1, 1] × v` have a common point or are parallel. -/
theorem FacetsRealize.isPencil (hs : FacetsRealize s) (φ : X ≃o FaceLattice squarePyramidPrism) :
    IsPencil fun i => affineSpan ℝ (s (φ.symm (squarePyramidPrismLine i))) := by
  have hd : 1 ≤ affineDim squarePyramidPrism := by rw [affineDim_squarePyramidPrism]; norm_num
  let L : Option (Fin 4) → AffineSubspace ℝ E := fun i =>
    affineSpan ℝ (s (φ.symm (squarePyramidPrismLine i)))
  have key : ∀ i : Fin 4, ((L none : Set E).Nonempty ∧ (L (some i) : Set E).Nonempty) ∧
      (∀ p, p ∈ L none → p ∈ L (some i) → p ∈ L (some (i + 1))) ∧
      ((L none).direction = (L (some i)).direction →
        (L none).direction = (L (some (i + 1))).direction) ∧
      ((∃ p, p ∈ L none ∧ p ∈ L (some i)) ∨ (L none).direction = (L (some i)).direction) := by
    intro i
    have hT := isFacet_pyramidTriangle i
    obtain ⟨h1, ψ, hψ⟩ := hs.exists_orderIso isPolytope_squarePyramidPrism φ
      ((isCoatom_iff_isFacet isPolytope_squarePyramidPrism hd).2
        (isFacet_squarePyramidPrismFace hT))
    have hTP : IsPolytope (pyramidTriangle i) := isPolytope_latticeHull _
    have hmem : ∀ j ∈ ({i.castSucc, (i + 1).castSucc, 4} : Finset (Fin 5)),
        latticePoint squarePyramidCoords j ∈ pyramidTriangle i := fun j hj => latticePoint_mem hj
    have h4 : pyramidVertex none ∈ pyramidTriangle i := hmem _ (by simp)
    have hi : pyramidVertex (some i) ∈ pyramidTriangle i := hmem _ (by simp)
    have hi' : pyramidVertex (some (i + 1)) ∈ pyramidTriangle i := hmem _ (by simp)
    have hv : ∀ {j}, pyramidVertex j ∈ pyramidTriangle i →
        IsFace (pyramidTriangle i) {pyramidVertex j} := fun {j} hj =>
      isFace_of_subset (isFace_pyramidVertex j) hT.1 (singleton_subset_iff.2 hj)
    have he : ∀ {j k}, pyramidVertex j ∈ pyramidTriangle i → pyramidVertex k ∈ pyramidTriangle i →
        IsFace squarePyramid (segment ℝ (pyramidVertex j) (pyramidVertex k)) →
        IsFace (pyramidTriangle i) (segment ℝ (pyramidVertex j) (pyramidVertex k)) :=
      fun hj hk h => isFace_of_subset h hT.1 (hTP.convex.segment_subset hj hk)
    have hline : ∀ {j} (hj : pyramidVertex j ∈ pyramidTriangle i),
        prismFace ψ (hv hj) = s (φ.symm (squarePyramidPrismLine j)) := fun {j} hj =>
      hψ (squarePyramidPrismLine j) _
    have hne : ∀ {j k}, j ≠ k → pyramidVertex j ≠ pyramidVertex k := fun h h' =>
      h (pyramidVertex_injective h')
    have h5 := mem_and_direction_of_prism h1 isPolytope_interval interval_nonempty
      affineDim_interval hTP ψ (hv h4) (hv hi) (hv hi') (he h4 hi (isFace_segment_apex i))
      (he h4 hi' (isFace_segment_apex (i + 1))) (he hi hi' (isFace_pyramidEdge' i))
      (hne (by simp)) (hne (by simp)) (hne (by simp))
    have h6 := fun {j} (hj : pyramidVertex j ∈ pyramidTriangle i) =>
      (affineDim_prismFace h1 isPolytope_interval interval_nonempty affineDim_interval hTP ψ
        (hv hj) (singleton_nonempty _)).1
    have h7 := h6 h4
    have h8 := h6 hi
    rw [hline h4] at h7
    rw [hline hi] at h8
    rw [hline h4, hline hi, hline hi'] at h5
    exact ⟨⟨(affineSpan_nonempty ℝ).2 h7, (affineSpan_nonempty ℝ).2 h8⟩, h5⟩
  have h := isPencil_of_fan (M := L none) (L := fun i => L (some i)) (key 0).1.1
    (fun i => (key i).1.2) (fun i => (key i).2.1) (fun i => (key i).2.2.1) (key 0).2.2.2
  have h1 : (fun i : Option (Fin 4) => i.elim (L none) fun i => L (some i)) = L := by
    funext i
    cases i <;> rfl
  rwa [h1] at h

/-- **The skew cube is not a facet.** Let `s` realize the facets of a lattice that is isomorphic to
the face lattice of the prism over a square pyramid. The skew cube is not affinely isomorphic to the
set of any coatom. -/
theorem FacetsRealize.not_affinelyIsomorphic_skewCube (hs : FacetsRealize s)
    (φ : X ≃o FaceLattice squarePyramidPrism) {x : X} (hx : IsCoatom x) :
    ¬ AffinelyIsomorphic skewCube (s x) := by
  rintro ⟨f, hf⟩
  have hd : 1 ≤ affineDim squarePyramidPrism := by rw [affineDim_squarePyramidPrism]; norm_num
  have hinj : InjOn f (affineSpan ℝ skewCube) :=
    injOn_affineSpan_of_convex isPolytope_skewCube.convex hf.injOn
  have htop : affineSpan ℝ skewCube = ⊤ := by
    have hne : skewCube.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have h1 := affineDim_skewCube
      rw [h, affineDim_empty] at h1
      omega
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne)]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← affineDim_eq_finrank_direction_affineSpan, affineDim_skewCube, finrank_euclideanSpace_fin]
  have hfi : Function.Injective f := by
    rw [htop, AffineSubspace.top_coe] at hinj
    exact injOn_univ.1 hinj
  let g : FaceLattice skewCube ≃o FaceLattice (s x) :=
    (imageFaceOrderIso hinj).trans (FaceLattice.congr hf.image_eq)
  have hg : ∀ F, (g F).1 = f '' F.1 := fun F => rfl
  have hK : IsCoatom (φ x) := (φ.isCoatom_iff x).2 hx
  have hKF := (isCoatom_iff_isFacet isPolytope_squarePyramidPrism hd).1 hK
  obtain ⟨h1, ψ, hψ⟩ := hs.exists_orderIso isPolytope_squarePyramidPrism φ hK
  have hKcube : φ x = squarePyramidPrismCube := by
    refine eq_squarePyramidPrismCube hKF ?_
    rw [← faceCount_zero_eq (isPolytope_squarePyramidPrism.of_isFace hKF.1),
      faceCount_eq_of_orderIso (isPolytope_squarePyramidPrism.of_isFace hKF.1) h1 ψ,
      φ.symm_apply_apply, ← faceCount_eq_of_orderIso isPolytope_skewCube
        (φ.symm_apply_apply x ▸ h1) g, faceCount_zero_eq isPolytope_skewCube,
      ncard_extremePoints_skewCube]
  obtain rfl : x = φ.symm squarePyramidPrismCube := by rw [← hKcube, φ.symm_apply_apply]
  obtain ⟨h2, ψ, hψ⟩ := hs.exists_orderIso isPolytope_squarePyramidPrism φ
    ((isCoatom_iff_isFacet isPolytope_squarePyramidPrism hd).2 isFacet_squarePyramidPrismCube)
  -- the isomorphism from the face lattice of the cubical facet to that of the skew cube
  let ψ' : FaceLattice (Icc (-1 : ℝ) 1 ×ˢ pyramidSquare) ≃o FaceLattice skewCube :=
    ψ.trans g.symm
  refine not_isPencil_of_orderIso_skewCube ψ' (IsPencil.of_map hfi ?_)
  have h3 : (fun i => (affineSpan ℝ (prismFace ψ' (isFace_pyramidVertex_square i))).map f) =
      fun i : Fin 4 => affineSpan ℝ (s (φ.symm (squarePyramidPrismLine (some i)))) := by
    funext i
    have h4 : f '' prismFace ψ' (isFace_pyramidVertex_square i) =
        s (φ.symm (squarePyramidPrismLine (some i))) := by
      refine Eq.trans ?_ (hψ (squarePyramidPrismLine (some i))
        (isFace_prod (isFace_self _) (isFace_pyramidVertex_square i)))
      exact congrArg Subtype.val (g.apply_symm_apply _)
    rw [AffineSubspace.map_span, h4]
  rw [h3]
  exact (hs.isPencil φ).imp (fun ⟨p, hp⟩ => ⟨p, fun i => hp (some i)⟩)
    fun h i j => h (some i) (some j)

end Realization

end TopComb.Polytopes
