module

public import TopComb.Polytopes.Facets
public import TopComb.Polytopes.Eulerian
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.VertexFacetIncidence
public import TopComb.Polytope.BoundaryBridge
public import TopComb.Convex.VertexFacetProduct
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

/-!
# The notions of a face of a polytope: a dictionary

The basic notion is `Convex.IsFace P F`: `F` is an exposed subset of `P`, and `∅` and `P` are faces.
The faces form the lattice `TopComb.Polytopes.FaceLattice P`, and `Convex.IsFacet P H` says that `H`
is a nonempty proper face of dimension `dim P - 1`. This file compares the other notions with these.

| notion | meaning | comparison |
|---|---|---|
| `PaperLib.polytopeFaces P` | nonempty faces | `polytopeFacesOrderIso` |
| `PaperLib.polytopeProperFaces P` | nonempty proper faces | `mem_polytopeProperFaces_iff_isFace` |
| `ProperFace P` | the poset of these | `iooEquivProperFace` |
| `TauCeti.IsPolyhedralFace P F` | nonempty faces | `isPolyhedralFace_iff` |
| `Convex.IsKFace P k F` | faces of dimension `k` | `isKFace_iff_faceRank`, `isKFace_iff_isFacet` |
| `Convex.faceCount P k` | the number of these | `faceCount_eq_ncard_isFacet`, `faceCount_zero_eq` |
| `TopComb.polytopeFacets P` | maximal proper faces | `polytopeFacets_eq` |
| `faceSystem P` | vertex sets of the nonempty faces | `faceVertexSets_eq_insert` |
| `Polytope.boundaryComplex P` | sets of vertices of a facet | `mem_boundaryComplex_iff_isFacet` |
| `Polytope.boundaryCx p` | sets of indices in a proper face | `mem_boundaryCx_iff_isFace` |
| `Polytope.IsExactFace p σ` | index sets of the proper faces | `isExactFace_iff_isFace` |

For a simplicial polytope the boundary complex is isomorphic to the poset of the proper nonempty
faces (`boundaryComplexOrderIso`), and the numbers of faces agree (`faceCount_boundaryComplex_eq` in
`TopComb/SimplicialPolytopes/UpperBoundTheorem.lean`).
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### Families of faces -/

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F : Set E}

theorem mem_polytopeFaces_iff_isFace :
    F ∈ PaperLib.polytopeFaces P ↔ IsFace P F ∧ F.Nonempty := Iff.rfl

theorem mem_polytopeProperFaces_iff_isFace :
    F ∈ PaperLib.polytopeProperFaces P ↔ IsFace P F ∧ F.Nonempty ∧ F ≠ P := Iff.rfl

/-- The nonempty faces are the elements of the face lattice above `∅`. -/
def polytopeFacesOrderIso (P : Set E) :
    Set.Ioi (⊥ : FaceLattice P) ≃o {F : Set E // F ∈ PaperLib.polytopeFaces P} where
  toFun F := ⟨F.1.1, F.1.2, FaceLattice.ne_bot_iff.1 (ne_of_gt F.2)⟩
  invFun F := ⟨⟨F.1, F.2.1⟩, bot_lt_iff_ne_bot.2 (FaceLattice.ne_bot_iff.2 F.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The nonempty faces, as a family of sets. -/
theorem polytopeFaces_eq_image (P : Set E) :
    PaperLib.polytopeFaces P = Subtype.val '' Set.Ioi (⊥ : FaceLattice P) := by
  ext F
  constructor
  · exact fun hF => ⟨((polytopeFacesOrderIso P).symm ⟨F, hF⟩).1,
      ((polytopeFacesOrderIso P).symm ⟨F, hF⟩).2, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact (polytopeFacesOrderIso P ⟨F, hF⟩).2

/-- The nonempty proper faces, as a family of sets. -/
theorem polytopeProperFaces_eq_image (P : Set E) :
    PaperLib.polytopeProperFaces P = Subtype.val '' Set.Ioo (⊥ : FaceLattice P) ⊤ := by
  ext F
  constructor
  · exact fun hF => ⟨((iooEquivProperFace P).symm ⟨F, hF⟩).1,
      ((iooEquivProperFace P).symm ⟨F, hF⟩).2, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact (iooEquivProperFace P ⟨F, hF⟩).2

/-- The faces of dimension `k` are the elements of rank `k + 1` of the face lattice. -/
theorem isKFace_iff_faceRank {k : ℕ} : IsKFace P k F ↔ IsFace P F ∧ faceRank F = k + 1 := by
  rw [isKFace_iff]
  refine and_congr_right fun _ => ⟨fun h => by rw [faceRank_of_nonempty h.1, h.2], fun h => ?_⟩
  have hne : F.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← faceRank_eq_zero_iff]
    omega
  rw [faceRank_of_nonempty hne] at h
  exact ⟨hne, by omega⟩

/-- The number of faces of dimension `k` is the number of elements of rank `k + 1`. -/
theorem faceCount_eq_ncard_faceRank (P : Set E) (k : ℕ) :
    faceCount P k = {F : FaceLattice P | faceRank F.1 = k + 1}.ncard := by
  rw [faceCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun F => ⟨⟨F.1, F.2.1⟩, (isKFace_iff_faceRank.1 F.2).2⟩
      invFun := fun F => ⟨F.1.1, isKFace_iff_faceRank.2 ⟨F.1.2, F.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F H : Set E}

theorem isPolyhedralFace_iff : TauCeti.IsPolyhedralFace P F ↔ IsFace P F ∧ F.Nonempty :=
  ⟨fun h => ⟨h.isExposed, h.nonempty⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The vertex sets of all faces are the empty set and the elements of `faceSystem P`. -/
theorem faceVertexSets_eq_insert (P : Set E) : faceVertexSets P = insert ∅ (faceSystem P) := by
  ext S
  constructor
  · rintro ⟨F, hF, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨F, hF, hne, rfl⟩
  · rintro (rfl | ⟨F, hF, -, rfl⟩)
    · exact ⟨∅, isFace_empty P, rfl⟩
    · exact ⟨F, hF, rfl⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The facets are the faces of dimension `dim P - 1`**, for a set of dimension at least one. -/
theorem isKFace_iff_isFacet {k : ℕ} (hk : affineDim P = k + 1) : IsKFace P k H ↔ IsFacet P H := by
  rw [isKFace_iff, isFacet_iff]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨?_, by omega⟩, fun h => by omega⟩
  rintro rfl
  omega

omit [FiniteDimensional ℝ E] in
/-- The number of facets as a number of faces. -/
theorem faceCount_eq_ncard_isFacet {k : ℕ} (hk : affineDim P = k + 1) :
    faceCount P k = {H | IsFacet P H}.ncard := by
  rw [faceCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun H => isKFace_iff_isFacet hk)

/-- The number of faces of dimension zero is the number of vertices. -/
theorem faceCount_zero_eq (hP : IsPolytope P) : faceCount P 0 = (P.extremePoints ℝ).ncard := by
  have h : {F | IsKFace P 0 F} = (fun v => {v}) '' P.extremePoints ℝ := by
    ext F
    rw [mem_ofPred_eq, isKFace_iff_faceRank]
    constructor
    · rintro ⟨hF, h⟩
      obtain ⟨v, hv, hvF⟩ := (isAtom_iff hP (F := ⟨F, hF⟩)).1 ((isAtom_iff_faceRank hP).2 h)
      exact ⟨v, hv, hvF.symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨isFace_vertex hP ⟨v, hv⟩, by
        rw [faceRank_of_nonempty (singleton_nonempty v), affineDim_singleton]⟩
  rw [faceCount_def, ← ncard_image_of_injective _ singleton_injective, ← h, ← Nat.card_coe_set_eq]
  rfl

/-- The number of faces of each dimension is invariant under isomorphisms of the face lattices. -/
theorem faceCount_eq_of_orderIso {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) (k : ℕ) : faceCount P k = faceCount Q k := by
  rw [faceCount_eq_ncard_faceRank, faceCount_eq_ncard_faceRank, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun F => by
    change _ ↔ faceRank (e F).1 = k + 1
    rw [faceRank_orderIso hP hQ e F]
    rfl)

/-! ### The boundary complex on the vertices -/

/-- **The faces of the boundary complex** are the nonempty sets of vertices of a common facet. -/
theorem mem_boundaryComplex_iff_isFacet (hP : IsPolytope P) {τ : Finset E} :
    τ ∈ Polytope.boundaryComplex P ↔
      τ.Nonempty ∧ (τ : Set E) ⊆ P.extremePoints ℝ ∧ ∃ H, IsFacet P H ∧ (τ : Set E) ⊆ H := by
  rw [Polytope.mem_boundaryComplex]
  refine and_congr_right fun hne => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨G, hG, hGP, hτ⟩
    obtain ⟨H, hH, hGH⟩ := exists_isFacet_superset hP hG ((Finset.coe_nonempty.2 hne).mono hτ) hGP
    exact ⟨H, hH, hτ.trans hGH⟩
  · rintro ⟨H, hH, hτ⟩
    exact ⟨H, hH.1, hH.2.2.1, hτ⟩

/-- For a simplicial polytope the faces of the boundary complex are the vertex sets of the proper
nonempty faces. -/
theorem mem_boundaryComplex_iff_isFace (hP : IsPolytope P) (hs : Polytope.IsSimplicial P)
    {τ : Finset E} : τ ∈ Polytope.boundaryComplex P ↔
      ∃ F, IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧ (τ : Set E) = P.extremePoints ℝ ∩ F := by
  constructor
  · intro hτ
    obtain ⟨hF, hFP, -⟩ := Polytope.isFace_convexHull hP hs hτ
    refine ⟨_, hF, (Finset.coe_nonempty.2 hτ.1).convexHull, hFP, ?_⟩
    refine (subset_inter hτ.2.1 (subset_convexHull ℝ _)).antisymm ?_
    rw [← hF.extremePoints_eq]
    exact extremePoints_convexHull_subset
  · rintro ⟨F, hF, hne, hFP, hτ⟩
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP hF hne
    exact ⟨Finset.coe_nonempty.1 (hτ ▸ ⟨v, hv, hvF⟩), hτ ▸ inter_subset_left, F, hF, hFP,
      hτ ▸ inter_subset_right⟩

/-- **The boundary complex of a simplicial polytope is its poset of proper nonempty faces**: a set
`τ` of vertices corresponds to the face `conv τ`. -/
noncomputable def boundaryComplexOrderIso (hP : IsPolytope P) (hs : Polytope.IsSimplicial P) :
    {τ : Finset E // τ ∈ Polytope.boundaryComplex P} ≃o ProperFace P where
  toFun τ := ⟨convexHull ℝ (τ.1 : Set E), (Polytope.isFace_convexHull hP hs τ.2).1,
    (Finset.coe_nonempty.2 τ.2.1).convexHull, (Polytope.isFace_convexHull hP hs τ.2).2.1⟩
  invFun F := ⟨(hP.extremePoints_finite.inter_of_left F.1).toFinset,
    (mem_boundaryComplex_iff_isFace hP hs).2
      ⟨F.1, F.2.1, F.2.2.1, F.2.2.2, Set.Finite.coe_toFinset _⟩⟩
  left_inv τ := by
    refine Subtype.ext (Finset.coe_injective ?_)
    have h := (Polytope.isFace_convexHull hP hs τ.2).1
    rw [Set.Finite.coe_toFinset]
    refine Subset.antisymm ?_ (subset_inter τ.2.2.1 (subset_convexHull ℝ _))
    change P.extremePoints ℝ ∩ convexHull ℝ (τ.1 : Set E) ⊆ _
    rw [← h.extremePoints_eq]
    exact extremePoints_convexHull_subset
  right_inv F := by
    refine Subtype.ext ?_
    change convexHull ℝ
      (((hP.extremePoints_finite.inter_of_left F.1).toFinset : Finset E) : Set E) = _
    rw [Set.Finite.coe_toFinset]
    exact (IsFace.eq_convexHull_extremePoints hP F.2.1).symm
  map_rel_iff' := by
    intro τ σ
    change convexHull ℝ (τ.1 : Set E) ⊆ convexHull ℝ (σ.1 : Set E) ↔ τ.1 ⊆ σ.1
    refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.2 h)⟩
    have hF := (Polytope.isFace_convexHull hP hs σ.2).1
    rw [← Finset.coe_subset]
    refine Subset.trans (subset_inter τ.2.2.1 ((subset_convexHull ℝ _).trans h)) ?_
    rw [← hF.extremePoints_eq]
    exact extremePoints_convexHull_subset

theorem coe_boundaryComplexOrderIso (hP : IsPolytope P) (hs : Polytope.IsSimplicial P)
    (τ : {τ : Finset E // τ ∈ Polytope.boundaryComplex P}) :
    (boundaryComplexOrderIso hP hs τ).1 = convexHull ℝ (τ.1 : Set E) := rfl

/-- A face of the boundary complex with `k + 1` vertices spans a face of dimension `k`. -/
theorem affineDim_boundaryComplexOrderIso (hP : IsPolytope P) (hs : Polytope.IsSimplicial P)
    (τ : {τ : Finset E // τ ∈ Polytope.boundaryComplex P}) :
    affineDim (boundaryComplexOrderIso hP hs τ).1 + 1 = τ.1.card := by
  have h1 := Finset.card_pos.2 τ.2.1
  have h2 := Polytope.finrank_vectorSpan_convexHull (m := τ.1.card - 1)
    (Polytope.isFace_convexHull hP hs τ.2).2.2 (by omega)
  rw [coe_boundaryComplexOrderIso, affineDim, h2]
  omega

/-! ### The complexes on the index set of a configuration -/

omit [FiniteDimensional ℝ E] in
/-- The faces of `hull p` that contain a point of the configuration. -/
theorem exists_functional_hull {N : ℕ} {p : Fin (N + 1) → E} {F : Set E}
    (hF : IsFace (Polytope.hull p) F) (hne : F.Nonempty) (hFP : F ≠ Polytope.hull p) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 ∧ (∀ x ∈ Polytope.hull p, l x ≤ c) ∧
      F = {x ∈ Polytope.hull p | l x = c} := by
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hF hne
  refine ⟨l, c, ?_, hl, rfl⟩
  rintro rfl
  obtain ⟨y, hy⟩ := hne
  exact hFP ((sep_subset _ _).antisymm fun x hx => ⟨hx, hy.2⟩)

omit [FiniteDimensional ℝ E] in
/-- For a nonzero functional the maximal face of a set with interior points is a proper face. -/
theorem setOf_eq_ne_of_interior {S : Set E} (hint : (interior S).Nonempty) {l : StrongDual ℝ E}
    (hl : l ≠ 0) {c : ℝ} (hle : ∀ x ∈ S, l x ≤ c) : {x ∈ S | l x = c} ≠ S := by
  intro h
  obtain ⟨y, hy⟩ := hint
  have hyS : y ∈ {x ∈ S | l x = c} := by
    rw [h]
    exact interior_subset hy
  exact Polytope.not_mem_interior_of_isMaxOn hl (fun z hz => (hle z hz).trans_eq hyS.2.symm) hy

omit [FiniteDimensional ℝ E] in
/-- **The complex `boundaryCx p`**: its faces are the nonempty sets of indices of points in a common
proper face of the polytope spanned by `p`. -/
theorem mem_boundaryCx_iff_isFace {N : ℕ} {p : Fin (N + 1) → E}
    (hint : (interior (Polytope.hull p)).Nonempty) {σ : Finset (Fin (N + 1))} :
    σ ∈ (Polytope.boundaryCx p).faces ↔ σ.Nonempty ∧
      ∃ F, IsFace (Polytope.hull p) F ∧ F ≠ Polytope.hull p ∧ ∀ v ∈ σ, p v ∈ F := by
  have hmem : ∀ v, p v ∈ Polytope.hull p := fun v => subset_convexHull ℝ _ ⟨v, rfl⟩
  constructor
  · intro hσ
    obtain ⟨l, hl, c, hle, heq⟩ := Polytope.exists_level hσ
    have hle' : ∀ x ∈ Polytope.hull p, l x ≤ c := fun x => Polytope.map_le_of_mem_hull hle
    refine ⟨hσ.1, {x ∈ Polytope.hull p | l x = c}, ?_, setOf_eq_ne_of_interior hint hl hle',
      fun v hv => ⟨hmem v, heq v hv⟩⟩
    have := isFace_setOf_eq_zero (functionalSub l c) (P := Polytope.hull p)
      fun x hx => sub_nonpos.2 (hle' x hx)
    simpa only [functionalSub_apply, sub_eq_zero] using this
  · rintro ⟨⟨w, hw⟩, F, hF, hFP, hσ⟩
    obtain ⟨l, c, hl, hle, rfl⟩ := exists_functional_hull hF ⟨_, hσ w hw⟩ hFP
    exact ⟨⟨w, hw⟩, l, hl, fun v u hu => (hle _ (hmem v)).trans_eq (hσ u hu).2.symm⟩

omit [FiniteDimensional ℝ E] in
/-- **The predicate `IsExactFace p σ`**: `σ` is the set of the indices of all points of `p` in some
proper face of the polytope spanned by `p`. -/
theorem isExactFace_iff_isFace {N : ℕ} {p : Fin (N + 1) → E}
    (hint : (interior (Polytope.hull p)).Nonempty) {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) :
    Polytope.IsExactFace p σ ↔
      ∃ F, IsFace (Polytope.hull p) F ∧ F ≠ Polytope.hull p ∧ ∀ v, v ∈ σ ↔ p v ∈ F := by
  have hmem : ∀ v, p v ∈ Polytope.hull p := fun v => subset_convexHull ℝ _ ⟨v, rfl⟩
  constructor
  · rintro ⟨l, hl, c, h⟩
    have hle' : ∀ x ∈ Polytope.hull p, l x ≤ c := fun x =>
      Polytope.map_le_of_mem_hull fun v => (h v).1
    refine ⟨{x ∈ Polytope.hull p | l x = c}, ?_, setOf_eq_ne_of_interior hint hl hle',
      fun v => ⟨fun hv => ⟨hmem v, (h v).2.2 hv⟩, fun hv => (h v).2.1 hv.2⟩⟩
    have := isFace_setOf_eq_zero (functionalSub l c) (P := Polytope.hull p)
      fun x hx => sub_nonpos.2 (hle' x hx)
    simpa only [functionalSub_apply, sub_eq_zero] using this
  · rintro ⟨F, hF, hFP, h⟩
    obtain ⟨w, hw⟩ := hσ
    obtain ⟨l, c, hl, hle, rfl⟩ := exists_functional_hull hF ⟨_, (h w).1 hw⟩ hFP
    exact ⟨l, hl, c, fun v =>
      ⟨hle _ (hmem v), fun hv => (h v).2 ⟨hmem v, hv⟩, fun hv => ((h v).1 hv).2⟩⟩

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The maximal nonempty proper exposed faces of a polytope are its facets. -/
theorem polytopeFacets_eq {P : Set E} (hP : IsPolytope P) :
    polytopeFacets P = {H | IsFacet P H} := by
  ext H
  constructor
  · rintro ⟨hH, hne, hHP, hmax⟩
    obtain ⟨G, hG, hHG⟩ := exists_isFacet_superset hP hH hne hHP
    rw [hmax G hG.1 hG.2.2.1 hHG]
    exact hG
  · intro hH
    refine ⟨hH.1, hH.2.1, hH.2.2.1, fun B hB hBP hHB => ?_⟩
    obtain ⟨G, hG, hBG⟩ := exists_isFacet_superset hP hB (hH.2.1.mono hHB) hBP
    have h : H = G := hH.eq_of_subset hP hG.1 hG.2.2.1 (hHB.trans hBG)
    exact hHB.antisymm (h ▸ hBG)

end InnerProduct

end TopComb.Polytopes
