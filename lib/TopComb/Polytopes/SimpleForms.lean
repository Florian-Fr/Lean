module

public import TopComb.Polytopes.SimpleVertices
public import TopComb.Polytopes.SimplicialForms

/-!
# Simple polytopes, polarity, and polytopes that are simple and simplicial

A polytope of dimension `d` is simple (`TopComb.Polytopes.IsSimple`) if every vertex has `d`
neighbors.

* `TopComb.Polytopes.isSimple_tfae`: **equivalent forms of "simple"**: by vertex figures, by
  iterated vertex figures, by the edges or the facets at a vertex, by the facets that contain a
  given face, and by the intervals `[F, P]` of the face lattice.
* `isSimple_iff_of_orderIso`: to be simple is a property of the face lattice.
* `IsCombinatoriallyPolar.isSimplicial_iff`, `IsCombinatoriallyPolar.isSimple_iff`: **a polytope is
  simplicial if and only if its combinatorially polar polytopes are simple**, and conversely.
* `StrongDual.isSimple_oneSidedPolar_iff`, `InnerProductSpace.isSimple_oneSidedPolar_iff` and the
  statements for "simplicial": the same for the polar polytope.
* `IsSimple.isSimplex_of_isFaceFigure`, `IsSimplicial.of_isFaceFigure`: the face figures of simple
  polytopes are simplices, those of simplicial polytopes are simplicial.
* `IsSimple.isSimplex_of_isSimplicial`: **a polytope of dimension at least three that is simple and
  simplicial is a simplex**; `isSimple_and_isSimplicial_iff` includes the small dimensions.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.5.
-/

public section

open Set Convex OrderDual TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P F Q : Set E} {R : Set E'} {v w : E}

/-! ### Equivalent forms -/

/-- A polytope is simple if and only if the upper intervals of its face lattice, except the whole
lattice, are boolean. -/
theorem isSimple_iff_isBooleanPoset (hP : IsPolytope P) :
    IsSimple P ↔ ∀ F : FaceLattice P, F ≠ ⊥ → IsBooleanPoset (Set.Ici F) := by
  rw [isSimple_iff_isSimpleVertex]
  constructor
  · intro h F hF
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP F.2 (FaceLattice.ne_bot_iff.1 hF)
    have h1 := (isSimpleVertex_iff_isBooleanPoset hP hv).1 (h v hv)
    exact (h1.Ici ⟨F, (vertexFace_le_iff hP hv).2 hvF⟩).congr (orderIsoIciIci _)
  · intro h v hv
    exact (isSimpleVertex_iff_isBooleanPoset hP hv).2
      (h _ (FaceLattice.ne_bot_iff.2 (singleton_nonempty v)))

/-- **The face figures of a simple polytope are simplices.** -/
theorem IsSimple.isSimplex_of_isFaceFigure (hP : IsPolytope P) (h : IsSimple P)
    (hQ : IsFaceFigure P F Q) : IsSimplex Q := by
  rw [isSimplex_iff_isBooleanPoset (hQ.isPolytope hP),
    ← isBooleanPoset_congr (IsFaceFigure.orderIso hP (F := ⟨F, hQ.isFace⟩) hQ)]
  exact (isSimple_iff_isBooleanPoset hP).1 h _ (FaceLattice.ne_bot_iff.2 hQ.nonempty)

/-- **The facets that contain a face of a simple polytope**: a face of dimension `k` of a simple
polytope of dimension `d` lies in exactly `d - k` facets. -/
theorem IsSimple.ncard_facets_superset (hP : IsPolytope P) (h : IsSimple P) (hF : IsFace P F)
    (hne : F.Nonempty) : {H | IsFacet P H ∧ F ⊆ H}.ncard = affineDim P - affineDim F := by
  obtain ⟨Q, hQ⟩ := exists_isFaceFigure hP hF hne
  rw [← hQ.ncard_facets hP, (isSimplex_iff_ncard_corank_one (hQ.isPolytope hP)).1
    (h.isSimplex_of_isFaceFigure hP hQ)]
  have h1 := hQ.faceRank_add hP
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty (hne.mono hF.subset)] at h1
  omega

/-- **Equivalent forms of "simple"** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.16):
for a polytope `P` of dimension `d` the following are equivalent. Every vertex has `d` neighbors;
every vertex figure is a simplex; every iterated vertex figure is a simplex; every vertex lies on
`d` edges; every vertex lies in `d` facets; every face of dimension `k` lies in `d - k` facets;
every interval `[F, P]` of the face lattice with `F ≠ ∅` is boolean. -/
theorem isSimple_tfae (hP : IsPolytope P) :
    [IsSimple P, ∀ v Q, IsVertexFigure P v Q → IsSimplex Q,
      ∀ Q, IsIteratedVertexFigure P Q → IsSimplex Q,
      ∀ v ∈ P.extremePoints ℝ, {F | IsEdge P F ∧ v ∈ F}.ncard = affineDim P,
      ∀ v ∈ P.extremePoints ℝ, {H | IsFacet P H ∧ v ∈ H}.ncard = affineDim P,
      ∀ k F, IsKFace P k F → {H | IsFacet P H ∧ F ⊆ H}.ncard = affineDim P - k,
      ∀ F : FaceLattice P, F ≠ ⊥ → IsBooleanPoset (Set.Ici F)].TFAE := by
  tfae_have 1 ↔ 7 := isSimple_iff_isBooleanPoset hP
  tfae_have 7 → 3 := fun h Q hQ => by
    obtain ⟨F, hF, ⟨e⟩⟩ := hQ.exists_orderIso hP
    exact (isSimplex_iff_isBooleanPoset (hQ.isPolytope hP)).2
      ((h F (FaceLattice.ne_bot_iff.2 hF)).congr e)
  tfae_have 3 → 2 := fun h v Q hQ => h Q hQ.isIteratedVertexFigure
  tfae_have 2 → 1 := fun h => isSimple_iff_isSimpleVertex.2 fun v hv => by
    obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
    exact (hQ.isSimplex_iff hP).1 (h v Q hQ)
  tfae_have 1 ↔ 4 := isSimple_iff_isSimpleVertex.trans
    (forall₂_congr fun v hv => (isSimpleVertex_tfae hP hv).out 1 2)
  tfae_have 1 ↔ 5 := isSimple_iff_isSimpleVertex.trans
    (forall₂_congr fun v hv => isSimpleVertex_iff_ncard_facets hP hv)
  tfae_have 1 → 6 := fun h k F ⟨hF, hne, hd⟩ => hd ▸ h.ncard_facets_superset hP hF hne
  tfae_have 6 → 5 := fun h v hv => by
    simpa only [singleton_subset_iff, Nat.sub_zero] using
      h 0 {v} ⟨(isFace_singleton_iff hP).2 hv, singleton_nonempty v, affineDim_singleton v⟩
  tfae_finish

omit [FiniteDimensional ℝ E] in
/-- A polytope of dimension `d` is simple if and only if its graph is regular of degree `d`. -/
theorem isSimple_iff_ncard_neighborSet :
    IsSimple P ↔ ∀ v, ((graph P).neighborSet v).ncard = affineDim P := by
  rw [Subtype.forall]
  refine forall₂_congr fun v hv => ?_
  have h1 : Subtype.val '' (graph P).neighborSet ⟨v, hv⟩ = neighbors P v := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact graph_adj_iff_mem_neighbors.1 hu
    · exact fun hw => ⟨⟨w, hw.1⟩, graph_adj_iff_mem_neighbors.2 hw, rfl⟩
  rw [← h1, ncard_image_of_injective _ Subtype.val_injective]

/-! ### Invariance and polarity -/

/-- **To be simple is a property of the face lattice.** -/
theorem isSimple_iff_of_orderIso (hP : IsPolytope P) (hR : IsPolytope R)
    (e : FaceLattice P ≃o FaceLattice R) : IsSimple P ↔ IsSimple R := by
  rw [isSimple_iff_isBooleanPoset hP, isSimple_iff_isBooleanPoset hR,
    ← e.toEquiv.forall_congr_right]
  exact forall_congr' fun F =>
    imp_congr (not_congr (map_eq_bot_iff e).symm) (isBooleanPoset_congr (orderIsoIci e F))

/-- **A polytope is simple if and only if the combinatorially polar polytopes are simplicial**
(G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.16). -/
theorem IsCombinatoriallyPolar.isSimple_iff (hP : IsPolytope P) (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar P R) : IsSimple P ↔ IsSimplicial R := by
  obtain ⟨e⟩ := h
  rw [isSimple_iff_isBooleanPoset hP, isSimplicial_iff_isBooleanPoset hR,
    ← (e.toEquiv.trans ofDual).forall_congr_right]
  refine forall_congr' fun F => imp_congr (not_congr ?_) ?_
  · exact (map_eq_bot_iff e).symm
  · rw [isBooleanPoset_congr (orderIsoIciDual e F), isBooleanPoset_dual_iff]
    rfl

/-- **A polytope is simplicial if and only if the combinatorially polar polytopes are simple**
(G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.16). -/
theorem IsCombinatoriallyPolar.isSimplicial_iff (hP : IsPolytope P) (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar P R) : IsSimplicial P ↔ IsSimple R :=
  (h.symm.isSimple_iff hR hP).symm

/-- A face figure of a simplicial polytope is simplicial. -/
theorem _root_.TopComb.Polytope.IsSimplicial.of_isFaceFigure (hP : IsPolytope P)
    (h : IsSimplicial P) (hQ : IsFaceFigure P F Q) : IsSimplicial Q := by
  rw [isSimplicial_iff_isBooleanPoset (hQ.isPolytope hP)]
  intro K hK
  let e := IsFaceFigure.orderIso hP (F := ⟨F, hQ.isFace⟩) hQ
  have h1 : (e.symm K).1 ≠ ⊤ := fun h1 => hK (by
    have h2 : e.symm K = ⊤ := Subtype.ext h1
    exact (map_eq_top_iff e.symm).1 h2)
  exact (((isSimplicial_iff_isBooleanPoset hP).1 h _ h1).Ici _).congr
    ((orderIsoIic e.symm K).trans (orderIsoIicIci (e.symm K))).symm

/-- A simplex is simple. -/
theorem IsSimplex.isSimple (h : IsSimplex P) : IsSimple P :=
  (isSimple_iff_isBooleanPoset h.1).2 fun F _ => h.isBooleanPoset.Ici F

/-- Polytopes of dimension at most two are simple. -/
theorem isSimple_of_affineDim_le_two (hP : IsPolytope P) (hd : affineDim P ≤ 2) : IsSimple P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · intro v hv
    simp at hv
  · obtain ⟨R, hR, -, hRd, h⟩ := exists_isCombinatoriallyPolar hP hne
    exact (h.isSimple_iff hP hR).2 (isSimplicial_of_affineDim_le_two hR (hRd.trans_le hd))

/-! ### Polytopes that are simple and simplicial -/

/-- **A polytope of dimension at least three that is simple and simplicial is a simplex**
(G. M. Ziegler, *Lectures on Polytopes*, Section 2.5). Any two neighbors of a vertex `v` span a
triangle with `v`, so they are neighbors. Hence `v` and its neighbors form a component of the
graph, which is connected. -/
theorem IsSimple.isSimplex_of_isSimplicial (hP : IsPolytope P) (hs : IsSimple P)
    (ht : IsSimplicial P) (hd : 3 ≤ affineDim P) : IsSimplex P := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
  have hfin := finite_neighbors hP v
  have hvN : v ∉ neighbors P v := fun h => h.2.1 rfl
  -- two neighbors of `v` are neighbors
  have h1 : ∀ w ∈ neighbors P v, ∀ u ∈ neighbors P v, u ≠ w → u ∈ neighbors P w := by
    intro w hw u hu huw
    obtain ⟨hF, hFd, hFN⟩ := (hs.isSimpleVertex hv).isFace_span hP
      (insert_subset hw (singleton_subset_iff.2 hu))
    rw [ncard_pair huw.symm] at hFd
    set F := P ∩ affineSpan ℝ (insert v {w, u})
    have hFs := (isSimplicial_iff_isSimplex hP).1 ht F hF (by intro h; rw [h] at hFd; omega)
    have hwF : w ∈ F := (hFN.superset (mem_insert w {u})).2
    have huF : u ∈ F := (hFN.superset (mem_insert_of_mem w rfl)).2
    have h2 := hFs.mem_neighbors ((mem_extremePoints_face hF).2 ⟨hw.1, hwF⟩)
      ((mem_extremePoints_face hF).2 ⟨hu.1, huF⟩) huw
    rw [neighbors_face hP hF hwF] at h2
    exact h2.1
  -- `v` and its neighbors are closed under adjacency
  have h2 : ∀ x ∈ insert v (neighbors P v), neighbors P x ⊆ insert v (neighbors P v) := by
    rintro x (rfl | hx)
    · exact subset_insert _ _
    · have h3 : insert v (neighbors P v \ {x}) ⊆ neighbors P x := by
        refine insert_subset ⟨hv, hx.2.1.symm, ?_⟩ fun u hu => h1 x hx u hu.1 hu.2
        rw [segment_symm]
        exact hx.2.2
      have h4 : insert v (neighbors P v \ {x}) = neighbors P x := by
        refine eq_of_subset_of_ncard_le h3 ?_ (finite_neighbors hP x)
        rw [ncard_insert_of_notMem (fun h : v ∈ neighbors P v \ {x} => hvN h.1) hfin.sdiff,
          ncard_sdiff_singleton_add_one hx hfin, hs v hv, hs x hx.1]
      rw [← h4]
      exact insert_subset_insert sdiff_subset
  have h3 : ∀ a b : P.extremePoints ℝ, (graph P).Reachable a b →
      (a : E) ∈ insert v (neighbors P v) → (b : E) ∈ insert v (neighbors P v) := by
    rintro a b ⟨p⟩ ha
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (h2 _ ha (graph_adj_iff_mem_neighbors.1 h))
  have h4 : P.extremePoints ℝ ⊆ insert v (neighbors P v) := fun x hx =>
    h3 ⟨v, hv⟩ ⟨x, hx⟩ ((connected_graph hP hne).preconnected _ _) (mem_insert v _)
  have h5 := ncard_le_ncard h4 (hfin.insert v)
  rw [ncard_insert_of_notMem hvN hfin, hs v hv, ← faceRank_of_nonempty hne] at h5
  exact (isSimplex_iff_ncard_extremePoints hP).2
    (h5.antisymm (faceRank_le_ncard_extremePoints hP))

/-- **A polytope is simple and simplicial if and only if it is a simplex or has dimension at most
two.** -/
theorem isSimple_and_isSimplicial_iff (hP : IsPolytope P) :
    IsSimple P ∧ IsSimplicial P ↔ IsSimplex P ∨ affineDim P ≤ 2 := by
  constructor
  · rintro ⟨hs, ht⟩
    by_cases hd : affineDim P ≤ 2
    · exact Or.inr hd
    · exact Or.inl (hs.isSimplex_of_isSimplicial hP ht (by omega))
  · rintro (h | h)
    · exact ⟨h.isSimple, h.isSimplicial⟩
    · exact ⟨isSimple_of_affineDim_le_two hP h, isSimplicial_of_affineDim_le_two hP h⟩

end TopComb.Polytopes

/-! ### The polar polytope -/

namespace StrongDual

open TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- The polar of a polytope `P` with `0` in its interior is simple if and only if `P` is
simplicial. -/
theorem isSimple_oneSidedPolar_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimple (oneSidedPolar P) ↔ IsSimplicial P :=
  ((isCombinatoriallyPolar_oneSidedPolar hP h0).isSimplicial_iff hP
    (isPolytope_oneSidedPolar hP h0)).symm

/-- The polar of a polytope `P` with `0` in its interior is simplicial if and only if `P` is
simple. -/
theorem isSimplicial_oneSidedPolar_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimplicial (oneSidedPolar P) ↔ IsSimple P :=
  ((isCombinatoriallyPolar_oneSidedPolar hP h0).isSimple_iff hP
    (isPolytope_oneSidedPolar hP h0)).symm

/-- The polar of a polytope `P` with `0` in its interior is a simplex if and only if `P` is. -/
theorem isSimplex_oneSidedPolar_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimplex (oneSidedPolar P) ↔ IsSimplex P :=
  ((isCombinatoriallyPolar_oneSidedPolar hP h0).isSimplex_iff hP
    (isPolytope_oneSidedPolar hP h0)).symm

end StrongDual

namespace InnerProductSpace

open TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

/-- The polar of a polytope `P` in the same space is simple if and only if `P` is simplicial. -/
theorem isSimple_oneSidedPolar_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimple (oneSidedPolar P) ↔ IsSimplicial P :=
  (IsCombinatoriallyPolar.isSimplicial_iff hP (isPolytope_oneSidedPolar hP h0)
    ⟨dualFaceOrderIso hP h0⟩).symm

/-- The polar of a polytope `P` in the same space is simplicial if and only if `P` is simple. -/
theorem isSimplicial_oneSidedPolar_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimplicial (oneSidedPolar P) ↔ IsSimple P :=
  (IsCombinatoriallyPolar.isSimple_iff hP (isPolytope_oneSidedPolar hP h0)
    ⟨dualFaceOrderIso hP h0⟩).symm

end InnerProductSpace
