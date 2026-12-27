module

public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.FaceVector
public import TopComb.Polytopes.NonseparatingCycles

/-!
# The facets of a polytope of dimension three as cycles in its graph

* `TopComb.Polytopes.preconnected_induce_compl_of_isFace`: **the vertices of a face do not separate
  the graph of a polytope**, in every dimension.
* `TopComb.Polytopes.exists_two_facets`: a face of dimension `d - 2` lies in exactly two facets.
* `TopComb.Polytopes.reachable_facets`: the facets that contain a given face form a connected
  subgraph of the facet graph.
* `TopComb.Polytopes.ncard_facets_add_ncard_extremePoints`: Euler's formula in dimension three.
* `TopComb.Polytopes.isNonseparatingInducedCycle_of_isFacet`: the vertices of a facet of a polytope
  of dimension three span a chordless cycle that does not separate the graph.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168.
* G. M. Ziegler, *Lectures on Polytopes*, Section 4.1.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F K e : Set E}

/-! ### The vertices outside of a face -/

/-- **The vertices of a face do not separate the graph**: the graph of a polytope without the
vertices of a face is connected, or empty. -/
theorem preconnected_induce_compl_of_isFace (hP : IsPolytope P) (hF : IsFace P F) :
    ((graph P).induce (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))ᶜ).Preconnected := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact reachable_of_isFace hP (isFace_self P) (fun _ _ => id) u.2.1 v.2.1
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨z, hz⟩ := hne
  have hmem {x : E} (hx : x ∈ P) : x ∈ F ↔ l z ≤ l x := by
    rw [hl] at hz
    constructor
    · intro h
      rw [hl] at h
      exact h.2 z hz.1
    · intro h
      rw [hl]
      exact ⟨hx, fun y hy => (hz.2 y hy).trans h⟩
  have hG : IsFace P {x ∈ P | ∀ y ∈ P, (-l) y ≤ (-l) x} := fun _ => ⟨-l, rfl⟩
  -- every vertex outside of the face is joined to a vertex with minimal value
  have key (w : P.extremePoints ℝ) (hw : w ∈ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))ᶜ) :
      ∃ (m : P.extremePoints ℝ) (hm : m ∈ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))ᶜ),
        (m : E) ∈ {x ∈ P | ∀ y ∈ P, (-l) y ≤ (-l) x} ∧
          ((graph P).induce _).Reachable ⟨w, hw⟩ ⟨m, hm⟩ := by
    obtain ⟨m, hm, hmP, hmax, -, hr⟩ := exists_reachable_max hP (isFace_self P)
      (-l).toLinearMap w w.2.1 hw fun x hx hwx => by
        rw [mem_compl_iff, mem_preimage, hmem hx, not_le]
        rw [mem_compl_iff, mem_preimage, hmem w.2.1, not_le] at hw
        have h1 : -l w < -l x := hwx
        linarith
    exact ⟨m, hm, ⟨hmP, hmax⟩, hr⟩
  obtain ⟨m, hm, hmG, hr⟩ := key u hu
  obtain ⟨m', hm', hmG', hr'⟩ := key v hv
  refine (hr.trans (reachable_of_isFace hP hG (fun w hw => ?_) hmG hmG')).trans hr'.symm
  rw [mem_compl_iff, mem_preimage, hmem hw.1, not_le]
  rw [mem_compl_iff, mem_preimage, hmem m.2.1, not_le] at hm
  have h1 : -l m ≤ -l w := hw.2 m m.2.1
  linarith

/-- The graph of a face of a polytope is connected, as an induced subgraph. -/
theorem connected_induce_of_isFace (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    ((graph P).induce (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))).Connected := by
  obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP hF hne
  have : Nonempty (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) := ⟨⟨⟨v, hv⟩, hvF⟩⟩
  exact ⟨fun u w => reachable_of_isFace hP hF (fun _ h => h) u.2 w.2⟩

/-- The neighbors in `P` that lie in a face, in terms of the neighbors in the face. -/
theorem ncard_neighborSet_inter_of_isFace (hP : IsPolytope P) (hF : IsFace P F)
    {v : P.extremePoints ℝ} (hv : (v : E) ∈ F) :
    ((graph P).neighborSet v ∩ Subtype.val ⁻¹' F).ncard = (neighbors F v).ncard := by
  rw [neighbors_face hP hF hv, ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨w, ⟨hw, hwF⟩, rfl⟩
    exact ⟨graph_adj_iff_mem_neighbors.1 hw, hwF⟩
  · rintro ⟨hw, hwF⟩
    exact ⟨⟨w, hw.1⟩, ⟨graph_adj_iff_mem_neighbors.2 hw, hwF⟩, rfl⟩

/-- Every vertex of a polygon has two neighbors. -/
theorem ncard_neighbors_of_affineDim_eq_two (hP : IsPolytope P) (hd : affineDim P = 2) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : (neighbors P v).ncard = 2 := by
  have h := isSimple_of_affineDim_le_two hP hd.le v hv
  rw [hd] at h
  exact h

/-! ### The facets that contain a face -/

/-- **A face of dimension `d - 2` lies in exactly two facets.** -/
theorem exists_two_facets (hP : IsPolytope P) (hK : IsFace P K) (hd : faceRank K + 2 = faceRank P) :
    ∃ F G, IsFacet P F ∧ IsFacet P G ∧ F ≠ G ∧ K ⊆ F ∧ K ⊆ G ∧
      ∀ H, IsFacet P H → K ⊆ H → H = F ∨ H = G := by
  have := Fact.mk hP
  obtain ⟨A, B, hne, hAB⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1
    (isThinPoset_faceLattice (P := P)) ⟨K, hK⟩ ⊤ le_top (by
      rw [grade_faceLattice, grade_faceLattice]
      exact hd.symm)
  have key (J : FaceLattice P) (hJ : J ∈ ({A, B} : Set (FaceLattice P))) :
      IsFacet P J.1 ∧ K ⊆ J.1 := by
    rw [← hAB] at hJ
    have h1 := faceRank_lt hP hJ.1
    have h2 := faceRank_lt hP hJ.2
    change faceRank K < _ at h1
    change _ < faceRank P at h2
    have hJne : J.1.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      rw [h, faceRank_empty] at h1
      omega
    rw [faceRank_of_nonempty hJne] at h1 h2
    rw [faceRank_of_nonempty (hJne.mono J.2.subset)] at h2 hd
    exact ⟨isFacet_iff_affineDim_add_one.2 ⟨⟨J.2, hJne⟩, by omega⟩, hJ.1.le⟩
  have hA := key A (Or.inl rfl)
  have hB := key B (Or.inr rfl)
  have hne' : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  exact ⟨A.1, B.1, hA.1, hB.1, hne', hA.2, hB.2, fun H hH hKH =>
    facet_eq_or_eq_of_ridge hP hK hd hA.1 hB.1 hH hne' hA.2 hB.2 hKH⟩

/-- **The facets that contain a nonempty face form a connected subgraph of the facet graph.** -/
theorem reachable_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (hK : IsFace P K)
    {F G : {F : Set E // IsFacet P F}} (hF : K ⊆ F.1) (hG : K ⊆ G.1) :
    ((facetGraph P).induce {H | K ⊆ H.1}).Reachable ⟨F, hF⟩ ⟨G, hG⟩ := by
  obtain ⟨Q, hQ, -, -, hPQ⟩ := exists_isCombinatoriallyPolar hP (F.2.2.1.mono F.2.1.subset)
  obtain ⟨φ⟩ := hPQ.symm
  let ψ := graphIsoFacetGraph hQ hP hd φ
  let K' : FaceLattice Q := φ.symm (toDual ⟨K, hK⟩)
  have hmem (w : Q.extremePoints ℝ) : (w : EuclideanSpace ℝ (Fin (affineDim P))) ∈ K'.1 ↔
      K ⊆ (ψ w).1 := by
    have h1 : vertexFace hQ w.2 ≤ K' ↔ φ (vertexFace hQ w.2) ≤ toDual ⟨K, hK⟩ :=
      (φ.le_symm_apply (x := vertexFace hQ w.2))
    exact singleton_subset_iff.symm.trans h1
  obtain ⟨u, rfl⟩ := ψ.surjective F
  obtain ⟨v, rfl⟩ := ψ.surjective G
  have h := reachable_of_isFace hQ K'.2 (A := {w | (w : EuclideanSpace ℝ _) ∈ K'.1})
    (fun _ h => h) ((hmem u).2 hF) ((hmem v).2 hG)
  exact h.map (⟨fun w => ⟨ψ w.1, (hmem w.1).1 w.2⟩, fun h => ψ.map_adj_iff.2 h⟩ :
    (graph Q).induce {w : Q.extremePoints ℝ | (w : EuclideanSpace ℝ _) ∈ K'.1} →g
      (facetGraph P).induce {H | K ⊆ H.1})

/-! ### Dimension three -/

/-- **Euler's formula**: for a polytope of dimension three the number of the facets plus the number
of the vertices is the number of the edges plus two. -/
theorem ncard_facets_add_ncard_extremePoints (hP : IsPolytope P) (hd : affineDim P = 3) :
    {F | IsFacet P F}.ncard + (P.extremePoints ℝ).ncard = {e | IsEdge P e}.ncard + 2 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have h := sum_neg_one_pow_affineDim hP hne
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 4) (g := affineDim) fun F hF => by
    have h1 := affineDim_mono ((hP.mem_nonemptyFacesFinset_iff.1 hF).1.subset)
    rw [Finset.mem_range]
    omega] at h
  have key (k : ℕ) : ∑ F ∈ hP.nonemptyFacesFinset with affineDim F = k, (-1 : ℤ) ^ affineDim F =
      (-1) ^ k * fVector P (k + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ k) fun F hF => by
      rw [(Finset.mem_filter.1 hF).2], Finset.sum_const, nsmul_eq_mul, mul_comm, fVector_succ,
      ← ncard_coe_finset]
    congr 3
    ext F
    rw [Finset.mem_coe, Finset.mem_filter, hP.mem_nonemptyFacesFinset_iff, mem_ofPred_eq,
      isKFace_iff, and_assoc]
  simp only [key, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h3 := fVector_affineDim hP hne
  have h2 : {F | IsFacet P F} = {F | IsKFace P 2 F} := by
    ext F
    rw [mem_ofPred_eq, mem_ofPred_eq, isFacet_iff_affineDim_add_one, isKFace_iff, hd, and_assoc]
    simp
  rw [hd] at h3
  rw [h3, zero_add, fVector_one hP, fVector_succ, fVector_succ, ← h2] at h
  change _ = {e | IsKFace P 1 e}.ncard + 2
  push_cast at h
  lia

/-- The edges at a vertex correspond to the neighbors: a sum over the edges that contain the vertex
`v` is a sum over the neighbors of `v`. -/
theorem sum_edges_eq_sum_neighbors {R : Type*} [AddCommMonoid R] (hP : IsPolytope P)
    [Fintype {e : Set E // IsEdge P e}] [Fintype (P.extremePoints ℝ)] (v : P.extremePoints ℝ)
    (g : Set E → R) :
    (∑ e : {e : Set E // IsEdge P e}, open Classical in if (v : E) ∈ e.1 then g e.1 else 0) =
      ∑ w, open Classical in if (graph P).Adj v w then g (segment ℝ (v : E) w) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun w hw => ⟨segment ℝ (v : E) w,
    isEdge_segment (graph_adj_iff_mem_neighbors.1 (Finset.mem_filter.1 hw).2)⟩) ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, left_mem_segment ℝ _ _⟩
  · intro w hw u hu hwu
    have hw := (Finset.mem_filter.1 hw).2
    have h1 : (w : E) ∈ segment ℝ (v : E) u := by
      rw [← show segment ℝ (v : E) w = segment ℝ (v : E) u from congrArg Subtype.val hwu]
      exact right_mem_segment ℝ _ _
    have h2 := (mem_extremePoints_face (Finset.mem_filter.1 hu).2.2).2 ⟨w.2, h1⟩
    rw [extremePoints_segment_eq] at h2
    exact Subtype.ext (h2.resolve_left fun h => hw.1 (Subtype.ext h.symm))
  · rintro ⟨e, he⟩ hv
    obtain ⟨w, hw, h⟩ := exists_eq_segment hP v.2 he (Finset.mem_filter.1 hv).2
    exact ⟨⟨w, hw.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, graph_adj_iff_mem_neighbors.2 hw⟩,
      Subtype.ext h.symm⟩
  · exact fun _ _ => rfl

/-- **The facets are nonseparating cycles**: the vertices of a facet of a polytope of dimension
three span a chordless cycle that does not separate the graph. -/
theorem isNonseparatingInducedCycle_of_isFacet (hP : IsPolytope P) (hd : affineDim P = 3)
    (hF : IsFacet P F) : IsNonseparatingInducedCycle (graph P) (Subtype.val ⁻¹' F) := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine isNonseparatingInducedCycle_iff.2 ⟨connected_induce_of_isFace hP hF.1 hF.2.1,
    fun v hv => ?_, preconnected_induce_compl_of_isFace hP hF.1⟩
  have h1 : affineDim F = 2 := by
    have := hF.2.2.2
    omega
  rw [ncard_neighborSet_inter_of_isFace hP hF.1 hv]
  exact ncard_neighbors_of_affineDim_eq_two (hP.of_isFace hF.1) h1
    ((mem_extremePoints_face hF.1).2 ⟨v.2, hv⟩)

end TopComb.Polytopes
