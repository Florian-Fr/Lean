module

public import TopComb.Convex.Parabola
public import TopComb.Graph.DistanceSpheres
public import TopComb.Polytopes.GraphDiameter
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The diameters of the graphs of polygons

A polytope of dimension two has as many facets as vertices, every vertex has exactly two neighbors,
and the diameter of its graph is half of the number of its facets, rounded down.

* `TopComb.Polytopes.ncard_facets_mem_eq_two`: every vertex of a polygon lies on two facets.
* `TopComb.Polytopes.ncard_facets_eq_ncard_extremePoints`: a polygon has as many facets as vertices.
* `TopComb.Polytopes.diam_graph_of_affineDim_eq_two`: **the diameter of the graph of a polygon with
  `n` facets is `⌊n / 2⌋`**. The upper bound uses that the graph is 2-connected, the lower bound
  that all degrees are two; no cyclic order of the vertices is needed.
* `TopComb.Polytopes.exists_isPolytope_two`: there are polygons with any number `n ≥ 3` of facets.
* `TopComb.Polytopes.maxDiam_two`: hence `maxDiam 2 n = ⌊n / 2⌋` for `n ≥ 3`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.3.
-/

public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- A nonempty polytope of dimension `d` has more than `d` vertices. -/
theorem affineDim_lt_ncard_extremePoints (hP : IsPolytope P) (hne : P.Nonempty) :
    affineDim P < (P.extremePoints ℝ).ncard := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have h := (isVertexConnected_graph hP hne).add_one_le_natCard
  rwa [Nat.card_coe_set_eq] at h

/-- A polytope of dimension one has two vertices. -/
theorem ncard_extremePoints_of_affineDim_eq_one (hP : IsPolytope P) (hd : affineDim P = 1) :
    (P.extremePoints ℝ).ncard = 2 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  refine le_antisymm ?_ ?_
  swap
  · have := affineDim_lt_ncard_extremePoints hP hne
    omega
  obtain ⟨F, G, -, hFG⟩ := exists_pair_of_affineDim_eq_one hP hd
  have h1 : (Subtype.val '' ({F, G} : Set (FaceLattice P))).ncard ≤ 2 :=
    (ncard_image_le (toFinite _)).trans (ncard_insert_le F {G} |>.trans (by rw [ncard_singleton]))
  refine le_trans (ncard_le_ncard_of_injOn (fun v => ({v} : Set E)) (fun v hv => ?_)
    (fun v _ w _ h => singleton_injective h) ((toFinite _).image _)) h1
  rw [← hFG]
  refine ⟨⟨{v}, (isFace_singleton_iff hP).2 hv⟩, ⟨?_, ?_⟩, rfl⟩
  · exact bot_lt_iff_ne_bot.2 (FaceLattice.ne_bot_iff.2 (singleton_nonempty v))
  · refine lt_top_iff_ne_top.2 fun h => ?_
    have h2 : ({v} : Set E) = P := congrArg Subtype.val h
    rw [← h2, affineDim_singleton] at hd
    exact zero_ne_one hd

/-- **Every vertex of a polygon lies on exactly two facets.** -/
theorem ncard_facets_mem_eq_two (hP : IsPolytope P) (hd : affineDim P = 2) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : {H | IsFacet P H ∧ v ∈ H}.ncard = 2 := by
  have := Fact.mk hP
  have hvP : v ∈ P := hv.1
  let x : FaceLattice P := ⟨{v}, (isFace_singleton_iff hP).2 hv⟩
  have hx : faceRank x.1 = 1 := by
    rw [faceRank_of_nonempty (singleton_nonempty v), affineDim_singleton]
  have hy : faceRank (⊤ : FaceLattice P).1 = 3 := by
    change faceRank P = 3
    rw [faceRank_of_nonempty ⟨v, hvP⟩, hd]
  obtain ⟨A, B, hAB, hoo⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1
    (isThinPoset_faceLattice (P := P)) x ⊤ le_top (by rw [grade_faceLattice, grade_faceLattice,
      hx, hy])
  have key : {H | IsFacet P H ∧ v ∈ H} = {A.1, B.1} := by
    have h1 : ({A.1, B.1} : Set (Set E)) = Subtype.val '' Ioo x ⊤ := by rw [hoo, image_pair]
    rw [h1]
    ext H
    constructor
    · rintro ⟨hH, hvH⟩
      refine ⟨⟨H, hH.1⟩, ⟨lt_of_le_of_ne (singleton_subset_iff.2 hvH) fun h => ?_,
        lt_top_iff_ne_top.2 fun h => hH.2.2.1 (congrArg Subtype.val h)⟩, rfl⟩
      have h2 : {v} = H := congrArg Subtype.val h
      have h3 := hH.2.2.2
      rw [← h2, affineDim_singleton, hd] at h3
      omega
    · rintro ⟨G, ⟨hxG, hG⟩, rfl⟩
      have h2 := faceRank_lt hP hxG
      have h3 := faceRank_lt hP hG
      have hvG : v ∈ G.1 := singleton_subset_iff.1 (FaceLattice.le_iff.1 hxG.le)
      refine ⟨⟨G.2, ⟨v, hvG⟩, fun h => hG.ne (Subtype.ext h), ?_⟩, hvG⟩
      rw [hx] at h2
      rw [hy] at h3
      rw [faceRank_of_nonempty ⟨v, hvG⟩] at h2 h3
      omega
  rw [key, ncard_pair fun h => hAB (Subtype.ext h)]

/-- Every vertex of a polygon has at most two neighbors. -/
theorem ncard_neighborSet_graph_le_two (hP : IsPolytope P) (hd : affineDim P = 2)
    (v : P.extremePoints ℝ) : ((graph P).neighborSet v).ncard ≤ 2 := by
  rw [← ncard_facets_mem_eq_two hP hd v.2]
  refine ncard_le_ncard_of_injOn (fun w => segment ℝ (v : E) w) (fun w hw => ?_)
    (fun w hw w' hw' h => ?_) ((finite_facets hP).subset fun _ h => h.1)
  · have hw' : (graph P).Adj v w := hw
    have h1 : affineDim (segment ℝ (v : E) w) = 1 := by
      rw [← convexHull_pair, affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
      exact vsub_ne_zero.2 fun h => hw'.1 (Subtype.ext h)
    refine ⟨⟨hw'.2, ⟨v, left_mem_segment ℝ _ _⟩, fun h => ?_, by rw [h1, hd]⟩,
      left_mem_segment ℝ _ _⟩
    rw [h, hd] at h1
    norm_num at h1
  · have hw1 : (graph P).Adj v w := hw
    have hw2 : (graph P).Adj v w' := hw'
    have h1 : (w : E) ∈ (segment ℝ (v : E) w').extremePoints ℝ := by
      rw [hw2.2.extremePoints_eq]
      have h2 : segment ℝ (v : E) w = segment ℝ (v : E) w' := h
      exact ⟨w.2, h2 ▸ right_mem_segment ℝ _ _⟩
    rw [← convexHull_pair] at h1
    rcases extremePoints_convexHull_subset h1 with h2 | h2
    · exact absurd (Subtype.ext h2.symm) hw1.1
    · exact Subtype.ext h2

/-- **A polygon has as many facets as vertices.** -/
theorem ncard_facets_eq_ncard_extremePoints (hP : IsPolytope P) (hd : affineDim P = 2) :
    {H | IsFacet P H}.ncard = (P.extremePoints ℝ).ncard := by
  classical
  have hfin := finite_facets hP
  have hfin' := hP.extremePoints_finite
  have h1 : ∀ v ∈ hfin'.toFinset,
      (hfin.toFinset.bipartiteAbove (fun v H => v ∈ H) v).card = 2 := fun v hv => by
    rw [← ncard_facets_mem_eq_two hP hd (hfin'.mem_toFinset.1 hv), ← ncard_coe_finset]
    congr 1
    ext H
    simp
  have h2 : ∀ H ∈ hfin.toFinset,
      (hfin'.toFinset.bipartiteBelow (fun v H => v ∈ H) H).card = 2 := fun H hH => by
    have hH : IsFacet P H := hfin.mem_toFinset.1 hH
    rw [← ncard_extremePoints_of_affineDim_eq_one (hP.of_isFace hH.1)
      (by have := hH.2.2.2; omega), ← ncard_coe_finset]
    congr 1
    ext v
    simp only [Finset.mem_coe, Finset.mem_bipartiteBelow, Finite.mem_toFinset]
    exact (mem_extremePoints_face hH.1).symm
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := hfin'.toFinset)
    (t := hfin.toFinset) fun (v : E) (H : Set E) => v ∈ H
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    ← ncard_eq_toFinset_card _ hfin, ← ncard_eq_toFinset_card _ hfin'] at h
  simp only [smul_eq_mul] at h
  omega

/-- **The diameter of the graph of a polygon** with `n` facets is `⌊n / 2⌋`. -/
theorem diam_graph_of_affineDim_eq_two (hP : IsPolytope P) (hd : affineDim P = 2) :
    (graph P).diam = {H | IsFacet P H}.ncard / 2 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hcard : Nat.card (P.extremePoints ℝ) = {H | IsFacet P H}.ncard := by
    rw [Nat.card_coe_set_eq, ncard_facets_eq_ncard_extremePoints hP hd]
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
  refine le_antisymm ((diam_graph_le_iff hP).2 fun u w => ?_) ?_
  · rcases eq_or_ne u w with rfl | huw
    · simp
    have h := (isVertexConnected_graph hP hne).mul_dist_sub_one_add_two_le_card
      (preconnected_graph hP u w) huw
    rw [hd, hcard] at h
    omega
  · have h := SimpleGraph.card_le_two_mul_add_one (ncard_neighborSet_graph_le_two hP hd)
      (preconnected_graph hP ⟨v, hv⟩) (dist_graph_le_diam hP ⟨v, hv⟩)
    rw [hcard] at h
    omega

/-- **Polygons**: for every `n ≥ 3` there is a polytope of dimension two in the plane with `n`
facets. -/
theorem exists_isPolytope_two {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)), IsPolytope P ∧ affineDim P = 2 ∧
      {H | IsFacet P H}.ncard = n := by
  classical
  obtain ⟨p, hp, hconv⟩ := exists_convex_position_plane (Fin n)
  let P := convexHull ℝ (range p)
  have hP : IsPolytope P := ⟨(finite_range p).toFinset, by rw [Finite.coe_toFinset]⟩
  have hext : P.extremePoints ℝ = range p := by
    refine Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i, rfl⟩
    have h1 : p '' (p ⁻¹' P.extremePoints ℝ) = P.extremePoints ℝ :=
      image_preimage_eq_of_subset extremePoints_convexHull_subset
    change i ∈ p ⁻¹' P.extremePoints ℝ
    refine (hconv _ i).1 ?_
    rw [h1, ← hP.convexHull_extremePoints]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hcard : (P.extremePoints ℝ).ncard = n := by
    rw [hext, ← image_univ, ncard_image_of_injective _ hp, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hd : affineDim P = 2 := by
    have h2 : affineDim P ≤ 2 := by
      have := Submodule.finrank_le (vectorSpan ℝ P)
      rwa [finrank_euclideanSpace_fin] at this
    by_contra hne
    rcases Nat.lt_or_ge (affineDim P) 1 with h | h
    · have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
      have h0 : P.Subsingleton := affineDim_eq_zero_iff_subsingleton.1 (by omega)
      have := ncard_le_one_iff_subsingleton.2
        (h0.anti (extremePoints_subset (𝕜 := ℝ)))
      omega
    · have := ncard_extremePoints_of_affineDim_eq_one hP (by omega)
      omega
  exact ⟨P, hP, hd, by rw [ncard_facets_eq_ncard_extremePoints hP hd, hcard]⟩

/-- **The largest diameter in dimension two** is `⌊n / 2⌋` for `n ≥ 3`. -/
theorem maxDiam_two {n : ℕ} (hn : 3 ≤ n) : maxDiam 2 n = n / 2 := by
  refine le_antisymm (maxDiam_le_iff.2 fun P hP hd hPn => ?_) ?_
  · rw [diam_graph_of_affineDim_eq_two hP hd]
    exact Nat.div_le_div_right hPn
  · obtain ⟨P, hP, hd, hPn⟩ := exists_isPolytope_two hn
    have h := diam_graph_le_maxDiam hP hPn.le
    rwa [diam_graph_of_affineDim_eq_two hP hd, hPn, hd] at h

end TopComb.Polytopes
