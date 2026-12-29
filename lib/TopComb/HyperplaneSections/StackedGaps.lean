module

public import TopComb.HyperplaneSections.StackedSections
public import TopComb.Planar.DeltaWyeReducible
public import TopComb.Polytopes.SteinitzTheorem

/-!
# Gaps of polytopes with all facets stacked

A simplicial `d`-polytope stays a simplicial `d`-polytope if pyramids are stacked onto all of its
facets, and the number `d + 1` is a gap after the stacking if it is not the number of vertices of a
section before, or if the polytope is a simplex. Repeated stacking gives infinitely many
`d`-polytopes with a gap whose graphs are not `(d + 1)`-connected.

* `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy`: a section of the stacked
  polytope has at most `d` vertices, or at least `d + 2` vertices, or the same vertices as the
  section of `P` by the same hyperplane.
* `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps`: **if `d + 1` is a gap of the
  simplicial `d`-polytope `P`, then also of the polytope with all facets stacked**
  (arXiv:2412.12419, Lemma 3.3, for simplicial polytopes).
* `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex`: `d + 1` is a gap of
  the simplex with all facets stacked.
* `TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps`,
  `TopComb.HyperplaneSections.infinite_ncard_extremePoints_three`: **infinitely many polytopes with
  a gap whose graphs are only `d`-connected** (arXiv:2412.12419, Theorem 1.3, for `d = 3`).

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 3.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.HyperplaneSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q F G : Set E} {y : Set E → E} {𝒢 : Set (Set E)} {l : E →ₗ[ℝ] ℝ} {c : ℝ} {v w : E}

/-- The numbers of vertices of the sections of a polytope are bounded. -/
theorem bddAbove_sectionVertexNumbers (hP : IsPolytope P) : BddAbove (sectionVertexNumbers P) := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine ⟨Nat.card (P.extremePoints ℝ) + Nat.card (P.extremePoints ℝ × P.extremePoints ℝ), ?_⟩
  rintro m hm
  obtain ⟨-, l, c, -, rfl⟩ := (mem_sectionVertexNumbers_iff' hP).1 hm
  exact Nat.add_le_add (ncard_le_card _) (ncard_le_card _)

/-- The number of vertices of a proper face of a simplicial polytope is at most the dimension. -/
theorem ncard_extremePoints_le_of_isSimplicial (hP : IsPolytope P) (hs : IsSimplicial P)
    (hG : IsFace P G) (hGP : G ≠ P) : (G.extremePoints ℝ).ncard ≤ affineDim P := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨F, hF, hGF⟩ := exists_isFacet_superset hP hG hne hGP
  have h1 := (isSimplicial_iff_isSimplex hP).1 hs F hF.1 hF.2.2.1
  have h2 := (isSimplex_iff_ncard_extremePoints h1.1).1 h1
  rw [faceRank_of_nonempty hF.2.1, hF.2.2.2] at h2
  rw [← h2]
  refine ncard_le_ncard (fun v hv => ?_) h1.1.extremePoints_finite
  exact (mem_extremePoints_face hF.1).2 ⟨((mem_extremePoints_face hG).1 hv).1, hGF hv.1⟩

/-- If vertices of `P` lie strictly on both sides of the hyperplane, then the section has at least
as many vertices as the dimension of `P`. -/
theorem affineDim_le_ncard_crossings (hP : IsPolytope P) (ha : ∃ a ∈ P.extremePoints ℝ, l a < c)
    (hb : ∃ b ∈ P.extremePoints ℝ, c < l b) : affineDim P ≤ (crossings P l c).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  obtain ⟨a, ha, hac⟩ := ha
  obtain ⟨b, hb, hbc⟩ := hb
  rw [ncard_crossings hP]
  exact le_cutNumber_of_isVertexConnected (isVertexConnected_graph hP ⟨a, ha.1⟩)
    (f := fun v => l v) ⟨⟨a, ha⟩, hac⟩ ⟨⟨b, hb⟩, hbc⟩

/-- An `l`-increasing edge in a polytope of positive dimension, for a suitable functional `l`. -/
theorem exists_edge_and_functional (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    ∃ v ∈ P.extremePoints ℝ, ∃ w ∈ P.extremePoints ℝ, ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ),
      IsFace P (segment ℝ v w) ∧ l v < c ∧ c < l w := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have h1 : 1 < (P.extremePoints ℝ).ncard :=
    hd.trans_lt (affineDim_lt_ncard_extremePoints hP hne)
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard hP.extremePoints_finite).1 h1
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point hab
  obtain ⟨u, hu, hne', hface, huc⟩ :=
    exists_edge_gt (l := l.toLinearMap) hP ha le_rfl hb hl hab.symm
  obtain ⟨c, hc1, hc2⟩ := exists_between huc
  exact ⟨a, ha, u, hu, l.toLinearMap, c, hface, hc1, hc2⟩

namespace IsFacetStacking

variable (hP : IsPolytope P) (hd : 3 ≤ affineDim P)

include hP hd

/-- If a hyperplane crosses an edge of `P`, then the section of the polytope with all facets stacked
has at least `d + 2` vertices. -/
theorem add_two_le (h : IsFacetStacking P y {F | IsFacet P F} Q) (hv : v ∈ P.extremePoints ℝ)
    (hw : w ∈ P.extremePoints ℝ) (hface : IsFace P (segment ℝ v w)) (hvc : l v < c)
    (hwc : c < l w) : affineDim P + 2 ≤ (crossings Q l c).ncard :=
  (Nat.add_le_add (affineDim_le_ncard_crossings hP ⟨v, hv, hvc⟩ ⟨w, hw, hwc⟩)
    (two_le_ncard_crossedFacets hP hd hv hw hface hvc hwc)).trans
    (h.ncard_crossings_add_le hP hd l c)

/-- A polytope of dimension `d` with all facets stacked has a section with at least `d + 2`
vertices. -/
theorem add_two_le_maxSectionVertices (h : IsFacetStacking P y {F | IsFacet P F} Q) :
    affineDim P + 2 ≤ maxSectionVertices Q := by
  have hQ := h.isPolytope hP
  obtain ⟨v, hv, w, hw, l, c, hface, hvc, hwc⟩ := exists_edge_and_functional hP (by omega)
  have h1 := h.add_two_le hP hd hv hw hface hvc hwc
  refine h1.trans (le_csSup (bddAbove_sectionVertexNumbers hQ) ?_)
  exact (mem_sectionVertexNumbers_iff' hQ).2 ⟨by omega, l, c, fun h0 => by
    rw [h0] at hvc hwc
    exact lt_asymm hvc hwc, (ncard_crossings hQ l c).symm⟩

variable (hs : IsSimplicial P)

include hs

/-- **Sections of a simplicial polytope with all facets stacked**: a section by a hyperplane that
does not contain the polytope has at most `d` vertices, or at least `d + 2` vertices, or it has the
same vertices as the section of `P`, and the hyperplane separates vertices of `P` but crosses no
facet of `P`. -/
theorem ncard_crossings_trichotomy (h : IsFacetStacking P y {F | IsFacet P F} Q)
    (hne : ∃ x ∈ Q, l x ≠ c) : (crossings Q l c).ncard ≤ affineDim P ∨
      affineDim P + 2 ≤ (crossings Q l c).ncard ∨
      (crossings Q l c = crossings P l c ∧ crossedFacets {F | IsFacet P F} l c = ∅ ∧
        (∃ a ∈ P.extremePoints ℝ, l a < c) ∧ ∃ b ∈ P.extremePoints ℝ, c < l b) := by
  have hQ := h.isPolytope hP
  by_cases hsep : (∃ a ∈ P.extremePoints ℝ, l a < c) ∧ ∃ b ∈ P.extremePoints ℝ, c < l b
  · right
    rcases (crossedFacets {F | IsFacet P F} l c).eq_empty_or_nonempty with h1 | h1
    · exact Or.inr ⟨h.crossings_eq hP hd hsep.1 hsep.2 h1, h1, hsep⟩
    · obtain ⟨F, hF, ⟨a, ha, hac⟩, b, hb, hbc⟩ := h1
      have hF' : IsFacet P F := hF
      have h2 := (isSimplicial_iff_isSimplex hP).1 hs F hF'.1 hF'.2.2.1
      have h3 := h2.isFace_convexHull (pair_subset ha hb)
      rw [convexHull_pair] at h3
      exact Or.inl (h.add_two_le hP hd ((mem_extremePoints_face hF'.1).1 ha).1
        ((mem_extremePoints_face hF'.1).1 hb).1 (hF'.1.trans hP h3) hac hbc)
  · left
    rcases h.exists_of_not_separated hP hd hne hsep with ⟨G, hG, hGQ, h1⟩ | ⟨F, hF, h1⟩
    · rw [h1, ← h.affineDim_eq hP]
      exact ncard_extremePoints_le_of_isSimplicial hQ (h.isSimplicial hP hs) hG hGQ
    · have hF' : IsFacet P F := hF
      exact h1.trans (ncard_extremePoints_le_of_isSimplicial hP hs hF'.1 hF'.2.2.1)

end IsFacetStacking

namespace IsAllFacetsStacking

variable (hP : IsPolytope P) (h : IsAllFacetsStacking P Q)

include hP h

theorem isPolytope : IsPolytope Q := h.elim fun _ h => h.isPolytope hP

theorem affineDim_eq : affineDim Q = affineDim P := h.elim fun _ h => h.affineDim_eq hP

theorem isSimplicial (hs : IsSimplicial P) : IsSimplicial Q :=
  h.elim fun _ h => h.isSimplicial hP hs

/-- Stacking pyramids onto all facets gives a polytope with more vertices. -/
theorem ncard_extremePoints_lt (hd : 2 ≤ affineDim P) :
    (P.extremePoints ℝ).ncard < (Q.extremePoints ℝ).ncard := by
  obtain ⟨y, h⟩ := h
  obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos hP (by omega) 0
  refine ncard_lt_ncard ⟨h.extremePoints_subset hP hd, fun h1 => ?_⟩
    (h.isPolytope hP).extremePoints_finite
  exact h.apex_notMem hP (F := F) hF (h1 (h.apex_mem_extremePoints hP hd (F := F) hF)).1

/-- **The graph is only `d`-connected**: an apex over a facet of a simplicial `d`-polytope has
exactly `d` neighbors. -/
theorem not_isVertexConnected (hd : 3 ≤ affineDim P) (hs : IsSimplicial P) :
    ¬ (graph Q).IsVertexConnected (affineDim P + 1) := by
  obtain ⟨y, h⟩ := h
  obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos hP (by omega) 0
  intro hG
  have hy := h.apex_mem_extremePoints hP (by omega) (F := F) hF
  have h1 := le_encard_neighborSet_of_isVertexConnected hG ⟨y F, hy⟩
  have h2 : Subtype.val '' (graph Q).neighborSet ⟨y F, hy⟩ ⊆ F.extremePoints ℝ := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : (graph Q).Adj ⟨y F, hy⟩ u := hu
    have hne : (u : E) ≠ y F := fun h3 => hu'.1 (Subtype.ext h3.symm)
    exact inter_extremePoints_subset_extremePoints_of_subset
      (hF.1.subset.trans (h.subset hP))
      ⟨(h.isFace_segment_apex_iff hP hd (F := F) hF u.2 hne).1 hu'.2, u.2⟩
  have h3 := encard_le_encard h2
  rw [Subtype.val_injective.encard_image,
    ← (hP.of_isFace hF.1).extremePoints_finite.cast_ncard_eq] at h3
  have h4 : affineDim P + 1 ≤ (F.extremePoints ℝ).ncard := by exact_mod_cast h1.trans h3
  have h5 := ncard_extremePoints_le_of_isSimplicial hP hs hF.1 hF.2.2.1
  omega

variable (hfull : affineDim P = Module.finrank ℝ E) (hd : 3 ≤ affineDim P) (hs : IsSimplicial P)

include hfull hd hs

/-- **The number `d + 1` stays a gap** (arXiv:2412.12419, Lemma 3.3, for simplicial polytopes). Let
`P` be a simplicial `d`-polytope in a `d`-dimensional space, `d ≥ 3`. If no section of `P` by a
hyperplane has exactly `d + 1` vertices, then `d + 1` is a gap of the polytope with all facets
stacked. -/
theorem mem_sectionGaps_of_notMem (hgap : affineDim P + 1 ∉ sectionVertexNumbers P) :
    affineDim P + 1 ∈ sectionGaps Q := by
  obtain ⟨y, h⟩ := h
  have hQ := h.isPolytope hP
  refine ⟨by omega, ?_, fun hmem => ?_⟩
  · exact (Nat.le_succ _).trans (h.add_two_le_maxSectionVertices hP hd)
  · obtain ⟨-, l, c, hl, h1⟩ := (mem_sectionVertexNumbers_iff' hQ).1 hmem
    rw [← ncard_crossings hQ] at h1
    have hne := exists_mem_apply_ne ((h.affineDim_eq hP).trans hfull) hl c
    rcases h.ncard_crossings_trichotomy hP hd hs hne with h2 | h2 | ⟨h2, -⟩
    · omega
    · omega
    · refine hgap ((mem_sectionVertexNumbers_iff' hP).2 ⟨by omega, l, c, hl, ?_⟩)
      rw [← ncard_crossings hP, ← h2, h1]

/-- **Gaps of polytopes with all facets stacked** (arXiv:2412.12419, Lemma 3.3, for simplicial
polytopes): if `d + 1` is a gap of the simplicial `d`-polytope `P`, then it is also a gap of the
polytope with all facets stacked. -/
theorem mem_sectionGaps (hgap : affineDim P + 1 ∈ sectionGaps P) :
    affineDim P + 1 ∈ sectionGaps Q :=
  h.mem_sectionGaps_of_notMem hP hfull hd hs hgap.2.2

end IsAllFacetsStacking

/-- **The simplex with all facets stacked** has the gap `d + 1`, for `d ≥ 3`. For `d = 3` this is
arXiv:2412.12419, Proposition 3.2, for the tetrahedron. -/
theorem IsAllFacetsStacking.mem_sectionGaps_of_isSimplex (hP : IsSimplex P)
    (h : IsAllFacetsStacking P Q) (hfull : affineDim P = Module.finrank ℝ E)
    (hd : 3 ≤ affineDim P) : affineDim P + 1 ∈ sectionGaps Q := by
  obtain ⟨y, h⟩ := h
  have hQ := h.isPolytope hP.1
  have hedge {v w : E} (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) :
      IsFace P (segment ℝ v w) := by
    rw [← convexHull_pair]
    exact hP.isFace_convexHull (pair_subset hv hw)
  refine ⟨by omega, ?_, fun hmem => ?_⟩
  · exact (Nat.le_succ _).trans (h.add_two_le_maxSectionVertices hP.1 hd)
  · obtain ⟨-, l, c, hl, h1⟩ := (mem_sectionVertexNumbers_iff' hQ).1 hmem
    rw [← ncard_crossings hQ] at h1
    have hne := exists_mem_apply_ne ((h.affineDim_eq hP.1).trans hfull) hl c
    rcases h.ncard_crossings_trichotomy hP.1 hd hP.isSimplicial hne with
      h2 | h2 | ⟨-, -, ⟨a, ha, hac⟩, b, hb, hbc⟩
    · omega
    · omega
    · have := h.add_two_le hP.1 hd ha hb (hedge ha hb) hac hbc
      omega

/-! ### Infinitely many polytopes -/

/-- For every `m` there is a simplicial `d`-polytope with more than `m` vertices for which `d + 1`
is a gap, although its graph is not `(d + 1)`-connected. -/
theorem exists_mem_sectionGaps_not_isVertexConnected {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ affineDim P = d ∧ IsSimplicial P ∧
      m < (P.extremePoints ℝ).ncard ∧ (graph P).IsVertexConnected d ∧
      ¬ (graph P).IsVertexConnected (d + 1) ∧ d + 1 ∈ sectionGaps P := by
  have hbal {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hdim : affineDim P = d) :
      (graph P).IsVertexConnected d := by
    have hne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hdim
      omega
    simpa only [hdim] using isVertexConnected_graph hP hne
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  induction m with
  | zero =>
    obtain ⟨T, hT, hdim, -⟩ := exists_isSimplex_hasRationalVertices d
    obtain ⟨Q, h⟩ := exists_isAllFacetsStacking hT.1
    have h1 := h.mem_sectionGaps_of_isSimplex hT (hdim.trans hfin.symm) (by omega)
    have h2 := h.not_isVertexConnected hT.1 (by omega) hT.isSimplicial
    rw [hdim] at h1 h2
    exact ⟨Q, h.isPolytope hT.1, (h.affineDim_eq hT.1).trans hdim,
      h.isSimplicial hT.1 hT.isSimplicial,
      (Nat.zero_le _).trans_lt (h.ncard_extremePoints_lt hT.1 (by omega)),
      hbal (h.isPolytope hT.1) ((h.affineDim_eq hT.1).trans hdim), h2, h1⟩
  | succ m ih =>
    obtain ⟨P, hP, hdim, hs, hm, -, -, hgap⟩ := ih
    obtain ⟨Q, h⟩ := exists_isAllFacetsStacking hP
    have h1 := h.mem_sectionGaps hP (hdim.trans hfin.symm) (by omega) hs (by rwa [hdim])
    have h2 := h.not_isVertexConnected hP (by omega) hs
    rw [hdim] at h1 h2
    exact ⟨Q, h.isPolytope hP, (h.affineDim_eq hP).trans hdim, h.isSimplicial hP hs,
      (Nat.succ_le_of_lt hm).trans_lt (h.ncard_extremePoints_lt hP (by omega)),
      hbal (h.isPolytope hP) ((h.affineDim_eq hP).trans hdim), h2, h1⟩

/-- **Infinitely many polytopes with a gap whose graphs are only `d`-connected**: for `d ≥ 3` the
`d`-polytopes with the gap `d + 1` whose graphs are `d`-connected, but not `(d + 1)`-connected, have
infinitely many different numbers of vertices. -/
theorem infinite_ncard_extremePoints_of_mem_sectionGaps {d : ℕ} (hd : 3 ≤ d) :
    {n | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ affineDim P = d ∧
      (graph P).IsVertexConnected d ∧ ¬ (graph P).IsVertexConnected (d + 1) ∧
      d + 1 ∈ sectionGaps P ∧ (P.extremePoints ℝ).ncard = n}.Infinite := by
  refine infinite_of_forall_exists_gt fun m => ?_
  obtain ⟨P, hP, hdim, -, hm, h1, h2, h3⟩ := exists_mem_sectionGaps_not_isVertexConnected hd m
  exact ⟨_, ⟨P, hP, hdim, h1, h2, h3, rfl⟩, hm⟩

/-- **Infinitely many only 3-connected polytopes with a gap** (arXiv:2412.12419, Theorem 1.3): the
3-polytopes with at least one gap whose graphs are 3-connected, but not 4-connected, have infinitely
many different numbers of vertices. -/
theorem infinite_ncard_extremePoints_three :
    {n | ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (graph P).IsVertexConnected 3 ∧ ¬ (graph P).IsVertexConnected 4 ∧
      (sectionGaps P).Nonempty ∧ (P.extremePoints ℝ).ncard = n}.Infinite := by
  refine (infinite_ncard_extremePoints_of_mem_sectionGaps le_rfl).mono ?_
  rintro n ⟨P, hP, hdim, h1, h2, h3, h4⟩
  exact ⟨P, hP, hdim, h1, h2, ⟨4, h3⟩, h4⟩

end TopComb.HyperplaneSections
