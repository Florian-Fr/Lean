module

public import TopComb.Polytopes.HalfspaceCuts
public import TopComb.Polytopes.CombinatorialPolarity
public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.FaceFigures

/-!
# The facet graph of a polytope

The facet graph of a polytope `P` of dimension `d` has the facets of `P` as vertices; two facets are
adjacent if they meet in a face of dimension `d - 2`. For `d = 3` these are the pairs of facets with
a common edge.

* `TopComb.Polytopes.facetGraph P`: the facet graph, on the type of the facets.
* `TopComb.Polytopes.graphIsoFacetGraph`: **the graph of a polytope is the facet graph of every
  combinatorially polar polytope**.
* `TopComb.Polytopes.facet_eq_or_eq_of_ridge`: at most two facets contain a given face of dimension
  `d - 2`.
* **The facet graph of a polytope that is cut by a half-space.** Let the hyperplane `f = c` properly
  separate two points of `P`, and let every facet of `P` have a point with `f > c`. Then the facets
  of the part of `P` where `f ≥ c` are the section by the hyperplane and the parts of the facets of
  `P` (`TopComb.Polytopes.cutFacet`, `TopComb.Polytopes.bijective_cutFacet`). Two of the latter
  are adjacent if and only if the two facets of `P` are adjacent and have a common point with
  `f > c`
  (`TopComb.Polytopes.facetGraph_cut_adj_iff`), and the section is adjacent to the parts of the
  facets with a point where `f < c` (`TopComb.Polytopes.facetGraph_cut_adj_level_iff`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 4.1.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

/-- **The facet graph** of a polytope `P`: its vertices are the facets of `P`, and two facets are
adjacent if they meet in a face whose dimension is `dim P - 2` (in the empty face for
`dim P = 1`). -/
def facetGraph {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    SimpleGraph {F : Set E // IsFacet P F} where
  Adj F G := F ≠ G ∧ faceRank (F.1 ∩ G.1) + 2 = faceRank P
  symm := ⟨fun F G h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem facetGraph_adj {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}
    {F G : {F : Set E // IsFacet P F}} :
    (facetGraph P).Adj F G ↔ F ≠ G ∧ faceRank (F.1 ∩ G.1) + 2 = faceRank P :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F G H K : Set E}

omit [FiniteDimensional ℝ E] in
/-- For a polytope of dimension three, two different facets are adjacent if and only if they have an
edge in common. -/
theorem facetGraph_adj_iff_affineDim_eq_one (hd : affineDim P = 3)
    {F G : {F : Set E // IsFacet P F}} :
    (facetGraph P).Adj F G ↔ F ≠ G ∧ affineDim (F.1 ∩ G.1) = 1 := by
  have hP : faceRank P = affineDim P + 1 := faceRank_of_nonempty (F.2.2.1.mono F.2.1.subset)
  rw [facetGraph_adj, hP, hd]
  refine and_congr_right fun _ => ?_
  rcases (F.1 ∩ G.1).eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [faceRank_of_nonempty h]
    omega

omit [FiniteDimensional ℝ E] in
/-- For a polytope of dimension at least two, two different facets are adjacent if and only if their
intersection is a facet of one of them. -/
theorem facetGraph_adj_iff_isFacet (hd : 2 ≤ affineDim P) {F G : {F : Set E // IsFacet P F}} :
    (facetGraph P).Adj F G ↔ IsFacet F.1 (F.1 ∩ G.1) := by
  have hF := F.2.2.2.2
  have hP : faceRank P = affineDim P + 1 := faceRank_of_nonempty (F.2.2.1.mono F.2.1.subset)
  rw [facetGraph_adj, hP]
  constructor
  · rintro ⟨-, h⟩
    have hne : (F.1 ∩ G.1).Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty.1 h', faceRank_empty] at h
      omega
    rw [faceRank_of_nonempty hne] at h
    refine ⟨isFace_of_subset (F.2.1.inter G.2.1) F.2.1 inter_subset_left, hne, fun h' => ?_,
      by omega⟩
    rw [h'] at h
    omega
  · rintro ⟨-, hne, hne', h⟩
    refine ⟨fun h' => hne' (by rw [h', inter_self]), ?_⟩
    rw [faceRank_of_nonempty hne]
    omega

/-- Two different vertices are adjacent if and only if the smallest face that contains both has
dimension one. -/
theorem graph_adj_iff_faceRank [Fact (IsPolytope P)] (hP : IsPolytope P)
    {u v : P.extremePoints ℝ} : (graph P).Adj u v ↔
      u ≠ v ∧ faceRank (vertexFace hP u.2 ⊔ vertexFace hP v.2 : FaceLattice P).1 = 2 := by
  rw [graph_adj]
  refine and_congr_right fun huv => ?_
  have huv' : (u : E) ≠ v := fun h => huv (Subtype.ext h)
  set S : FaceLattice P := vertexFace hP u.2 ⊔ vertexFace hP v.2 with hS
  have hu : (u : E) ∈ S.1 := (show vertexFace hP u.2 ≤ S from le_sup_left) rfl
  have hv : (v : E) ∈ S.1 := (show vertexFace hP v.2 ≤ S from le_sup_right) rfl
  have hSP := hP.of_isFace S.2
  have hsub : segment ℝ (u : E) v ⊆ S.1 := hSP.convex.segment_subset hu hv
  constructor
  · intro h
    have hle : S ≤ ⟨segment ℝ (u : E) v, h⟩ :=
      sup_le (singleton_subset_iff.2 (left_mem_segment ℝ _ _))
        (singleton_subset_iff.2 (right_mem_segment ℝ _ _))
    rw [show S.1 = segment ℝ (u : E) v from Subset.antisymm hle hsub,
      faceRank_of_nonempty ⟨_, left_mem_segment ℝ _ _⟩, affineDim_segment huv']
  · intro h
    rw [faceRank_of_nonempty ⟨_, hu⟩] at h
    obtain ⟨x, y, hxy, hSxy⟩ := exists_eq_segment_of_affineDim_eq_one hSP (by omega)
    have hmem {w : P.extremePoints ℝ} (hw : (w : E) ∈ S.1) : (w : E) = x ∨ (w : E) = y := by
      have h1 := (mem_extremePoints_face S.2).2 ⟨w.2, hw⟩
      rw [hSxy, extremePoints_segment_eq] at h1
      simpa using h1
    have : segment ℝ (u : E) v = S.1 := by
      rw [hSxy]
      rcases hmem hu with h1 | h1 <;> rcases hmem hv with h2 | h2
      · exact absurd (h1.trans h2.symm) huv'
      · rw [h1, h2]
      · rw [h1, h2, segment_symm]
      · exact absurd (h1.trans h2.symm) huv'
    rw [this]
    exact S.2

section Polar

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q : Set E'}

/-- The facet of `Q` that corresponds to a vertex of a combinatorially polar polytope `P`. -/
def polarFacet (hP : IsPolytope P) (hQ : IsPolytope Q) (hd : 1 ≤ affineDim Q)
    (e : FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) (v : P.extremePoints ℝ) :
    {F : Set E' // IsFacet Q F} :=
  ⟨(ofDual (e (vertexFace hP v.2))).1, (isFacet_orderIso_dual_iff hP hQ hd e _).2 ⟨v, v.2, rfl⟩⟩

/-- **The graph of a polytope is the facet graph of a combinatorially polar polytope**
(G. M. Ziegler, *Lectures on Polytopes*, Section 4.1). -/
noncomputable def graphIsoFacetGraph (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hd : 1 ≤ affineDim Q) (e : FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) :
    graph P ≃g facetGraph Q where
  toEquiv := Equiv.ofBijective (polarFacet hP hQ hd e) <| by
    constructor
    · intro u v h
      have h0 : ofDual (e (vertexFace hP u.2)) = ofDual (e (vertexFace hP v.2)) :=
        Subtype.ext (congrArg (fun F : {F : Set E' // IsFacet Q F} => F.1) h)
      exact Subtype.ext (singleton_injective (congrArg Subtype.val (e.injective h0)))
    · rintro ⟨F, hF⟩
      have h1 := e.apply_symm_apply (toDual (⟨F, hF.1⟩ : FaceLattice Q))
      obtain ⟨v, hv, h2⟩ := (isFacet_orderIso_dual_iff hP hQ hd e
        (e.symm (toDual ⟨F, hF.1⟩))).1 (by rw [h1]; exact hF)
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      have h3 : vertexFace hP hv = e.symm (toDual ⟨F, hF.1⟩) := Subtype.ext h2.symm
      change (ofDual (e (vertexFace hP hv))).1 = F
      rw [h3, h1]
      rfl
  map_rel_iff' := by
    intro u v
    have := Fact.mk hP
    have := Fact.mk hQ
    have hinj : polarFacet hP hQ hd e u = polarFacet hP hQ hd e v ↔ u = v := by
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      have h0 : ofDual (e (vertexFace hP u.2)) = ofDual (e (vertexFace hP v.2)) :=
        Subtype.ext (congrArg (fun F : {F : Set E' // IsFacet Q F} => F.1) h)
      exact Subtype.ext (singleton_injective (congrArg Subtype.val (e.injective h0)))
    change (facetGraph Q).Adj (polarFacet hP hQ hd e u) (polarFacet hP hQ hd e v) ↔ _
    rw [facetGraph_adj, graph_adj_iff_faceRank hP, Ne, hinj]
    refine and_congr_right fun _ => ?_
    have h1 := faceRank_add_faceRank_of_orderIso_dual hP hQ e
      (vertexFace hP u.2 ⊔ vertexFace hP v.2)
    rw [map_sup, ofDual_sup, FaceLattice.coe_inf] at h1
    change faceRank ((ofDual (e (vertexFace hP u.2))).1 ∩
      (ofDual (e (vertexFace hP v.2))).1) + 2 = _ ↔ _
    omega

@[simp]
theorem coe_graphIsoFacetGraph (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hd : 1 ≤ affineDim Q) (e : FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) (v : P.extremePoints ℝ) :
    (graphIsoFacetGraph hP hQ hd e v).1 = (ofDual (e (vertexFace hP v.2))).1 :=
  rfl

/-- **Combinatorially polar polytopes**: the graph of one is isomorphic to the facet graph of the
other. -/
theorem IsCombinatoriallyPolar.nonempty_graph_iso_facetGraph (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hd : 1 ≤ affineDim Q) (h : IsCombinatoriallyPolar P Q) :
    Nonempty (graph P ≃g facetGraph Q) :=
  h.map (graphIsoFacetGraph hP hQ hd)

end Polar

/-- **At most two facets contain a given ridge**: if the different facets `F` and `G` contain the
face `K` of dimension `dim P - 2`, then every facet that contains `K` is `F` or `G`. -/
theorem facet_eq_or_eq_of_ridge (hP : IsPolytope P) (hK : IsFace P K)
    (hd : faceRank K + 2 = faceRank P) (hF : IsFacet P F) (hG : IsFacet P G) (hH : IsFacet P H)
    (hFG : F ≠ G) (hKF : K ⊆ F) (hKG : K ⊆ G) (hKH : K ⊆ H) : H = F ∨ H = G := by
  have := Fact.mk hP
  obtain ⟨A, B, -, hAB⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1
    (isThinPoset_faceLattice (P := P)) ⟨K, hK⟩ ⊤ le_top (by
      rw [grade_faceLattice, grade_faceLattice]
      exact hd.symm)
  have key {J : Set E} (hJ : IsFacet P J) (hKJ : K ⊆ J) :
      (⟨J, hJ.1⟩ : FaceLattice P) ∈ ({A, B} : Set (FaceLattice P)) := by
    rw [← hAB]
    have hJP : faceRank P = faceRank J + 1 := by
      rw [faceRank_of_nonempty hJ.2.1, faceRank_of_nonempty (hJ.2.1.mono hJ.1.subset), hJ.2.2.2]
    refine ⟨lt_of_le_of_ne hKJ fun h => ?_, lt_of_le_of_ne le_top fun h => ?_⟩
    · have : K = J := congrArg Subtype.val h
      rw [this] at hd
      omega
    · exact hJ.2.2.1 (congrArg Subtype.val h)
  have h1 := key hF hKF
  have h2 := key hG hKG
  have h3 := key hH hKH
  have hne : (⟨F, hF.1⟩ : FaceLattice P) ≠ ⟨G, hG.1⟩ := fun h => hFG (congrArg Subtype.val h)
  have : (⟨H, hH.1⟩ : FaceLattice P) = ⟨F, hF.1⟩ ∨ (⟨H, hH.1⟩ : FaceLattice P) = ⟨G, hG.1⟩ := by
    simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
    grind
  exact this.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-! ### Cutting by a half-space -/

section Cut

variable {f : E →ₗ[ℝ] ℝ} {c : ℝ} {x : E}

/-- The section of `P` by the hyperplane `f = c` is a facet of the part of `P` where `f ≥ c`, if the
hyperplane properly separates two points of `P`. -/
theorem isFacet_level (hP : IsPolytope P) {x y : E} (hx : x ∈ P) (hxc : f x < c) (hy : y ∈ P)
    (hyc : c < f y) : IsFacet (upperPart P f c) {z ∈ P | f z = c} := by
  have h1 := affineDim_level_add_one hP hx hxc hy hyc
  have h2 : affineDim (upperPart P f c) = affineDim P := affineDim_inter_halfspace hP.convex hy hyc
  have h3 : {z ∈ P | f z = c} = {z ∈ upperPart P f c | f z ≤ c} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩, fun h => ⟨h.1.1, h.2.antisymm h.1.2⟩⟩
  refine ⟨h3 ▸ isFace_level P f c, ?_, fun h => ?_, h1.trans h2.symm⟩
  · have hc : c ∈ f '' P := by
      refine (hP.convex.linear_image f).ordConnected.out (mem_image_of_mem f hx)
        (mem_image_of_mem f hy) ⟨hxc.le, hyc.le⟩
    obtain ⟨z, hz, hzc⟩ := hc
    exact ⟨z, hz, hzc⟩
  · rw [h, h2] at h1
    omega

omit [FiniteDimensional ℝ E] in
/-- The part `f ≥ c` of a facet of `P` with a point where `f > c` is a facet of the part of `P`
where `f ≥ c`. -/
theorem isFacet_inter_upperPart (hP : IsPolytope P) (hF : IsFacet P F) (hx : x ∈ F)
    (hxc : c < f x) : IsFacet (upperPart P f c) (F ∩ {x | c ≤ f x}) := by
  have h1 : affineDim (upperPart P f c) = affineDim P :=
    affineDim_inter_halfspace hP.convex (hF.1.subset hx) hxc
  have h2 := affineDim_inter_halfspace (hP.of_isFace hF.1).convex hx hxc
  have h3 := hF.2.2.2
  refine ⟨isFace_inter_upperPart hF.1, ⟨x, hx, hxc.le⟩, fun h => ?_, by omega⟩
  rw [h] at h2
  omega

omit [FiniteDimensional ℝ E] in
/-- Different facets with points where `f > c` have different parts where `f ≥ c`. -/
theorem eq_of_inter_halfspace_eq (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G)
    {x y : E} (hx : x ∈ F) (hxc : c < f x) (hy : y ∈ G) (hyc : c < f y)
    (h : F ∩ {x | c ≤ f x} = G ∩ {x | c ≤ f x}) : F = G := by
  refine eq_of_affineSpan_eq hF hG ?_
  rw [← affineSpan_inter_halfspace (hP.of_isFace hF).convex hx hxc, h,
    affineSpan_inter_halfspace (hP.of_isFace hG).convex hy hyc]

/-- The facets of the part of `P` where `f ≥ c`: the section by the hyperplane `f = c` is the image
of `none`, and the part of the facet `F` of `P` is the image of `some F`. -/
def cutFacet (hP : IsPolytope P) (hx : ∃ x ∈ P, f x < c) (hy : ∃ y ∈ P, c < f y)
    (hF : ∀ F, IsFacet P F → ∃ x ∈ F, c < f x) :
    Option {F : Set E // IsFacet P F} → {F : Set E // IsFacet (upperPart P f c) F}
  | none => ⟨{z ∈ P | f z = c}, hx.elim fun _ hx => hy.elim fun _ hy =>
      isFacet_level hP hx.1 hx.2 hy.1 hy.2⟩
  | some F => ⟨F.1 ∩ {x | c ≤ f x}, (hF F.1 F.2).elim fun _ h =>
      isFacet_inter_upperPart hP F.2 h.1 h.2⟩

variable (hP : IsPolytope P) (hx : ∃ x ∈ P, f x < c) (hy : ∃ y ∈ P, c < f y)
  (hF : ∀ F, IsFacet P F → ∃ x ∈ F, c < f x)

include hF in
theorem cutFacet_some_ne_none (F : {F : Set E // IsFacet P F}) :
    cutFacet hP hx hy hF (some F) ≠ cutFacet hP hx hy hF none := by
  intro h
  obtain ⟨x, hxF, hxc⟩ := hF F.1 F.2
  have : x ∈ {z ∈ P | f z = c} := by
    rw [← show F.1 ∩ {x | c ≤ f x} = {z ∈ P | f z = c} from congrArg Subtype.val h]
    exact ⟨hxF, hxc.le⟩
  exact hxc.ne' this.2

/-- **The facets of a polytope that is cut by a half-space.** -/
theorem bijective_cutFacet : Function.Bijective (cutFacet hP hx hy hF) := by
  constructor
  · rintro (_ | F) (_ | G) h
    · rfl
    · exact absurd h.symm (cutFacet_some_ne_none hP hx hy hF G)
    · exact absurd h (cutFacet_some_ne_none hP hx hy hF F)
    · obtain ⟨x, hxF, hxc⟩ := hF F.1 F.2
      obtain ⟨y, hyG, hyc⟩ := hF G.1 G.2
      exact congrArg some (Subtype.ext (eq_of_inter_halfspace_eq hP F.2.1 G.2.1 hxF hxc hyG hyc
        (congrArg Subtype.val h)))
  · rintro ⟨G, hG⟩
    by_cases h : ∃ y ∈ G, c < f y
    · obtain ⟨y, hyG, hyc⟩ := h
      obtain ⟨F, hFP, rfl⟩ := exists_isFace_of_isFace_upperPart hP.convex hG.1 hyG hyc
      have h1 := affineDim_inter_halfspace (hP.of_isFace hFP).convex hyG.1 hyc
      have h2 : affineDim (upperPart P f c) = affineDim P :=
        affineDim_inter_halfspace hP.convex (hFP.subset hyG.1) hyc
      have h3 := hG.2.2.2
      refine ⟨some ⟨F, hFP, ⟨y, hyG.1⟩, fun h => ?_, by omega⟩, rfl⟩
      have h4 : affineDim F = affineDim P := congrArg affineDim h
      omega
    · push Not at h
      refine ⟨none, Subtype.ext ?_⟩
      have hU := isPolytope_upperPart hP f c
      have hsub : G ⊆ {z ∈ P | f z = c} := fun z hz =>
        ⟨(hG.1.subset hz).1, (h z hz).antisymm (hG.1.subset hz).2⟩
      have hN := (cutFacet hP hx hy hF none).2
      exact (hG.eq_of_subset hU hN.1 hN.2.2.1 hsub).symm

omit [FiniteDimensional ℝ E] in
theorem faceRank_upperPart {y : E} (hP : Convex ℝ P) (hy : y ∈ P) (hyc : c < f y) :
    faceRank (upperPart P f c) = faceRank P := by
  have h : (upperPart P f c).Nonempty := ⟨y, hy, hyc.le⟩
  rw [faceRank_of_nonempty h, faceRank_of_nonempty (nonempty_of_mem hy), upperPart,
    affineDim_inter_halfspace hP hy hyc]

/-- **Adjacent facets of a polytope that is cut by a half-space.** The parts of two facets `F` and
`G` of `P` are adjacent if and only if `F` and `G` are adjacent and have a common point with
`f > c`. -/
theorem facetGraph_cut_adj_iff (F G : {F : Set E // IsFacet P F}) :
    (facetGraph (upperPart P f c)).Adj (cutFacet hP hx hy hF (some F))
      (cutFacet hP hx hy hF (some G)) ↔ (facetGraph P).Adj F G ∧ ∃ x ∈ F.1 ∩ G.1, c < f x := by
  obtain ⟨y, hyP, hyc⟩ := id hy
  have hU := isPolytope_upperPart hP f c
  have hinj := (bijective_cutFacet hP hx hy hF).1
  have hset : (cutFacet hP hx hy hF (some F)).1 ∩ (cutFacet hP hx hy hF (some G)).1 =
      (F.1 ∩ G.1) ∩ {x | c ≤ f x} := inter_inter_distrib_right _ _ _ |>.symm
  have hFG := F.2.1.inter G.2.1
  have hconv := (hP.of_isFace hFG).convex
  rw [facetGraph_adj, facetGraph_adj, hset, faceRank_upperPart hP.convex hyP hyc, hinj.ne_iff,
    (Option.some_injective _).ne_iff]
  have hrank (h : ∃ x ∈ F.1 ∩ G.1, c < f x) :
      faceRank ((F.1 ∩ G.1) ∩ {x | c ≤ f x}) = faceRank (F.1 ∩ G.1) :=
    h.elim fun x hx => faceRank_upperPart hconv hx.1 hx.2
  refine ⟨fun ⟨hne, h⟩ => ?_, fun ⟨⟨hne, h⟩, h'⟩ => ⟨hne, (hrank h').symm ▸ h⟩⟩
  suffices h' : ∃ x ∈ F.1 ∩ G.1, c < f x from ⟨⟨hne, hrank h' ▸ h⟩, h'⟩
  -- otherwise the intersection lies in three facets
  by_contra! hcon
  have hKf : IsFace (upperPart P f c) ((F.1 ∩ G.1) ∩ {x | c ≤ f x}) := isFace_inter_upperPart hFG
  have h3 := facet_eq_or_eq_of_ridge hU hKf (h.trans (faceRank_upperPart hP.convex hyP hyc).symm)
    (cutFacet hP hx hy hF (some F)).2 (cutFacet hP hx hy hF (some G)).2
    (cutFacet hP hx hy hF none).2 (fun h' => hne (Option.some_injective _ (hinj (Subtype.ext h'))))
    (fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => ⟨hx.1.2, hx.2⟩)
    (fun x hx => ⟨hFG.subset hx.1, (hcon x hx.1).antisymm hx.2⟩)
  rcases h3 with h3 | h3
  · exact cutFacet_some_ne_none hP hx hy hF F (Subtype.ext h3.symm)
  · exact cutFacet_some_ne_none hP hx hy hF G (Subtype.ext h3.symm)

/-- **The facets that are adjacent to the section.** The section of `P` by the hyperplane `f = c` is
adjacent to the parts of those facets of `P` that have a point with `f < c`. -/
theorem facetGraph_cut_adj_level_iff (F : {F : Set E // IsFacet P F}) :
    (facetGraph (upperPart P f c)).Adj (cutFacet hP hx hy hF none)
      (cutFacet hP hx hy hF (some F)) ↔ ∃ x ∈ F.1, f x < c := by
  obtain ⟨y, hyP, hyc⟩ := id hy
  obtain ⟨z, hzF, hzc⟩ := hF F.1 F.2
  have hU := isPolytope_upperPart hP f c
  have hFp := hP.of_isFace F.2.1
  have hinj := (bijective_cutFacet hP hx hy hF).1
  have hset : (cutFacet hP hx hy hF none).1 ∩ (cutFacet hP hx hy hF (some F)).1 =
      {x ∈ F.1 | f x = c} := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨F.2.1.subset h.1, h.2⟩, h.1, h.2.ge⟩⟩
  have hFd := F.2.2.2.2
  have hPr : faceRank P = affineDim P + 1 := faceRank_of_nonempty ⟨y, hyP⟩
  rw [facetGraph_adj, hset, faceRank_upperPart hP.convex hyP hyc]
  constructor
  · rintro ⟨-, h⟩
    by_contra! hcon
    -- then `F` lies in the upper part, and the intersection is a ridge of `P`
    have hFU : F.1 ∩ {x | c ≤ f x} = F.1 := inter_eq_left.2 hcon
    have hKF : IsFace F.1 {x ∈ F.1 | f x = c} := by
      have h1 := isFace_level F.1 f c
      rw [upperPart, hFU] at h1
      convert h1 using 1
      ext x
      exact and_congr_right fun hx => ⟨fun h => h.le, fun h => h.antisymm (hcon x hx)⟩
    have hKP : IsFace P {x ∈ F.1 | f x = c} := F.2.1.trans hP hKF
    have := Fact.mk hP
    obtain ⟨A, B, hAB, hI⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1
      (isThinPoset_faceLattice (P := P)) ⟨_, hKP⟩ ⊤ le_top (by
        rw [grade_faceLattice, grade_faceLattice]
        exact h.symm)
    -- the second facet `G` of `P` that contains the ridge
    obtain ⟨G, hG, hGF⟩ : ∃ G : FaceLattice P, G ∈ Ioo (⟨_, hKP⟩ : FaceLattice P) ⊤ ∧
        G.1 ≠ F.1 := by
      by_cases hA : A.1 = F.1
      · exact ⟨B, hI ▸ Or.inr rfl, fun hB => hAB (Subtype.ext (hA.trans hB.symm))⟩
      · exact ⟨A, hI ▸ Or.inl rfl, hA⟩
    have hGr1 := faceRank_lt hP hG.1
    have hGr2 := faceRank_lt hP hG.2
    have hd : 1 ≤ affineDim P := by omega
    have hGfac : IsFacet P G.1 := by
      rw [← isCoatom_iff_isFacet hP hd, isCoatom_iff_faceRank hP]
      change faceRank _ < faceRank P at hGr2
      change faceRank {x ∈ F.1 | f x = c} < _ at hGr1
      omega
    have hKU : IsFace (upperPart P f c) {x ∈ F.1 | f x = c} := by
      rw [← hset]
      exact (cutFacet hP hx hy hF none).2.1.inter (cutFacet hP hx hy hF (some F)).2.1
    have h3 := facet_eq_or_eq_of_ridge hU hKU
      (h.trans (faceRank_upperPart hP.convex hyP hyc).symm)
      (cutFacet hP hx hy hF (some F)).2 (cutFacet hP hx hy hF (some ⟨G.1, hGfac⟩)).2
      (cutFacet hP hx hy hF none).2
      (fun h' => hGF (congrArg Subtype.val
        (Option.some_injective _ (hinj (Subtype.ext h')))).symm)
      (fun x hx => ⟨hx.1, hx.2.ge⟩) (fun x hx => ⟨hG.1.le hx, hx.2.ge⟩)
      (fun x hx => ⟨F.2.1.subset hx.1, hx.2⟩)
    rcases h3 with h3 | h3
    · exact cutFacet_some_ne_none hP hx hy hF F (Subtype.ext h3.symm)
    · exact cutFacet_some_ne_none hP hx hy hF _ (Subtype.ext h3.symm)
  · rintro ⟨x, hxF, hxc⟩
    refine ⟨(cutFacet_some_ne_none hP _ hy hF F).symm, ?_⟩
    have h1 := affineDim_level_add_one hFp hxF hxc hzF hzc
    have h2 : {x ∈ F.1 | f x = c}.Nonempty := (isFacet_level hFp hxF hxc hzF hzc).2.1
    rw [faceRank_of_nonempty h2]
    omega

end Cut

end TopComb.Polytopes
