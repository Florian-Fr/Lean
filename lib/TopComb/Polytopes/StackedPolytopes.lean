module

public import TopComb.Connectivity.Polyhedron
public import TopComb.Polytope.BoundarySphere
public import TopComb.Polytopes.CappedPolytopes
public import TopComb.Polytopes.SimplicialForms
public import TopComb.Polytopes.VertexStarShellings
public import TopComb.Simplicial.ConnectedSums

/-!
# Stacked polytopes and connected sums of simplex boundaries

A *stacked polytope* of dimension `d` is a simplicial polytope that arises from a `d`-dimensional
simplex by attaching `d`-dimensional simplices to facets.

* `TopComb.Polytopes.IsStackedPolytope d P`: the stacked polytopes. A simplex `S` is attached to the
  facet `F` of `P` if `F` is a facet of `S`, `P ∩ S = F`, and `P ∪ S` is a simplicial polytope that
  has all vertices of `P` as vertices.
* `TopComb.Polytopes.isFacetGluing_of_isSimplicial`: under these conditions the two polytopes fit
  together along `F` in the sense of `TopComb.Polytopes.IsFacetGluing`: the vertex of `S` that is
  not in `F` is beyond `F`. `TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing` is the
  equivalence, and `TopComb.Polytopes.IsStackedPolytope.convexHull_insert` says that the convex hull
  of a stacked polytope and a point beyond a facet is stacked.
* `TopComb.Polytopes.vertexComplex P`: the boundary complex `Δ(P)` as a complex on the vertices.
* `TopComb.Polytopes.IsFacetGluing.isConnectedSum`: **`Δ(P ∪ S)` is the `d`-connected sum of `Δ(P)`
  and `Δ(S)`** for `d ≥ 2`.
* `TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum`: **the boundary complex of a
  stacked polytope with `n` vertices is a `d`-connected sum of `n - d` boundaries of
  `d`-dimensional simplices.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.Polytope

universe u

namespace TopComb.Polytopes

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {P S F G : Set E} {d : ℕ}

/-! ### The definition -/

/-- **Stacked polytopes** of dimension `d` (Section 1 of arXiv:0902.2444): the `d`-dimensional
simplices, and the simplicial polytopes `P ∪ S` that arise from a stacked polytope `P` by attaching
a simplex `S` to a facet `F` of `P`. The simplex has `F` as a facet, `P ∩ S = F`, the union is
convex and simplicial, and the vertices of `P` are vertices of the union; there the last condition
is not mentioned. Without it the apex of `S` may lie on the extension of an edge of `P`, and the
boundary complex of the union is not a connected sum of the two boundary complexes. -/
inductive IsStackedPolytope (d : ℕ) : Set E → Prop
  /-- A simplex is stacked. -/
  | simplex {P : Set E} (h : IsSimplex P) (hne : P.Nonempty) (hd : affineDim P = d) :
      IsStackedPolytope d P
  /-- A simplex is attached to a facet. -/
  | attach {P S F : Set E} (h : IsStackedPolytope d P) (hS : IsSimplex S) (hPF : IsFacet P F)
      (hSF : IsFacet S F) (hi : P ∩ S = F) (hc : Convex ℝ (P ∪ S)) (hs : IsSimplicial (P ∪ S))
      (hV : P.extremePoints ℝ ⊆ (P ∪ S).extremePoints ℝ) : IsStackedPolytope d (P ∪ S)

/-! ### Attached simplices fit together with the polytope -/

section Gluing

variable [FiniteDimensional ℝ E]

/-- A face `[a, b]` of the union whose end `b` is not in `P` meets `P` at most in `a`. -/
private theorem inter_segment_subset (hP : IsPolytope P) (hV : P.extremePoints ℝ ⊆
    (P ∪ S).extremePoints ℝ) {a b : E} (hb : b ∉ P) (h : IsFace (P ∪ S) (segment ℝ a b)) :
    P ∩ segment ℝ a b ⊆ {a} := by
  have h1 : IsFace P (P ∩ segment ℝ a b) :=
    (hP.isFace_iff_isExtreme (hP.convex.inter (convex_segment a b))).2
      ⟨inter_subset_left, fun x hx y hy z hz hxy => ⟨hx,
        h.isExtreme.left_mem_of_mem_openSegment (.inl hx) (.inl hy) hz.2 hxy⟩⟩
  have h2 := IsFace.eq_convexHull_extremePoints hP h1
  rw [h2]
  refine (convexHull_mono ?_).trans (convexHull_singleton a).subset
  rintro v ⟨hv, hvP, hvs⟩
  have h3 : v ∈ (segment ℝ a b).extremePoints ℝ := h.extremePoints_eq ▸ ⟨hV hv, hvs⟩
  rw [← convexHull_pair] at h3
  rcases extremePoints_convexHull_subset h3 with rfl | rfl
  · rfl
  · exact absurd hvP hb

/-- If `P ∪ S` is convex and simplicial and has all vertices of `P` as vertices, then no segment
from `P \ F` to `S \ F` meets a proper face of `P ∪ S` in an inner point. -/
private theorem eq_union_of_mem_openSegment (hP : IsPolytope P) (hS : IsPolytope S)
    (hi : P ∩ S = F) (hc : Convex ℝ (P ∪ S)) (hs : IsSimplicial (P ∪ S))
    (hV : P.extremePoints ℝ ⊆ (P ∪ S).extremePoints ℝ) {x y z : E} (hx : x ∈ P \ F)
    (hy : y ∈ S \ F) (hz : z ∈ openSegment ℝ x y) (hG : IsFace (P ∪ S) G) (hzG : z ∈ G) :
    G = P ∪ S := by
  classical
  by_contra hGQ
  have hQ : IsPolytope (P ∪ S) := by
    rw [← hc.convexHull_eq]
    exact isPolytope_convexHull_union hP hS
  have hxG := hG.isExtreme.left_mem_of_mem_openSegment (.inl hx.1) (.inr hy.1) hzG hz
  have hyG := hG.isExtreme.right_mem_of_mem_openSegment (.inl hx.1) (.inr hy.1) hzG hz
  have hxS : x ∉ S := fun h => hx.2 (hi ▸ ⟨hx.1, h⟩)
  have hyP : y ∉ P := fun h => hy.2 (hi ▸ ⟨h, hy.1⟩)
  have hGe := IsFace.eq_convexHull_extremePoints hQ hG
  -- the face has a vertex `a` that is not in `S` and a vertex `b` that is not in `P`
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ (P ∪ S).extremePoints ℝ ∩ G, a ∉ S := by
    by_contra! h
    exact hxS (convexHull_min h hS.convex (hGe ▸ hxG))
  obtain ⟨b, hb, hbP⟩ : ∃ b ∈ (P ∪ S).extremePoints ℝ ∩ G, b ∉ P := by
    by_contra! h
    exact hyP (convexHull_min h hP.convex (hGe ▸ hyG))
  have hab : a ≠ b := fun h => haS ((hb.1.1.resolve_left hbP) |> fun h' => h ▸ h')
  have hface : IsFace (P ∪ S) (segment ℝ a b) := by
    have h1 := (isFace_convexHull hQ hs (τ := {a, b}) ⟨by simp, ?_, G, hG, hGQ, ?_⟩).1
    · rwa [Finset.coe_pair, convexHull_pair] at h1
    · rw [Finset.coe_pair]
      exact insert_subset ha.1 (singleton_subset_iff.2 hb.1)
    · rw [Finset.coe_pair]
      exact insert_subset ha.2 (singleton_subset_iff.2 hb.2)
  -- the open segment is contained in `S`, which is closed
  have hsub : openSegment ℝ a b ⊆ S := fun w hw => by
    refine (hface.subset (openSegment_subset_segment ℝ a b hw)).resolve_left fun hwP => ?_
    obtain rfl := inter_segment_subset hP hV hbP hface ⟨hwP, openSegment_subset_segment ℝ _ _ hw⟩
    exact hab ((left_mem_openSegment_iff).1 hw)
  exact haS (hS.isCompact.isClosed.closure_subset_iff.2 hsub
    (segment_subset_closure_openSegment (left_mem_segment ℝ a b)))

/-- **Attached polytopes fit together.** Let `F` be a common facet of the polytopes `P` and `S` with
`P ∩ S = F`. If the union is convex and simplicial and has all vertices of `P` as vertices, then the
segments between `P \ F` and `S \ F` pass through the relative interior of `F`. -/
theorem isFacetGluing_of_isSimplicial (hP : IsPolytope P) (hS : IsPolytope S) (hPF : IsFacet P F)
    (hSF : IsFacet S F) (hi : P ∩ S = F) (hc : Convex ℝ (P ∪ S)) (hs : IsSimplicial (P ∪ S))
    (hV : P.extremePoints ℝ ⊆ (P ∪ S).extremePoints ℝ) : IsFacetGluing P S F := by
  refine ⟨hPF, hSF, fun x hx y hy => ?_⟩
  have hQ : IsPolytope (P ∪ S) := by
    rw [← hc.convexHull_eq]
    exact isPolytope_convexHull_union hP hS
  -- the segment meets both closed sets, hence their intersection
  obtain ⟨z, hz, hzP, hzS⟩ := isPreconnected_closed_iff.1 (convex_segment x y).isPreconnected P S
    hP.isCompact.isClosed hS.isCompact.isClosed (hc.segment_subset (.inl hx.1) (.inr hy.1))
    ⟨x, left_mem_segment ℝ x y, hx.1⟩ ⟨y, right_mem_segment ℝ x y, hy.1⟩
  have hzF : z ∈ F := hi ▸ ⟨hzP, hzS⟩
  have hzo : z ∈ openSegment ℝ x y := mem_openSegment_of_ne_left_right
    (fun h => hx.2 (h ▸ hzF)) (fun h => hy.2 (h ▸ hzF)) hz
  refine ⟨z, hzo, (mem_intrinsicInterior_iff (hP.of_isFace hPF.1) hzF).2 fun K hK hzK => ?_⟩
  have hzQ : z ∈ intrinsicInterior ℝ (P ∪ S) := (mem_intrinsicInterior_iff hQ (.inl hzP)).2
    fun G hG hzG => eq_union_of_mem_openSegment hP hS hi hc hs hV hx hy hzo hG hzG
  refine hK.subset.antisymm fun p hp => ?_
  -- the segment from `p` to `z` can be extended in the union, and the end is in `F`
  have h1 := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hzQ
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (.inl hzP))
      (subset_affineSpan ℝ (P ∪ S) (.inl (hPF.1.subset hp))))
  obtain ⟨ε, hw, hε⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε : 0 < ε := hε
  have hzw : z ∈ openSegment ℝ p (z + ε • (z -ᵥ p)) := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    rw [vsub_eq_sub]
    match_scalars <;> field_simp; ring
  have hwF : z + ε • (z -ᵥ p) ∈ F := by
    rcases hw with hw | hw
    · exact hPF.1.isExtreme.right_mem_of_mem_openSegment (hPF.1.subset hp) hw hzF hzw
    · exact hSF.1.isExtreme.right_mem_of_mem_openSegment (hSF.1.subset hp) hw hzF hzw
  exact hK.isExtreme.left_mem_of_mem_openSegment hp hwF hzK hzw

omit [FiniteDimensional ℝ E] in
private theorem ne_singleton_of_affineDim (hd : 1 ≤ affineDim P) (v : E) : ({v} : Set E) ≠ P := by
  rintro rfl
  rw [affineDim_singleton] at hd
  omega

/-- For polytopes of dimension at least two that fit together, the vertices of `P` are vertices of
the union. -/
theorem IsFacetGluing.extremePoints_subset (h : IsFacetGluing P S F) (hP : IsPolytope P)
    (hS : IsPolytope S) (hd : 2 ≤ affineDim P) :
    P.extremePoints ℝ ⊆ (P ∪ S).extremePoints ℝ := fun v hv => by
  have hF := h.left.2.2.2
  exact (isFace_singleton_iff (h.isPolytope hP hS)).1 (h.isFace_union hP hS
    ((isFace_singleton_iff hP).2 hv) (ne_singleton_of_affineDim (by omega) v)
      (ne_singleton_of_affineDim (by omega) v))

/-- The union of two simplicial polytopes that fit together is simplicial. -/
theorem IsFacetGluing.isSimplicial_union (h : IsFacetGluing P S F) (hP : IsPolytope P)
    (hS : IsPolytope S) (hPs : IsSimplicial P) (hSs : IsSimplicial S) : IsSimplicial (P ∪ S) := by
  intro G hG hGQ
  rw [← hG.extremePoints_eq]
  rcases ((h.isFace_union_iff hP hS).1 hG).resolve_left hGQ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h1.extremePoints_eq]
    exact hPs G h1 h2
  · rw [h1.extremePoints_eq]
    exact hSs G h1 h2

/-- **The conditions on an attached simplex.** Let `F` be a common facet of the simplicial polytope
`P` of dimension at least two and of the simplex `S`. Then `P ∩ S = F` and `P ∪ S` is a simplicial
polytope with all vertices of `P` as vertices if and only if `P` and `S` fit together along `F`. By
`TopComb.Polytopes.isFacetGluing_iff_isBeyond` this means that `S \ F` is beyond the facet `F`. -/
theorem isSimplicial_union_iff_isFacetGluing (hP : IsPolytope P) (hPs : IsSimplicial P)
    (hd : 2 ≤ affineDim P) (hS : IsSimplex S) (hPF : IsFacet P F) (hSF : IsFacet S F) :
    (P ∩ S = F ∧ Convex ℝ (P ∪ S) ∧ IsSimplicial (P ∪ S) ∧
      P.extremePoints ℝ ⊆ (P ∪ S).extremePoints ℝ) ↔ IsFacetGluing P S F :=
  ⟨fun h => isFacetGluing_of_isSimplicial hP hS.1 hPF hSF h.1 h.2.1 h.2.2.1 h.2.2.2, fun h =>
    ⟨h.inter_eq, h.convex_union hP.convex hS.1.convex,
      h.isSimplicial_union hP hS.1 hPs hS.isSimplicial, h.extremePoints_subset hP hS.1 hd⟩⟩

end Gluing

/-! ### Properties of stacked polytopes -/

namespace IsStackedPolytope

theorem isPolytope (h : IsStackedPolytope d P) : IsPolytope P := by
  induction h with
  | simplex h _ _ => exact h.1
  | attach _ hS _ _ _ hc _ _ ih =>
    rw [← hc.convexHull_eq]
    exact isPolytope_convexHull_union ih hS.1

theorem isSimplicial (h : IsStackedPolytope d P) : IsSimplicial P := by
  cases h with
  | simplex h _ _ => exact h.isSimplicial
  | attach _ _ _ _ _ _ hs _ => exact hs

variable [FiniteDimensional ℝ E]

theorem affineDim_eq (h : IsStackedPolytope d P) : affineDim P = d := by
  induction h with
  | simplex _ _ hd => exact hd
  | attach h hS hPF hSF hi hc hs hV ih =>
    have h1 := isFacetGluing_of_isSimplicial h.isPolytope hS.1 hPF hSF hi hc hs hV
    exact h1.affineDim_union.trans ih

/-- A simplex that fits together with a stacked polytope along a facet can be attached. -/
theorem union (h : IsStackedPolytope d P) (hd : 2 ≤ d) (hS : IsSimplex S)
    (hF : IsFacetGluing P S F) : IsStackedPolytope d (P ∪ S) := by
  have h1 := (isSimplicial_union_iff_isFacetGluing h.isPolytope h.isSimplicial
    (h.affineDim_eq.symm ▸ hd) hS hF.left hF.right).2 hF
  exact h.attach hS hF.left hF.right h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

/-- **Points beyond a facet**: for a point `a` beyond a facet `F` of a stacked polytope `P` of
dimension at least two the convex hull of `P` and `a` is stacked. -/
theorem convexHull_insert (h : IsStackedPolytope d P) (hd : 2 ≤ d) (hF : IsFacet P F) {a : E}
    (ha : IsBeyond P F a) : IsStackedPolytope d (convexHull ℝ (insert a P)) := by
  have hP := h.isPolytope
  have h1 := (ha.isFacetGluing_pyramid hP hF).symm
  have h2 : a ∉ affineSpan ℝ F := fun h2 => by
    obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
    exact (ha.lt_apply hl (hFl ▸ hF) fun x hx => (hFl.le hx).2).ne'
      (eq_of_mem_affineSpan (l := l.toLinearMap) (fun x hx => (hFl.le hx).2) h2)
  have h3 : IsSimplex (pyramid F a) := (isSimplex_pyramid_iff (hP.of_isFace hF.1) h2).2
    ((isSimplicial_iff_isSimplex hP).1 h.isSimplicial F hF.1 hF.2.2.1)
  rw [← ha.pyramid_union_eq hP hF, union_comm]
  exact h.union hd h3 h1

end IsStackedPolytope

/-! ### The boundary complex on the vertices -/

variable (P) in
/-- The vertices of the boundary complex of a polytope. For a polytope of positive dimension these
are the vertices of the polytope (`TopComb.Polytopes.singleton_mem_boundaryComplex_iff`). -/
abbrev BoundaryVertex : Type u := {a : E // ({a} : Finset E) ∈ boundaryComplex P}

variable (P) in
/-- **The boundary complex** `Δ(P)` of a simplicial polytope as a complex on its vertices. A
nonempty set of vertices is a face if it is contained in a proper face of `P`. Equivalently, it is
not the set of all vertices and its convex hull is a face of `P`
(`TopComb.Polytopes.mem_vertexComplex_iff`). -/
abbrev vertexComplex : AbstractSimplicialComplex (BoundaryVertex P) :=
  PreCx.toCx (boundaryComplex P)

section Boundary

variable [FiniteDimensional ℝ E]

theorem card_boundaryVertex (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    Nat.card (BoundaryVertex P) = (P.extremePoints ℝ).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => singleton_mem_boundaryComplex_iff hP hd)

omit [FiniteDimensional ℝ E] in
theorem finite_boundaryVertex (hP : IsPolytope P) : Finite (BoundaryVertex P) := by
  have h1 : {a | ({a} : Finset E) ∈ boundaryComplex P} ⊆ P.extremePoints ℝ :=
    fun _ h => (mem_boundaryComplex.1 h).2.1 (by simp)
  exact (hP.extremePoints_finite.subset h1).to_subtype

/-- The faces of the boundary complex are the nonempty sets of vertices, different from the set of
all vertices, whose convex hull is a face of `P`. -/
theorem mem_vertexComplex_iff (hP : IsPolytope P) (hs : IsSimplicial P) (hd : 1 ≤ affineDim P)
    {s : Finset (BoundaryVertex P)} : s ∈ vertexComplex P ↔
      s.Nonempty ∧ (s : Set (BoundaryVertex P)) ≠ Set.univ ∧
        IsFace P (convexHull ℝ (Subtype.val '' (s : Set (BoundaryVertex P)))) := by
  have h1 : ((s.map (Function.Embedding.subtype _) : Finset E) : Set E) =
      Subtype.val '' (s : Set (BoundaryVertex P)) := Finset.coe_map _ _
  have h2 : Subtype.val '' (Set.univ : Set (BoundaryVertex P)) = P.extremePoints ℝ := by
    rw [image_univ, Subtype.range_coe_subtype]
    exact Set.ext fun a => singleton_mem_boundaryComplex_iff hP hd
  rw [PreCx.mem_toCx]
  constructor
  · intro h
    have h3 := isFace_convexHull hP hs h
    rw [h1] at h3
    refine ⟨Finset.map_nonempty.1 h.1, fun hu => h3.2.1 ?_, h3.1⟩
    rw [hu, h2]
    exact hP.convexHull_extremePoints.symm
  · rintro ⟨hne, hu, hF⟩
    refine ⟨hne.map, ?_, _, hF, fun h => hu ?_, h1 ▸ subset_convexHull ℝ _⟩
    · rw [h1, ← h2]
      exact image_mono (subset_univ _)
    · refine Subtype.val_injective.image_injective ?_
      rw [h2]
      refine Subset.antisymm (h2 ▸ image_mono (subset_univ _)) ?_
      have h4 := extremePoints_convexHull_subset (𝕜 := ℝ)
        (A := Subtype.val '' (s : Set (BoundaryVertex P)))
      rwa [h] at h4

/-- The faces of the boundary complex of a union of two polytopes that fit together: the faces of
the two boundary complexes, except for the set of the vertices of `F`. -/
theorem IsFacetGluing.mem_boundaryComplex_union_iff (h : IsFacetGluing P S F) (hP : IsPolytope P)
    (hS : IsPolytope S) (hPs : IsSimplicial P) (hSs : IsSimplicial S) (hd : 2 ≤ affineDim P)
    {τ : Finset E} : τ ∈ boundaryComplex (P ∪ S) ↔
      (τ ∈ boundaryComplex P ∨ τ ∈ boundaryComplex S) ∧ (τ : Set E) ≠ F.extremePoints ℝ := by
  have hQ := h.isPolytope hP hS
  have hFe := (hP.of_isFace h.left.1).convexHull_extremePoints
  -- a face of one of the polytopes gives a face of the union
  have key : ∀ {X Y : Set E}, IsFacetGluing X Y F → IsPolytope X → IsPolytope Y →
      IsSimplicial X → 2 ≤ affineDim X → τ ∈ boundaryComplex X →
        (τ : Set E) ≠ F.extremePoints ℝ → τ ∈ boundaryComplex (X ∪ Y) := by
    intro X Y h hX hY hXs hd hτ hne
    obtain ⟨h1, h2, -⟩ := isFace_convexHull hX hXs hτ
    have h3 : convexHull ℝ (τ : Set E) ≠ F := fun h' => hne (by
      rw [← extremePoints_inter_convexHull hX hτ, h', h.left.1.extremePoints_eq])
    refine ⟨hτ.1, hτ.2.1.trans (h.extremePoints_subset hX hY hd), _, h.isFace_union hX hY h1 h2 h3,
      fun h' => h2 (h1.subset.antisymm (h' ▸ subset_union_left)), subset_convexHull ℝ _⟩
  constructor
  · rintro ⟨hne, hV, G, hG, hGQ, hτG⟩
    refine ⟨?_, fun h' => hGQ ?_⟩
    · rcases ((h.isFace_union_iff hP hS).1 hG).resolve_left hGQ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · exact .inl ⟨hne, fun v hv => inter_extremePoints_subset_extremePoints_of_subset
          subset_union_left ⟨h1.subset (hτG hv), hV hv⟩, G, h1, h2, hτG⟩
      · exact .inr ⟨hne, fun v hv => inter_extremePoints_subset_extremePoints_of_subset
          subset_union_right ⟨h1.subset (hτG hv), hV hv⟩, G, h1, h2, hτG⟩
    · have hFG : F ⊆ G := by
        rw [hFe, ← h']
        exact convexHull_min hτG (hQ.of_isFace hG).convex
      by_contra
      rcases ((h.isFace_union_iff hP hS).1 hG).resolve_left hGQ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact h3 (h.left.eq_of_subset hP h1 h2 hFG).symm
      · exact h3 (h.right.eq_of_subset hS h1 h2 hFG).symm
  · rintro ⟨hτ | hτ, hne⟩
    · exact key h hP hS hPs hd hτ hne
    · exact union_comm S P ▸ key h.symm hS hP hSs (h.affineDim_eq.symm ▸ hd) hτ hne

/-- The vertices of a facet form a maximal face of the boundary complex. -/
private theorem maximal_faceVertices (hP : IsPolytope P)
    (hF : IsFacet P F) : Maximal (· ∈ boundaryComplex P) (faceVertices P F) := by
  refine ⟨faceVertices_mem_boundaryComplex hP hF.1 hF.2.1 hF.2.2.1, ?_⟩
  rintro τ ⟨-, hV, G, hG, hGP, hτG⟩ hle v hv
  have hFG : F ⊆ G := by
    rw [← convexHull_faceVertices hP hF.1]
    exact convexHull_min ((Finset.coe_subset.2 hle).trans hτG) (hP.of_isFace hG).convex
  exact (mem_faceVertices hP).2 ⟨hV hv, hF.eq_of_subset hP hG hGP hFG ▸ hτG hv⟩

end Boundary

/-! ### Connected sums of boundary complexes -/

section Sums

variable {A B : PreAbstractSimplicialComplex E}

/-- The inclusion of the vertices of one complex into the vertices of another one. -/
private def vertexInclusion (h : ∀ a, {a} ∈ A → {a} ∈ B) :
    {a : E // ({a} : Finset E) ∈ A} ↪ {a : E // ({a} : Finset E) ∈ B} :=
  ⟨fun a => ⟨a.1, h _ a.2⟩, fun _ _ h' => Subtype.ext (Subtype.mk.inj h')⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem map_vertexInclusion (h : ∀ a, {a} ∈ A → {a} ∈ B)
    (s : Finset {a : E // ({a} : Finset E) ∈ A}) :
    (s.map (vertexInclusion h)).map (Function.Embedding.subtype _) =
      s.map (Function.Embedding.subtype _) := by
  rw [Finset.map_map]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every face is a set of vertices. -/
private theorem exists_map_eq {τ : Finset E} (hτ : τ ∈ A) :
    ∃ s ∈ PreCx.toCx A, s.map (Function.Embedding.subtype _) = τ := by
  classical
  have h1 : (τ.subtype fun a => ({a} : Finset E) ∈ A).map (Function.Embedding.subtype _) = τ := by
    rw [Finset.subtype_map, Finset.filter_eq_self]
    exact fun a ha => (A.isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a)
  exact ⟨_, (PreCx.mem_toCx A).2 (h1.symm ▸ hτ), h1⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem exists_map_vertexInclusion_iff (h : ∀ a, {a} ∈ A → {a} ∈ B)
    {s : Finset {a : E // ({a} : Finset E) ∈ B}} :
    (∃ s₁ ∈ PreCx.toCx A, s₁.map (vertexInclusion h) = s) ↔
      s.map (Function.Embedding.subtype _) ∈ A := by
  constructor
  · rintro ⟨s₁, hs₁, rfl⟩
    rw [map_vertexInclusion]
    exact (PreCx.mem_toCx A).1 hs₁
  · intro hs
    obtain ⟨s₁, hs₁, h1⟩ := exists_map_eq hs
    refine ⟨s₁, hs₁, Finset.map_injective (Function.Embedding.subtype _) ?_⟩
    rw [map_vertexInclusion, h1]

variable [FiniteDimensional ℝ E]

/-- **Attaching a polytope is a connected sum**: if the simplicial polytopes `P` and `S` of
dimension `d ≥ 2` fit together along the common facet `F`, then the boundary complex of `P ∪ S` is a
`d`-connected sum of the boundary complexes of `P` and `S`, for the set of the vertices of `F`
(Section 3 of arXiv:0902.2444). -/
theorem IsFacetGluing.isConnectedSum (h : IsFacetGluing P S F) (hP : IsPolytope P)
    (hS : IsPolytope S) (hPs : IsSimplicial P) (hSs : IsSimplicial S) (hd : 2 ≤ d)
    (hdP : affineDim P = d) :
    ComplexSums.IsConnectedSum d (vertexComplex P) (vertexComplex S) (vertexComplex (P ∪ S)) := by
  subst hdP
  have hdS : 2 ≤ affineDim S := h.affineDim_eq.symm ▸ hd
  have hmP := maximal_faceVertices hP h.left
  have hmS := maximal_faceVertices hS h.right
  have hcP := (card_faceVertices_of_isFacet hP hPs (affineDim_def P).symm h.left).2
  have hcS := (card_faceVertices_of_isFacet hS hSs (affineDim_def S).symm h.right).2
  have hVP : ((faceVertices P F : Finset E) : Set E) = F.extremePoints ℝ := by
    rw [coe_faceVertices hP, h.left.1.extremePoints_eq]
  have hVS : ((faceVertices S F : Finset E) : Set E) = F.extremePoints ℝ := by
    rw [coe_faceVertices hS, h.right.1.extremePoints_eq]
  have hVV : faceVertices S F = faceVertices P F := Finset.coe_injective (hVS.trans hVP.symm)
  have h₁ : ∀ a, {a} ∈ boundaryComplex P → {a} ∈ boundaryComplex (P ∪ S) := fun a ha =>
    (singleton_mem_boundaryComplex_iff (h.isPolytope hP hS) (by rw [h.affineDim_union]; omega)).2
      (h.extremePoints_subset hP hS hd ((singleton_mem_boundaryComplex_iff hP (by omega)).1 ha))
  have h₂ : ∀ a, {a} ∈ boundaryComplex S → {a} ∈ boundaryComplex (P ∪ S) := fun a ha =>
    (singleton_mem_boundaryComplex_iff (h.isPolytope hP hS) (by rw [h.affineDim_union]; omega)).2
      (union_comm S P ▸ h.symm.extremePoints_subset hS hP hdS
        ((singleton_mem_boundaryComplex_iff hS (by omega)).1 ha))
  obtain ⟨F₁, hF₁, hF₁'⟩ := exists_map_eq hmP.prop
  obtain ⟨F₂, hF₂, hF₂'⟩ := exists_map_eq hmS.prop
  have hmem : ∀ {X : Set E} {F' : Finset (BoundaryVertex X)},
      F'.map (Function.Embedding.subtype _) = faceVertices X F → ∀ a, a ∈ F' ↔
        a.1 ∈ faceVertices X F := fun hF' a => by
    rw [← hF', Finset.mem_map]
    exact ⟨fun h' => ⟨a, h', rfl⟩, fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb⟩
  have hmax : ∀ {X : Set E} {F' : Finset (BoundaryVertex X)},
      Maximal (· ∈ boundaryComplex X) (faceVertices X F) → F' ∈ vertexComplex X →
      F'.map (Function.Embedding.subtype _) = faceVertices X F →
        Maximal (· ∈ vertexComplex X) F' := fun hm hF hF' => by
    refine ⟨hF, fun s hs hle => ?_⟩
    have h1 := hm.le_of_ge ((PreCx.mem_toCx _).1 hs) (hF' ▸ Finset.map_subset_map.2 hle)
    rw [← hF'] at h1
    exact Finset.map_subset_map.1 h1
  have himage : F₂.map (vertexInclusion h₂) = F₁.map (vertexInclusion h₁) :=
    Finset.map_injective (Function.Embedding.subtype _) (by
      rw [map_vertexInclusion, map_vertexInclusion, hF₁', hF₂', hVV])
  refine ⟨F₁, F₂, vertexInclusion h₁, vertexInclusion h₂, by
    rw [← hcP, ← hF₁', Finset.card_map], by
    rw [← h.affineDim_eq, ← hcS, ← hF₂', Finset.card_map],
    hmax hmP hF₁ hF₁', hmax hmS hF₂ hF₂', ?_, ?_, ?_, fun s => ?_⟩
  · refine eq_univ_of_forall fun a => ?_
    rcases ((h.mem_boundaryComplex_union_iff hP hS hPs hSs hd).1 a.2).1 with ha | ha
    · exact .inl ⟨⟨a.1, ha⟩, rfl⟩
    · exact .inr ⟨⟨a.1, ha⟩, rfl⟩
  · ext a
    constructor
    · rintro ⟨⟨b, rfl⟩, c, hc⟩
      have hbc : c.1 = b.1 := congrArg Subtype.val hc
      refine ⟨b, (hmem hF₁' b).2 ((mem_faceVertices hP).2 ?_), rfl⟩
      have h1 := (singleton_mem_boundaryComplex_iff hP (by omega)).1 b.2
      have h2 := (singleton_mem_boundaryComplex_iff hS (by omega)).1 c.2
      exact ⟨h1, h.inter_eq ▸ ⟨h1.1, hbc ▸ h2.1⟩⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨b, rfl⟩, ?_⟩
      have h1 : vertexInclusion h₁ b ∈ F₂.map (vertexInclusion h₂) :=
        himage ▸ Finset.mem_map_of_mem _ hb
      obtain ⟨c, -, hc⟩ := Finset.mem_map.1 h1
      exact ⟨c, hc⟩
  · rw [← Finset.coe_map, ← Finset.coe_map, himage]
  · rw [exists_map_vertexInclusion_iff, exists_map_vertexInclusion_iff, PreCx.mem_toCx,
      h.mem_boundaryComplex_union_iff hP hS hPs hSs hd, ← hVP, ← hF₁', ← map_vertexInclusion h₁]
    exact and_congr_right fun _ => not_congr ⟨fun h' => Finset.map_injective _
      (Finset.coe_injective h'), fun h' => by rw [h']⟩

end Sums

/-- `K` is **the boundary of a `d`-dimensional simplex**: it has `d + 1` vertices, and its faces are
the nonempty sets of vertices different from the set of all vertices. -/
def IsSimplexBoundary (d : ℕ) {V : Type*} (K : AbstractSimplicialComplex V) : Prop :=
  Nat.card V = d + 1 ∧ ∀ s : Finset V, s ∈ K ↔ s.Nonempty ∧ (s : Set V) ≠ Set.univ

variable [FiniteDimensional ℝ E]

/-- The boundary complex of a `d`-dimensional simplex. -/
theorem IsSimplex.isSimplexBoundary (h : IsSimplex P) (hne : P.Nonempty) (hd : 1 ≤ d)
    (hdP : affineDim P = d) : IsSimplexBoundary d (vertexComplex P) := by
  subst hdP
  refine ⟨?_, fun s => ?_⟩
  · rw [card_boundaryVertex h.1 hd, (isSimplex_iff_ncard_extremePoints h.1).1 h,
      faceRank_of_nonempty hne]
  · rw [mem_vertexComplex_iff h.1 h.isSimplicial hd]
    refine and_congr_right fun _ => and_iff_left (h.isFace_convexHull ?_)
    rintro _ ⟨a, -, rfl⟩
    exact (singleton_mem_boundaryComplex_iff h.1 hd).1 a.2

/-- **The boundary complex of a stacked polytope**: let `P` be a stacked polytope of dimension
`d ≥ 2` with `n` vertices. Then `d + 1 ≤ n`, and the boundary complex of `P` is a `d`-connected sum
of `n - d` boundaries of `d`-dimensional simplices (Section 3 of arXiv:0902.2444). -/
theorem IsStackedPolytope.exists_isIteratedConnectedSum (h : IsStackedPolytope d P) (hd : 2 ≤ d) :
    ∃ (V₁ : Type u) (K₁ : AbstractSimplicialComplex V₁)
      (l : List (Σ W : Type u, AbstractSimplicialComplex W)),
        ComplexSums.IsIteratedConnectedSum d K₁ l (vertexComplex P) ∧ IsSimplexBoundary d K₁ ∧
          (∀ L ∈ l, IsSimplexBoundary d L.2) ∧
            (P.extremePoints ℝ).ncard = d + (l.length + 1) := by
  induction h with
  | @simplex P h hne hdP =>
    refine ⟨_, _, [], .refl d (vertexComplex P), h.isSimplexBoundary hne (by omega) hdP,
      by simp, ?_⟩
    rw [(isSimplex_iff_ncard_extremePoints h.1).1 h, faceRank_of_nonempty hne, hdP]
    rfl
  | @attach P S F h hS hPF hSF hi hc hs hV ih =>
    obtain ⟨V₁, K₁, l, h1, h2, h3, h4⟩ := ih
    have hF := isFacetGluing_of_isSimplicial h.isPolytope hS.1 hPF hSF hi hc hs hV
    have hSne : S.Nonempty := hSF.2.1.mono hSF.1.subset
    have hdS := hF.affineDim_eq.trans h.affineDim_eq
    have h5 := hF.isConnectedSum h.isPolytope hS.1 h.isSimplicial hS.isSimplicial hd h.affineDim_eq
    refine ⟨V₁, K₁, _, h1.append_singleton h5, h2, fun L hL => ?_, ?_⟩
    · rcases List.mem_append.1 hL with hL | hL
      · exact h3 L hL
      · obtain rfl := List.mem_singleton.1 hL
        exact hS.isSimplexBoundary hSne (by omega) hdS
    · have := finite_boundaryVertex h.isPolytope
      have := finite_boundaryVertex hS.1
      have h6 := h5.card_add
      rw [card_boundaryVertex (hF.isPolytope h.isPolytope hS.1) (by
          rw [hF.affineDim_union, h.affineDim_eq]
          omega), card_boundaryVertex h.isPolytope (by rw [h.affineDim_eq]; omega), h4,
        (hS.isSimplexBoundary hSne (by omega) hdS).1] at h6
      rw [List.length_append, List.length_singleton]
      omega

end TopComb.Polytopes
