module

public import TopComb.Planar.DrawingExamples
public import TopComb.Polytopes.GraphDiameter
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.Bipyramids
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The graph of a polytope of dimension three is planar

The edges of a polytope of dimension three with `0` in its interior are projected radially to the
unit sphere. The stereographic projection from a point that corresponds to a relative interior point
of a facet maps them into the plane.

* `TopComb.GraphDrawing.codRestrict`: a drawing whose points and curves lie in a set `S`, as a
  drawing in the subspace `S`.
* `TopComb.Polytopes.injOn_radial_frontier`: the radial projection is injective on the boundary of a
  convex set with `0` in its interior.
* `TopComb.Polytopes.isPlanarGraph_graph`: **the graph of a polytope of dimension three is planar**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 4.1.
-/

@[expose] public section

open Set Convex unitInterval

namespace TopComb

/-- A drawing whose points and curves lie in the set `S`, as a drawing in the subspace `S`. -/
def GraphDrawing.codRestrict {V E X : Type*} [TopologicalSpace X] {ends : E → Sym2 V}
    (D : GraphDrawing ends X) (S : Set X) (hp : ∀ v, D.point v ∈ S) (ha : ∀ e t, D.arc e t ∈ S) :
    GraphDrawing ends S where
  point v := ⟨D.point v, hp v⟩
  arc e := ⟨fun t => ⟨D.arc e t, ha e t⟩, (D.arc e).continuous.subtype_mk _⟩
  point_injective _ _ h := D.point_injective (congrArg Subtype.val h)
  arc_ends e := by
    refine Sym2.map.injective Subtype.val_injective ?_
    rw [Sym2.map_map]
    exact D.arc_ends e
  arc_injOn e _ hs _ ht h := D.arc_injOn e hs ht (congrArg Subtype.val h)
  arc_ne_point e t ht v h := D.arc_ne_point e t ht v (congrArg Subtype.val h)
  arc_ne_arc e e' he t ht t' ht' h := D.arc_ne_arc e e' he t ht t' ht' (congrArg Subtype.val h)

namespace Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- **The radial projection** to the unit sphere is injective on the boundary of a convex set with
`0` in its interior. -/
theorem injOn_radial_frontier (hP : Convex ℝ P) (h0 : 0 ∈ interior P) :
    InjOn (fun x : E => ‖x‖⁻¹ • x) (frontier P) := by
  -- a point on the open segment from `0` to a boundary point is an interior point
  have key {x : E} (hx : x ∈ frontier P) {t : ℝ} (h1 : 0 < t) (h2 : t < 1) :
      t • x ∉ frontier P := fun h => by
    refine h.2 (hP.openSegment_interior_closure_subset_interior h0 hx.1 ?_)
    exact ⟨1 - t, t, sub_pos.2 h2, h1, sub_add_cancel 1 t, by simp⟩
  have hne {x : E} (hx : x ∈ frontier P) : 0 < ‖x‖ :=
    norm_pos_iff.2 fun h => hx.2 (h ▸ h0)
  have hle {x y : E} (hx : x ∈ frontier P) (hy : y ∈ frontier P) (h : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y) :
      ‖y‖ ≤ ‖x‖ := by
    by_contra! hlt
    have h1 : x = (‖x‖ / ‖y‖) • y := by
      rw [div_eq_mul_inv, mul_smul, ← h, smul_inv_smul₀ (hne hx).ne']
    exact key hy (div_pos (hne hx) (hne hy)) ((div_lt_one (hne hy)).2 hlt) (h1 ▸ hx)
  intro x hx y hy h
  have h1 := (hle hy hx h.symm).antisymm (hle hx hy h)
  have h2 : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := h
  rw [h1] at h2
  exact smul_right_injective E (inv_ne_zero (hne hy).ne') h2

variable [FiniteDimensional ℝ E]

/-- A relative interior point of a segment that is a face lies in no other face that is a
segment between two vertices. -/
theorem disjoint_openSegment_of_isFace {a b c d : E} (h : IsFace P (segment ℝ a b))
    (h' : IsFace P (segment ℝ c d)) (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  rw [disjoint_left]
  intro x hx hx'
  have hsub {a b c d : E} (h : IsFace P (segment ℝ a b)) (h' : IsFace P (segment ℝ c d))
      (hx : x ∈ openSegment ℝ a b) (hx' : x ∈ openSegment ℝ c d) :
      segment ℝ a b ⊆ segment ℝ c d := by
    refine Polytope.subset_of_isFace_of_mem_intrinsicInterior h' h.subset
      (openSegment_subset_segment ℝ c d hx') (mem_intrinsicInterior_segment hx)
  have h1 := (hsub h h' hx hx').antisymm (hsub h' h hx' hx)
  have h2 : ({a, b} : Set E) = {c, d} := by
    rw [← extremePoints_segment_eq a b, h1, extremePoints_segment_eq]
  refine hne (Sym2.ext fun z => ?_)
  simpa only [Sym2.mem_iff, mem_insert_iff, mem_singleton_iff] using Set.ext_iff.1 h2 z

/-- **The graph of a polytope of dimension three is planar**
(G. M. Ziegler, *Lectures on Polytopes*, Section 4.1). -/
theorem isPlanarGraph_graph (hP : IsPolytope P) (hd : affineDim P = 3) :
    IsPlanarGraph (graph P) := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  -- a polytope in `ℝ³` with `0` in its interior
  obtain ⟨Q, hQ, hfull, hcent, ⟨e⟩⟩ := exists_centered hP hne
  have h0 : 0 ∈ interior Q := (Convex.isPolytope_oneSidedPolar hQ hfull hcent).2.2.1
  obtain ⟨φ, -⟩ := exists_graphIso hP hQ e
  refine IsPlanarGraph.of_hom ?_ φ.toHom φ.injective
  have hQd : affineDim Q = 3 := (affineDim_eq_of_orderIso hP hQ e).symm.trans hd
  have hfr := frontier_eq_sUnion_facets hQ ⟨0, h0⟩
  -- a relative interior point `q` of a facet
  obtain ⟨H, hH, -⟩ := exists_isFacet_notMem_of_affineDim_pos hQ (by omega) 0
  obtain ⟨q, hq⟩ := hH.2.1.intrinsicInterior (hQ.of_isFace hH.1).convex
  have hqH := intrinsicInterior_subset hq
  have hqfr : q ∈ frontier Q := hfr ▸ ⟨H, hH, hqH⟩
  -- the edges lie in the boundary and do not contain `q`
  let S : Set (EuclideanSpace ℝ (Fin (affineDim P))) := {x | x ∈ frontier Q ∧ x ≠ q}
  have hface {F : Set (EuclideanSpace ℝ (Fin (affineDim P)))} (hF : IsFace Q F)
      (hFd : affineDim F ≤ 1) : F ⊆ S := by
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact empty_subset _
    obtain ⟨G, hG, hFG⟩ := exists_isFacet_superset hQ hF hFne fun h => by
      rw [h] at hFd
      omega
    refine fun x hx => ⟨hfr ▸ ⟨G, hG, hFG hx⟩, ?_⟩
    rintro rfl
    have h1 := affineDim_mono (Polytope.subset_of_isFace_of_mem_intrinsicInterior hF
      hH.1.subset hx hq)
    have h2 := hH.2.2.2
    omega
  have hseg {a b : Q.extremePoints ℝ} (hab : (graph Q).Adj a b) :
      segment ℝ (a : EuclideanSpace ℝ (Fin (affineDim P))) b ⊆ S :=
    hface hab.2 (affineDim_segment fun h => hab.1 (Subtype.ext h)).le
  let D := GraphDrawing.ofSegments (graph Q) (fun v => (v : EuclideanSpace ℝ (Fin (affineDim P))))
    Subtype.val_injective (fun a b v hab hv => by
      have h1 := v.2.2 a.2.1 b.2.1 hv
      have h2 := v.2.2 b.2.1 a.2.1 (by rw [openSegment_symm]; exact hv)
      exact hab.1 (Subtype.ext (h1.trans h2.symm)))
    fun a b c d hab hcd hne => disjoint_openSegment_of_isFace hab.2 hcd.2 fun h => hne
      (Sym2.map.injective Subtype.val_injective h)
  let D' := D.codRestrict S
    (fun v => hface ((isFace_singleton_iff hQ).2 v.2) (by simp) rfl) fun e t => by
      have hadj : (graph Q).Adj (Quot.out e.1).1 (Quot.out e.1).2 :=
        (congrArg (· ∈ (graph Q).edgeSet) (Quot.out_eq e.1)).mpr e.2
      refine hseg hadj ?_
      rw [segment_eq_image_lineMap]
      exact ⟨t, t.2, rfl⟩
  -- the radial projection and the stereographic projection
  have hnorm {x : EuclideanSpace ℝ (Fin (affineDim P))} (hx : x ∈ frontier Q) : x ≠ 0 :=
    fun h => hx.2 (h ▸ h0)
  let r (x : EuclideanSpace ℝ (Fin (affineDim P))) (hx : x ∈ frontier Q) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (affineDim P))) 1 :=
    ⟨‖x‖⁻¹ • x, by simp [norm_smul, hnorm hx]⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (affineDim P))) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin, hd]⟩
  let st := stereographic' 2 (r q hqfr)
  have hinj := injOn_radial_frontier hQ.convex h0
  have hsrc (x : S) : r x.1 x.2.1 ∈ st.source := by
    rw [stereographic'_source]
    exact fun h => x.2.2 (hinj x.2.1 hqfr (congrArg Subtype.val (mem_singleton_iff.1 h)))
  refine ⟨D'.map ⟨fun x => st (r x.1 x.2.1), ?_⟩ ?_⟩
  · refine st.continuousOn.comp_continuous (Continuous.subtype_mk ?_ _) hsrc
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 (hnorm x.2.1)).smul
      continuous_subtype_val
  · intro x y hxy
    have h1 := st.injOn (hsrc x) (hsrc y) hxy
    exact Subtype.ext (hinj x.2.1 y.2.1 (congrArg Subtype.val h1))

end Polytopes

end TopComb
