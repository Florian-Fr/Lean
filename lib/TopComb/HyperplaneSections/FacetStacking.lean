module

public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.CappedPolytopes
public import TopComb.Polytopes.StackedPolytopes

/-!
# Stacking pyramids onto facets of a polytope

Pyramids are stacked onto facets of a polytope `P` one after the other: in each step a new vertex is
chosen that is beyond a facet `F` of `P` and beneath all other facets of the polytope that has been
constructed so far, and the convex hull is taken.

* `TopComb.HyperplaneSections.IsFacetStacking P y 𝒢 Q`: the polytope `Q` arises in this way from `P`
  by stacking onto the facets in `𝒢`, and `y F` is the new vertex for the facet `F`.
* `TopComb.HyperplaneSections.IsAllFacetsStacking P Q`: the case of all facets, `Q = σ(P)`.
* `TopComb.HyperplaneSections.exists_isAllFacetsStacking`: such a polytope exists.
* `TopComb.HyperplaneSections.IsFacetStacking.isFace_iff`: **the proper faces of `Q`** are the
  proper faces of `P` that are not in `𝒢` and the pyramids with apex `y F` over the proper faces of
  `F`, for `F` in `𝒢`.
* `TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq`,
  `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff`,
  `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff`: the vertices and edges of
  `Q`.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 3.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.HyperplaneSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F G K R : Set E}
  {y : Set E → E} {𝒢 : Set (Set E)} {u v : E}

/-- The polytope `Q` arises from `P` by **stacking pyramids onto the facets** in `𝒢`: in each step a
point `y F` beyond the facet `F` and beneath all other facets of the present polytope is added. -/
inductive IsFacetStacking (P : Set E) (y : Set E → E) : Set (Set E) → Set E → Prop
  /-- No facet. -/
  | base : IsFacetStacking P y ∅ P
  /-- A pyramid is stacked onto a further facet `F` of `P`. -/
  | step {𝒢 : Set (Set E)} {Q F : Set E} (h : IsFacetStacking P y 𝒢 Q) (hF : IsFacet P F)
      (hF𝒢 : F ∉ 𝒢) (hy : IsBeyond Q F (y F)) :
      IsFacetStacking P y (insert F 𝒢) (convexHull ℝ (insert (y F) Q))

/-- **All-facets stacked polytopes**: `Q` arises from `P` by stacking a pyramid onto every facet. In
arXiv:2412.12419 it is denoted by `σ(P)`. -/
def IsAllFacetsStacking (P Q : Set E) : Prop := ∃ y, IsFacetStacking P y {F | IsFacet P F} Q

/-! ### Faces of pyramids -/

theorem mem_pyramid_apex (R : Set E) (x : E) : x ∈ pyramid R x := by
  rw [pyramid_def]
  exact subset_convexHull ℝ _ (mem_insert _ _)

theorem subset_pyramid (R : Set E) (x : E) : R ⊆ pyramid R x := by
  rw [pyramid_def]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

theorem affineDim_segment_le (u v : E) : affineDim (segment ℝ u v) ≤ 1 := by
  by_cases h : u = v
  · rw [h, segment_same, affineDim_singleton]
    exact Nat.zero_le _
  · exact (affineDim_segment h).le

section

variable [FiniteDimensional ℝ E]

/-- The faces of a pyramid are the faces of the base and the pyramids over them. -/
theorem isFace_pyramid_iff {x : E} (hx : x ∉ affineSpan ℝ F) (hF : Convex ℝ F) :
    IsFace (pyramid F x) K ↔ ∃ R, IsFace F R ∧ (K = R ∨ K = pyramid R x) := by
  rw [pyramid_eq_convexHull_union, isFace_convexHull_union_iff (areSkew_singleton hx)]
  constructor
  · rintro ⟨R, G, hR, hG, rfl⟩
    rcases subset_singleton_iff_eq.1 hG.subset with rfl | rfl
    · exact ⟨R, hR, Or.inl (by rw [union_empty, (hR.convex hF).convexHull_eq])⟩
    · exact ⟨R, hR, Or.inr pyramid_eq_convexHull_union.symm⟩
  · rintro ⟨R, hR, rfl | rfl⟩
    · exact ⟨K, ∅, hR, isFace_empty _, by rw [union_empty, (hR.convex hF).convexHull_eq]⟩
    · exact ⟨R, {x}, hR, isFace_self _, pyramid_eq_convexHull_union⟩

theorem inter_pyramid {x : E} (hx : x ∉ affineSpan ℝ F) (hR : IsFace F R) :
    F ∩ pyramid R x = R := by
  rw [pyramid_eq_convexHull_union]
  exact ((areSkew_singleton hx).isFace_convexHull hR (isFace_self _)).2.1

omit [FiniteDimensional ℝ E] in
/-- A point beyond a facet is not in the affine hull of the facet. -/
theorem notMem_affineSpan_of_isBeyond (hF : IsFacet P F) {x : E} (hx : IsBeyond P F x) :
    x ∉ affineSpan ℝ F := fun h => by
  obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
  exact (hx.lt_apply hl (hFl ▸ hF) fun x hx => (hFl.le hx).2).ne'
    (eq_of_mem_affineSpan (l := l.toLinearMap) (fun x hx => (hFl.le hx).2) h)

/-! ### The faces of a stacked polytope -/

/-- The properties of a polytope that arises by stacking pyramids onto facets. -/
private structure StackingData (P : Set E) (y : Set E → E) (𝒢 : Set (Set E)) (Q : Set E) :
    Prop where
  isPolytope : IsPolytope Q
  affineDim_eq : affineDim Q = affineDim P
  subset : P ⊆ Q
  isFacet : ∀ F ∈ 𝒢, IsFacet P F
  mem : ∀ F ∈ 𝒢, y F ∈ Q
  injOn : InjOn y 𝒢
  notMem : ∀ F ∈ 𝒢, y F ∉ P
  notMem_affineSpan : ∀ F ∈ 𝒢, y F ∉ affineSpan ℝ F
  isFace_iff : ∀ K, IsFace Q K ∧ K ≠ Q ↔ (IsFace P K ∧ K ≠ P ∧ K ∉ 𝒢) ∨
    ∃ F ∈ 𝒢, ∃ R, IsFace F R ∧ R ≠ F ∧ K = pyramid R (y F)

omit [FiniteDimensional ℝ E] in
private theorem StackingData.isFacet_of_notMem (d : StackingData P y 𝒢 Q) (hF : IsFacet P F)
    (hF𝒢 : F ∉ 𝒢) : IsFacet Q F := by
  have h := (d.isFace_iff F).2 (Or.inl ⟨hF.1, hF.2.2.1, hF𝒢⟩)
  exact ⟨h.1, hF.2.1, h.2, by rw [d.affineDim_eq]; exact hF.2.2.2⟩

private theorem IsFacetStacking.data (hP : IsPolytope P) (h : IsFacetStacking P y 𝒢 Q) :
    StackingData P y 𝒢 Q := by
  induction h with
  | base => exact ⟨hP, rfl, subset_rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | @step 𝒢 Q F h hF hF𝒢 hy ih =>
    have hFQ := ih.isFacet_of_notMem hF hF𝒢
    have hg := hy.isFacetGluing_pyramid ih.isPolytope hFQ
    have hu := hy.pyramid_union_eq ih.isPolytope hFQ
    have hyF := notMem_affineSpan_of_isBeyond hFQ hy
    have hyQ : y F ∉ Q := hy.notMem ih.isPolytope hFQ.1 hFQ.2.1 hFQ.2.2.1
    have hFp := hP.of_isFace hF.1
    have hpyr : IsPolytope (pyramid F (y F)) := by
      rw [pyramid_eq_convexHull_union]
      exact isPolytope_convexHull_union hFp ⟨{y F}, by simp⟩
    rw [← hu]
    refine ⟨hg.isPolytope hpyr ih.isPolytope, ?_, ih.subset.trans subset_union_right,
      ?_, ?_, ?_, ?_, ?_, fun K => ?_⟩
    · rw [hg.affineDim_union, ← hg.affineDim_eq, ih.affineDim_eq]
    · rintro G (rfl | hG)
      exacts [hF, ih.isFacet G hG]
    · rintro G (rfl | hG)
      exacts [Or.inl (mem_pyramid_apex _ _), Or.inr (ih.mem G hG)]
    · rintro G (rfl | hG) G' (rfl | hG') hGG
      · rfl
      · exact absurd (hGG ▸ ih.mem G' hG') hyQ
      · exact absurd (hGG ▸ ih.mem G hG) hyQ
      · exact ih.injOn hG hG' hGG
    · rintro G (rfl | hG)
      exacts [fun h => hyQ (ih.subset h), ih.notMem G hG]
    · rintro G (rfl | hG)
      exacts [hyF, ih.notMem_affineSpan G hG]
    · -- the faces of the union
      have hne : IsFace (pyramid F (y F) ∪ Q) K ∧ K ≠ pyramid F (y F) ∪ Q ↔
          (IsFace (pyramid F (y F)) K ∧ K ≠ pyramid F (y F) ∧ K ≠ F) ∨
            (IsFace Q K ∧ K ≠ Q ∧ K ≠ F) := by
        rw [hg.isFace_union_iff hpyr ih.isPolytope]
        constructor
        · rintro ⟨h | h, h'⟩
          exacts [absurd h h', h]
        · refine fun h => ⟨Or.inr h, ?_⟩
          rintro rfl
          rcases h with h | h
          · exact h.2.1 (h.1.subset.antisymm subset_union_left)
          · exact h.2.1 (h.1.subset.antisymm subset_union_right)
      rw [hne]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · obtain ⟨R, hR, rfl | rfl⟩ := (isFace_pyramid_iff hyF hFp.convex).1 h1
          · refine Or.inl ⟨hF.1.trans hP hR, fun h => ?_, ?_⟩
            · exact hF.2.2.1 (hF.1.subset.antisymm (h ▸ hR.subset))
            · rintro (h | h)
              · exact h3 h
              · exact h3 ((ih.isFacet _ h).eq_of_subset hP hF.1 hF.2.2.1 hR.subset)
          · refine Or.inr ⟨F, mem_insert _ _, R, hR, ?_, rfl⟩
            rintro rfl
            exact h2 rfl
        · rcases (ih.isFace_iff K).1 ⟨h1, h2⟩ with ⟨h4, h5, h6⟩ | ⟨G, hG, R, hR, hRG, rfl⟩
          · exact Or.inl ⟨h4, h5, fun h => h.elim h3 h6⟩
          · exact Or.inr ⟨G, mem_insert_of_mem _ hG, R, hR, hRG, rfl⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨G, rfl | hG, R, hR, hRG, rfl⟩)
        · rw [mem_insert_iff, not_or] at h3
          have h4 := (ih.isFace_iff K).2 (Or.inl ⟨h1, h2, h3.2⟩)
          exact Or.inr ⟨h4.1, h4.2, h3.1⟩
        · refine Or.inl ⟨(isFace_pyramid_iff hyF hFp.convex).2 ⟨R, hR, Or.inr rfl⟩, fun h => ?_,
            fun h => hyF (subset_affineSpan ℝ _ (h.subset (mem_pyramid_apex R (y G))))⟩
          have h1 := inter_pyramid hyF hR
          rw [h, inter_eq_left.2 (subset_pyramid _ _)] at h1
          exact hRG h1.symm
        · have h4 := (ih.isFace_iff _).2 (Or.inr ⟨G, hG, R, hR, hRG, rfl⟩)
          refine Or.inr ⟨h4.1, h4.2, fun h => ih.notMem G hG (hF.1.subset ?_)⟩
          exact h.subset (mem_pyramid_apex R (y G))

namespace IsFacetStacking

variable (hP : IsPolytope P) (h : IsFacetStacking P y 𝒢 Q)

include hP h

theorem isPolytope : IsPolytope Q := (h.data hP).isPolytope

theorem affineDim_eq : affineDim Q = affineDim P := (h.data hP).affineDim_eq

theorem subset : P ⊆ Q := (h.data hP).subset

theorem isFacet (hF : F ∈ 𝒢) : IsFacet P F := (h.data hP).isFacet F hF

theorem injOn : InjOn y 𝒢 := (h.data hP).injOn

theorem apex_notMem (hF : F ∈ 𝒢) : y F ∉ P := (h.data hP).notMem F hF

theorem apex_notMem_affineSpan (hF : F ∈ 𝒢) : y F ∉ affineSpan ℝ F :=
  (h.data hP).notMem_affineSpan F hF

/-- **The proper faces of a polytope with stacked facets** are the proper faces of `P` except for
the facets in `𝒢`, and the pyramids over the proper faces of the facets in `𝒢`. -/
theorem isFace_iff : IsFace Q K ∧ K ≠ Q ↔ (IsFace P K ∧ K ≠ P ∧ K ∉ 𝒢) ∨
    ∃ F ∈ 𝒢, ∃ R, IsFace F R ∧ R ≠ F ∧ K = pyramid R (y F) :=
  (h.data hP).isFace_iff K

omit [FiniteDimensional ℝ E] hP h in
private theorem mem_of_mem_convexHull {S : Set E} (hS : convexHull ℝ S ⊆ Q)
    (hv : v ∈ Q.extremePoints ℝ) (hvS : v ∈ convexHull ℝ S) : v ∈ S :=
  extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hS ⟨hvS, hv⟩)

/-- **The vertices** are the vertices of `P` and the apices of the stacked pyramids. -/
theorem extremePoints_eq (hd : 2 ≤ affineDim P) :
    Q.extremePoints ℝ = P.extremePoints ℝ ∪ y '' 𝒢 := by
  have hdQ := h.affineDim_eq hP
  ext v
  have hvQ : ({v} : Set E) ≠ Q := by
    rintro rfl
    rw [affineDim_singleton] at hdQ
    omega
  rw [← isFace_singleton_iff (h.isPolytope hP), ← and_iff_left (a := IsFace Q {v}) hvQ,
    h.isFace_iff hP, mem_union, ← isFace_singleton_iff hP]
  refine or_congr ⟨fun h => h.1, fun h1 => ⟨h1, ?_, fun h2 => ?_⟩⟩ ⟨?_, ?_⟩
  · rintro rfl
    rw [affineDim_singleton] at hd
    omega
  · have h3 := (h.isFacet hP h2).2.2.2
    rw [affineDim_singleton] at h3
    omega
  · rintro ⟨F, hF, R, -, -, h1⟩
    exact ⟨F, hF, h1.symm.subset (mem_pyramid_apex R (y F))⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, ∅, isFace_empty _, (h.isFacet hP hF).2.1.ne_empty.symm, by simp [pyramid_def]⟩

theorem extremePoints_subset (hd : 2 ≤ affineDim P) :
    P.extremePoints ℝ ⊆ Q.extremePoints ℝ :=
  (h.extremePoints_eq hP hd).symm ▸ subset_union_left

theorem apex_mem_extremePoints (hd : 2 ≤ affineDim P) (hF : F ∈ 𝒢) :
    y F ∈ Q.extremePoints ℝ :=
  (h.extremePoints_eq hP hd).symm ▸ Or.inr (mem_image_of_mem y hF)

/-- **The edges between vertices of `P`** are the edges of `P`, in dimension at least three. -/
theorem isFace_segment_iff (hd : 3 ≤ affineDim P) (hu : u ∈ P) (hv : v ∈ P) :
    IsFace Q (segment ℝ u v) ↔ IsFace P (segment ℝ u v) := by
  have hdQ := h.affineDim_eq hP
  have h1 : affineDim (segment ℝ u v) ≤ 1 := affineDim_segment_le u v
  have h2 : segment ℝ u v ≠ Q := by rintro h; rw [h] at h1; omega
  have h3 : segment ℝ u v ≠ P := by rintro h; rw [h] at h1; omega
  have h4 : segment ℝ u v ∉ 𝒢 := fun h4 => by
    have := (h.isFacet hP h4).2.2.2
    omega
  rw [← and_iff_left (a := IsFace Q (segment ℝ u v)) h2, h.isFace_iff hP]
  refine ⟨?_, fun h => Or.inl ⟨h, h3, h4⟩⟩
  rintro (h5 | ⟨F, hF, R, -, -, h5⟩)
  · exact h5.1
  · exact absurd (hP.convex.segment_subset hu hv (h5.symm.subset (mem_pyramid_apex R (y F))))
      (h.apex_notMem hP hF)

/-- **The edges at an apex** join it with the vertices of the facet, in dimension at least three. -/
theorem isFace_segment_apex_iff (hd : 3 ≤ affineDim P) (hF : F ∈ 𝒢)
    (hv : v ∈ Q.extremePoints ℝ) (hne : v ≠ y F) :
    IsFace Q (segment ℝ (y F) v) ↔ v ∈ F := by
  have hdQ := h.affineDim_eq hP
  have hF' := h.isFacet hP hF
  have hyF := h.apex_mem_extremePoints hP (by omega) hF
  have h1 : affineDim (segment ℝ (y F) v) ≤ 1 := affineDim_segment_le _ _
  have h2 : segment ℝ (y F) v ≠ Q := by rintro h; rw [h] at h1; omega
  rw [← and_iff_left (a := IsFace Q (segment ℝ (y F) v)) h2, h.isFace_iff hP]
  constructor
  · rintro (h3 | ⟨G, hG, R, hR, -, h3⟩)
    · exact absurd (h3.1.subset (left_mem_segment ℝ _ _)) (h.apex_notMem hP hF)
    · have hsub : segment ℝ (y F) v ⊆ Q :=
        (h.isPolytope hP).convex.segment_subset hyF.1 hv.1
      have hRP : R ⊆ P := hR.subset.trans (h.isFacet hP hG).1.subset
      rw [pyramid_def] at h3
      have h5 := mem_of_mem_convexHull (h3 ▸ hsub) hyF (h3 ▸ left_mem_segment ℝ _ _)
      obtain rfl : F = G := h.injOn hP hF hG (h5.resolve_right fun h6 =>
        h.apex_notMem hP hF (hRP h6))
      have h6 := mem_of_mem_convexHull (h3 ▸ hsub) hv (h3 ▸ right_mem_segment ℝ _ _)
      exact hR.subset (h6.resolve_left hne)
  · intro hvF
    refine Or.inr ⟨F, hF, {v}, ?_, ?_, ?_⟩
    · rw [isFace_singleton_iff (hP.of_isFace hF'.1)]
      exact inter_extremePoints_subset_extremePoints_of_subset
        (hF'.1.subset.trans (h.subset hP)) ⟨hvF, hv⟩
    · rintro rfl
      have := hF'.2.2.2
      rw [affineDim_singleton] at this
      omega
    · rw [pyramid_def, convexHull_pair]

/-- Stacking pyramids onto facets of a simplicial polytope gives a simplicial polytope. -/
theorem isSimplicial (hs : IsSimplicial P) : IsSimplicial Q := by
  rw [isSimplicial_iff_isSimplex hP] at hs
  rw [isSimplicial_iff_isSimplex (h.isPolytope hP)]
  intro K hK hKQ
  rcases (h.isFace_iff hP).1 ⟨hK, hKQ⟩ with h1 | ⟨F, hF, R, hR, -, rfl⟩
  · exact hs K h1.1 h1.2.1
  · have hF' := h.isFacet hP hF
    have h1 := (hs F hF'.1 hF'.2.2.1).of_isFace hR
    exact (isSimplex_pyramid_iff h1.1 fun h2 => h.apex_notMem_affineSpan hP hF
      (affineSpan_mono ℝ hR.subset h2)).2 h1

omit [FiniteDimensional ℝ E] hP in
/-- Only the apices for the facets in `𝒢` are used. -/
theorem congr {y' : Set E → E} (hy : ∀ F ∈ 𝒢, y F = y' F) : IsFacetStacking P y' 𝒢 Q := by
  induction h with
  | base => exact .base
  | @step 𝒢 Q F h hF hF𝒢 hyF ih =>
    rw [hy F (mem_insert F 𝒢)] at hyF ⊢
    exact .step (ih fun G hG => hy G (mem_insert_of_mem F hG)) hF hF𝒢 hyF

omit h in
/-- Pyramids can be stacked onto every set of facets. -/
theorem exists_isFacetStacking (h𝒢 : 𝒢 ⊆ {F | IsFacet P F}) :
    ∃ y Q, IsFacetStacking P y 𝒢 Q := by
  classical
  induction 𝒢, (finite_facets hP).subset h𝒢 using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, P, .base⟩
  | @insert F 𝒢 hF𝒢 _ ih =>
    obtain ⟨y, Q, h⟩ := ih ((subset_insert F 𝒢).trans h𝒢)
    have hF : IsFacet P F := h𝒢 (mem_insert F 𝒢)
    have hFQ := (h.data hP).isFacet_of_notMem hF hF𝒢
    obtain ⟨x, hx⟩ := hF.2.1.intrinsicInterior (hP.of_isFace hF.1).convex
    obtain ⟨a, -, ha⟩ := exists_isBeyond (h.isPolytope hP) hFQ.1 hx Filter.univ_mem
    have h1 : IsFacetStacking P (Function.update y F a) 𝒢 Q := h.congr fun G hG => by
      rw [Function.update_of_ne]
      rintro rfl
      exact hF𝒢 hG
    exact ⟨_, _, .step h1 hF hF𝒢 (by rwa [Function.update_self])⟩

end IsFacetStacking

/-- **All-facets stacked polytopes exist.** -/
theorem exists_isAllFacetsStacking (hP : IsPolytope P) : ∃ Q, IsAllFacetsStacking P Q := by
  obtain ⟨y, Q, h⟩ := IsFacetStacking.exists_isFacetStacking hP subset_rfl
  exact ⟨Q, y, h⟩

end

end TopComb.HyperplaneSections
