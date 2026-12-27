module

public import TopComb.Polytopes.FaceVector
public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.SimpleVertices

/-!
# The f-vector of a polytope with a vertex cut off

Let `v` be a vertex of the polytope `P`, and let `f = c` be a hyperplane that separates `v` from the
other vertices (`TopComb.Polytopes.IsCutOff P v f c`). The part of `P` where `f ≥ c` is `P` with the
vertex `v` cut off. Its faces are the parts of the faces `G ≠ {v}` of `P` and the faces of the
section by the hyperplane, which is a vertex figure of `P` at `v`.

* `TopComb.Polytopes.IsCutOff.isFacet_level`, `isVertexFigure_level`: the section is a facet of the
  truncated polytope, and it is a vertex figure.
* `TopComb.Polytopes.IsCutOff.fVector_upperPart`: the f-vector of the truncated polytope is the sum
  of the f-vectors of `P` and of the vertex figure, minus one for the vertex `v`.
* `TopComb.Polytopes.exists_isCutOff`: every vertex can be cut off.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 2.3 and 8.6.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {v : E}
  {f : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- The hyperplane `f = c` **cuts off the vertex** `v` of `P`: `f v < c`, and `f w > c` for all
other vertices `w`. -/
structure IsCutOff (P : Set E) (v : E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Prop where
  /-- `v` is a vertex. -/
  mem_extremePoints : v ∈ P.extremePoints ℝ
  /-- The value at `v` is smaller than `c`. -/
  lt : f v < c
  /-- The values at the other vertices are larger than `c`. -/
  gt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → c < f w

/-- The entries of the f-vector as numbers of sets. -/
theorem fVector_eq_ncard (P : Set E) (k : ℕ) :
    fVector P k = {G | IsFace P G ∧ faceRank G = k}.ncard := by
  rw [fVector, ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext G
  exact ⟨fun ⟨H, hH, h⟩ => h ▸ ⟨H.2, hH⟩, fun h => ⟨⟨G, h.1⟩, h.2, rfl⟩⟩

namespace IsCutOff

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A nonempty face `G ≠ {v}` has a vertex on the other side of the hyperplane. -/
theorem exists_gt_of_isFace (h : IsCutOff P v f c) (hP : IsPolytope P) {G : Set E}
    (hG : IsFace P G) (hne : G.Nonempty) (hGv : G ≠ {v}) : ∃ w ∈ G, c < f w := by
  by_contra! hle
  refine hGv ?_
  have h1 : ∀ w ∈ P.extremePoints ℝ ∩ G, w = v := fun w hw => by
    by_contra hwv
    exact absurd (h.gt w hw.1 hwv) (hle w hw.2).not_gt
  have h2 : P.extremePoints ℝ ∩ G = {v} := by
    obtain ⟨w, hw, hwG⟩ := exists_extremePoint_mem hP hG hne
    refine Subset.antisymm (fun w hw => h1 w hw) ?_
    rintro _ rfl
    exact h1 w ⟨hw, hwG⟩ ▸ ⟨hw, hwG⟩
  rw [hG.eq_convexHull_extremePoints hP, h2, convexHull_singleton]

omit [FiniteDimensional ℝ E] in
theorem exists_gt (h : IsCutOff P v f c) (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    ∃ w ∈ P, c < f w := by
  refine h.exists_gt_of_isFace hP (isFace_self P) ⟨v, h.mem_extremePoints.1⟩ ?_
  rintro rfl
  rw [affineDim_singleton] at hd
  omega

/-- The section by the hyperplane is a facet of the truncated polytope. -/
theorem isFacet_level (h : IsCutOff P v f c) (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    IsFacet (upperPart P f c) {x ∈ P | f x = c} := by
  obtain ⟨w, hw, hwc⟩ := h.exists_gt hP hd
  exact TopComb.Polytopes.isFacet_level hP h.mem_extremePoints.1 h.lt hw hwc

/-- The section by the hyperplane is a vertex figure. -/
theorem isVertexFigure_level (h : IsCutOff P v f c) : IsVertexFigure P v {x ∈ P | f x = c} := by
  refine ⟨h.mem_extremePoints, -f.toContinuousLinearMap, -c, neg_lt_neg h.lt,
    fun w hw hwv => neg_lt_neg (h.gt w hw hwv), ?_⟩
  ext x
  exact and_congr_right fun _ => neg_inj.symm

omit [FiniteDimensional ℝ E] in
theorem affineDim_upperPart (h : IsCutOff P v f c) (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    affineDim (upperPart P f c) = affineDim P := by
  obtain ⟨w, hw, hwc⟩ := h.exists_gt hP hd
  exact affineDim_inter_halfspace hP.convex hw hwc

omit [FiniteDimensional ℝ E] in
theorem faceRank_inter (h : IsCutOff P v f c) (hP : IsPolytope P) {G : Set E}
    (hG : IsFace P G) (hne : G.Nonempty) (hGv : G ≠ {v}) :
    faceRank (G ∩ {x | c ≤ f x}) = faceRank G := by
  obtain ⟨w, hw, hwc⟩ := h.exists_gt_of_isFace hP hG hne hGv
  have hne' : (G ∩ {x | c ≤ f x}).Nonempty := ⟨w, hw, hwc.le⟩
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty hne',
    affineDim_inter_halfspace (hP.of_isFace hG).convex hw hwc]

/-- **The nonempty faces of the truncated polytope**: the parts of the faces `G ≠ {v}` of `P`, and
the faces of the section by the hyperplane. -/
theorem isFace_upperPart_iff (h : IsCutOff P v f c) (hP : IsPolytope P) (hd : 1 ≤ affineDim P)
    {K : Set E} (hK : K.Nonempty) :
    IsFace (upperPart P f c) K ↔
      (∃ G, IsFace P G ∧ G.Nonempty ∧ G ≠ {v} ∧ K = G ∩ {x | c ≤ f x}) ∨
        IsFace {x ∈ P | f x = c} K := by
  have hV := (h.isFacet_level hP hd).1
  constructor
  · intro h1
    by_cases hy : ∃ y ∈ K, c < f y
    · obtain ⟨y, hy, hyc⟩ := hy
      obtain ⟨G, hG, rfl⟩ := exists_isFace_of_isFace_upperPart hP.convex h1 hy hyc
      refine Or.inl ⟨G, hG, ⟨y, hy.1⟩, ?_, rfl⟩
      rintro rfl
      exact absurd h.lt (mem_singleton_iff.1 hy.1 ▸ hyc).not_gt
    · push Not at hy
      exact Or.inr (IsExposed.mono h1 hV.subset fun x hx =>
        ⟨(h1.subset hx).1, (hy x hx).antisymm (h1.subset hx).2⟩)
  · rintro (⟨G, hG, -, -, rfl⟩ | h1)
    · exact isFace_inter_upperPart hG
    · exact IsFace.trans (isPolytope_upperPart hP f c) hV h1

/-- **The f-vector of a polytope with a vertex cut off**: for faces of dimension `k - 1 ≥ 0` the
number is the sum of the numbers for `P` and for the section by the hyperplane, minus `1` for
`k = 1`. -/
theorem fVector_upperPart (h : IsCutOff P v f c) (hP : IsPolytope P) (hd : 1 ≤ affineDim P)
    {k : ℕ} (hk : 1 ≤ k) :
    fVector (upperPart P f c) k + (if k = 1 then 1 else 0) =
      fVector P k + fVector {x ∈ P | f x = c} k := by
  have hne : ∀ {G : Set E}, faceRank G = k → G.Nonempty := fun hG =>
    nonempty_iff_ne_empty.2 fun h0 => by
      rw [h0, faceRank_empty] at hG
      omega
  set A := {G | (IsFace P G ∧ faceRank G = k) ∧ G ≠ {v}} with hA
  have hAfin : A.Finite := hP.finite_faces.subset fun G hG => hG.1.1
  have h1 : {K | IsFace (upperPart P f c) K ∧ faceRank K = k} =
      (fun G => G ∩ {x | c ≤ f x}) '' A ∪ {K | IsFace {x ∈ P | f x = c} K ∧ faceRank K = k} := by
    ext K
    constructor
    · rintro ⟨hK, hKk⟩
      rcases (h.isFace_upperPart_iff hP hd (hne hKk)).1 hK with ⟨G, hG, hG0, hGv, rfl⟩ | hK
      · exact Or.inl ⟨G, ⟨⟨hG, (h.faceRank_inter hP hG hG0 hGv).symm.trans hKk⟩, hGv⟩, rfl⟩
      · exact Or.inr ⟨hK, hKk⟩
    · rintro (⟨G, ⟨⟨hG, hGk⟩, hGv⟩, rfl⟩ | ⟨hK, hKk⟩)
      · exact ⟨isFace_inter_upperPart hG, (h.faceRank_inter hP hG (hne hGk) hGv).trans hGk⟩
      · exact ⟨(h.isFace_upperPart_iff hP hd (hne hKk)).2 (Or.inr hK), hKk⟩
  have h2 : Disjoint ((fun G => G ∩ {x | c ≤ f x}) '' A)
      {K | IsFace {x ∈ P | f x = c} K ∧ faceRank K = k} := by
    rw [Set.disjoint_left]
    rintro _ ⟨G, ⟨⟨hG, hGk⟩, hGv⟩, rfl⟩ ⟨hK, -⟩
    obtain ⟨w, hw, hwc⟩ := h.exists_gt_of_isFace hP hG (hne hGk) hGv
    exact hwc.ne' (hK.subset ⟨hw, hwc.le⟩).2
  have h3 : ((fun G => G ∩ {x | c ≤ f x}) '' A).ncard = A.ncard := by
    refine InjOn.ncard_image fun G hG G' hG' hGG => ?_
    obtain ⟨w, hw, hwc⟩ := h.exists_gt_of_isFace hP hG.1.1 (hne hG.1.2) hG.2
    obtain ⟨w', hw', hwc'⟩ := h.exists_gt_of_isFace hP hG'.1.1 (hne hG'.1.2) hG'.2
    exact eq_of_inter_halfspace_eq hP hG.1.1 hG'.1.1 hw hwc hw' hwc' hGG
  have h4 : A.ncard + (if k = 1 then 1 else 0) = fVector P k := by
    rw [fVector_eq_ncard]
    split_ifs with hk1
    · have hv : {v} ∈ {G | IsFace P G ∧ faceRank G = k} :=
        ⟨(isFace_singleton_iff hP).2 h.mem_extremePoints, hk1 ▸ faceRank_singleton v⟩
      exact ncard_sdiff_singleton_add_one hv (hP.finite_faces.subset fun G hG => hG.1)
    · refine congrArg ncard (Set.ext fun G => ⟨fun hG => hG.1, fun hG => ⟨hG, ?_⟩⟩)
      rintro rfl
      exact hk1 (hG.2.symm.trans (faceRank_singleton v))
  have h5 := (h.isFacet_level hP hd).1
  rw [fVector_eq_ncard (upperPart P f c), h1, ncard_union_eq h2 (hAfin.image _)
    (((isPolytope_upperPart hP f c).of_isFace h5).finite_faces.subset fun K hK => hK.1), h3,
    ← fVector_eq_ncard, ← h4]
  omega

end IsCutOff

variable [FiniteDimensional ℝ E]

/-- Every vertex of a polytope can be cut off by a hyperplane. -/
theorem exists_isCutOff (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), IsCutOff P v f c := by
  obtain ⟨Q, -, l, c, hlc, hw, -⟩ := exists_isVertexFigure hP hv
  exact ⟨-l.toLinearMap, -c, hv, neg_lt_neg hlc, fun w hw' hwv => neg_lt_neg (hw w hw' hwv)⟩

end TopComb.Polytopes
