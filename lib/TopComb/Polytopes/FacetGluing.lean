module

public import TopComb.Polytopes.BeyondFaces
public import TopComb.Polytopes.Joins
public import TopComb.Polytopes.VertexTruncations

/-!
# Two polytopes that are glued along a common facet

Let `P` and `Q` be polytopes with a common facet `F`. They **fit together** along `F`
(`TopComb.Polytopes.IsFacetGluing P Q F`) if every segment from a point of `P \ F` to a point of
`Q \ F` passes through the relative interior of `F`. Then `P ∪ Q` is a polytope whose boundary
complex is obtained from the two boundary complexes: the facet `F` is removed from both of them, and
they are identified along the boundary of `F`.

* `TopComb.Polytopes.isFacetGluing_iff_isBeyond`: the condition says that the points of `Q \ F` are
  beyond the facet `F` of `P`. It is symmetric (`TopComb.Polytopes.IsFacetGluing.symm`).
* `TopComb.Polytopes.IsFacetGluing.isPolytope`: `P ∪ Q` is a polytope, and `P ∩ Q = F`.
* `TopComb.Polytopes.IsFacetGluing.isFace_union_iff`: **the faces of the union.** The proper faces
  of `P ∪ Q` are the proper faces of `P` and those of `Q`, except for `F`.
* `TopComb.Polytopes.IsFacetGluing.fVector_union_add`, `fVector_union_add_two`: **the f-vector of
  the union**, `f_k(P ∪ Q) = f_k(P) + f_k(Q) - f_k(F)` for `k < dim F`, and
  `f_k(P ∪ Q) = f_k(P) + f_k(Q) - 2` for `k = dim F`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 8.41.
* J. Eckhoff, *Combinatorial properties of f-vectors of convex polytopes*, 1985.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F G S : Set E} {x y z : E}

/-- The polytopes `P` and `Q` **fit together along the facet** `F`: the set `F` is a facet of both,
and every segment from a point of `P` to a point of `Q`, both not in `F`, has an inner point in the
relative interior of `F`. -/
structure IsFacetGluing (P Q F : Set E) : Prop where
  /-- `F` is a facet of `P`. -/
  left : IsFacet P F
  /-- `F` is a facet of `Q`. -/
  right : IsFacet Q F
  /-- The segments between `P \ F` and `Q \ F` pass through the relative interior of `F`. -/
  exists_mem : ∀ x ∈ P \ F, ∀ y ∈ Q \ F, ∃ z ∈ openSegment ℝ x y, z ∈ intrinsicInterior ℝ F

namespace IsFacetGluing

theorem symm (h : IsFacetGluing P Q F) : IsFacetGluing Q P F :=
  ⟨h.right, h.left, fun x hx y hy => by
    obtain ⟨z, hz, hzF⟩ := h.exists_mem y hy x hx
    exact ⟨z, openSegment_symm ℝ y x ▸ hz, hzF⟩⟩

theorem nonempty_diff (hF : IsFacet P F) : (P \ F).Nonempty := by
  by_contra! h
  exact hF.2.2.1 (hF.1.subset.antisymm (sdiff_eq_empty.1 h))

theorem inter_eq (h : IsFacetGluing P Q F) : P ∩ Q = F := by
  refine Subset.antisymm (fun x hx => ?_) (subset_inter h.left.1.subset h.right.1.subset)
  by_contra hxF
  obtain ⟨z, hz, hzF⟩ := h.exists_mem x ⟨hx.1, hxF⟩ x ⟨hx.2, hxF⟩
  rw [openSegment_same, mem_singleton_iff] at hz
  exact hxF (hz ▸ intrinsicInterior_subset hzF)

theorem convex_union (h : IsFacetGluing P Q F) (hP : Convex ℝ P) (hQ : Convex ℝ Q) :
    Convex ℝ (P ∪ Q) := by
  have key : ∀ x ∈ P \ F, ∀ y ∈ Q \ F, openSegment ℝ x y ⊆ P ∪ Q := by
    intro x hx y hy
    obtain ⟨z, hz, hzF⟩ := h.exists_mem x hx y hy
    have hzF := intrinsicInterior_subset hzF
    refine (openSegment_subset_union x y (by
      obtain ⟨t, -, ht⟩ := openSegment_eq_image_lineMap ℝ x y ▸ hz
      exact ⟨t, ht⟩)).trans (insert_subset (Or.inl (h.left.1.subset hzF)) ?_)
    exact union_subset_union (hP.openSegment_subset hx.1 (h.left.1.subset hzF))
      (hQ.openSegment_subset (h.right.1.subset hzF) hy.1)
  rw [convex_iff_openSegment_subset]
  intro x hx y hy
  by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
  · exact (hP.openSegment_subset hxP hyP).trans subset_union_left
  · by_cases hxQ : x ∈ Q
    · exact (hQ.openSegment_subset hxQ (hy.resolve_left hyP)).trans subset_union_right
    · exact key x ⟨hxP, fun hF => hxQ (h.right.1.subset hF)⟩ y
        ⟨hy.resolve_left hyP, fun hF => hyP (h.left.1.subset hF)⟩
  · by_cases hyQ : y ∈ Q
    · exact (hQ.openSegment_subset (hx.resolve_left hxP) hyQ).trans subset_union_right
    · rw [openSegment_symm]
      exact key y ⟨hyP, fun hF => hyQ (h.right.1.subset hF)⟩ x
        ⟨hx.resolve_left hxP, fun hF => hxP (h.left.1.subset hF)⟩
  · exact (hQ.openSegment_subset (hx.resolve_left hxP) (hy.resolve_left hyP)).trans
      subset_union_right

/-- **The union is a polytope.** -/
theorem isPolytope (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (P ∪ Q) := by
  rw [← (h.convex_union hP.convex hQ.convex).convexHull_eq]
  exact isPolytope_convexHull_union hP hQ

theorem mem_affineSpan (h : IsFacetGluing P Q F) (hy : y ∈ Q) : y ∈ affineSpan ℝ P := by
  by_cases hyF : y ∈ F
  · exact subset_affineSpan ℝ P (h.left.1.subset hyF)
  obtain ⟨x, hx⟩ := nonempty_diff h.left
  obtain ⟨z, hz, hzF⟩ := h.exists_mem x hx y ⟨hy, hyF⟩
  obtain ⟨t, ht, rfl⟩ := openSegment_eq_image_lineMap ℝ x y ▸ hz
  have h1 := AffineMap.lineMap_mem (Q := affineSpan ℝ P) t⁻¹ (subset_affineSpan ℝ P hx.1)
    (subset_affineSpan ℝ P (h.left.1.subset (intrinsicInterior_subset hzF)))
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.1.ne', AffineMap.lineMap_apply_one] at h1

theorem affineSpan_union (h : IsFacetGluing P Q F) : affineSpan ℝ (P ∪ Q) = affineSpan ℝ P :=
  le_antisymm (affineSpan_le.2 (union_subset (subset_affineSpan ℝ P) fun _ => h.mem_affineSpan))
    (affineSpan_mono ℝ subset_union_left)

theorem affineDim_union (h : IsFacetGluing P Q F) : affineDim (P ∪ Q) = affineDim P := by
  rw [affineDim_eq_finrank_direction_affineSpan, h.affineSpan_union,
    ← affineDim_eq_finrank_direction_affineSpan]

theorem affineDim_eq (h : IsFacetGluing P Q F) : affineDim Q = affineDim P :=
  h.right.2.2.2.symm.trans h.left.2.2.2

section Faces

variable [FiniteDimensional ℝ E]

/-- A face `G ≠ P, F` of `P` has no point in the relative interior of `F`. -/
theorem notMem_intrinsicInterior (hP : IsPolytope P) (hF : IsFacet P F) (hG : IsFace P G)
    (hGP : G ≠ P) (hGF : G ≠ F) (hz : z ∈ intrinsicInterior ℝ F) : z ∉ G := fun hzG =>
  hGF (hF.eq_of_subset hP hG hGP
    (subset_of_isFace_of_mem_intrinsicInterior hG hF.1.subset hzG hz)).symm

/-- A segment from `P \ F` to `Q \ F` has no inner point in a face `G ≠ P, F` of `P`. -/
private theorem notMem_of_mem_openSegment (h : IsFacetGluing P Q F) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hG : IsFace P G) (hGP : G ≠ P) (hGF : G ≠ F) (hx : x ∈ P \ F)
    (hy : y ∈ Q \ F) (hz : z ∈ openSegment ℝ x y) : z ∉ G := by
  intro hzG
  obtain ⟨w, hw, hwF⟩ := h.exists_mem x hx y hy
  have hwG := notMem_intrinsicInterior hP h.left hG hGP hGF hwF
  have hwF := intrinsicInterior_subset hwF
  rcases openSegment_subset_union x y (by
      obtain ⟨t, -, ht⟩ := openSegment_eq_image_lineMap ℝ x y ▸ hw
      exact ⟨t, ht⟩) hz with rfl | hz | hz
  · exact hwG hzG
  · exact hwG (hG.isExtreme.right_mem_of_mem_openSegment hx.1 (h.left.1.subset hwF) hzG hz)
  · have hzF : z ∈ F := h.inter_eq ▸ ⟨hG.subset hzG,
      hQ.convex.openSegment_subset (h.right.1.subset hwF) hy.1 hz⟩
    exact hy.2 (h.right.1.isExtreme.right_mem_of_mem_openSegment (h.right.1.subset hwF) hy.1 hzF hz)

theorem isFace_union (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hG : IsFace P G) (hGP : G ≠ P) (hGF : G ≠ F) : IsFace (P ∪ Q) G := by
  refine (h.isPolytope hP hQ).isFace_iff_convex_and_isExtreme.2
    ⟨(hP.of_isFace hG).convex, hG.subset.trans subset_union_left, fun x hx y hy z hz hxy => ?_⟩
  have hx' : x ∉ P → x ∈ Q \ F := fun h' =>
    ⟨hx.resolve_left h', fun h1 => h' (h.left.1.subset h1)⟩
  have hy' : y ∉ P → y ∈ Q \ F := fun h' =>
    ⟨hy.resolve_left h', fun h1 => h' (h.left.1.subset h1)⟩
  have hQQ : x ∈ Q → y ∈ Q → x ∈ G := by
    intro hxQ hyQ
    have hzF : z ∈ F := h.inter_eq ▸ ⟨hG.subset hz, hQ.convex.openSegment_subset hxQ hyQ hxy⟩
    have hGF' : IsFace Q (G ∩ F) := IsFace.trans hQ h.right.1
      (IsExposed.mono (hG.inter h.left.1) h.left.1.subset inter_subset_right)
    exact (hGF'.isExtreme.left_mem_of_mem_openSegment hxQ hyQ ⟨hz, hzF⟩ hxy).1
  by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
  · exact hG.isExtreme.left_mem_of_mem_openSegment hxP hyP hz hxy
  · by_cases hxF : x ∈ F
    · exact hQQ (h.right.1.subset hxF) (hy' hyP).1
    · exact absurd hz (h.notMem_of_mem_openSegment hP hQ hG hGP hGF ⟨hxP, hxF⟩ (hy' hyP) hxy)
  · by_cases hyF : y ∈ F
    · exact hQQ (hx' hxP).1 (h.right.1.subset hyF)
    · exact absurd hz (h.notMem_of_mem_openSegment hP hQ hG hGP hGF ⟨hyP, hyF⟩ (hx' hxP)
        (openSegment_symm ℝ x y ▸ hxy))
  · exact hQQ (hx' hxP).1 (hy' hyP).1

/-- **The faces of the union.** The faces of `P ∪ Q` are `P ∪ Q`, the faces of `P` different from
`P` and `F`, and the faces of `Q` different from `Q` and `F`. -/
theorem isFace_union_iff (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsFace (P ∪ Q) G ↔ G = P ∪ Q ∨ (IsFace P G ∧ G ≠ P ∧ G ≠ F) ∨
      (IsFace Q G ∧ G ≠ Q ∧ G ≠ F) := by
  constructor
  swap
  · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact isFace_self _
    · exact h.isFace_union hP hQ h1 h2 h3
    · exact union_comm P Q ▸ h.symm.isFace_union hQ hP h1 h2 h3
  intro hG
  obtain ⟨x, hx⟩ := nonempty_diff h.left
  obtain ⟨y, hy⟩ := nonempty_diff h.right
  -- a face that contains `F` contains everything
  have hFG : F ⊆ G → P ∪ Q ⊆ G := by
    intro hF
    refine union_subset (fun p hp => ?_) fun q hq => ?_
    · by_cases hpF : p ∈ F
      · exact hF hpF
      obtain ⟨z, hz, hzF⟩ := h.exists_mem p ⟨hp, hpF⟩ y hy
      exact hG.isExtreme.left_mem_of_mem_openSegment (Or.inl hp) (Or.inr hy.1)
        (hF (intrinsicInterior_subset hzF)) hz
    · by_cases hqF : q ∈ F
      · exact hF hqF
      obtain ⟨z, hz, hzF⟩ := h.exists_mem x hx q ⟨hq, hqF⟩
      exact hG.isExtreme.right_mem_of_mem_openSegment (Or.inl hx.1) (Or.inr hq)
        (hF (intrinsicInterior_subset hzF)) hz
  by_cases hGS : G = P ∪ Q
  · exact Or.inl hGS
  have hnF : ¬F ⊆ G := fun h' => hGS (hG.subset.antisymm (hFG h'))
  refine Or.inr ?_
  by_cases hGP : G ⊆ P
  · exact Or.inl ⟨IsExposed.mono hG subset_union_left hGP,
      fun h' => hnF (h' ▸ h.left.1.subset), fun h' => hnF h'.ge⟩
  by_cases hGQ : G ⊆ Q
  · exact Or.inr ⟨IsExposed.mono hG subset_union_right hGQ,
      fun h' => hnF (h' ▸ h.right.1.subset), fun h' => hnF h'.ge⟩
  obtain ⟨p, hpG, hpP⟩ := not_subset.1 hGP
  obtain ⟨q, hqG, hqQ⟩ := not_subset.1 hGQ
  obtain ⟨z, hz, hzF⟩ := h.exists_mem q ⟨(hG.subset hqG).resolve_right hqQ,
    fun h' => hqQ (h.right.1.subset h')⟩ p ⟨(hG.subset hpG).resolve_left hpP,
    fun h' => hpP (h.left.1.subset h')⟩
  exact absurd (subset_of_isFace_of_mem_intrinsicInterior hG
    (h.left.1.subset.trans subset_union_left)
    (((h.isPolytope hP hQ).of_isFace hG).convex.openSegment_subset hqG hpG hz) hzF) hnF

/-- The facets of the union are the facets of `P` and of `Q`, except for `F`. -/
theorem isFacet_union_iff (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsFacet (P ∪ Q) G ↔ (IsFacet P G ∨ IsFacet Q G) ∧ G ≠ F := by
  have h1 := h.affineDim_union
  have h2 := h.affineDim_eq
  constructor
  · rintro ⟨hG, hne, hGS, hdim⟩
    rcases ((h.isFace_union_iff hP hQ).1 hG).resolve_left hGS with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · exact ⟨Or.inl ⟨h3, hne, h4, hdim.trans h1⟩, h5⟩
    · exact ⟨Or.inr ⟨h3, hne, h4, hdim.trans (h1.trans h2.symm)⟩, h5⟩
  · rintro ⟨⟨hG, hne, hGS, hdim⟩ | ⟨hG, hne, hGS, hdim⟩, hGF⟩
    · refine ⟨(h.isFace_union_iff hP hQ).2 (Or.inr (Or.inl ⟨hG, hGS, hGF⟩)), hne, ?_,
        hdim.trans h1.symm⟩
      rintro rfl
      omega
    · refine ⟨(h.isFace_union_iff hP hQ).2 (Or.inr (Or.inr ⟨hG, hGS, hGF⟩)), hne, ?_,
        hdim.trans (h2.trans h1.symm)⟩
      rintro rfl
      omega

/-- The faces of rank `k` of the union, other than the union itself. -/
private theorem setOf_isFace_union (h : IsFacetGluing P Q F) (hP : IsPolytope P)
    (hQ : IsPolytope Q) {k : ℕ} (hk : k ≤ affineDim P) :
    {G | IsFace (P ∪ Q) G ∧ faceRank G = k} =
      {G | (IsFace P G ∧ G ≠ P ∧ G ≠ F) ∧ faceRank G = k} ∪
        {G | (IsFace Q G ∧ G ≠ Q ∧ G ≠ F) ∧ faceRank G = k} := by
  ext G
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, h.isFace_union_iff hP hQ,
    ← or_and_right]
  refine and_congr_left fun hG => or_iff_right ?_
  rintro rfl
  rw [faceRank_of_nonempty (h.left.2.1.mono (h.left.1.subset.trans subset_union_left)),
    h.affineDim_union] at hG
  omega

private theorem setOf_isFace_inter (h : IsFacetGluing P Q F) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (k : ℕ) :
    {G | (IsFace P G ∧ G ≠ P ∧ G ≠ F) ∧ faceRank G = k} ∩
        {G | (IsFace Q G ∧ G ≠ Q ∧ G ≠ F) ∧ faceRank G = k} =
      {G | (IsFace F G ∧ G ≠ F) ∧ faceRank G = k} := by
  ext G
  constructor
  · rintro ⟨⟨⟨h1, -, h2⟩, h3⟩, ⟨h4, -, -⟩, -⟩
    exact ⟨⟨IsExposed.mono h1 h.left.1.subset (h.inter_eq ▸ subset_inter h1.subset h4.subset),
      h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨IsFace.trans hP h.left.1 h1, fun h4 => h.left.2.2.1
      (h.left.1.subset.antisymm (h4 ▸ h1.subset)), h2⟩, h3⟩,
      ⟨⟨IsFace.trans hQ h.right.1 h1, fun h4 => h.right.2.2.1
      (h.right.1.subset.antisymm (h4 ▸ h1.subset)), h2⟩, h3⟩⟩

/-- **The f-vector of the union, below the dimension of `F`**: for `k < dim P`, that is for faces of
dimension `k - 1 < dim F`, the number of the faces of `P ∪ Q` and that of the faces of `F` add up to
the numbers of the faces of `P` and of `Q`. -/
theorem fVector_union_add (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q)
    {k : ℕ} (hk : k < affineDim P) :
    fVector (P ∪ Q) k + fVector F k = fVector P k + fVector Q k := by
  have hF : IsPolytope F := hP.of_isFace h.left.1
  have h1 : ∀ {X G : Set E}, IsFacet X F → affineDim X = affineDim P → faceRank G = k →
      G ≠ X ∧ G ≠ F := by
    rintro X G hX hd hG
    have h2 := hX.2.2.2
    constructor <;> rintro rfl
    · rw [faceRank_of_nonempty (hX.2.1.mono hX.1.subset)] at hG
      omega
    · rw [faceRank_of_nonempty hX.2.1] at hG
      omega
  have h2 : ∀ X, IsFacet X F → affineDim X = affineDim P →
      {G | (IsFace X G ∧ G ≠ X ∧ G ≠ F) ∧ faceRank G = k} = {G | IsFace X G ∧ faceRank G = k} :=
    fun X hX hd => Set.ext fun G => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1 hX hd h.2⟩, h.2⟩⟩
  have h3 : {G | (IsFace F G ∧ G ≠ F) ∧ faceRank G = k} = {G | IsFace F G ∧ faceRank G = k} :=
    Set.ext fun G => ⟨fun h => ⟨h.1.1, h.2⟩, fun h' => ⟨⟨h'.1, (h1 h.left rfl h'.2).2⟩, h'.2⟩⟩
  have h4 := ncard_union_add_ncard_inter
    {G | (IsFace P G ∧ G ≠ P ∧ G ≠ F) ∧ faceRank G = k}
    {G | (IsFace Q G ∧ G ≠ Q ∧ G ≠ F) ∧ faceRank G = k}
    (hP.finite_faces.subset fun G hG => hG.1.1) (hQ.finite_faces.subset fun G hG => hG.1.1)
  rwa [← h.setOf_isFace_union hP hQ hk.le, h.setOf_isFace_inter hP hQ, h3, h2 P h.left rfl,
    h2 Q h.right h.affineDim_eq, ← fVector_eq_ncard, ← fVector_eq_ncard, ← fVector_eq_ncard,
    ← fVector_eq_ncard] at h4

/-- **The f-vector of the union, in the dimension of `F`**: the facet `F` of `P` and of `Q` is not a
face of `P ∪ Q`. -/
theorem fVector_union_add_two (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    fVector (P ∪ Q) (affineDim P) + 2 =
      fVector P (affineDim P) + fVector Q (affineDim P) := by
  have hrF : faceRank F = affineDim P := by
    rw [faceRank_of_nonempty h.left.2.1, h.left.2.2.2]
  have h2 : ∀ X, IsPolytope X → IsFacet X F → affineDim X = affineDim P →
      {G | (IsFace X G ∧ G ≠ X ∧ G ≠ F) ∧ faceRank G = affineDim P}.ncard + 1 =
        fVector X (affineDim P) := by
    intro X hX hXF hd
    have h3 : {G | (IsFace X G ∧ G ≠ X ∧ G ≠ F) ∧ faceRank G = affineDim P} =
        {G | IsFace X G ∧ faceRank G = affineDim P} \ {F} := by
      ext G
      refine ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩, fun h => ⟨⟨h.1.1, ?_, h.2⟩, h.1.2⟩⟩
      rintro rfl
      have h4 := h.1.2
      rw [faceRank_of_nonempty (hXF.2.1.mono hXF.1.subset)] at h4
      omega
    rw [fVector_eq_ncard, h3]
    exact ncard_sdiff_singleton_add_one (show F ∈ {G | IsFace X G ∧ faceRank G = affineDim P} from
      ⟨hXF.1, hrF⟩) (hX.finite_faces.subset fun G hG => hG.1)
  have h3 : {G | (IsFace F G ∧ G ≠ F) ∧ faceRank G = affineDim P} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun G hG => ?_
    have h4 := faceRank_lt (hP.of_isFace h.left.1) (F := ⟨G, hG.1.1⟩) (G := ⊤)
      (lt_top_iff_ne_top.2 fun h5 => hG.1.2 (congrArg Subtype.val h5))
    rw [FaceLattice.coe_top, hrF] at h4
    exact h4.ne hG.2
  have h4 := ncard_union_add_ncard_inter
    {G | (IsFace P G ∧ G ≠ P ∧ G ≠ F) ∧ faceRank G = affineDim P}
    {G | (IsFace Q G ∧ G ≠ Q ∧ G ≠ F) ∧ faceRank G = affineDim P}
    (hP.finite_faces.subset fun G hG => hG.1.1) (hQ.finite_faces.subset fun G hG => hG.1.1)
  rw [h.setOf_isFace_inter hP hQ, h3, ncard_empty] at h4
  have h5 := h2 P hP h.left rfl
  have h6 := h2 Q hQ h.right h.affineDim_eq
  rw [fVector_eq_ncard, h.setOf_isFace_union hP hQ le_rfl]
  omega

end Faces

end IsFacetGluing

variable [FiniteDimensional ℝ E]

/-- **The polytopes fit together if and only if `Q \ F` is beyond `F`**: let `F` be a facet of the
polytope `P` and of `Q`. Then `P` and `Q` fit together along `F` if and only if every point of `Q`
that is not in `F` is beyond the facet `F` of `P`. -/
theorem isFacetGluing_iff_isBeyond (hP : IsPolytope P) (hF : IsFacet P F) (hQF : IsFacet Q F) :
    IsFacetGluing P Q F ↔ ∀ y ∈ Q \ F, IsBeyond P F y := by
  constructor
  · intro h y hy
    refine ⟨h.mem_affineSpan hy.1, fun l c hl hH => ⟨fun hlF => ?_, fun hlF => ?_⟩⟩
    · have hFH : F = {x ∈ P | l x = c} := hF.eq_of_subset hP hH.1 hH.2.2.1
        fun x hx => ⟨hF.1.subset hx, hlF x hx⟩
      obtain ⟨x, hx⟩ := IsFacetGluing.nonempty_diff hF
      obtain ⟨z, hz, hzF⟩ := h.exists_mem x hx y hy
      have h1 : l x < c := (hl x hx.1).lt_of_ne fun h' => hx.2 (hFH.ge ⟨hx.1, h'⟩)
      have h2 := hlF z (intrinsicInterior_subset hzF)
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
      by_contra! h3
      have h4 : b * l y ≤ b * c := mul_le_mul_of_nonneg_left h3 hb.le
      have h5 : a * l x < a * c := mul_lt_mul_of_pos_left h1 ha
      have h6 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    · have hHF : ¬{x ∈ P | l x = c} ⊆ F := fun h' => hlF fun x hx =>
        ((hH.eq_of_subset hP hF.1 hF.2.2.1 h').ge hx).2
      obtain ⟨x, hx, hxF⟩ := not_subset.1 hHF
      obtain ⟨z, hz, hzF⟩ := h.exists_mem x ⟨hx.1, hxF⟩ y hy
      have h1 := hl z (hF.1.subset (intrinsicInterior_subset hzF))
      have h2 : l z ≠ c := fun h' => hlF (forall_eq_of_mem_intrinsicInterior hP hF.1 hzF hl h')
      have h3 := lt_of_le_of_ne h1 h2
      have h4 := hx.2
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h4] at h3
      have h6 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      exact lt_of_mul_lt_mul_left (by linarith : b * l y < b * c) hb.le
  · refine fun h => ⟨hF, hQF, fun x hx y hy => ?_⟩
    have hy := h y hy
    obtain ⟨l, c, hlc, hPl⟩ := exists_facet_inequalities (P := P)
      (isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨⟨x, hx.1⟩, hP⟩).isConvexPolyhedron
    have hle : ∀ H, ∀ p ∈ P, l H p ≤ c H := fun H p hp => (hPl.le hp).2 H
    have hyF : c ⟨F, hF⟩ < l ⟨F, hF⟩ y := hy.lt_apply (hle _) (hlc ⟨F, hF⟩ ▸ hF)
      fun p hp => ((hlc ⟨F, hF⟩).le hp).2
    have hxF : l ⟨F, hF⟩ x < c ⟨F, hF⟩ := (hle _ x hx.1).lt_of_ne fun h' =>
      hx.2 ((hlc ⟨F, hF⟩).ge ⟨hx.1, h'⟩)
    have hyH : ∀ H : {H // IsFacet P H}, H.1 ≠ F → l H y < c H := fun H hH =>
      hy.apply_lt (hle H) (hlc H ▸ H.2) fun h' => hH (hF.eq_of_subset hP H.2.1 H.2.2.2.1
        fun p hp => (hlc H).ge ⟨hF.1.subset hp, h' p hp⟩).symm
    -- the point of the segment on the hyperplane of `F`
    set t := (c ⟨F, hF⟩ - l ⟨F, hF⟩ x) / (l ⟨F, hF⟩ y - l ⟨F, hF⟩ x) with htdef
    have hd : 0 < l ⟨F, hF⟩ y - l ⟨F, hF⟩ x := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hd
    have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
    have hval : ∀ H, l H (AffineMap.lineMap x y t) = l H x + t * (l H y - l H x) := by
      intro H
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
        smul_eq_mul, add_comm]
    have hzF : l ⟨F, hF⟩ (AffineMap.lineMap x y t) = c ⟨F, hF⟩ := by
      rw [hval, htdef, div_mul_cancel₀ _ hd.ne']
      ring
    have hzH : ∀ H : {H // IsFacet P H}, H.1 ≠ F → l H (AffineMap.lineMap x y t) < c H := by
      intro H hH
      rw [hval]
      nlinarith [hyH H hH, hle H x hx.1, mul_lt_mul_of_pos_left (hyH H hH) ht0,
        mul_le_mul_of_nonneg_left (hle H x hx.1) (sub_nonneg.2 ht1.le)]
    have hzP : AffineMap.lineMap x y t ∈ P := by
      rw [hPl]
      refine ⟨AffineMap.lineMap_mem _ (subset_affineSpan ℝ P hx.1) hy.1, fun H => ?_⟩
      by_cases hH : H.1 = F
      · obtain ⟨H, hH'⟩ := H
        obtain rfl : H = F := hH
        exact hzF.le
      · exact (hzH H hH).le
    have hzF' : AffineMap.lineMap x y t ∈ F := (hlc ⟨F, hF⟩).ge ⟨hzP, hzF⟩
    refine ⟨AffineMap.lineMap x y t, ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · refine (mem_intrinsicInterior_iff (hP.of_isFace hF.1) hzF').2 fun K hK hzK => ?_
      by_contra hKF
      have hK' := IsFace.trans hP hF.1 hK
      have hKP : K ≠ P := fun h' => hF.2.2.1 (hF.1.subset.antisymm (h' ▸ hK.subset))
      have h1 : ¬F ⊆ K := fun h' => hKF (hK.subset.antisymm h')
      rw [eq_sInter_facets hP hK' ⟨_, hzK⟩ hKP, subset_sInter_iff] at h1
      push Not at h1
      obtain ⟨H, ⟨hH, hKH⟩, hFH⟩ := h1
      exact (hzH ⟨H, hH⟩ fun h' => hFH (h' : H = F).ge).ne ((hlc ⟨H, hH⟩).le (hKH hzK)).2

end TopComb.Polytopes
