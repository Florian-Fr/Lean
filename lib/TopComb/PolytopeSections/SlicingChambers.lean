module

public import TopComb.PolytopeSections.SectionTriangulation
public import TopComb.PolytopeSections.SlicingArrangements
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.DenselyOrdered
import TopComb.Arrangement.FaceCounts.Perturbation

/-!
# Slicing chambers

Let `P` be a polytope in a real inner product space `E` of dimension `d`. Two pairs of arrangements
organize the affine hyperplanes of `E`.

* A pair `(t, u)` gives the hyperplane `{x | ⟪u, x⟫ = -⟪u, t⟫}`; its translate by `t` is the
  hyperplane through the origin orthogonal to `u`. Two pairs `(t, u)` and `(t', u')` lie in the same
  *rotational slicing chamber* if `t` and `t'` lie in the same cell of the cocircuit arrangement of
  `P` and the cells of `u` in the central arrangement of `P + t` and of `u'` in the central
  arrangement of `P + t'` correspond to each other, that is, `⟪v + t, u⟫` and `⟪v + t', u'⟫` have
  the same sign for each vertex `v` of `P`.
* A pair `(u, β)` gives the hyperplane `{x | ⟪u, x⟫ = β}`. Two pairs `(u, β)` and `(u', β')` lie in
  the same *translational slicing chamber* if `u` and `u'` lie in the same cell of the sweep
  arrangement of `P` and `β` and `β'` have the same position among the values of `⟪u, ·⟫` and
  `⟪u', ·⟫` at the vertices: the numbers of the vertices with a smaller value agree, and the numbers
  of the vertices with a value that is not larger agree.

Cells of all dimensions are included. The open cells are the connected components of the complement
of the hyperplanes.

## Main results

* `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central`,
  `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel`: the sections by the
  hyperplanes of one open chamber of the central or the parallel arrangement.
* `TopComb.PolytopeSections.sign_shiftedDet_eq`,
  `TopComb.PolytopeSections.range_vertexSigns_eq`: for `t` in one cell of the cocircuit arrangement
  the vectors `v + t` have the same oriented matroid.
* `TopComb.PolytopeSections.exists_equiv_strictMono`: for `u` in one region of the sweep arrangement
  the functionals `⟪u, ·⟫` induce the same order of the vertices.
* `TopComb.PolytopeSections.equivalentSections_rotationalChamber`,
  `TopComb.PolytopeSections.equivalentSections_translationalChamber`: **hyperplanes in the same
  slicing chamber give the vertices the same signs, meet the same faces, in particular the same
  edges, and have combinatorially equivalent sections with one common triangulation**.
* `TopComb.PolytopeSections.exists_rotational_of_forall_ne`: each hyperplane without vertices of `P`
  is given by a pair `(t, u)` in open cells of the arrangements.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 (i), Lemmas 2.1, 2.8, 3.1, 3.7.
-/

@[expose] public section

open Module Set Convex TopComb.AffineArrangement TopComb.Polytopes
open scoped RealInnerProductSpace Pointwise

namespace TopComb.PolytopeSections

/-! ### Families of hyperplanes with equivalent sections -/

/-- The hyperplanes `{x | l x = c}` for the pairs `(l, c) ∈ S` **have equivalent sections** with
`P`: they give the vertices of `P` the same signs up to a common change of sign, they meet the same
faces of `P`, in particular the same edges, the face lattices of the sections are isomorphic, and
one set of families of pairs of vertices of `P` describes a triangulation of each section. -/
structure EquivalentSections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Set E) (S : Set ((E →ₗ[ℝ] ℝ) × ℝ)) : Prop where
  /-- The hyperplanes give the vertices the same signs. -/
  sameVertexSigns : ∀ p ∈ S, ∀ q ∈ S, SameVertexSigns P p.1 p.2 q.1 q.2
  /-- The hyperplanes meet the same faces, in particular the same edges. -/
  nonempty_inter_iff : ∀ p ∈ S, ∀ q ∈ S, ∀ G, IsFace P G →
    ((G ∩ {x | p.1 x = p.2}).Nonempty ↔ (G ∩ {x | q.1 x = q.2}).Nonempty)
  /-- The sections are combinatorially equivalent. -/
  nonempty_orderIso : ∀ p ∈ S, ∀ q ∈ S,
    Nonempty (FaceLattice {x ∈ P | p.1 x = p.2} ≃o FaceLattice {x ∈ P | q.1 x = q.2})
  /-- The sections have a common triangulation. -/
  exists_isSectionTriangulation : ∃ (n : ℕ)
    (𝒯 : Finset (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ)),
      ∀ p ∈ S, IsSectionTriangulation P p.1 p.2 n 𝒯

/-- Hyperplanes that give the vertices the same signs have equivalent sections. -/
theorem equivalentSections_of_sameVertexSigns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {S : Set ((E →ₗ[ℝ] ℝ) × ℝ)} (hP : IsPolytope P)
    (h : ∀ p ∈ S, ∀ q ∈ S, SameVertexSigns P p.1 p.2 q.1 q.2) : EquivalentSections P S where
  sameVertexSigns := h
  nonempty_inter_iff p hp q hq _ hG := (h p hp q hq).nonempty_inter_iff hP hG
  nonempty_orderIso p hp q hq := (h p hp q hq).nonempty_orderIso hP
  exists_isSectionTriangulation := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, ∅, fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨𝒯, -, h𝒯⟩ := PolytopeSections.exists_isSectionTriangulation hP p.1 p.2
      exact ⟨_, 𝒯, fun q hq => h𝒯 q.1 q.2 (h p hp q hq)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Set E}
  {t t' u u' : E} {β β' : ℝ}

/-! ### One arrangement: rotations about the origin and translations -/

/-- Two vectors in the same cell of the central arrangement of `P` give the vertices of `P` the same
signs with respect to the orthogonal hyperplanes. -/
theorem vertexSigns_eq_of_signVector_central
    (h : signVector (centralArrangement P 0) u = signVector (centralArrangement P 0) u') :
    vertexSigns P (innerₗ E u) 0 = vertexSigns P (innerₗ E u') 0 := by
  simpa using signVector_centralArrangement_eq_iff.1 h

/-- **Rotation of a hyperplane about the origin** (compare Lemma 2.1 of arXiv:2304.14239): let `u`
lie on no hyperplane of the central arrangement of `P`. The hyperplanes orthogonal to the vectors in
the connected component of `u` in the complement of this arrangement have equivalent sections with
`P`; in particular they intersect the same edges of `P`, and the sections are combinatorially
equivalent. -/
theorem equivalentSections_connectedComponentIn_central [FiniteDimensional ℝ E]
    (hP : IsPolytope P) (hu : u ∈ complement (centralArrangement P 0)) :
    EquivalentSections P ((fun u' => (innerₗ E u', (0 : ℝ))) ''
      connectedComponentIn (complement (centralArrangement P 0)) u) := by
  rw [connectedComponentIn_complement hu]
  refine equivalentSections_of_sameVertexSigns hP ?_
  rintro _ ⟨u₁, h₁, rfl⟩ _ ⟨u₂, h₂, rfl⟩
  exact Or.inl (vertexSigns_eq_of_signVector_central (h₂.trans h₁.symm))

/-- The number `β` is not one of the points of the parallel arrangement of `u` if and only if the
hyperplane `{x | ⟪u, x⟫ = β}` contains no vertex. -/
theorem mem_complement_parallelArrangement_iff :
    β ∈ complement (parallelArrangement P u) ↔ ∀ v ∈ P.extremePoints ℝ, ⟪u, v⟫ ≠ β :=
  ⟨fun h v hv h1 => h ⟨v, hv⟩ (sub_eq_zero.2 h1), fun h v h1 => h v v.2 (sub_eq_zero.1 h1)⟩

/-- **Translation of a hyperplane** (compare Lemma 2.8 of arXiv:2304.14239): let the hyperplane
`{x | ⟪u, x⟫ = β}` contain no vertex of `P`. The hyperplanes `{x | ⟪u, x⟫ = β'}`, for `β'` in the
connected component of `β` in the complement of the parallel arrangement, have equivalent sections
with `P`; in particular they intersect the same edges of `P`. The normal fans of these sections
agree, see `TopComb.PolytopeSections.normalFan_section_eq`. -/
theorem equivalentSections_connectedComponentIn_parallel [FiniteDimensional ℝ E]
    (hP : IsPolytope P) (hβ : β ∈ complement (parallelArrangement P u)) :
    EquivalentSections P ((fun β' => (innerₗ E u, β')) ''
      connectedComponentIn (complement (parallelArrangement P u)) β) := by
  rw [connectedComponentIn_complement hβ]
  refine equivalentSections_of_sameVertexSigns hP ?_
  rintro _ ⟨β₁, h₁, rfl⟩ _ ⟨β₂, h₂, rfl⟩
  exact Or.inl (h₂.trans h₁.symm)

/-! ### The cocircuit arrangement -/

section Cocircuit

variable [FiniteDimensional ℝ E]

private theorem chirotope_coordEquiv (t : E) (s : Fin (finrank ℝ E) → P.extremePoints ℝ) :
    chirotope (fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t)) s =
      SignType.sign (shiftedDet (fun i => (s i : E)) t) := by
  rw [shiftedDet_apply]
  rfl

/-- **The oriented matroid of the translated vertices** (compare Lemma 3.1 (i) of arXiv:2304.14239):
if `t` and `t'` lie in the same cell of the cocircuit arrangement, then for all vertices
`v₁, …, v_d` of `P` the determinants `det(v₁ + t, …, v_d + t)` and `det(v₁ + t', …, v_d + t')` have
the same sign. -/
theorem sign_shiftedDet_eq
    (h : signVector (cocircuitArrangement P) t = signVector (cocircuitArrangement P) t')
    (s : Fin (finrank ℝ E) → P.extremePoints ℝ) :
    SignType.sign (shiftedDet (fun i => (s i : E)) t) =
      SignType.sign (shiftedDet (fun i => (s i : E)) t') := by
  rw [← chirotope_coordEquiv, ← chirotope_coordEquiv]
  refine congrFun (chirotope_eq_of_enumSubset fun s => ?_) s
  rw [chirotope_coordEquiv, chirotope_coordEquiv]
  by_cases hs : AffineIndependent ℝ fun i => enumVertex s i
  · exact congrFun h ⟨s, hs⟩
  · rw [shiftedDet_eq_zero_of_not_affineIndependent hs,
      shiftedDet_eq_zero_of_not_affineIndependent hs]

/-- Every linear functional is the inner product with a vector. -/
theorem exists_innerₗ_eq (l : E →ₗ[ℝ] ℝ) : ∃ u, innerₗ E u = l := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap l), ?_⟩
  ext x
  simp

omit [FiniteDimensional ℝ E] in
theorem affineSpan_extremePoints_eq_top (hP : IsPolytope P) (hd : affineSpan ℝ P = ⊤) :
    affineSpan ℝ (P.extremePoints ℝ) = ⊤ := by
  rw [← hd]
  conv_rhs => rw [hP.convexHull_extremePoints, affineSpan_convexHull]

private theorem isCovector_iff {σ : P.extremePoints ℝ → SignType} :
    IsCovector (fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t)) σ ↔
      ∃ u, vertexSigns P (innerₗ E u) (-⟪u, t⟫) = σ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨u, hu⟩ := exists_innerₗ_eq (f ∘ₗ (coordEquiv E).toLinearMap)
    refine ⟨u, funext fun v => ?_⟩
    rw [vertexSigns_inner_neg, ← hf v, real_inner_comm, ← innerₗ_apply_apply, hu]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨innerₗ E u ∘ₗ (coordEquiv E).symm.toLinearMap, fun v => ?_⟩
    rw [vertexSigns_inner_neg, real_inner_comm]
    simp

/-- **Corresponding cells of the central arrangements** (compare Lemma 3.1 (i) of arXiv:2304.14239):
let the affine hull of `P` be the whole space. If `t` and `t'` lie in the same cell of the cocircuit
arrangement, then the central arrangements of `P + t` and `P + t'` have the same sign vectors: the
signs of `⟪v + t, u⟫` for the vertices `v` of `P` are the signs of `⟪v + t', u'⟫` for a vector
`u'`, and conversely. -/
theorem range_vertexSigns_eq (hP : IsPolytope P) (hd : affineSpan ℝ P = ⊤)
    (h : signVector (cocircuitArrangement P) t = signVector (cocircuitArrangement P) t') :
    range (fun u => vertexSigns P (innerₗ E u) (-⟪u, t⟫)) =
      range fun u => vertexSigns P (innerₗ E u) (-⟪u, t'⟫) := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hspan (t : E) : Submodule.span ℝ
      (range fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t)) = ⊤ := by
    have h1 : range (fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t)) =
        coordEquiv E '' range fun v : P.extremePoints ℝ => (v : E) + t := by
      rw [← range_comp]
      rfl
    have h2 : Submodule.span ℝ (range fun v : P.extremePoints ℝ => (v : E) + t) = ⊤ := by
      rw [eq_top_iff]
      have h3 : affineSpan ℝ (P.extremePoints ℝ) ≤ ((Submodule.span ℝ (range fun v :
          P.extremePoints ℝ => (v : E) + t)).toAffineSubspace).comap
            (LinearMap.id.toAffineMap + AffineMap.const ℝ E t) := by
        rw [affineSpan_le]
        exact fun v hv => Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      rw [affineSpan_extremePoints_eq_top hP hd] at h3
      intro x _
      have h4 := h3 (AffineSubspace.mem_top ℝ E (x - t))
      simpa using h4
    rw [h1]
    exact (Submodule.map_span (coordEquiv E).toLinearMap _).symm.trans (by
      rw [h2, Submodule.map_top, LinearEquiv.range])
  have key {t t' : E}
      (h : signVector (cocircuitArrangement P) t = signVector (cocircuitArrangement P) t') :
      range (fun u => vertexSigns P (innerₗ E u) (-⟪u, t⟫)) ⊆
        range fun u => vertexSigns P (innerₗ E u) (-⟪u, t'⟫) := by
    rintro σ hσ
    have h1 : chirotope (fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t)) =
        chirotope fun v : P.extremePoints ℝ => coordEquiv E ((v : E) + t') := funext fun s => by
      rw [chirotope_coordEquiv, chirotope_coordEquiv, sign_shiftedDet_eq h]
    exact isCovector_iff.1 (IsCovector.of_chirotope_eq (hspan t) h1 (isCovector_iff.2 hσ))
  exact Subset.antisymm (key h) (key h.symm)

end Cocircuit

/-- **Hyperplanes through the origin and translates of `P`** (compare Lemma 3.1 (ii) of
arXiv:2304.14239): if the cells of `u` in the central arrangement of `P + t` and of `u'` in the
central arrangement of `P + t'` have the same signs, then for each face `G` of `P`, in particular
for each edge, the translate `G + t` meets the hyperplane orthogonal to `u` if and only if the
translate `G + t'` meets the hyperplane orthogonal to `u'`. -/
theorem nonempty_vadd_inter_iff [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (h : ∀ v ∈ P.extremePoints ℝ, SignType.sign ⟪v + t, u⟫ = SignType.sign ⟪v + t', u'⟫)
    {G : Set E} (hG : IsFace P G) :
    ((t +ᵥ G) ∩ {x | ⟪u, x⟫ = 0}).Nonempty ↔ ((t' +ᵥ G) ∩ {x | ⟪u', x⟫ = 0}).Nonempty := by
  have key (t u : E) : ((t +ᵥ G) ∩ {x | ⟪u, x⟫ = 0}).Nonempty ↔
      (G ∩ {x | innerₗ E u x = -⟪u, t⟫}).Nonempty := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h0⟩
      have h0 : ⟪u, t + x⟫ = 0 := h0
      refine ⟨x, hx, ?_⟩
      rw [inner_add_right] at h0
      exact eq_neg_of_add_eq_zero_right h0
    · rintro ⟨x, hx, h0⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      have h0 : ⟪u, x⟫ = -⟪u, t⟫ := h0
      change ⟪u, t + x⟫ = 0
      rw [inner_add_right, h0, add_neg_cancel]
  rw [key, key]
  refine SameVertexSigns.nonempty_inter_iff hP (Or.inl (funext fun v => ?_)) hG
  rw [vertexSigns_inner_neg, vertexSigns_inner_neg, h v v.2]

/-! ### The sweep arrangement -/

/-- **The order of the vertices** (compare Lemma 3.7 of arXiv:2304.14239): let `u` lie on no
hyperplane of the sweep arrangement of `P`. There is an order `v₁, …, vₙ` of the vertices of `P`
such that `⟪u', v₁⟫ < ⋯ < ⟪u', vₙ⟫` for all `u'` in the region of `u`. -/
theorem exists_equiv_strictMono [FiniteDimensional ℝ E] (hP : (P.extremePoints ℝ).Finite)
    (hu : u ∈ complement (sweepArrangement P)) :
    ∃ e : Fin (P.extremePoints ℝ).ncard ≃ P.extremePoints ℝ,
      ∀ u' ∈ connectedComponentIn (complement (sweepArrangement P)) u,
        StrictMono fun i => ⟪u', (e i : E)⟫ := by
  have := hP.fintype
  let _ : LinearOrder (P.extremePoints ℝ) :=
    LinearOrder.lift' _ (mem_complement_sweepArrangement_iff.1 hu)
  have hc : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e := Fintype.orderIsoFinOfCardEq (P.extremePoints ℝ) hc
  refine ⟨e.toEquiv, fun u' hu' i j hij => ?_⟩
  rw [connectedComponentIn_complement hu] at hu'
  exact (signVector_sweepArrangement_eq_iff.1 hu' _ _).2 (e.strictMono hij)

/-- The number of the vertices of `P` at which the functional `⟪u, ·⟫` is smaller than `β`. -/
noncomputable def numBelow (P : Set E) (u : E) (β : ℝ) : ℕ :=
  {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ < β}.ncard

/-- The number of the vertices of `P` at which the functional `⟪u, ·⟫` is at most `β`. -/
noncomputable def numAtMost (P : Set E) (u : E) (β : ℝ) : ℕ :=
  {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ ≤ β}.ncard

private theorem subset_or_subset {ι : Type*} {g g' : ι → ℝ} (h : ∀ v w, g v < g w ↔ g' v < g' w)
    (β β' : ℝ) : ({v | g v < β} ⊆ {v | g' v < β'} ∧ {v | g v ≤ β} ⊆ {v | g' v ≤ β'}) ∨
      ({v | g' v < β'} ⊆ {v | g v < β} ∧ {v | g' v ≤ β'} ⊆ {v | g v ≤ β}) := by
  by_contra hcon
  simp only [not_or, not_and_or, not_subset, mem_ofPred_eq, not_lt, not_le] at hcon
  obtain ⟨⟨v, h1, h2⟩ | ⟨v, h1, h2⟩, ⟨w, h3, h4⟩ | ⟨w, h3, h4⟩⟩ := hcon
  · exact lt_asymm ((h v w).1 (h1.trans_le h4)) (h3.trans_le h2)
  · exact (h3.trans h2).not_gt ((h v w).1 (h1.trans h4))
  · exact (h1.trans h4).not_gt ((h w v).2 (h3.trans h2))
  · exact lt_asymm ((h v w).1 (h1.trans_lt h4)) (h3.trans_lt h2)

/-- **The position determines the signs of the vertices.** Let `u` and `u'` lie in the same cell of
the sweep arrangement. If the sum of `numBelow` and `numAtMost` is the same for `(u, β)` and
`(u', β')`, then the hyperplanes `{x | ⟪u, x⟫ = β}` and `{x | ⟪u', x⟫ = β'}` give the vertices of
`P` the same signs. -/
theorem vertexSigns_eq_of_numBelow_add_numAtMost_eq (hP : (P.extremePoints ℝ).Finite)
    (h : signVector (sweepArrangement P) u = signVector (sweepArrangement P) u')
    (h' : numBelow P u β + numAtMost P u β = numBelow P u' β' + numAtMost P u' β') :
    vertexSigns P (innerₗ E u) β = vertexSigns P (innerₗ E u') β' := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  have key : {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ < β} =
        {v : P.extremePoints ℝ | ⟪u', (v : E)⟫ < β'} ∧
      {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ ≤ β} =
        {v : P.extremePoints ℝ | ⟪u', (v : E)⟫ ≤ β'} := by
    unfold numBelow numAtMost at h'
    rcases subset_or_subset (signVector_sweepArrangement_eq_iff.1 h) β β' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := ncard_le_ncard h1 (toFinite _)
      have h4 := ncard_le_ncard h2 (toFinite _)
      exact ⟨eq_of_subset_of_ncard_le h1 (by omega) (toFinite _),
        eq_of_subset_of_ncard_le h2 (by omega) (toFinite _)⟩
    · have h3 := ncard_le_ncard h1 (toFinite _)
      have h4 := ncard_le_ncard h2 (toFinite _)
      exact ⟨(eq_of_subset_of_ncard_le h1 (by omega) (toFinite _)).symm,
        (eq_of_subset_of_ncard_le h2 (by omega) (toFinite _)).symm⟩
  funext v
  have h1 : ⟪u, (v : E)⟫ < β ↔ ⟪u', (v : E)⟫ < β' := Set.ext_iff.1 key.1 v
  have h2 : ⟪u, (v : E)⟫ ≤ β ↔ ⟪u', (v : E)⟫ ≤ β' := Set.ext_iff.1 key.2 v
  rcases lt_trichotomy ⟪u, (v : E)⟫ β with h3 | h3 | h3
  · rw [vertexSigns_eq_neg_one_iff.2 h3, vertexSigns_eq_neg_one_iff.2 (h1.1 h3)]
  · rw [vertexSigns_eq_zero_iff.2 h3, vertexSigns_eq_zero_iff.2
      (le_antisymm (h2.1 h3.le) (not_lt.1 fun h4 => h3.not_lt (h1.2 h4)))]
  · rw [vertexSigns_eq_one_iff.2 h3,
      vertexSigns_eq_one_iff.2 (not_le.1 fun h4 => h3.not_ge (h2.2 h4))]

theorem numBelow_eq_of_vertexSigns_eq
    (h : vertexSigns P (innerₗ E u) β = vertexSigns P (innerₗ E u') β') :
    numBelow P u β = numBelow P u' β' := by
  have h1 (u : E) (β : ℝ) : {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ < β} =
      {v : P.extremePoints ℝ | vertexSigns P (innerₗ E u) β v = -1} := by
    ext v
    exact (vertexSigns_eq_neg_one_iff (l := innerₗ E u)).symm
  rw [numBelow, numBelow, h1, h1, h]

theorem numAtMost_eq_of_vertexSigns_eq
    (h : vertexSigns P (innerₗ E u) β = vertexSigns P (innerₗ E u') β') :
    numAtMost P u β = numAtMost P u' β' := by
  have h1 (u : E) (β : ℝ) : {v : P.extremePoints ℝ | ⟪u, (v : E)⟫ ≤ β} =
      {v : P.extremePoints ℝ | vertexSigns P (innerₗ E u) β v ≠ 1} := by
    ext v
    rw [mem_ofPred_eq, mem_ofPred_eq, ne_eq, vertexSigns_eq_one_iff, not_lt]
    rfl
  rw [numAtMost, numAtMost, h1, h1, h]

/-- **Corresponding cells of the parallel arrangements**: if `u` and `u'` lie in the same cell of
the sweep arrangement, then for each `β` there is a number `β'` such that `{x | ⟪u, x⟫ = β}` and
`{x | ⟪u', x⟫ = β'}` give the vertices of `P` the same signs. -/
theorem exists_vertexSigns_eq (hP : (P.extremePoints ℝ).Finite)
    (h : signVector (sweepArrangement P) u = signVector (sweepArrangement P) u') (β : ℝ) :
    ∃ β', vertexSigns P (innerₗ E u) β = vertexSigns P (innerₗ E u') β' := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  have h1 := signVector_sweepArrangement_eq_iff.1 h
  by_cases h0 : ∃ v : P.extremePoints ℝ, ⟪u, (v : E)⟫ = β
  · obtain ⟨v, rfl⟩ := h0
    refine ⟨⟪u', (v : E)⟫, funext fun w => ?_⟩
    rcases lt_trichotomy ⟪u, (w : E)⟫ ⟪u, (v : E)⟫ with h2 | h2 | h2
    · rw [vertexSigns_eq_neg_one_iff.2 h2, vertexSigns_eq_neg_one_iff.2 ((h1 _ _).1 h2)]
    · rw [vertexSigns_eq_zero_iff.2 h2, vertexSigns_eq_zero_iff.2 (le_antisymm
        (not_lt.1 fun h3 => ((h1 _ _).2 h3).ne' h2) (not_lt.1 fun h3 => ((h1 _ _).2 h3).ne h2))]
    · rw [vertexSigns_eq_one_iff.2 h2, vertexSigns_eq_one_iff.2 ((h1 _ _).1 h2)]
  · push Not at h0
    obtain ⟨β', h2, h3⟩ := Set.Finite.exists_between'
      (s := (fun v : P.extremePoints ℝ => ⟪u', (v : E)⟫) '' {v | ⟪u, (v : E)⟫ < β})
      (t := (fun v : P.extremePoints ℝ => ⟪u', (v : E)⟫) '' {v | β < ⟪u, (v : E)⟫})
      (toFinite _) (toFinite _) (by
        rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
        exact (h1 v w).1 (lt_trans hv hw))
    refine ⟨β', funext fun w => ?_⟩
    rcases (h0 w).lt_or_gt with h4 | h4
    · rw [vertexSigns_eq_neg_one_iff.2 h4, vertexSigns_eq_neg_one_iff.2 (h2 _ ⟨w, h4, rfl⟩)]
    · rw [vertexSigns_eq_one_iff.2 h4, vertexSigns_eq_one_iff.2 (h3 _ ⟨w, h4, rfl⟩)]

/-! ### Rotational slicing chambers -/

section Rotational

variable [FiniteDimensional ℝ E]

/-- The signs that describe the rotational slicing chamber of a pair `(t, u)`: the signs of `t` in
the cocircuit arrangement of `P`, and the signs of `⟪v + t, u⟫` for the vertices `v` of `P`. -/
noncomputable def rotationalSigns (P : Set E) (p : E × E) :
    (CocircuitIndex P → SignType) × (P.extremePoints ℝ → SignType) :=
  (signVector (cocircuitArrangement P) p.1, fun v => SignType.sign ⟪(v : E) + p.1, p.2⟫)

/-- **The rotational slicing chamber** of a pair `(t, u)`: the pairs `(t', u')` such that `t'` lies
in the cell of `t` in the cocircuit arrangement of `P`, and the cell of `u'` in the central
arrangement of `P + t'` has the same signs as the cell of `u` in the central arrangement of
`P + t`. -/
def rotationalChamber (P : Set E) (p : E × E) : Set (E × E) :=
  {q | rotationalSigns P q = rotationalSigns P p}

/-- The hyperplane `{x | ⟪u, x⟫ = -⟪u, t⟫}` of a pair `(t, u)`. Its translate by `t` is the
hyperplane through the origin orthogonal to `u`. -/
noncomputable def rotationalHyperplane (p : E × E) : (E →ₗ[ℝ] ℝ) × ℝ :=
  (innerₗ E p.2, -⟪p.2, p.1⟫)

theorem mem_rotationalChamber_iff {p q : E × E} : q ∈ rotationalChamber P p ↔
    signVector (cocircuitArrangement P) q.1 = signVector (cocircuitArrangement P) p.1 ∧
      ∀ v ∈ P.extremePoints ℝ, SignType.sign ⟪v + q.1, q.2⟫ = SignType.sign ⟪v + p.1, p.2⟫ := by
  rw [rotationalChamber, mem_ofPred_eq, rotationalSigns, rotationalSigns, Prod.mk_inj]
  exact and_congr_right fun _ => funext_iff.trans Subtype.forall

theorem self_mem_rotationalChamber (p : E × E) : p ∈ rotationalChamber P p := rfl

/-- The part of a rotational slicing chamber with first entry `t` is a cell of the central
arrangement of `P + t`. -/
theorem prodMk_mem_rotationalChamber_iff :
    (t, u') ∈ rotationalChamber P (t, u) ↔
      u' ∈ faceSet (centralArrangement P t) (signVector (centralArrangement P t) u) := by
  refine mem_rotationalChamber_iff.trans
    (Iff.trans ?_ signVector_centralArrangement_eq_iff.symm)
  refine (and_iff_right rfl).trans (Iff.trans ?_ (funext_iff.trans Subtype.forall).symm)
  simp only [vertexSigns_inner_neg]

/-- **All points of a cell of the cocircuit arrangement contribute to each chamber over it**
(compare Lemma 3.1 of arXiv:2304.14239): if the affine hull of `P` is the whole space, then the
first entries of the pairs in the rotational slicing chamber of `(t, u)` are all points of the cell
of `t` in the cocircuit arrangement. -/
theorem image_fst_rotationalChamber (hP : IsPolytope P) (hd : affineSpan ℝ P = ⊤) (p : E × E) :
    Prod.fst '' rotationalChamber P p =
      faceSet (cocircuitArrangement P) (signVector (cocircuitArrangement P) p.1) := by
  refine Subset.antisymm ?_ fun t' ht' => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_rotationalChamber_iff.1 hq).1
  · have h1 : vertexSigns P (innerₗ E p.2) (-⟪p.2, p.1⟫) ∈
        range fun u => vertexSigns P (innerₗ E u) (-⟪u, p.1⟫) := ⟨p.2, rfl⟩
    rw [range_vertexSigns_eq hP hd (Eq.symm ht')] at h1
    obtain ⟨u', hu'⟩ := h1
    refine ⟨(t', u'), mem_rotationalChamber_iff.2 ⟨ht', fun v hv => ?_⟩, rfl⟩
    have h2 := congrFun hu' ⟨v, hv⟩
    simpa only [vertexSigns_inner_neg] using h2

/-- The hyperplanes of the pairs in a rotational slicing chamber give the vertices of `P` the same
signs. -/
theorem vertexSigns_eq_of_mem_rotationalChamber {p q : E × E} (h : q ∈ rotationalChamber P p) :
    vertexSigns P (rotationalHyperplane q).1 (rotationalHyperplane q).2 =
      vertexSigns P (rotationalHyperplane p).1 (rotationalHyperplane p).2 := by
  funext v
  simp only [rotationalHyperplane, vertexSigns_inner_neg]
  exact (mem_rotationalChamber_iff.1 h).2 v v.2

/-- **Sections in a rotational slicing chamber** (Theorem 1.1 (i) of arXiv:2304.14239 for the first
decomposition, one direction): hyperplanes in the same rotational slicing chamber give the vertices
of `P` the same signs. They meet the same faces of `P`, in particular the same edges, the sections
are combinatorially equivalent, and there is one common triangulation of the sections. -/
theorem equivalentSections_rotationalChamber (hP : IsPolytope P) (p : E × E) :
    EquivalentSections P (rotationalHyperplane '' rotationalChamber P p) := by
  refine equivalentSections_of_sameVertexSigns hP ?_
  rintro _ ⟨q₁, h₁, rfl⟩ _ ⟨q₂, h₂, rfl⟩
  exact Or.inl ((vertexSigns_eq_of_mem_rotationalChamber h₂).trans
    (vertexSigns_eq_of_mem_rotationalChamber h₁).symm)

omit [FiniteDimensional ℝ E] in
/-- Each hyperplane is the hyperplane of a pair `(t, u)`. -/
theorem exists_rotationalHyperplane_eq (hu : u ≠ 0) (β : ℝ) :
    ∃ t, rotationalHyperplane (t, u) = (innerₗ E u, β) := by
  refine ⟨(-β / ⟪u, u⟫) • u, Prod.ext rfl ?_⟩
  change -⟪u, (-β / ⟪u, u⟫) • u⟫ = β
  rw [inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 hu), neg_neg]

/-- **Hyperplanes without vertices and open chambers**: each hyperplane `{x | ⟪u, x⟫ = β}`, `u ≠ 0`,
that contains no vertex of `P` is the hyperplane of a pair `(t, u)` such that `t` lies in an open
region of the cocircuit arrangement of `P` and `u` lies in an open chamber of the central
arrangement of `P + t`. -/
theorem exists_rotational_of_forall_ne (hP : (P.extremePoints ℝ).Finite) (hu : u ≠ 0)
    (hβ : ∀ v ∈ P.extremePoints ℝ, ⟪u, v⟫ ≠ β) :
    ∃ t ∈ complement (cocircuitArrangement P), u ∈ complement (centralArrangement P t) ∧
      rotationalHyperplane (t, u) = (innerₗ E u, β) := by
  classical
  have hfin : Finite (P.extremePoints ℝ) := hP
  have := Fintype.ofFinite (CocircuitIndex P)
  obtain ⟨t₀, ht₀⟩ := exists_rotationalHyperplane_eq hu β
  have ht₀ : -⟪u, t₀⟫ = β := congrArg Prod.snd ht₀
  let A : AffineSubspace ℝ E := AffineSubspace.mk' t₀ (LinearMap.ker (innerₗ E u))
  have hA {t : E} : t ∈ A ↔ -⟪u, t⟫ = β := by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, innerₗ_apply_apply,
      inner_sub_right, sub_eq_zero, ← ht₀, neg_inj]
  have hpos : 0 < finrank ℝ E := finrank_pos_iff_exists_ne_zero.2 ⟨u, hu⟩
  obtain ⟨t, htA, ht⟩ := exists_mem_forall_ne_zero (f := cocircuitArrangement P) (E := A)
    (x := t₀) (hA.2 ht₀) Finset.univ (fun s _ hs => by
      rw [hyperplane_cocircuitArrangement] at hs
      have h1 : finrank ℝ (LinearMap.ker (innerₗ E u)) + 1 = finrank ℝ E := by
        have h2 := (innerₗ E u).finrank_range_add_finrank_ker
        have h3 : LinearMap.range (innerₗ E u) = ⊤ :=
          LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => hu (by
            have h4 := congrArg (fun l : E →ₗ[ℝ] ℝ => l u) h0
            exact inner_self_eq_zero.1 h4))
        rw [h3, finrank_top, finrank_self] at h2
        omega
      have h2 : finrank ℝ (vectorSpan ℝ (range fun i => -enumVertex s.1 i)) ≤
          finrank ℝ (LinearMap.ker (innerₗ E u)) :=
        finrank_vectorSpan_range_le ℝ _ (by rw [Fintype.card_fin, h1])
      have h3 : A = affineSpan ℝ (range fun i => -enumVertex s.1 i) := by
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨t₀, hA.2 ht₀⟩ hs
        have h4 := AffineSubspace.direction_le hs
        rw [direction_affineSpan, AffineSubspace.direction_mk'] at h4 ⊢
        exact Submodule.eq_of_le_of_finrank_le h4 h2
      have h4 : -enumVertex s.1 ⟨0, hpos⟩ ∈ A :=
        h3 ▸ subset_affineSpan ℝ _ (mem_range_self (⟨0, hpos⟩ : Fin (finrank ℝ E)))
      rw [hA, inner_neg_right, neg_neg] at h4
      exact hβ _ (Subtype.prop _) h4)
  have htA := hA.1 htA
  refine ⟨t, fun s => (ht s (Finset.mem_univ s)).1, fun v h0 => ?_, Prod.ext rfl htA⟩
  rw [centralArrangement_apply, inner_add_left, real_inner_comm, real_inner_comm u] at h0
  exact hβ v v.1.2 (by rw [← htA]; exact eq_neg_of_add_eq_zero_left h0)

end Rotational

/-! ### Translational slicing chambers -/

/-- The data that describe the translational slicing chamber of a pair `(u, β)`: the signs of `u` in
the sweep arrangement of `P`, and the position of `β` among the values of `⟪u, ·⟫` at the
vertices. -/
noncomputable def translationalSigns (P : Set E) (p : E × ℝ) :
    ({s : Finset (P.extremePoints ℝ) // s.card = 2} → SignType) × ℕ × ℕ :=
  (signVector (sweepArrangement P) p.1, numBelow P p.1 p.2, numAtMost P p.1 p.2)

/-- **The translational slicing chamber** of a pair `(u, β)`: the pairs `(u', β')` such that `u'`
lies in the cell of `u` in the sweep arrangement of `P`, and `β'` has the same position among the
values of `⟪u', ·⟫` at the vertices as `β` among those of `⟪u, ·⟫`. -/
def translationalChamber (P : Set E) (p : E × ℝ) : Set (E × ℝ) :=
  {q | translationalSigns P q = translationalSigns P p}

/-- The hyperplane `{x | ⟪u, x⟫ = β}` of a pair `(u, β)`. -/
noncomputable def translationalHyperplane (p : E × ℝ) : (E →ₗ[ℝ] ℝ) × ℝ := (innerₗ E p.1, p.2)

theorem self_mem_translationalChamber (p : E × ℝ) : p ∈ translationalChamber P p := rfl

/-- Two pairs lie in the same translational slicing chamber if and only if the directions lie in the
same cell of the sweep arrangement and the hyperplanes give the vertices the same signs. -/
theorem mem_translationalChamber_iff (hP : (P.extremePoints ℝ).Finite) {p q : E × ℝ} :
    q ∈ translationalChamber P p ↔
      signVector (sweepArrangement P) q.1 = signVector (sweepArrangement P) p.1 ∧
        vertexSigns P (innerₗ E q.1) q.2 = vertexSigns P (innerₗ E p.1) p.2 := by
  simp only [translationalChamber, mem_ofPred_eq, translationalSigns, Prod.mk_inj]
  refine and_congr_right fun h => ⟨fun h1 => ?_, fun h1 =>
    ⟨numBelow_eq_of_vertexSigns_eq h1, numAtMost_eq_of_vertexSigns_eq h1⟩⟩
  exact vertexSigns_eq_of_numBelow_add_numAtMost_eq hP h (by rw [h1.1, h1.2])

/-- The part of a translational slicing chamber with first entry `u` is a cell of the parallel
arrangement of `u`. -/
theorem prodMk_mem_translationalChamber_iff (hP : (P.extremePoints ℝ).Finite) :
    (u, β') ∈ translationalChamber P (u, β) ↔
      β' ∈ faceSet (parallelArrangement P u) (signVector (parallelArrangement P u) β) := by
  rw [mem_translationalChamber_iff hP]
  exact and_iff_right rfl

/-- **All directions in a cell of the sweep arrangement contribute to each chamber over it**: the
first entries of the pairs in the translational slicing chamber of `(u, β)` are all points of the
cell of `u` in the sweep arrangement. -/
theorem image_fst_translationalChamber (hP : (P.extremePoints ℝ).Finite) (p : E × ℝ) :
    Prod.fst '' translationalChamber P p =
      faceSet (sweepArrangement P) (signVector (sweepArrangement P) p.1) := by
  refine Subset.antisymm ?_ fun u' hu' => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ((mem_translationalChamber_iff hP).1 hq).1
  · obtain ⟨β', hβ'⟩ := exists_vertexSigns_eq hP (Eq.symm hu') p.2
    exact ⟨(u', β'), (mem_translationalChamber_iff hP).2 ⟨hu', hβ'.symm⟩, rfl⟩

/-- **Sections in a translational slicing chamber** (Theorem 1.1 (i) of arXiv:2304.14239 for the
second decomposition, one direction): hyperplanes in the same translational slicing chamber give the
vertices of `P` the same signs. They meet the same faces of `P`, in particular the same edges, the
sections are combinatorially equivalent, and there is one common triangulation of the sections. -/
theorem equivalentSections_translationalChamber [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (p : E × ℝ) : EquivalentSections P (translationalHyperplane '' translationalChamber P p) := by
  refine equivalentSections_of_sameVertexSigns hP ?_
  rintro _ ⟨q₁, h₁, rfl⟩ _ ⟨q₂, h₂, rfl⟩
  exact Or.inl (((mem_translationalChamber_iff hP.extremePoints_finite).1 h₂).2.trans
    ((mem_translationalChamber_iff hP.extremePoints_finite).1 h₁).2.symm)

end TopComb.PolytopeSections
