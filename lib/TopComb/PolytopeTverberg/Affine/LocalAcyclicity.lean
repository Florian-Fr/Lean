module

public import TopComb.HomologicalConnectivity.Basic
public import TopComb.HomologicalConnectivity.CechCohomology
public import TopComb.HomologicalConnectivity.ConvexTriangulations
public import TopComb.PolytopeTverberg.Affine.BadVertexTriangulations

/-!
# Local acyclicity of the deleted join

Let `T` be a bad-vertex triangulation, with the set `B` of bad points, of the join of a face family
`𝓕` (`IsBadVertexTriangulation`), and let `D` be the deleted join. For a join `G` of members of `𝓕`
let `goodComplex T B G` be the complex of the faces of `T` in `G` without bad vertices.

* `TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex`: it triangulates `D ∩ G`;
  `IsBadVertexTriangulation.space_goodComplex_univ`: the faces of `T` without bad vertices
  triangulate `D`;
* `TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex`: **local
  acyclicity** (Lemma 6.2 of arXiv:2609.12483): `H̃_j(D ∩ G) = 0` for `j ≤ m(G) - 1`, stated for
  the simplicial homology of the triangulation with coefficients in any commutative ring;
* `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin`: **the deleted join of a polytope
  of dimension `N` has the Čech cohomology of a point in the degrees below `N`** (Lemma 3.2 of
  arXiv:2609.12483, polytopal case).

The proof replaces the general position argument of the paper by an algebraic lemma. The complex of
the faces of `T` in `G` triangulates a ball of dimension `k = dim G`, so the reduced homology of the
link of a face with `c` vertices vanishes in the degrees below `k - c`. Faces with only bad vertices
have at most `k - m(G)` vertices. Under these conditions the removal of the bad vertices, one after
the other, preserves the vanishing of the reduced homology in the degrees below `m(G)`
(`TopComb.IsAcyclicBelow.of_links_of_card_le`).

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 6.
-/

@[expose] public section

open CategoryTheory Set Convex Module TopComb.Polytopes TopComb.Polytope.Triangulation TauCeti
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb.PolytopeTverberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {𝓕 : Set (Set E)} {T : Geometry.SimplicialComplex ℝ (JoinSpace ι E)}
  {B : Set (JoinSpace ι E)}

/-- **The good complex of `G`**: the faces of `T` in `G` that have no vertices in the set `B` of bad
points. -/
noncomputable def goodComplex (T : Geometry.SimplicialComplex ℝ (JoinSpace ι E))
    (B G : Set (JoinSpace ι E)) :
    Geometry.SimplicialComplex ℝ (JoinSpace ι E) := restrict T (G \ B)

omit [DecidableEq ι] in
theorem mem_faces_goodComplex {G : Set (JoinSpace ι E)} {s : Finset (JoinSpace ι E)} :
    s ∈ (goodComplex T B G).faces ↔
      s ∈ T.faces ∧ (s : Set (JoinSpace ι E)) ⊆ G ∧ Disjoint (s : Set (JoinSpace ι E)) B := by
  rw [goodComplex, mem_restrict, subset_sdiff]

omit [DecidableEq ι] in
/-- The faces of `T` in `G ∩ H` without bad vertices are the common faces of the good complexes of
`G` and `H`. -/
theorem goodComplex_inter (G H : Set (JoinSpace ι E)) :
    (goodComplex T B (G ∩ H)).toPreAbstractSimplicialComplex =
      (goodComplex T B G).toPreAbstractSimplicialComplex ⊓
        (goodComplex T B H).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun s => ?_
  change s ∈ (goodComplex T B (G ∩ H)).faces ↔
    s ∈ (goodComplex T B G).faces ∧ s ∈ (goodComplex T B H).faces
  simp only [mem_faces_goodComplex, subset_inter_iff]
  tauto

namespace IsBadVertexTriangulation

omit [DecidableEq ι] in
theorem finite_goodComplex (hT : T.faces.Finite) (G : Set (JoinSpace ι E)) :
    (goodComplex T B G).faces.Finite := finite_restrict hT _

/-- **The space of the triangulation** is the union of the joins of members of `𝓕`; for the faces of
a polytope `P` it is `P^{*r}`. -/
theorem space_eq (hT : IsBadVertexTriangulation 𝓕 T B) (h𝓕 : IsFaceFamily 𝓕) :
    T.space = ⋃₀ joinFaces ι 𝓕 := by
  ext x
  rw [T.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨G, hG, hsG⟩ := hT.exists_subset s hs
    exact ⟨G, hG, convexHull_min hsG (h𝓕.joinFaces.convex hG) hx⟩
  · rintro ⟨G, hG, hx⟩
    rw [← hT.space_restrict G hG] at hx
    obtain ⟨s, hs, hxs⟩ := (restrict T G).mem_space_iff.1 hx
    exact ⟨s, hs.1, hxs⟩

/-- **The faces of `T` in `G` without bad vertices triangulate `D ∩ G`.** -/
theorem space_goodComplex (hT : IsBadVertexTriangulation 𝓕 T B) (h𝓕 : IsFaceFamily 𝓕)
    {G : Set (JoinSpace ι E)} (hG : G ∈ joinFaces ι 𝓕) :
    (goodComplex T B G).space = deletedJoin ι 𝓕 ∩ G := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨h1, h2, h3⟩ := mem_faces_goodComplex.1 hs
    obtain ⟨H, hH, hsH⟩ := (hT.disjoint_iff s h1).1 h3
    exact ⟨⟨H, hH, convexHull_min hsH (h𝓕.deletedJoinFaces.convex hH) hx⟩,
      convexHull_min h2 (h𝓕.joinFaces.convex hG) hx⟩
  · rintro ⟨⟨H, hH, hxH⟩, hxG⟩
    have h1 : H ∩ G ∈ deletedJoinFaces ι 𝓕 := h𝓕.deletedJoinFaces.mem_of_isFace H hH _
      (h𝓕.joinFaces.isFace_inter H (deletedJoinFaces_subset 𝓕 hH) G hG)
    have h2 : x ∈ H ∩ G := ⟨hxH, hxG⟩
    rw [← hT.space_restrict _ (deletedJoinFaces_subset 𝓕 h1)] at h2
    obtain ⟨s, hs, hxs⟩ := (restrict T (H ∩ G)).mem_space_iff.1 h2
    exact ⟨s, mem_faces_goodComplex.2 ⟨hs.1, hs.2.trans inter_subset_right,
      (hT.disjoint_iff s hs.1).2 ⟨_, h1, hs.2⟩⟩, hxs⟩

/-- **The faces of `T` without bad vertices triangulate the deleted join** (property (1) in Lemma
6.1 of arXiv:2609.12483). -/
theorem space_goodComplex_univ (hT : IsBadVertexTriangulation 𝓕 T B) (h𝓕 : IsFaceFamily 𝓕) :
    (goodComplex T B univ).space = deletedJoin ι 𝓕 := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨h1, -, h3⟩ := mem_faces_goodComplex.1 hs
    obtain ⟨H, hH, hsH⟩ := (hT.disjoint_iff s h1).1 h3
    exact ⟨H, hH, convexHull_min hsH (h𝓕.deletedJoinFaces.convex hH) hx⟩
  · rintro ⟨H, hH, hxH⟩
    have h2 : x ∈ deletedJoin ι 𝓕 ∩ H := ⟨⟨H, hH, hxH⟩, hxH⟩
    rw [← hT.space_goodComplex h𝓕 (deletedJoinFaces_subset 𝓕 hH),
      Geometry.SimplicialComplex.mem_space_iff] at h2
    obtain ⟨s, hs, hxs⟩ := h2
    obtain ⟨h1, -, h3⟩ := mem_faces_goodComplex.1 hs
    exact ⟨s, mem_faces_goodComplex.2 ⟨h1, subset_univ _, h3⟩, hxs⟩

/-- **The number of bad vertices.** A face of `T` in `G` with only bad vertices has at most
`dim G - m(G)` vertices. -/
theorem card_add_projDim_le (hT : IsBadVertexTriangulation 𝓕 T B)
    (h𝓕 : IsFaceFamily 𝓕) {G : Set (JoinSpace ι E)} (hG : G ∈ joinFaces ι 𝓕) (hne : G.Nonempty)
    {s : Finset (JoinSpace ι E)} (hs : s ∈ T.faces) (hsG : (s : Set (JoinSpace ι E)) ⊆ G)
    (hsB : (s : Set (JoinSpace ι E)) ⊆ B) : s.card + projDim G ≤ affineDim G := by
  classical
  have hspace := hT.space_restrict G hG
  have hpure := isPure (finite_restrict hT.finite G)
    (hspace.symm ▸ h𝓕.joinFaces.convex hG : Convex ℝ (restrict T G).space)
    (k := affineDim G) (by rw [hspace, affineDim_def])
  obtain ⟨t, ht, hst, htc⟩ :=
    PreAbstractSimplicialComplex.isPure_iff.1 hpure s ⟨hs, hsG⟩
  have h1 := hT.projDim_add_one_le G hG hne t ht.1 ht.2 htc
  have h2 : ((t : Set (JoinSpace ι E)) \ B).ncard ≤ (t \ s).card := by
    rw [← ncard_coe_finset, Finset.coe_sdiff]
    exact ncard_le_ncard (sdiff_subset_sdiff_right hsB) (toFinite _)
  rw [Finset.card_sdiff_of_subset hst] at h2
  have h3 := Finset.card_le_card hst
  omega

omit [DecidableEq ι] in
/-- `m(G) ≤ dim G`. -/
theorem _root_.TopComb.PolytopeTverberg.projDim_le_affineDim [FiniteDimensional ℝ E]
    (G : Set (JoinSpace ι E)) : projDim G ≤ affineDim G := by
  have h := AffineMap.map_vectorSpan (joinProj ι E).toAffineMap (s := G)
  rw [LinearMap.coe_toAffineMap] at h
  rw [projDim, affineDim_def, affineDim_def, ← h]
  exact Submodule.finrank_map_le _ _

/-- **Local acyclicity** (Lemma 6.2 of arXiv:2609.12483): `H̃_j(D ∩ G) = 0` for `j ≤ m(G) - 1` and
every nonempty join `G` of members of `𝓕`. Here `D ∩ G` is triangulated by the faces of `T` in `G`
without bad vertices (`space_goodComplex`), the statement holds for coefficients in any commutative
ring, and the case `j = -1` says that `D ∩ G` is not empty. -/
theorem isAcyclicBelow_goodComplex {R : Type*} [CommRing R] [FiniteDimensional ℝ E]
    (hT : IsBadVertexTriangulation 𝓕 T B) (h𝓕 : IsFaceFamily 𝓕) {G : Set (JoinSpace ι E)}
    (hG : G ∈ joinFaces ι 𝓕) (hne : G.Nonempty) :
    IsAcyclicBelow R (goodComplex T B G).toPreAbstractSimplicialComplex (projDim G + 1) := by
  classical
  have hspace := hT.space_restrict G hG
  have hfin := finite_restrict hT.finite G
  have hvert : {v | ({v} : Finset (JoinSpace ι E)) ∈ T.faces}.Finite :=
    hT.finite.preimage Finset.singleton_injective.injOn
  let W : Finset (JoinSpace ι E) := hvert.toFinset.filter (· ∈ B)
  have hW : ∀ {v}, v ∈ W ↔ {v} ∈ T.faces ∧ v ∈ B := by simp [W]
  have hle := projDim_le_affineDim G
  have h1 : affineDim G + 1 - (affineDim G - projDim G) = projDim G + 1 := by omega
  rw [← h1]
  refine IsAcyclicBelow.of_links_of_card_le (K := (restrict T G).toPreAbstractSimplicialComplex)
    (W := W) (fun s => ?_) (fun s hs hsW => ?_) fun s hs _ => ?_
  · refine mem_faces_goodComplex.trans ?_
    rw [← and_assoc]
    refine and_congr_right fun hs => ?_
    rw [disjoint_left, Finset.disjoint_left]
    refine forall₂_congr fun v hv => not_congr ⟨fun h => hW.2 ⟨?_, h⟩, fun h => (hW.1 h).2⟩
    exact T.down_closed hs.1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  · have := hT.card_add_projDim_le h𝓕 hG hne hs.1 hs.2 fun v hv => (hW.1 (hsW hv)).2
    omega
  · exact isAcyclicBelow_link_of_convex_space hfin
      (hspace.symm ▸ h𝓕.joinFaces.convex hG) (hspace.symm ▸ hne)
      (by rw [hspace, affineDim_def]) hs

/-- **Acyclicity of the deleted join of a polytope** (Lemma 3.2 of arXiv:2609.12483, polytopal
case). Let `P` be a nonempty polytope of dimension `N`. The reduced homology of the deleted join `D`
of the face family of `P` vanishes in the degrees `j ≤ N - 1`. -/
theorem isAcyclicBelow_goodComplex_univ {R : Type*} [CommRing R] [FiniteDimensional ℝ E]
    [Nonempty ι] {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    (hT : IsBadVertexTriangulation {F | IsFace P F} T B) :
    IsAcyclicBelow R (goodComplex T B univ).toPreAbstractSimplicialComplex (affineDim P + 1) := by
  have h𝓕 := isFaceFamily_faces hP
  have hQ : joinPower ι P ∈ joinFaces ι {F | IsFace P F} :=
    ⟨fun _ => P, fun _ => isFace_self P, rfl⟩
  have h1 := hT.isAcyclicBelow_goodComplex (R := R) h𝓕 hQ
    (joinHull_nonempty_iff.2 ⟨Classical.arbitrary ι, hne⟩)
  rw [projDim_joinPower] at h1
  convert h1 using 2
  refine Geometry.SimplicialComplex.ext (Set.ext fun s => ?_)
  change s ∈ (goodComplex T B univ).faces ↔ s ∈ (goodComplex T B (joinPower ι P)).faces
  rw [mem_faces_goodComplex, mem_faces_goodComplex]
  refine and_congr_right fun hs => and_congr_left fun _ => iff_of_true (subset_univ _) ?_
  obtain ⟨G, hG, hsG⟩ := hT.exists_subset s hs
  rw [joinFaces_faces] at hG
  exact hsG.trans hG.subset

end IsBadVertexTriangulation

/-- **Local acyclicity for Čech cohomology** (Lemma 6.2 of arXiv:2609.12483): for a nonempty join
`G` of members of `𝓕` the intersection `D ∩ G` has the Čech cohomology of a point in the degrees
below `m(G)`, with coefficients in a field. -/
theorem isIso_pointCohomologyMap_deletedJoin_inter {k : Type} [Field k] {ι : Type} [Fintype ι]
    [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝓕 : Set (Set E)} (h𝓕 : IsFaceFamily 𝓕) {G : Set (JoinSpace ι E)} (hG : G ∈ joinFaces ι 𝓕)
    (hne : G.Nonempty) {n : ℕ} (hn : n < projDim G) :
    IsIso (Cech.pointCohomologyMap (deletedJoin ι 𝓕 ∩ G : Set (JoinSpace ι E))
      (Smith.fieldCoeff.{0, 0} k) n) := by
  obtain ⟨T, hT⟩ := exists_isBadVertexTriangulation (ι := ι) h𝓕
  exact isIso_pointCohomologyMap_of_space
    (IsBadVertexTriangulation.finite_goodComplex hT.finite G)
    (hT.isAcyclicBelow_goodComplex h𝓕 hG hne) (.setCongr (hT.space_goodComplex h𝓕 hG)) hn

/-- **Acyclicity of the deleted join** (Lemma 3.2 of arXiv:2609.12483, polytopal case): the deleted
join of a nonempty polytope `P` has the Čech cohomology of a point in the degrees below `dim P`,
with coefficients in a field. In particular the reduced cohomology in the degree `dim P - 1`
vanishes. -/
theorem isIso_pointCohomologyMap_deletedJoin {k : Type} [Field k] {ι : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) {n : ℕ}
    (hn : n < affineDim P) :
    IsIso (Cech.pointCohomologyMap (deletedJoin ι {F | IsFace P F})
      (Smith.fieldCoeff.{0, 0} k) n) := by
  obtain ⟨T, hT⟩ := exists_isBadVertexTriangulation (ι := ι) (isFaceFamily_faces hP)
  exact isIso_pointCohomologyMap_of_space
    (IsBadVertexTriangulation.finite_goodComplex hT.finite univ)
    (hT.isAcyclicBelow_goodComplex_univ hP hne)
    (.setCongr (hT.space_goodComplex_univ (isFaceFamily_faces hP))) hn

end TopComb.PolytopeTverberg
