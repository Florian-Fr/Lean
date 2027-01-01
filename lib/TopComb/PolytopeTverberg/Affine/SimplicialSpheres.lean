module

public import TopComb.HomologicalConnectivity.SphereTriangulations
public import TopComb.PolytopeTverberg.Affine.LocalAcyclicity
public import TopComb.PolytopeTverberg.Affine.SphericalJoins

/-!
# Deleted joins of simplicial spheres

Let `S` be a finite geometric simplicial complex with affinely independent vertices whose space is
homeomorphic to the sphere of dimension `N - 1`, `N ≥ 1`. For `r ≥ 3` the `r`-fold deleted join of
`S` has the cohomology of a point in the degrees below `N`:

* `TopComb.PolytopeTverberg.simplexFamily`: the face family of the simplices of `S`, with the empty
  set;
* `TopComb.PolytopeTverberg.isAcyclicBelow_goodComplex_of_sphere`: the reduced simplicial homology
  of the good complex of a bad-vertex triangulation of `S^{*r}` vanishes in the degrees below `N`;
* `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere`: **acyclicity of the
  deleted join** (Lemma 3.2 of arXiv:2609.12483 in the simplicial-ball case, where `S = ∂P` for a
  simplicial ball `P` of dimension `N`).

The complex `S` can be realized with affinely independent vertices, so this is no restriction. For
such a complex the number `m(G) + 1` of a face `G = Q₁ * ⋯ * Q_r` of `S^{*r}` is the number of
distinct vertices of `Q₁, …, Q_r`, as in the paper.

The proof is that of the paper, with a combinatorial argument in the place of the Alexander duality
theorem (`TopComb.isAcyclicBelow_of_free_facets_of_space`). A face of the triangulation with only
bad vertices has at most `c = (r - 1) N` vertices. If it has `c` vertices, it lies in `σ * ⋯ * σ`
for a facet `σ` of `S` and contains the bad apex of this join, and the opposite facet lies in no
other face with `c` vertices, all of them bad. For the last step the condition `r ≥ 3` is needed.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 6.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes TauCeti

namespace TopComb.PolytopeTverberg

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Geometry.SimplicialComplex ℝ E}

/-- **The face family of a geometric simplicial complex**: its simplices and the empty set. -/
def simplexFamily (S : Geometry.SimplicialComplex ℝ E) : Set (Set E) := insert ∅ (simplices S)

theorem mem_simplexFamily_iff {F : Set E} : F ∈ simplexFamily S ↔
    ∃ s : Finset E, (s = ∅ ∨ s ∈ S.faces) ∧ F = convexHull ℝ (s : Set E) := by
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, .inl rfl, by simp⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (by simp)
    · exact .inr ⟨s, hs, rfl⟩

theorem convexHull_mem_simplexFamily {s : Finset E} (hs : s ∈ S.faces) :
    convexHull ℝ (s : Set E) ∈ simplexFamily S := .inr ⟨s, hs, rfl⟩

theorem sUnion_simplexFamily : ⋃₀ simplexFamily S = S.space := by
  rw [simplexFamily, sUnion_insert, empty_union, sUnion_simplices]

theorem isFaceFamily_simplexFamily [FiniteDimensional ℝ E] (hS : S.faces.Finite) :
    IsFaceFamily (simplexFamily S) :=
  isFaceFamily_insert_cells (Γ := GeometricPolyhedralComplex.ofSimplicialComplex S)
    ((hS.image fun s : Finset E => convexHull ℝ (s : Set E)).subset
      fun _ ⟨s, hs, h⟩ => ⟨s, hs, h⟩)

/-- The rank of a simplex is the number of its vertices. -/
theorem faceRank_convexHull {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    faceRank (convexHull ℝ (s : Set E)) = s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [faceRank_of_nonempty hne.to_set.convexHull, Polytope.affineDim_convexHull, affineDim_def]
    have h := hs.finrank_vectorSpan (n := s.card - 1) (by
      have := hne.card_pos
      rw [Fintype.card_coe]
      omega)
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h
    rw [h]
    exact Nat.sub_add_cancel hne.card_pos

end Families

section Joins

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Geometry.SimplicialComplex ℝ E}

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Every join of simplices of a complex that is pure of dimension `N - 1` lies in a join of facets.
-/
theorem exists_joinHull_facets {N : ℕ} (hN : ∃ t ∈ S.faces, t.card = N)
    (hpure : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ t.card = N) {G : Set (JoinSpace ι E)}
    (hG : G ∈ joinFaces ι (simplexFamily S)) : ∃ t : ι → Finset E,
      (∀ i, t i ∈ S.faces ∧ (t i).card = N) ∧
        G ⊆ joinHull fun i => convexHull ℝ (t i : Set E) := by
  obtain ⟨F, hF, rfl⟩ := hG
  have h : ∀ i, ∃ t ∈ S.faces, t.card = N ∧ F i ⊆ convexHull ℝ (t : Set E) := fun i => by
    obtain ⟨s, rfl | hs, h⟩ := mem_simplexFamily_iff.1 (hF i)
    · obtain ⟨t, ht, htc⟩ := hN
      exact ⟨t, ht, htc, by simp [h]⟩
    · obtain ⟨t, ht, hst, htc⟩ := hpure s hs
      exact ⟨t, ht, htc, h.subset.trans (convexHull_mono (Finset.coe_subset.2 hst))⟩
  choose t ht htc hFt using h
  exact ⟨t, fun i => ⟨ht i, htc i⟩, joinHull_mono hFt⟩

/-- The dimension of a join of simplices, increased by one, is the sum of the numbers of vertices.
-/
theorem affineDim_joinHull_simplices [Nonempty ι] {t : ι → Finset E} (ht : ∀ i, t i ∈ S.faces) :
    affineDim (joinHull fun i => convexHull ℝ (t i : Set E)) + 1 = ∑ i, (t i).card := by
  have hne : (joinHull fun i => convexHull ℝ (t i : Set E)).Nonempty :=
    joinHull_nonempty_iff.2 ⟨Classical.arbitrary ι,
      (S.nonempty_of_mem_faces (ht _)).to_set.convexHull⟩
  rw [← faceRank_of_nonempty hne, faceRank_joinHull]
  exact Finset.sum_congr rfl fun i _ => faceRank_convexHull (S.indep (ht i))

variable {N : ℕ} {T : Geometry.SimplicialComplex ℝ (JoinSpace ι E)} {B : Set (JoinSpace ι E)}

namespace IsBadVertexTriangulation

open Polytope.Triangulation in
/-- The bad vertices of a triangulation of `σ^{*r}`, where `σ` is a simplex with `N` vertices. If a
face `τ` of the triangulation in `σ^{*r}` has `(r - 1) N` vertices and all of them are bad, then it
contains every vertex `v ∈ B` that is common to the faces of full dimension. -/
theorem mem_of_card_eq [Nonempty ι] (hT : IsBadVertexTriangulation (simplexFamily S) T B)
    (hS : S.faces.Finite) {t : Finset E} (ht : t ∈ S.faces) (htc : t.card = N)
    {τ : Finset (JoinSpace ι E)} (hτ : τ ∈ T.faces) (hτB : (τ : Set (JoinSpace ι E)) ⊆ B)
    (hτt : (τ : Set (JoinSpace ι E)) ⊆ joinPower ι (convexHull ℝ (t : Set E)))
    (hτc : τ.card = (Fintype.card ι - 1) * N) {v : JoinSpace ι E} (hvB : v ∈ B)
    (hv : ∀ s ∈ T.faces, (s : Set (JoinSpace ι E)) ⊆ joinPower ι (convexHull ℝ (t : Set E)) →
      s.card = affineDim (joinPower ι (convexHull ℝ (t : Set E))) + 1 → v ∈ s) : v ∈ τ := by
  classical
  have h𝓕 := isFaceFamily_simplexFamily hS
  have hne : (convexHull ℝ (t : Set E)).Nonempty :=
    (S.nonempty_of_mem_faces ht).to_set.convexHull
  set G := joinPower ι (convexHull ℝ (t : Set E)) with hGdef
  have hG : G ∈ joinFaces ι (simplexFamily S) :=
    ⟨fun _ => convexHull ℝ (t : Set E), fun _ => convexHull_mem_simplexFamily ht, rfl⟩
  have hGne : G.Nonempty := joinHull_nonempty_iff.2 ⟨Classical.arbitrary ι, hne⟩
  have hspace := hT.space_restrict G hG
  have hpure := isPure (finite_restrict hT.finite G)
    (hspace.symm ▸ h𝓕.joinFaces.convex hG : Convex ℝ (restrict T G).space)
    (k := affineDim G) (by rw [hspace, affineDim_def])
  obtain ⟨u, hu, hτu, huc⟩ := PreAbstractSimplicialComplex.isPure_iff.1 hpure τ ⟨hτ, hτt⟩
  have h1 := hT.projDim_add_one_le G hG hGne u hu.1 hu.2 huc
  have h2 : projDim G + 1 = N := by
    rw [projDim_joinPower, ← faceRank_of_nonempty hne, faceRank_convexHull (S.indep ht), htc]
  have h3 : affineDim G + 1 = Fintype.card ι * N := by
    rw [hGdef, affineDim_joinHull_simplices fun _ => ht]
    simp [htc]
  by_contra hvτ
  have hvu := hv u hu.1 hu.2 huc
  have h4 : ((u : Set (JoinSpace ι E)) \ B).ncard ≤ (u \ insert v τ).card := by
    rw [← ncard_coe_finset, Finset.coe_sdiff, Finset.coe_insert]
    exact ncard_le_ncard (sdiff_subset_sdiff_right (insert_subset hvB hτB)) (toFinite _)
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset hvu hτu),
    Finset.card_insert_of_notMem hvτ, hτc, huc, h3] at h4
  have h5 : Fintype.card ι * N = (Fintype.card ι - 1) * N + N := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨_, (Nat.succ_pred Fintype.card_ne_zero).symm⟩
    rw [hm, Nat.add_sub_cancel, Nat.succ_mul]
  have h6 : 0 < N := htc ▸ (S.nonempty_of_mem_faces ht).card_pos
  omega

/-- **Faces with only bad vertices** in the join of a complex that is pure of dimension `N - 1`,
with affinely independent vertices: they have at most `(r - 1) N` vertices, and those with this
number of vertices lie in `σ^{*r}` for a facet `σ`. -/
theorem exists_facet_of_card_ge [Nonempty ι] (hT : IsBadVertexTriangulation (simplexFamily S) T B)
    (hS : S.faces.Finite) (hind : AffineIndependent ℝ ((↑) : S.vertices → E))
    (hN : ∃ t ∈ S.faces, t.card = N)
    (hpure : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ t.card = N)
    {τ : Finset (JoinSpace ι E)} (hτ : τ ∈ T.faces) (hτB : (τ : Set (JoinSpace ι E)) ⊆ B) :
    τ.card ≤ (Fintype.card ι - 1) * N ∧ (τ.card = (Fintype.card ι - 1) * N → ∃ t ∈ S.faces,
      t.card = N ∧ (τ : Set (JoinSpace ι E)) ⊆ joinPower ι (convexHull ℝ (t : Set E))) := by
  classical
  have h𝓕 := isFaceFamily_simplexFamily hS
  obtain ⟨G₀, hG₀, hτG₀⟩ := hT.exists_subset τ hτ
  obtain ⟨t, ht, hG₀t⟩ := exists_joinHull_facets hN hpure hG₀
  set G := joinHull fun i => convexHull ℝ (t i : Set E) with hGdef
  have hG : G ∈ joinFaces ι (simplexFamily S) :=
    ⟨_, fun i => convexHull_mem_simplexFamily (ht i).1, rfl⟩
  have hτG := hτG₀.trans hG₀t
  have hGne : G.Nonempty := (T.nonempty_of_mem_faces hτ).to_set.mono hτG
  have h1 := hT.card_add_projDim_le h𝓕 hG hGne hτ hτG hτB
  have h2 : affineDim G + 1 = Fintype.card ι * N := by
    rw [hGdef, affineDim_joinHull_simplices fun i => (ht i).1]
    simp [(ht _).2]
  let i₀ := Classical.arbitrary ι
  have h3 : projDim G + 1 = (Finset.univ.biUnion t).card :=
    projDim_joinHull_simplices hind (fun i x hx => S.down_closed (ht i).1
      (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
      ⟨i₀, S.nonempty_of_mem_faces (ht i₀).1⟩
  have h4 : ∀ i, t i ⊆ Finset.univ.biUnion t := fun i =>
    Finset.subset_biUnion_of_mem t (Finset.mem_univ i)
  have h5 : N ≤ (Finset.univ.biUnion t).card := (ht i₀).2 ▸ Finset.card_le_card (h4 i₀)
  have h6 : Fintype.card ι * N = (Fintype.card ι - 1) * N + N := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨_, (Nat.succ_pred Fintype.card_ne_zero).symm⟩
    rw [hm, Nat.add_sub_cancel, Nat.succ_mul]
  refine ⟨by omega, fun h => ⟨t i₀, (ht i₀).1, (ht i₀).2, ?_⟩⟩
  have h7 : ∀ i, t i = t i₀ := fun i => by
    have h8 : ∀ i, t i = Finset.univ.biUnion t := fun i =>
      Finset.eq_of_subset_of_card_le (h4 i) (by rw [(ht i).2]; omega)
    rw [h8 i, ← h8 i₀]
  simp only [hGdef, h7] at hτG
  exact hτG

/-- **Acyclicity of the deleted join of a simplicial sphere** (Lemma 3.2 of arXiv:2609.12483,
simplicial-ball case), for the simplicial homology of the good complex. Let the space of `S` be a
sphere of dimension `N - 1`, `N ≥ 1`, and `r ≥ 3`. The faces without bad vertices of a bad-vertex
triangulation of `S^{*r}` form a complex whose reduced homology vanishes in the degrees below `N`.
-/
theorem isAcyclicBelow_goodComplex_of_sphere {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Geometry.SimplicialComplex ℝ (JoinSpace ι E)} {B : Set (JoinSpace ι E)}
    {k : Type} [Field k] (hr : 3 ≤ Fintype.card ι)
    (hT : IsBadVertexTriangulation (simplexFamily S) T B) (hS : S.faces.Finite)
    (hind : AffineIndependent ℝ ((↑) : S.vertices → E)) (hN : 1 ≤ N)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IsAcyclicBelow k (goodComplex T B univ).toPreAbstractSimplicialComplex (N + 1) := by
  classical
  have h𝓕 := isFaceFamily_simplexFamily hS
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card ι = q + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have hpure : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ t.card = M + 1 := fun s hs =>
    exists_card_eq_of_space_homeomorph_sphere hS e hs
  have hex : ∃ t ∈ S.faces, t.card = M + 1 := by
    obtain ⟨x, hx⟩ : S.space.Nonempty :=
      ⟨_, (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2⟩
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, -, htc⟩ := hpure s hs
    exact ⟨t, ht, htc⟩
  have hsub : Fintype.card ι - 1 = q := by omega
  have key := fun {τ} (hτ : τ ∈ T.faces) (hτB : (τ : Set (JoinSpace ι E)) ⊆ B) =>
    hsub ▸ hT.exists_facet_of_card_ge hS hind hex hpure hτ hτB
  -- the triangulated sphere
  have hpos : 0 < Fintype.card ι * (M + 1) := Nat.mul_pos (by omega) (Nat.succ_pos M)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι * (M + 1) = n + 1 :=
    ⟨Fintype.card ι * (M + 1) - 1, (Nat.sub_add_cancel hpos).symm⟩
  obtain ⟨e₁⟩ := nonempty_homeomorph_sUnion_joinFaces (ι := ι) h𝓕
    ((Homeomorph.setCongr sUnion_simplexFamily).trans e) hn
  have hspace : T.space = ⋃₀ joinFaces ι (simplexFamily S) := hT.space_eq h𝓕
  have hc : 2 ≤ q * (M + 1) := Nat.mul_le_mul (by omega : 2 ≤ q) (by omega : 1 ≤ M + 1)
  have hnq : n + 1 = q * (M + 1) + (M + 1) := by rw [← hn, hq, Nat.succ_mul]
  have hmain := isAcyclicBelow_of_free_facets_of_space (k := k) hT.finite
    ((Homeomorph.setCongr hspace).trans e₁) (B := B) hc (fun τ hτ hτB => (key hτ hτB).1)
    (fun τ hτ hτB hτc => ?_) (L := (goodComplex T B univ).toPreAbstractSimplicialComplex)
    fun τ => ?_
  · rwa [show n + 2 - q * (M + 1) = M + 1 + 1 by omega] at hmain
  · -- the free facet
    obtain ⟨t, ht, htc, hτt⟩ := (key hτ hτB).2 hτc
    have hne : (convexHull ℝ (t : Set E)).Nonempty :=
      (S.nonempty_of_mem_faces ht).to_set.convexHull
    have hG : joinPower ι (convexHull ℝ (t : Set E)) ∈ joinFaces ι (simplexFamily S) :=
      ⟨_, fun _ => convexHull_mem_simplexFamily ht, rfl⟩
    obtain ⟨v, -, hvB, hv⟩ := hT.exists_common _ hG
      (joinHull_nonempty_iff.2 ⟨i₀, hne⟩)
    replace hvB : v ∈ B := hvB.2 fun h => by
      have h1 := (joinHull_mem_deletedJoinFaces_iff h𝓕
        fun _ => convexHull_mem_simplexFamily ht).1 h i₀ i₁ hi
      exact hne.ne_empty (disjoint_self.1 h1)
    have hvmem := fun {τ'} (hτ' : τ' ∈ T.faces) hτB' hτt' (hτc' : τ'.card = q * (M + 1)) =>
      hT.mem_of_card_eq (N := M + 1) hS ht htc (τ := τ') hτ' hτB' hτt'
        (hτc'.trans (by rw [hsub])) hvB hv
    refine ⟨v, hvmem hτ hτB hτt hτc, fun τ' hτ' hτB' hτc' hle => ?_⟩
    obtain ⟨t', ht', htc', hτt'⟩ := (key hτ' hτB').2 hτc'
    by_cases htt : t' = t
    · subst htt
      have hv' := hvmem hτ' hτB' hτt' hτc'
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (hτc'.trans hτc.symm).le).symm
      by_cases hxv : x = v
      · exact hxv ▸ hv'
      · exact hle x hx hxv
    · exfalso
      -- the opposite facet lies in the join of copies of the intersection
      have hvτ := hvmem hτ hτB hτt hτc
      have hρc : (τ.erase v).card = q * (M + 1) - 1 := by rw [Finset.card_erase_of_mem hvτ, hτc]
      have hρne : (τ.erase v).Nonempty := Finset.card_pos.1 (by omega)
      have hρ := T.down_closed hτ (Finset.erase_subset v τ) hρne
      have hρB : ((τ.erase v : Finset _) : Set (JoinSpace ι E)) ⊆ B :=
        (Finset.coe_subset.2 (Finset.erase_subset v τ)).trans hτB
      have hρG : ((τ.erase v : Finset _) : Set (JoinSpace ι E)) ⊆
          joinPower ι (convexHull ℝ ((t ∩ t' : Finset E) : Set E)) := by
        intro x hx
        obtain ⟨hxv, hxτ⟩ := Finset.mem_erase.1 hx
        have h1 : x ∈ joinPower ι (convexHull ℝ (t : Set E)) ∩
            joinPower ι (convexHull ℝ (t' : Set E)) := ⟨hτt hxτ, hτt' (hle x hxτ hxv)⟩
        rw [joinHull_inter (fun _ => convex_convexHull ℝ _) fun _ => convex_convexHull ℝ _] at h1
        simpa only [S.convexHull_inter_convexHull ht ht', ← Finset.coe_inter] using h1
      have hane : (t ∩ t').Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        obtain ⟨i, hi⟩ := joinHull_nonempty_iff.1 (hρne.to_set.mono hρG)
        simp [h] at hi
      have ha : t ∩ t' ∈ S.faces := S.down_closed ht Finset.inter_subset_left hane
      have h1 := hT.card_add_projDim_le h𝓕
        ⟨_, fun _ => convexHull_mem_simplexFamily ha, rfl⟩ (hρne.to_set.mono hρG) hρ hρG hρB
      have h2 := affineDim_joinHull_simplices (ι := ι) (t := fun _ => t ∩ t') fun _ => ha
      have h3 : projDim (joinPower ι (convexHull ℝ ((t ∩ t' : Finset E) : Set E))) + 1 =
          (t ∩ t').card := by
        rw [projDim_joinPower, ← faceRank_of_nonempty hane.to_set.convexHull,
          faceRank_convexHull (S.indep ha)]
      have h4 : (t ∩ t').card ≤ M := by
        by_contra h
        have h5 : t ∩ t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h6 : t ⊆ t' := Finset.inter_eq_left.1 h5
        exact htt (Finset.eq_of_subset_of_card_le h6 (by omega)).symm
      rw [Finset.sum_const, Finset.card_univ, hq, smul_eq_mul, Nat.succ_mul] at h2
      change projDim (joinHull fun _ : ι => convexHull ℝ ((t ∩ t' : Finset E) : Set E)) + 1 = _
        at h3
      have h5 : q * (t ∩ t').card ≤ q * M := Nat.mul_le_mul_left q h4
      rw [Nat.mul_succ] at hρc hc
      omega
  · change τ ∈ (goodComplex T B univ).faces ↔ _
    rw [mem_faces_goodComplex]
    exact and_congr_right fun _ => and_iff_right (subset_univ _)

end IsBadVertexTriangulation

end Joins

/-- **Acyclicity of the deleted join of a simplicial sphere** (Lemma 3.2 of arXiv:2609.12483,
simplicial-ball case). Let `S` be a finite geometric simplicial complex with affinely independent
vertices whose space is homeomorphic to the unit sphere of `ℝ^N`, `N ≥ 1`, and let `r ≥ 3`. The
`r`-fold deleted join of `S` has the Čech cohomology of a point in the degrees below `N`, with
coefficients in a field. In particular the reduced cohomology in the degree `N - 1` vanishes. -/
theorem isIso_pointCohomologyMap_deletedJoin_of_sphere {k : Type} [Field k] {ι : Type} [Fintype ι]
    [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Geometry.SimplicialComplex ℝ E} (hr : 3 ≤ Fintype.card ι) (hS : S.faces.Finite)
    (hind : AffineIndependent ℝ ((↑) : S.vertices → E)) {N : ℕ} (hN : 1 ≤ N)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {n : ℕ} (hn : n < N) :
    CategoryTheory.IsIso (Cech.pointCohomologyMap (deletedJoin ι (simplexFamily S))
      (Smith.fieldCoeff.{0, 0} k) n) := by
  have h𝓕 := isFaceFamily_simplexFamily hS
  obtain ⟨T, hT⟩ := exists_isBadVertexTriangulation (ι := ι) h𝓕
  exact isIso_pointCohomologyMap_of_space
    (IsBadVertexTriangulation.finite_goodComplex hT.finite univ)
    (hT.isAcyclicBelow_goodComplex_of_sphere hr hS hind hN e)
    (.setCongr (hT.space_goodComplex_univ h𝓕)) hn

end TopComb.PolytopeTverberg
