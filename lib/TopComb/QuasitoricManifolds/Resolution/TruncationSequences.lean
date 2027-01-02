module

public import TopComb.QuasitoricManifolds.Resolution.AdmissibleTruncations

/-!
# The facet graph under truncations

Two facets of a simple polytope are adjacent if and only if they have a common point. A truncation
of a face `L` of codimension at least two destroys the intersection of two facets if and only if `L`
is this intersection. Hence truncations of faces of codimension at least three embed the facet graph
of the original polytope as an induced subgraph.

## Main results

* `TopComb.Polytopes.IsSimple.facetGraph_adj_iff`: adjacent facets of a simple polytope.
* `TopComb.Polytopes.IsFaceCut.isSimple`: the truncation of a simple polytope is simple.
* `TopComb.Polytopes.IsFaceCut.inter_eq_empty_iff`: the destroyed intersections.
* `TopComb.QuasitoricManifolds.truncationSteps_isSimple`,
  `TopComb.QuasitoricManifolds.truncationSteps_isFacet`: sequences of truncations.
* `TopComb.Polytopes.facetIntersectionGraph`: the intersection graph of the facets.
* `TopComb.QuasitoricManifolds.truncationSteps_preservesFacetIntersections`: truncations of faces of
  codimension at least three preserve the intersections of facets.
* `TopComb.QuasitoricManifolds.PreservesFacetIntersections.embedding`: the embedding of the
  intersection graphs.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 2;
  `IsFaceCut.inter_eq_empty_iff` is Lemma 2 there.
-/

@[expose] public section

open Set Convex TopComb.Polytope Relation

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P L F G : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- Two different facets of a simple polytope with a common point meet in a face of codimension
two. -/
theorem IsSimple.affineDim_inter_add_two (hP : IsPolytope P) (hs : IsSimple P) (hF : IsFacet P F)
    (hG : IsFacet P G) (hFG : F ≠ G) (hne : (F ∩ G).Nonempty) :
    affineDim (F ∩ G) + 2 = affineDim P := by
  have hpair : P ∩ ⋂₀ {F, G} = F ∩ G := by
    rw [sInter_pair, inter_eq_right.2 (inter_subset_left.trans hF.1.subset)]
  have hfac : ∀ H ∈ ({F, G} : Set (Set E)), IsFacet P H := by
    rintro H (rfl | rfl)
    exacts [hF, hG]
  have hface : IsFace P (F ∩ G) := hpair ▸ isFace_sInter hP fun H hH => (hfac H hH).1
  have h1 := hs.ncard_facets_superset hP hface hne
  have h2 : {H | IsFacet P H ∧ F ∩ G ⊆ H} = {F, G} := by
    ext H
    refine ⟨fun hH => hs.mem_of_sInter_subset hP hfac (hpair ▸ hne) hH.1 (hpair ▸ hH.2), fun hH =>
      ⟨hfac H hH, ?_⟩⟩
    rcases hH with rfl | rfl
    exacts [inter_subset_left, inter_subset_right]
  rw [h2, ncard_pair hFG] at h1
  omega

/-- **The intersection graph of the facets**: the vertices are the facets of `P`, and two different
facets are adjacent if they have a common point. For simple polytopes of dimension at least two this
is the facet graph; the two facets of a segment are not adjacent. -/
def facetIntersectionGraph {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : SimpleGraph {F : Set E // IsFacet P F} where
  Adj F G := F ≠ G ∧ (F.1 ∩ G.1).Nonempty
  symm := ⟨fun F G h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Adjacent facets of a simple polytope**: two different facets are adjacent if and only if they
have a common point. -/
theorem IsSimple.facetGraph_adj_iff (hP : IsPolytope P) (hs : IsSimple P) (hd : 2 ≤ affineDim P)
    {F G : {F : Set E // IsFacet P F}} :
    (facetGraph P).Adj F G ↔ F ≠ G ∧ (F.1 ∩ G.1).Nonempty := by
  have hPne : P.Nonempty := F.2.2.1.mono F.2.1.subset
  rw [facetGraph_adj]
  refine and_congr_right fun hFG => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [h0, faceRank_empty, faceRank_of_nonempty hPne] at h
    omega
  · rw [faceRank_of_nonempty h, faceRank_of_nonempty hPne,
      ← hs.affineDim_inter_add_two hP F.2 G.2 (fun h => hFG (Subtype.ext h)) h]

/-- For a simple polytope of dimension at least two, the intersection graph of the facets is the
facet graph. -/
theorem IsSimple.facetIntersectionGraph_eq (hP : IsPolytope P) (hs : IsSimple P)
    (hd : 2 ≤ affineDim P) : facetIntersectionGraph P = facetGraph P := by
  ext F G
  exact (hs.facetGraph_adj_iff hP hd).symm

namespace IsFaceCut

/-- **The truncation of a simple polytope is simple.** -/
theorem isSimple (h : IsFaceCut P L f c) (hP : IsPolytope P) (hs : IsSimple P) :
    IsSimple (upperPart P f c) := by
  classical
  obtain ⟨A, 𝓕, e, he, hA, hfac⟩ := QuasitoricManifolds.exists_isFacetNumbering hP hs
  let s : QuasitoricManifolds.LabelledFamily Unit := ⟨A, 𝓕, fun _ => ()⟩
  have hn : QuasitoricManifolds.IsNumberedPair (affineDim P) P (fun _ => ()) s e :=
    ⟨hP, hs, rfl, hA, he, fun _ _ _ => rfl⟩
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset A
  have hL := eq_inter_facets_of_nonempty hP h.isFace h.nonempty
  obtain ⟨S, hS, hSe⟩ : ∃ S ⊆ A, e '' (S : Set ℕ) = {F | IsFacet P F ∧ L ⊆ F} := by
    refine ⟨{i ∈ A | L ⊆ e i}, Finset.filter_subset _ _, ?_⟩
    ext F
    simp only [Finset.coe_filter, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, ⟨hi, hiL⟩, rfl⟩
      exact ⟨hfac i hi, hiL⟩
    · rintro ⟨hF, hFL⟩
      obtain ⟨i, hi, rfl⟩ := he.exists_eq F hF
      exact ⟨i, ⟨hi, hFL⟩, rfl⟩
  rw [← hSe] at hL
  obtain ⟨x, hx⟩ := h.nonempty
  have hSI : ∃ I ∈ 𝓕, S ⊆ I := (he.exists_mem_iff S hS).1
    ⟨x, h.isFace.subset hx, fun i hi => (hL ▸ hx).2 _ (mem_image_of_mem e hi)⟩
  exact (hn.truncate (μ := ()) hw hSI (hL ▸ h) (ν' := fun _ => ())
    (fun _ _ _ => rfl) rfl).isSimple

/-- **The intersections that are destroyed by a truncation.** Let `L` be a face of codimension at
least two of a simple polytope, and let `F` and `G` be different facets with a common point. Their
intersection is destroyed by the truncation of `L` if and only if `L = F ∩ G`. -/
theorem inter_eq_empty_iff (h : IsFaceCut P L f c) (hP : IsPolytope P) (hs : IsSimple P)
    (hL : affineDim L + 2 ≤ affineDim P) (hF : IsFacet P F) (hG : IsFacet P G) (hFG : F ≠ G)
    (hne : (F ∩ G).Nonempty) : F ∩ G ∩ upperPart P f c = ∅ ↔ L = F ∩ G := by
  have hface : IsFace P (F ∩ G) := hF.1.inter hG.1
  have h1 : F ∩ G ∩ upperPart P f c = ∅ ↔ F ∩ G ⊆ L := by
    rw [← not_nonempty_iff_eq_empty, not_iff_comm, ← h.exists_ge_iff hP hface]
    exact ⟨fun ⟨x, hx, hxc⟩ => ⟨x, hx, hface.subset hx, hxc⟩, fun ⟨x, hx, hxc⟩ => ⟨x, hx, hxc.2⟩⟩
  rw [h1]
  refine ⟨fun hsub => ?_, fun h => h.ge⟩
  have h2 := hs.affineDim_inter_add_two hP hF hG hFG hne
  by_contra hcon
  have h3 := faceRank_lt hP (F := ⟨F ∩ G, hface⟩) (G := ⟨L, h.isFace⟩)
    (lt_of_le_of_ne hsub fun heq => hcon (congrArg Subtype.val heq).symm)
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty h.nonempty] at h3
  omega

end IsFaceCut

end TopComb.Polytopes

namespace TopComb.QuasitoricManifolds

open TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q F G : Set E} {m : ℕ}

omit [FiniteDimensional ℝ E] in
theorem TruncationStep.mono {m' : ℕ} (hm : m ≤ m') (h : TruncationStep m' P Q) :
    TruncationStep m P Q := by
  obtain ⟨L, f, c, hcut, hL, rfl⟩ := h
  exact ⟨L, f, c, hcut, by omega, rfl⟩

/-- Truncations of a simple polytope give a simple polytope of the same dimension. -/
theorem truncationSteps_isSimple (h : ReflTransGen (TruncationStep m) P Q) (hP : IsPolytope P)
    (hs : IsSimple P) : IsPolytope Q ∧ IsSimple Q ∧ affineDim Q = affineDim P ∧ Q ⊆ P := by
  induction h with
  | refl => exact ⟨hP, hs, rfl, subset_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hQ, hsQ, hd, hsub⟩ := ih
    obtain ⟨L, f, c, hcut, -, rfl⟩ := hstep
    exact ⟨isPolytope_upperPart hQ f c, hcut.isSimple hQ hsQ,
      (hcut.affineDim_upperPart hQ).trans hd, inter_subset_left.trans hsub⟩

/-- After truncations of faces of codimension at least two, every facet `F` of the original polytope
gives a facet `F ∩ Q`, and different facets give different facets. -/
theorem truncationSteps_isFacet (hm : 2 ≤ m) (h : ReflTransGen (TruncationStep m) P Q)
    (hP : IsPolytope P) (hs : IsSimple P) :
    (∀ F, IsFacet P F → IsFacet Q (F ∩ Q)) ∧ InjOn (· ∩ Q) {F | IsFacet P F} := by
  induction h with
  | refl =>
    have key {F : Set E} (hF : IsFacet P F) : F ∩ P = F := inter_eq_left.2 hF.1.subset
    refine ⟨fun F hF => (key hF).symm ▸ hF, fun F hF G hG hFG => ?_⟩
    simpa only [key hF, key hG] using hFG
  | @tail Q Q' hst hstep ih =>
    obtain ⟨hQ, hsQ, hd, hsub⟩ := truncationSteps_isSimple hst hP hs
    obtain ⟨L, f, c, hcut, hL, rfl⟩ := hstep
    have hne {H : Set E} (hH : IsFacet Q H) : H ≠ L := by
      rintro rfl
      have := hH.2.2.2
      omega
    have key (F : Set E) : F ∩ upperPart Q f c = F ∩ Q ∩ {x | c ≤ f x} := (inter_assoc ..).symm
    refine ⟨fun F hF => ?_, fun F hF G hG hFG => ?_⟩
    · rw [key]
      exact hcut.isFacet_inter hQ (ih.1 F hF) (hne (ih.1 F hF))
    · simp only [key] at hFG
      exact ih.2 hF hG (hcut.injOn_inter hQ ⟨ih.1 F hF, hne (ih.1 F hF)⟩
        ⟨ih.1 G hG, hne (ih.1 G hG)⟩ hFG)

/-- **Truncations of faces of codimension at least three preserve the intersections of two
facets.** -/
theorem truncationSteps_nonempty_inter (hm : 3 ≤ m) (h : ReflTransGen (TruncationStep m) P Q)
    (hP : IsPolytope P) (hs : IsSimple P) (hF : IsFacet P F) (hG : IsFacet P G)
    (hne : (F ∩ G).Nonempty) : (F ∩ G ∩ Q).Nonempty := by
  rcases eq_or_ne F G with rfl | hFG
  · rw [inter_self]
    exact ((truncationSteps_isFacet (by omega) h hP hs).1 F hF).2.1
  induction h with
  | refl => rwa [inter_eq_left.2 (inter_subset_left.trans hF.1.subset)]
  | @tail Q Q' hst hstep ih =>
    obtain ⟨hQ, hsQ, hd, hsub⟩ := truncationSteps_isSimple hst hP hs
    have hfac := truncationSteps_isFacet (by omega) hst hP hs
    obtain ⟨L, f, c, hcut, hL, rfl⟩ := hstep
    have h1 : F ∩ Q ∩ (G ∩ Q) = F ∩ G ∩ Q := (inter_inter_distrib_right F G Q).symm
    have h2 := hcut.inter_eq_empty_iff hQ hsQ (by omega) (hfac.1 F hF) (hfac.1 G hG)
      (fun h => hFG (hfac.2 hF hG h)) (h1 ▸ ih)
    have h4 : upperPart Q f c ⊆ Q := inter_subset_left
    rw [h1, inter_assoc (F ∩ G), inter_eq_right.2 h4] at h2
    rw [nonempty_iff_ne_empty, Ne, h2]
    rintro rfl
    have h3 := hsQ.affineDim_inter_add_two hQ (hfac.1 F hF) (hfac.1 G hG)
      (fun h => hFG (hfac.2 hF hG h)) (h1 ▸ ih)
    rw [h1] at h3
    omega

/-- **The facets of `P` keep their intersections in `Q`**: every facet `F` of `P` gives a facet
`F ∩ Q` of `Q`, different facets give different facets, and two facets of `P` have a common point in
`Q` if and only if they have a common point in `P`. -/
structure PreservesFacetIntersections (P Q : Set E) : Prop where
  /-- The facet `F` becomes `F ∩ Q`. -/
  isFacet : ∀ F, IsFacet P F → IsFacet Q (F ∩ Q)
  /-- Different facets stay different. -/
  injOn : InjOn (· ∩ Q) {F | IsFacet P F}
  /-- The intersections are the same. -/
  nonempty_inter_iff : ∀ F G, IsFacet P F → IsFacet P G →
    ((F ∩ Q ∩ (G ∩ Q)).Nonempty ↔ (F ∩ G).Nonempty)

/-- **Truncations of faces of codimension at least three** preserve the intersections of facets. -/
theorem truncationSteps_preservesFacetIntersections (hm : 3 ≤ m)
    (h : ReflTransGen (TruncationStep m) P Q) (hP : IsPolytope P) (hs : IsSimple P) :
    PreservesFacetIntersections P Q := by
  have h1 := truncationSteps_isFacet (by omega) h hP hs
  refine ⟨h1.1, h1.2, fun F G hF hG =>
    ⟨fun h => h.mono (inter_subset_inter inter_subset_left inter_subset_left), fun hne => ?_⟩⟩
  rw [← inter_inter_distrib_right]
  exact truncationSteps_nonempty_inter hm h hP hs hF hG hne

omit [FiniteDimensional ℝ E] in
/-- **The intersection graph of the original facets is an induced subgraph.** The facet `F` is
mapped to `F ∩ Q`. -/
def PreservesFacetIntersections.embedding (h : PreservesFacetIntersections P Q) :
    facetIntersectionGraph P ↪g facetIntersectionGraph Q where
  toFun F := ⟨F.1 ∩ Q, h.isFacet F.1 F.2⟩
  inj' F G hFG := Subtype.ext (h.injOn F.2 G.2 (congrArg Subtype.val hFG))
  map_rel_iff' {F G} := and_congr (not_congr
    ⟨fun hFG => Subtype.ext (h.injOn F.2 G.2 (congrArg Subtype.val hFG)), fun h => h ▸ rfl⟩)
    (h.nonempty_inter_iff F.1 G.1 F.2 G.2)

end TopComb.QuasitoricManifolds
