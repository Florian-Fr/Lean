module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.PolytopeTverberg.Neighborly
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.SimplicialForms
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# The combinatorial type of cyclic polytopes

The facets of the cyclic polytope with the parameters `t 0 < ⋯ < t N` in dimension `d ≥ 2` are
described by Gale's evenness condition, which does not mention the parameters. So the combinatorial
type depends only on the dimension and on the number of vertices.

* `TopComb.Polytopes.exists_orderIso_of_isFacet_iff`: two polytopes whose vertices are labelled by
  the same finite set have isomorphic face lattices if the same sets of labels belong to facets.
* `TopComb.Polytopes.eq_setOf_of_forall_facet`: a system of valid inequalities that contains one
  inequality for each facet describes the polytope.
* `TopComb.Polytopes.IsGaleEven S`: between any two indices outside `S` there is an even number of
  elements of `S`.
* `TopComb.Polytopes.isFacet_cyclicPolytope_iff`: **the facets of a cyclic polytope** are the hulls
  of the points of the sets `S` with `d` elements that satisfy Gale's evenness condition.
* `TopComb.Polytopes.exists_orderIso_cyclicPolytope`: **the combinatorial type of a cyclic polytope
  does not depend on the parameters**; the isomorphism sends the `i`-th vertex to the `i`-th vertex.
* `TopComb.Polytopes.ncard_facets_cyclicPolytope`,
  `TopComb.Polytopes.ncard_facets_superset_cyclicPolytope`: the number of all facets, and of the
  facets that contain given vertices, as numbers of sets of indices.

## References

* D. Gale, *Neighborly and cyclic polytopes*, 1963.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Examples 0.6 and Theorem 0.7.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.FaceNumbers TopComb.PolytopeTverberg

namespace TopComb.Polytopes

/-! ### Polytopes with labelled vertices -/

section Labels

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {P H : Set E} {Q : Set E'} {ι : Type*} {p : ι → E} {q : ι → E'}

/-- A face is the convex hull of the vertices whose labels belong to points of the face. -/
theorem convexHull_image_preimage_of_extremePoints (hP : IsPolytope P)
    (hp : P.extremePoints ℝ = range p) (hH : IsFace P H) : convexHull ℝ (p '' (p ⁻¹' H)) = H := by
  have h := IsFace.eq_convexHull_extremePoints hP hH
  rw [image_preimage_eq_range_inter, ← hp]
  exact h.symm

/-- The vertex sets of facets in terms of a labelling of the vertices. -/
theorem mem_facetVertexSets_iff_labels (hP : IsPolytope P) (c : ι ≃ P.extremePoints ℝ)
    (hc : ∀ i, (c i : E) = p i) (S : Set (P.extremePoints ℝ)) :
    S ∈ facetVertexSets P ↔ IsFacet P (convexHull ℝ (p '' (c ⁻¹' S))) := by
  have him : p '' (c ⁻¹' S) = Subtype.val '' S := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨c i, hi, hc i⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨c.symm v, by simpa using hv, by rw [← hc, c.apply_symm_apply]⟩
  rw [him]
  constructor
  · rintro ⟨H, hH, rfl⟩
    rw [Subtype.image_preimage_coe, ← IsFace.eq_convexHull_extremePoints hP hH.1]
    exact hH
  · intro hF
    refine ⟨_, hF, ?_⟩
    ext v
    refine ⟨fun hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩, fun hv => ?_⟩
    obtain ⟨w, hw, hwv⟩ := extremePoints_convexHull_subset
      ((mem_extremePoints_face hF.1).2 ⟨v.2, hv⟩)
    rwa [← Subtype.ext hwv]

/-- **Two polytopes whose vertices are labelled by the same set have isomorphic face lattices if the
same sets of labels span facets.** The isomorphism respects the labels. -/
theorem exists_orderIso_of_isFacet_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hP : IsPolytope P) (hQ : IsPolytope Q) (hp : P.extremePoints ℝ = range p)
    (hq : Q.extremePoints ℝ = range q) (hpi : Function.Injective p) (hqi : Function.Injective q)
    (h : ∀ S : Set ι, IsFacet P (convexHull ℝ (p '' S)) ↔ IsFacet Q (convexHull ℝ (q '' S))) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, ∀ F i, q i ∈ (e F).1 ↔ p i ∈ F.1 := by
  let a : ι ≃ P.extremePoints ℝ := (Equiv.ofInjective p hpi).trans (Set.equivOfEq hp.symm)
  let b : ι ≃ Q.extremePoints ℝ := (Equiv.ofInjective q hqi).trans (Set.equivOfEq hq.symm)
  have ha : ∀ i, (a i : E) = p i := fun i => rfl
  have hb : ∀ i, (b i : E') = q i := fun i => rfl
  have hσ : ∀ S, S ∈ facetVertexSets P ↔ (a.symm.trans b) '' S ∈ facetVertexSets Q := by
    intro S
    rw [mem_facetVertexSets_iff_labels hP a ha, mem_facetVertexSets_iff_labels hQ b hb, h]
    have h1 : b ⁻¹' ((a.symm.trans b) '' S) = a ⁻¹' S := by
      ext i
      constructor
      · rintro ⟨v, hv, hvi⟩
        have : a.symm v = i := b.injective hvi
        rw [mem_preimage, ← this, a.apply_symm_apply]
        exact hv
      · exact fun hi => ⟨a i, hi, by simp⟩
    rw [h1]
  obtain ⟨e, he⟩ := exists_orderIso_of_vertexEquiv hP hQ (a.symm.trans b)
    (faceVertexSets_iff_of_facetVertexSets hP hQ _ hσ)
  refine ⟨e, fun F i => ?_⟩
  have h1 := he F (a i)
  rwa [Equiv.trans_apply, a.symm_apply_apply, ha, hb] at h1

/-- A polytope with interior points is the set of the solutions of a system of inequalities if these
hold on the polytope and every facet is defined by one of them. -/
theorem eq_setOf_of_forall_facet [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (hint : (interior P).Nonempty) {κ : Type*} {l : κ → StrongDual ℝ E} {c : κ → ℝ}
    (hle : ∀ r, ∀ x ∈ P, l r x ≤ c r)
    (h : ∀ H, IsFacet P H → ∃ r, H = {x ∈ P | l r x = c r}) : P = {x | ∀ r, l r x ≤ c r} := by
  refine Subset.antisymm (fun x hx r => hle r x hx) fun x hx => ?_
  choose f hf using fun H : {H // IsFacet P H} => h H.1 H.2
  rw [eq_setOf_facet_inequalities (isCompactPolyhedron_iff_nonempty_and_isPolytope.2
      ⟨hint.mono interior_subset, hP⟩).isConvexPolyhedron
    (h := fun H => functionalSub (l (f H)) (c (f H)))
    (fun H y hy => by simpa using hle (f H) y hy)
    (fun H => by simpa [sub_eq_zero] using hf H)]
  refine ⟨?_, fun H => by simpa using hx (f H)⟩
  rw [(hP.convex.interior_nonempty_iff_affineSpan_eq_top).1 hint]
  trivial

end Labels

/-! ### Gale's evenness condition -/

/-- **Gale's evenness condition**: between any two indices outside `S` there is an even number of
elements of `S`. -/
def IsGaleEven {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ i j, i ∉ S → j ∉ S → i < j → Even (S.filter fun k => i < k ∧ k < j).card

instance {n : ℕ} (S : Finset (Fin n)) : Decidable (IsGaleEven S) := by
  unfold IsGaleEven
  infer_instance

variable {N d : ℕ} {t s : Fin (N + 1) → ℝ}

/-- **The facets of a cyclic polytope** (Gale's evenness condition). The points with the indices in
`S` span a facet if and only if `S` has `d` elements and there is an even number of elements of `S`
between any two indices outside `S`. -/
theorem isFacet_cyclicPolytope_iff (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N)
    {S : Finset (Fin (N + 1))} :
    IsFacet (cyclicPolytope d t) (convexHull ℝ (cyclicPts d t '' S)) ↔
      S.card = d ∧ IsGaleEven S := by
  classical
  have hP : IsPolytope (cyclicPolytope d t) := isPolytope_cyclicPolytope d t
  have hext := extremePoints_cyclicPolytope ht h2
  have hinj := cyclicPts_injective (by omega : 1 ≤ d) ht
  have hsimp : IsSimplicial (cyclicPolytope d t) := isSimplicial_hull_cyclicPts ht
  have hdimP : affineDim (cyclicPolytope d t) = d := finrank_vectorSpan_hull_cyclicPts ht hd
  have hiff := image_mem_boundaryComplex_iff (σ := S)
    (interior_hull_cyclicPts_nonempty (D := d) ht.injective hd)
  constructor
  · intro h
    have hcard : S.card = d := by
      have h0 : IsSimplicial (cyclicPolytope d t) ↔ ∀ F, IsFacet (cyclicPolytope d t) F →
          (F.extremePoints ℝ).ncard = affineDim (cyclicPolytope d t) :=
        (isSimplicial_tfae hP).out 1 4
      have h1 := h0.1 hsimp _ h
      have h3 : (convexHull ℝ (cyclicPts d t '' S)).extremePoints ℝ = cyclicPts d t '' S := by
        refine Subset.antisymm extremePoints_convexHull_subset fun v hv => ?_
        exact (mem_extremePoints_face h.1).2
          ⟨hext.ge (image_subset_range _ _ hv), subset_convexHull ℝ _ hv⟩
      rwa [h3, ncard_image_of_injective _ hinj, ncard_coe_finset, hdimP] at h1
    refine ⟨hcard, (gale_evenness ht (by omega) hd hcard).1 ?_⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    refine (hiff.1 ⟨hne.image _, ?_, _, h.1, h.2.2.1, ?_⟩).1
    · change _ ⊆ (cyclicPolytope d t).extremePoints ℝ
      rw [hext, Finset.coe_image]
      exact image_subset_range _ _
    · rw [Finset.coe_image]
      exact subset_convexHull ℝ _
  · rintro ⟨hS, hG⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hF, hFP, hind⟩ := isFace_convexHull hP hsimp
      (hiff.2 ⟨(gale_evenness ht (by omega) hd hS).2 hG, fun v _ => hext.ge ⟨v, rfl⟩⟩)
    have hcard : (S.image (cyclicPts d t)).card = (d - 1) + 1 := by
      rw [Finset.card_image_of_injective _ hinj, hS]
      omega
    have hdim := finrank_vectorSpan_convexHull hind hcard
    rw [Finset.coe_image] at hF hFP hdim
    refine ⟨hF, ((hne.to_set).image _).convexHull, hFP, ?_⟩
    rw [hdimP, show affineDim (convexHull ℝ (cyclicPts d t '' S)) = d - 1 from hdim]
    omega

/-- **The combinatorial type of a cyclic polytope does not depend on the parameters** (G. M.
Ziegler, *Lectures on Polytopes*, p. 15): for two sequences `t`, `s` of `N + 1 > d ≥ 2` parameters
there is an isomorphism of the face lattices that sends the vertex with the parameter `t i` to the
vertex with the parameter `s i`. -/
theorem exists_orderIso_cyclicPolytope (ht : StrictMono t) (hs : StrictMono s) (h2 : 2 ≤ d)
    (hd : d ≤ N) :
    ∃ e : FaceLattice (cyclicPolytope d t) ≃o FaceLattice (cyclicPolytope d s),
      ∀ F i, cyclicPts d s i ∈ (e F).1 ↔ cyclicPts d t i ∈ F.1 := by
  refine exists_orderIso_of_isFacet_iff (isPolytope_cyclicPolytope d t)
    (isPolytope_cyclicPolytope d s) (extremePoints_cyclicPolytope ht h2)
    (extremePoints_cyclicPolytope hs h2) (cyclicPts_injective (by omega) ht)
    (cyclicPts_injective (by omega) hs) fun S => ?_
  classical
  lift S to Finset (Fin (N + 1)) using S.toFinite
  rw [isFacet_cyclicPolytope_iff ht h2 hd, isFacet_cyclicPolytope_iff hs h2 hd]

/-- The facets of a cyclic polytope that contain the points with the indices in `T` correspond to
the sets with `d` elements that contain `T` and satisfy Gale's evenness condition. -/
theorem ncard_facets_superset_cyclicPolytope (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N)
    (T : Finset (Fin (N + 1))) :
    {H | IsFacet (cyclicPolytope d t) H ∧ ∀ i ∈ T, cyclicPts d t i ∈ H}.ncard =
      ((Finset.univ.powersetCard d).filter fun S => IsGaleEven S ∧ T ⊆ S).card := by
  classical
  have hP : IsPolytope (cyclicPolytope d t) := isPolytope_cyclicPolytope d t
  have hext := extremePoints_cyclicPolytope ht h2
  have hinj := cyclicPts_injective (by omega : 1 ≤ d) ht
  -- the points of the configuration in the hull of the points of `S`
  have hmem : ∀ S : Finset (Fin (N + 1)), IsFacet (cyclicPolytope d t)
      (convexHull ℝ (cyclicPts d t '' S)) → ∀ i,
      cyclicPts d t i ∈ convexHull ℝ (cyclicPts d t '' S) ↔ i ∈ S := by
    refine fun S hS i => ⟨fun hi => ?_, fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
    obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset
      ((mem_extremePoints_face hS.1).2 ⟨hext.ge ⟨i, rfl⟩, hi⟩)
    exact hinj hji ▸ hj
  have him : {H | IsFacet (cyclicPolytope d t) H ∧ ∀ i ∈ T, cyclicPts d t i ∈ H} =
      (fun S : Finset (Fin (N + 1)) => convexHull ℝ (cyclicPts d t '' S)) ''
        ((Finset.univ.powersetCard d).filter fun S => IsGaleEven S ∧ T ⊆ S :
          Finset (Finset (Fin (N + 1)))) := by
    ext H
    constructor
    · rintro ⟨hH, hT⟩
      have h1 := convexHull_image_preimage_of_extremePoints hP hext hH.1
      obtain ⟨S, hS⟩ := (toFinite (cyclicPts d t ⁻¹' H)).exists_finset_coe
      rw [← hS] at h1
      rw [← h1] at hH
      obtain ⟨h3, h4⟩ := (isFacet_cyclicPolytope_iff ht h2 hd).1 hH
      refine ⟨S, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, h3⟩, h4, fun i hi => ?_⟩), h1⟩
      exact Finset.mem_coe.1 (hS.ge (hT i hi))
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hS)
      exact ⟨(isFacet_cyclicPolytope_iff ht h2 hd).2 ⟨(Finset.mem_powersetCard.1 h3).2, h4⟩,
        fun i hi => subset_convexHull ℝ _ ⟨i, h5 hi, rfl⟩⟩
  rw [him, InjOn.ncard_image, ncard_coe_finset]
  intro S hS S' hS' h
  have hfacet : ∀ S ∈ ((Finset.univ.powersetCard d).filter fun S => IsGaleEven S ∧ T ⊆ S :
      Finset (Finset (Fin (N + 1)))), IsFacet (cyclicPolytope d t)
      (convexHull ℝ (cyclicPts d t '' S)) := fun S hS => by
    obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hS
    exact (isFacet_cyclicPolytope_iff ht h2 hd).2 ⟨(Finset.mem_powersetCard.1 h3).2, h4⟩
  ext i
  rw [← hmem S (hfacet S hS), ← hmem S' (hfacet S' hS')]
  exact iff_of_eq (congrArg (cyclicPts d t i ∈ ·) h)

/-- The number of the facets of a cyclic polytope is the number of the sets with `d` elements that
satisfy Gale's evenness condition. -/
theorem ncard_facets_cyclicPolytope (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N) :
    {H | IsFacet (cyclicPolytope d t) H}.ncard =
      ((Finset.univ.powersetCard d).filter fun S : Finset (Fin (N + 1)) => IsGaleEven S).card := by
  simpa using ncard_facets_superset_cyclicPolytope ht h2 hd ∅

end TopComb.Polytopes
