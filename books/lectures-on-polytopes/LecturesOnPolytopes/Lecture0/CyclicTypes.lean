module

public import TopComb.Polytopes.CyclicTypes
public import TopComb.Polytopes.FacetInequalities
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# Lecture 0: the combinatorial type of cyclic polytopes, the example `C_4(8)`

G. M. Ziegler, *Lectures on Polytopes*, 0.6 and 0.7, pp. 11–16.

`cyclicPolytope d t` is the convex hull of the points `cyclicPts d t i = (s, s², …, s^d)`,
`s = t i`, of the moment curve. The parameters `t 0 < ⋯ < t N` are numbered from `0` on, so the
number of the vertices is `N + 1`. The facets of `C_4(8)` are described in the book by a computer
output for the parameters `0, …, 7`; here they are obtained from Gale's evenness condition.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes TopComb.PolytopeTverberg

namespace LecturesOnPolytopes

/-- **Example 0.6, the combinatorial type** (pp. 11 and 15). The combinatorial type of a cyclic
polytope with `n > d ≥ 2` vertices does not depend on the parameters: for two sequences `t`, `s` of
`n` parameters there is an isomorphism of the face lattices that respects the numbering of the
vertices. -/
theorem example_0_6_type {N d : ℕ} (h2 : 2 ≤ d) (hd : d ≤ N) {t s : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) :
    CombinatoriallyEquivalent (cyclicPolytope d t) (cyclicPolytope d s) ∧
      ∃ e : FaceLattice (cyclicPolytope d t) ≃o FaceLattice (cyclicPolytope d s),
        ∀ F i, cyclicPts d s i ∈ (e F).1 ↔ cyclicPts d t i ∈ F.1 := by
  obtain ⟨e, he⟩ := exists_orderIso_cyclicPolytope ht hs h2 hd
  exact ⟨⟨e⟩, e, he⟩

/-- **The facets of `C_4(8)`** (pp. 12–13). The cyclic polytope of dimension `4` with `8` vertices
has `20` facets, each with `4` vertices; every vertex belongs to `10` facets, and any two vertices
belong to at least three facets and are adjacent. -/
theorem page_13_facets {t : Fin 8 → ℝ} (ht : StrictMono t) :
    {H | IsFacet (cyclicPolytope 4 t) H}.ncard = 20 ∧
      (∀ H, IsFacet (cyclicPolytope 4 t) H → (H.extremePoints ℝ).ncard = 4) ∧
      (∀ i, {H | IsFacet (cyclicPolytope 4 t) H ∧ cyclicPts 4 t i ∈ H}.ncard = 10) ∧
      ∀ i j, i ≠ j →
        3 ≤ {H | IsFacet (cyclicPolytope 4 t) H ∧ cyclicPts 4 t i ∈ H ∧ cyclicPts 4 t j ∈ H}.ncard ∧
          IsEdge (cyclicPolytope 4 t) (segment ℝ (cyclicPts 4 t i) (cyclicPts 4 t j)) := by
  have hP : IsPolytope (cyclicPolytope 4 t) := isPolytope_cyclicPolytope 4 t
  have hext := extremePoints_cyclicPolytope (D := 4) ht (by norm_num)
  refine ⟨?_, ?_, fun i => ?_, fun i j hij => ⟨?_, ?_⟩⟩
  · rw [ncard_facets_cyclicPolytope ht (by norm_num) (by norm_num)]
    decide +kernel
  · have h0 : IsSimplicial (cyclicPolytope 4 t) ↔ ∀ F, IsFacet (cyclicPolytope 4 t) F →
        (F.extremePoints ℝ).ncard = affineDim (cyclicPolytope 4 t) := (isSimplicial_tfae hP).out 1 4
    have h1 : affineDim (cyclicPolytope 4 t) = 4 :=
      TopComb.FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht (by norm_num)
    exact fun H hH => (h0.1 (TopComb.FaceNumbers.isSimplicial_hull_cyclicPts ht) H hH).trans h1
  · have h := ncard_facets_superset_cyclicPolytope (d := 4) ht (by norm_num) (by norm_num) {i}
    simp only [Finset.mem_singleton, forall_eq] at h
    rw [h]
    clear h
    revert i
    decide +kernel
  · have h := ncard_facets_superset_cyclicPolytope (d := 4) ht (by norm_num) (by norm_num) {i, j}
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    rw [h]
    clear h
    revert i j
    decide +kernel
  · refine isEdge_segment ⟨hext.ge ⟨j, rfl⟩, fun h => ?_, ?_⟩
    · exact hij (cyclicPts_injective (by norm_num) ht h).symm
    · have h := isFace_convexHull_cyclicPts (D := 4) (k := 2) ht (by norm_num)
        (Finset.card_le_two (a := i) (b := j))
      rwa [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair] at h

/-- The cyclic polytope `C_4(8)` with the parameters `0, …, 7` (p. 11). -/
noncomputable def cyclicFourEight : Set (EuclideanSpace ℝ (Fin 4)) :=
  cyclicPolytope 4 fun i : Fin 8 => (i : ℝ)

/-- The coefficients of the inequalities of `C_4(8)` for the parameters `0, …, 7` (p. 12). -/
def cyclicRows : Fin 20 → Fin 4 → ℤ :=
  ![![-210, 107, -18, 1], ![-140, 83, -16, 1], ![-84, 61, -14, 1], ![-42, 41, -12, 1],
    ![-14, 23, -10, 1], ![6, -11, 6, -1], ![12, -19, 8, -1], ![20, -29, 10, -1],
    ![30, -41, 12, -1], ![42, -55, 14, -1], ![50, -35, 10, -1], ![78, -49, 12, -1],
    ![112, -65, 14, -1], ![152, -83, 16, -1], ![154, -71, 14, -1], ![216, -91, 16, -1],
    ![288, -113, 18, -1], ![342, -119, 18, -1], ![450, -145, 20, -1], ![638, -179, 22, -1]]

/-- The right-hand sides of the inequalities of `C_4(8)` for the parameters `0, …, 7` (p. 12). -/
def cyclicBounds : Fin 20 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 40, 60, 84, 120, 180, 252, 360, 504, 840]

/-- **The inequalities of `C_4(8)`** (p. 12). For the parameters `0, …, 7` the cyclic polytope of
dimension `4` is the set of the solutions of the `20` inequalities with the coefficients
`cyclicRows` and the right-hand sides `cyclicBounds`. Different inequalities define different
facets, and every facet is defined by one of them; so none of them can be omitted. -/
theorem page_12_inequalities :
    cyclicFourEight = {x | ∀ r, ∑ j, (cyclicRows r j : ℝ) * x j ≤ cyclicBounds r} ∧
      (Function.Injective fun r =>
        {x ∈ cyclicFourEight | ∑ j, (cyclicRows r j : ℝ) * x j = cyclicBounds r}) ∧
      {H | IsFacet cyclicFourEight H} =
        range fun r =>
          {x ∈ cyclicFourEight | ∑ j, (cyclicRows r j : ℝ) * x j = cyclicBounds r} := by
  rw [cyclicFourEight]
  have ht : StrictMono fun i : Fin 8 => (i : ℝ) := fun i j h =>
    Nat.cast_lt.2 (Fin.lt_def.1 h)
  have hPp : IsPolytope (cyclicPolytope 4 fun i : Fin 8 => (i : ℝ)) := isPolytope_cyclicPolytope 4 _
  have hext := extremePoints_cyclicPolytope (D := 4) ht (by norm_num)
  let l : Fin 20 → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := fun r =>
    ∑ j, (cyclicRows r j : ℝ) • EuclideanSpace.proj j
  have hl : ∀ r x, l r x = ∑ j, (cyclicRows r j : ℝ) * x j := fun r x => by simp [l]
  -- the values of the rows at the vertices
  have hval : ∀ r i, l r (cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) i) =
      ((∑ j : Fin 4, cyclicRows r j * (i : ℤ) ^ (j.val + 1) : ℤ) : ℝ) := fun r i => by
    rw [hl]
    push_cast
    rfl
  have h1 : ∀ r, ∀ i : Fin 8, ∑ j : Fin 4, cyclicRows r j * (i : ℤ) ^ (j.val + 1) ≤
      cyclicBounds r := by decide +kernel
  let S : Fin 20 → Finset (Fin 8) := fun r => Finset.univ.filter fun i =>
    ∑ j : Fin 4, cyclicRows r j * (i : ℤ) ^ (j.val + 1) = cyclicBounds r
  have h2 : ∀ r, (S r).card = 4 ∧ IsGaleEven (S r) := by decide +kernel
  have h3 : ∀ T ∈ Finset.univ.powersetCard 4, IsGaleEven T → ∃ r, S r = T := by decide +kernel
  have h4 : Function.Injective S := by decide +kernel
  have hle : ∀ r, ∀ x ∈ cyclicPolytope 4 (fun i : Fin 8 => (i : ℝ)), l r x ≤ cyclicBounds r := by
    intro r x hx
    refine convexHull_min (t := {x | l r x ≤ cyclicBounds r}) ?_
      (convex_halfSpace_le (l r).toLinearMap.isLinear _) hx
    rintro _ ⟨i, rfl⟩
    change l r _ ≤ _
    rw [hval]
    exact_mod_cast h1 r i
  -- the face of a row is the hull of the points with the indices in `S r`
  have hface : ∀ r, {x ∈ cyclicPolytope 4 (fun i : Fin 8 => (i : ℝ)) | l r x = cyclicBounds r} =
      convexHull ℝ (cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) '' S r) := by
    intro r
    have hF := isFace_setOf_eq_zero (P := cyclicPolytope 4 fun i : Fin 8 => (i : ℝ))
      (functionalSub (l r) (cyclicBounds r)) fun x hx => by simpa using hle r x hx
    simp only [functionalSub_apply, sub_eq_zero] at hF
    rw [← convexHull_image_preimage_of_extremePoints hPp hext hF]
    congr 2
    ext i
    simp only [mem_preimage, mem_ofPred_eq, hval, S, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [Int.cast_inj]
    exact and_iff_right (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hfac : ∀ H, IsFacet (cyclicPolytope 4 fun i : Fin 8 => (i : ℝ)) H →
      ∃ r, H = {x ∈ cyclicPolytope 4 (fun i : Fin 8 => (i : ℝ)) | l r x = cyclicBounds r} := by
    intro H hH
    have h5 := convexHull_image_preimage_of_extremePoints hPp hext hH.1
    obtain ⟨T, hT⟩ := (toFinite (cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) ⁻¹' H)).exists_finset_coe
    rw [← hT] at h5
    rw [← h5] at hH
    obtain ⟨h6, h7⟩ := (isFacet_cyclicPolytope_iff ht (by norm_num) (by norm_num)).1 hH
    obtain ⟨r, hr⟩ := h3 T (Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, h6⟩) h7
    exact ⟨r, by rw [hface, hr, h5]⟩
  simp only [← hl]
  refine ⟨eq_setOf_of_forall_facet hPp
    (interior_hull_cyclicPts_nonempty (D := 4) ht.injective (by norm_num)) hle hfac, ?_, ?_⟩
  · intro r r' h
    simp only [hface] at h
    refine h4 (Finset.ext fun i => ?_)
    have hmem : ∀ r, cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) i ∈
        convexHull ℝ (cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) '' S r) ↔ i ∈ S r := fun r => by
      have hi : cyclicPts 4 (fun i : Fin 8 => (i : ℝ)) i ∈
          cyclicPolytope 4 fun i : Fin 8 => (i : ℝ) := subset_convexHull ℝ _ ⟨i, rfl⟩
      rw [← hface, mem_ofPred_eq, hval, Int.cast_inj, and_iff_right hi]
      simp [S]
    rw [← hmem r, ← hmem r', h]
  · refine Subset.antisymm (fun H hH => ?_) ?_
    · obtain ⟨r, rfl⟩ := hfac H hH
      exact ⟨r, rfl⟩
    · rintro _ ⟨r, rfl⟩
      simp only [hface]
      exact (isFacet_cyclicPolytope_iff ht (by norm_num) (by norm_num)).2 (h2 r)

/-- The facets of a polytope of positive dimension `d` are the faces of dimension `d - 1`. -/
theorem setOf_isFacet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : 1 ≤ affineDim P) : {H | IsFacet P H} = {H | IsKFace P (affineDim P - 1) H} := by
  ext H
  constructor
  · rintro ⟨h1, h3, -, h4⟩
    exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, h3, fun h => by rw [h] at h4; omega, by omega⟩

/-- **The number of the facets** (p. 16). No polytope of dimension `d ≥ 2` with `n` vertices has
more facets than the cyclic polytope `C_d(n)`. The book refers to the upper bound theorem in
Section 8.4 for the proof. -/
theorem page_16_facets_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) {d N : ℕ} (h2 : 2 ≤ d)
    (hdim : affineDim P = d) (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) :
    {H | IsFacet P H}.ncard ≤ {H | IsFacet (cyclicPolytope d t) H}.ncard := by
  have hd : d ≤ N := by
    have := faceRank_le_ncard_extremePoints hP
    rw [faceRank_of_nonempty, hdim, hn] at this
    · omega
    · by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, extremePoints_empty, ncard_empty] at hn
      omega
  have hdim' : affineDim (cyclicPolytope d t) = d :=
    TopComb.FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hd
  have h3 := TopComb.SimplicialPolytopes.ncard_isKFace_le_cyclic (j := d - 1) ht h2 hP hdim hn
    (by omega)
  rw [setOf_isFacet_eq (by omega), setOf_isFacet_eq (by omega), hdim, hdim']
  exact h3

end LecturesOnPolytopes
