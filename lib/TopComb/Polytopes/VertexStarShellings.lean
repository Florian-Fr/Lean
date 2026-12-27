module

public import TopComb.FaceNumbers.VertexLinks
public import TopComb.Polytopes.LineShellingExistence

/-!
# Shellings of simplicial polytopes that begin with the star of a vertex

Let `P` be a simplicial polytope of dimension `d + 1` with `n` vertices, and let `h_k` be the
entries of the h-vector of its boundary complex.

* `TopComb.Polytopes.exists_isShellingOrder_vertex_first`: for each vertex `w` the boundary complex
  has a shelling in which the facets that contain `w` come first.
* `TopComb.Polytopes.hNumber_link_le`: `h_k (link w) ≤ h_k` for each vertex `w`.
* `TopComb.Polytopes.succ_mul_hNumber_succ_le`: `(k + 1) h_(k+1) ≤ (n - (d + 1) + k) h_k`, the
  inequality from which P. McMullen derives the bounds `h_k ≤ binom (n - d - 2 + k) k` by induction.

## References

* P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179–184.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 256–257.
-/

public section

open Set Convex PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Polytope
open TopComb.FaceNumbers TopComb.Pseudomanifold TopComb.Rigidity

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

/-- An initial part of `Fin m` that is described by a predicate. -/
theorem exists_forall_iff_lt {m : ℕ} {p : Fin m → Prop} (h : ∀ i j, i ≤ j → p j → p i) :
    ∃ s ≤ m, ∀ i, p i ↔ i.1 < s := by
  classical
  have hex : ∃ s, ∀ i : Fin m, s ≤ i.1 → ¬p i := ⟨m, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun i hi => absurd i.2 (not_lt.2 hi), fun i =>
    ⟨fun hi => not_le.1 fun hle => Nat.find_spec hex i hle hi, fun hi => ?_⟩⟩
  have h1 := Nat.find_min hex hi
  push Not at h1
  obtain ⟨j, hij, hj⟩ := h1
  exact h i j hij hj

/-- The vertices of the boundary complex of a polytope of positive dimension. -/
theorem singleton_mem_boundaryComplex_iff (hP : IsPolytope P) (hd : 1 ≤ affineDim P) {w : E} :
    {w} ∈ boundaryComplex P ↔ w ∈ P.extremePoints ℝ := by
  refine ⟨fun h => by simpa using h.2.1, fun hw => ⟨Finset.singleton_nonempty w, by simpa using hw,
    {w}, (isFace_singleton_iff hP).2 hw, ?_, by simp⟩⟩
  rintro rfl
  rw [affineDim_singleton] at hd
  omega

/-- **Shellings that begin with the star of a vertex** (G. M. Ziegler, *Lectures on Polytopes*, p.
257). The boundary complex of a simplicial polytope of dimension `d + 1` has for each vertex `w` a
shelling in which the facets that contain `w` come first. -/
theorem exists_isShellingOrder_vertex_first (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hd : affineDim P = d + 1) {w : E} (hw : w ∈ P.extremePoints ℝ) :
    ∃ (m s : ℕ) (F : Fin m → Finset E), IsShellingOrder d F ∧ boundaryComplex P = ofFacets F ∧
      0 < s ∧ s ≤ m ∧ ∀ i, w ∈ F i ↔ i.1 < s := by
  classical
  have := finite_facetIndex hP d
  have := Fintype.ofFinite (FacetIndex P d)
  have hne : P.Nonempty := ⟨w, hw.1⟩
  obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hP.convex
  have hx₀P : x₀ ∈ P := intrinsicInterior_subset hx₀
  let W : FaceLattice P := ⟨{w}, (isFace_singleton_iff hP).2 hw⟩
  obtain ⟨c, -, hc, u, u', hl, hu⟩ := exists_isLineShelling_face_first hP hx₀ (G := W) (y := w)
    (by rw [intrinsicInterior_singleton]; exact mem_singleton w) Filter.univ_mem
  -- the facets as elements of the face lattice, and their functionals
  have hfac : ∀ σ : FacetIndex P d, ∃ F : FaceLattice P, F.1 = convexHull ℝ (σ.1 : Set E) ∧
      F ⋖ ⊤ := by
    intro σ
    obtain ⟨h1, h2, h3⟩ := isFace_convexHull hP hsimp σ.2.1
    refine ⟨⟨_, h1⟩, rfl, covBy_top_iff.2 ((isCoatom_iff_isFacet hP (by omega)).2 ?_)⟩
    refine ⟨h1, (Finset.coe_nonempty.2 σ.2.1.1).convexHull, h2, ?_⟩
    rw [affineDim_def, finrank_vectorSpan_convexHull h3 σ.2.2, hd]
  choose Φ hΦ hΦc using hfac
  choose f hf using fun σ => exists_isNormalizedAt hP hx₀ (hΦc σ)
  have hmemσ : ∀ (σ : FacetIndex P d), ∀ v ∈ P.extremePoints ℝ, (v ∈ (Φ σ).1 ↔ v ∈ σ.1) := by
    intro σ v hv
    rw [hΦ σ]
    have h := extremePoints_inter_convexHull hP σ.2.1
    exact ⟨fun h1 => Finset.mem_coe.1 (h ▸ ⟨hv, h1⟩), fun h1 => subset_convexHull ℝ _ h1⟩
  have hf1 : ∀ (σ : FacetIndex P d), ∀ v ∈ P.extremePoints ℝ, (f σ (v - x₀) = 1 ↔ v ∈ σ.1) := by
    intro σ v hv
    rw [(hf σ).apply_eq_one_iff hv.1, hmemσ σ v hv]
  have hΦinj : Function.Injective Φ := fun σ τ h => by
    refine Subtype.ext (Finset.coe_injective ?_)
    rw [← extremePoints_inter_convexHull hP σ.2.1, ← extremePoints_inter_convexHull hP τ.2.1,
      ← hΦ, ← hΦ, h]
  have hspan : ∀ σ : FacetIndex P d,
      Submodule.span ℝ ((fun v => v - x₀) '' (σ.1 : Set E)) = vectorSpan ℝ P := by
    intro σ
    have hli : LinearIndependent ℝ fun v : σ.1 => (v : E) - x₀ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : ∑ v, g v = 0 := by
        have := congrArg (f σ) hg
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_smul, (hf1 σ v (σ.2.1.2.1 v.2)).2 v.2, smul_eq_mul, mul_one]
      have h2 : ∑ v, g v • (v : E) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib] at hg
        rwa [← Finset.sum_smul, h1, zero_smul, sub_zero] at hg
      have hind := (isFace_convexHull hP hsimp σ.2.1).2.2
      intro v
      exact (affineIndependent_iff.1 hind) Finset.univ g h1 h2 v (Finset.mem_univ v)
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact vsub_mem_vectorSpan ℝ (σ.2.1.2.1 hv).1 hx₀P
    · have := finrank_span_eq_card hli
      rw [Fintype.card_coe, σ.2.2] at this
      refine Eq.trans ?_ (this.trans hd.symm)
      rw [image_eq_range]
      rfl
  -- the order of the facets
  have hlt : ∀ σ τ : FacetIndex P d, σ ≠ τ → f τ c < f σ c ∨ f σ c < f τ c := by
    intro σ τ hne
    have h1 : (u ++ u').Pairwise fun F G : FaceLattice P => ∀ f g : StrongDual ℝ E,
        IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c < f c ∨ f c < g c :=
      hl.2.2.imp fun h f g hf hg => Or.inl (h f g hf hg)
    have hsymm : Std.Symm fun F G : FaceLattice P => ∀ f g : StrongDual ℝ E,
        IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c < f c ∨ f c < g c :=
      ⟨fun F G h f g hf hg => (h g f hg hf).symm⟩
    exact h1.forall ((hl.2.1 (Φ σ)).2 (hΦc σ)) ((hl.2.1 (Φ τ)).2 (hΦc τ))
      (hΦinj.ne hne) _ _ (hf σ) (hf τ)
  have hstar : ∀ σ τ : FacetIndex P d, w ∈ σ.1 → w ∉ τ.1 → f τ c < f σ c := by
    intro σ τ hσ hτ
    have h1 : Φ σ ∈ u := (hu _).2 ⟨hΦc σ, singleton_subset_iff.2 ((hmemσ σ w hw).2 hσ)⟩
    have h2 : Φ τ ∈ u' := by
      rcases List.mem_append.1 ((hl.2.1 (Φ τ)).2 (hΦc τ)) with h | h
      · exact absurd ((hmemσ τ w hw).1 (((hu _).1 h).2 rfl)) hτ
      · exact h
    exact (List.pairwise_append.1 hl.2.2).2.2 _ h1 _ h2 _ _ (hf σ) (hf τ)
  have hF : FacetFunctionals d (fun σ : FacetIndex P d => σ.1) (fun v => v - x₀)
      (fun σ => (f σ).toLinearMap) c := by
    refine ⟨fun σ => σ.2.2, fun σ τ v hv => (hf τ).1 v (σ.2.1.2.1 hv).1,
      fun σ τ v hv => hf1 τ v (σ.2.1.2.1 hv), fun σ v hv => ?_, fun σ => ?_, fun σ τ h => ?_⟩
    · obtain ⟨τ, hτ, hτc, hne, hr⟩ := exists_adjacent_facet hP hsimp hd σ.2.1 σ.2.2 hv
      exact ⟨⟨τ, hτ, hτc⟩, fun h => hne (congrArg Subtype.val h), hr⟩
    · rw [hspan, ← direction_affineSpan]
      exact hc
    · by_contra hne
      have h' : f σ c = f τ c := h
      rcases hlt σ τ hne with h1 | h1
      · exact h1.ne h'.symm
      · exact h1.ne h'
  obtain ⟨e, he⟩ := FacetFunctionals.exists_strictAnti hF.injective
  obtain ⟨s, hsm, hs⟩ := exists_forall_iff_lt (p := fun i => w ∈ (e i).1) fun i j hij hj => by
    by_contra hi
    exact absurd (he.antitone hij) (not_le.2 (hstar _ _ hj hi))
  refine ⟨_, s, _, hF.isShellingOrder he, SetLike.ext fun σ => ?_, ?_, hsm, hs⟩
  · rw [mem_boundaryComplex_iff_exists_facet hP hsimp hd, mem_ofFacets_iff]
    exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩,
      fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  · -- the vertex `w` lies in a facet
    have h1 := (singleton_mem_boundaryComplex_iff hP (by omega)).2 hw
    obtain ⟨-, τ, hτ⟩ := (mem_boundaryComplex_iff_exists_facet hP hsimp hd _).1 h1
    have h2 := (hs (e.symm τ)).1 (by simpa using hτ)
    omega

/-- **The h-vector of the link of a vertex** (P. McMullen; G. M. Ziegler, *Lectures on Polytopes*,
p. 257): `0 ≤ h_k (link w) ≤ h_k` for each vertex `w` of a simplicial polytope of dimension
`d + 1`. -/
theorem hNumber_link_le [DecidableEq E] (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hd : affineDim P = d + 1) {w : E} (hw : w ∈ P.extremePoints ℝ) (k : ℕ) :
    0 ≤ (link (boundaryComplex P) {w}).hNumber d k ∧
      (link (boundaryComplex P) {w}).hNumber d k ≤ (boundaryComplex P).hNumber (d + 1) k := by
  obtain ⟨m, s, F, hF, hK, hs0, hsm, hs⟩ := exists_isShellingOrder_vertex_first hP hsimp hd hw
  rw [hK]
  exact hNumber_link_le_of_isShellingOrder hF hs hs0 hsm k

/-- The sum of the h-vectors of the links of the vertices is at most the `n`-fold h-vector of a
simplicial polytope with `n` vertices (G. M. Ziegler, *Lectures on Polytopes*, (8.27b)). -/
theorem sum_hNumber_link_le [DecidableEq E] (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hd : affineDim P = d + 1) (k : ℕ) :
    ∑ v ∈ hP.extremePoints_finite.toFinset, (link (boundaryComplex P) {v}).hNumber d k ≤
      (P.extremePoints ℝ).ncard * (boundaryComplex P).hNumber (d + 1) k := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun v hv =>
    (hNumber_link_le hP hsimp hd (hP.extremePoints_finite.mem_toFinset.1 hv) k).2).trans_eq ?_
  rw [nsmul_eq_mul, ncard_eq_toFinset_card _ hP.extremePoints_finite]

/-- The sum over the vertices of a simplicial polytope of the h-numbers of the links. -/
theorem sum_hNumber_link_boundaryComplex [DecidableEq E] (hP : IsPolytope P)
    (hd : 1 ≤ affineDim P) (d k : ℕ) :
    ∑ v ∈ hP.extremePoints_finite.toFinset, (link (boundaryComplex P) {v}).hNumber d k =
      (k + 1) * (boundaryComplex P).hNumber (d + 1) (k + 1) +
        (d + 1 - k) * (boundaryComplex P).hNumber (d + 1) k := by
  rw [← sum_hNumber_link (finite_boundaryComplex hP) d k]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
  rw [Finite.mem_toFinset, Finite.mem_toFinset, Rigidity.mem_vertices,
    singleton_mem_boundaryComplex_iff hP hd]

/-- **McMullen's inequality** (G. M. Ziegler, *Lectures on Polytopes*, (8.27)): a simplicial
polytope of dimension `d + 1` with `n` vertices satisfies
`(k + 1) h_(k+1) ≤ (n - (d + 1) + k) h_k`. -/
theorem succ_mul_hNumber_succ_le (hP : IsPolytope P) (hsimp : IsSimplicial P)
    (hd : affineDim P = d + 1) (k : ℕ) :
    (k + 1) * (boundaryComplex P).hNumber (d + 1) (k + 1) ≤
      ((P.extremePoints ℝ).ncard - (d + 1) + k) * (boundaryComplex P).hNumber (d + 1) k := by
  classical
  have h1 := sum_hNumber_link_le hP hsimp hd k
  rw [sum_hNumber_link_boundaryComplex hP (by omega)] at h1
  linarith

end TopComb.Polytopes
