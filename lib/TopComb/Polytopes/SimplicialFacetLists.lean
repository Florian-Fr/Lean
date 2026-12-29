module

public import TopComb.Polytopes.CyclicTypes
public import TopComb.Polytopes.FacetCycles
public import TopComb.Polytopes.SimplicialForms

/-!
# Lists of facets of simplicial polytopes

Let `p i` be finitely many points of a space of dimension `d`, and let `𝓕` be a nonempty family of
sets of `d` indices. Assume that for every `W ∈ 𝓕` some affine function is zero at the points `p i`
with `i ∈ W` and positive at the other points, and that for every `W ∈ 𝓕` and `i ∈ W` some member
of `𝓕` contains `W \ {i}` but not `i`. Then the convex hull `P` of the points is a simplicial
polytope of dimension `d`, and its facets are the simplices `conv {p i | i ∈ W}` with `W ∈ 𝓕`. No
determinants have to be computed: the points `p i` with `i ∈ W` are affinely independent because the
functions of the neighbors of `W` separate them. The list is complete because the facet graph of a
polytope is connected and every ridge lies in only two facets.

* `TopComb.Polytopes.IsSimplicialFacetSystem p 𝓕`: the assumption.
* `TopComb.Polytopes.IsSimplicialFacetSystem.isFacet_iff`: **the facets**.
* `TopComb.Polytopes.IsSimplicialFacetSystem.isSimplicial`,
  `TopComb.Polytopes.IsSimplicialFacetSystem.affineDim_eq`,
  `TopComb.Polytopes.IsSimplicialFacetSystem.extremePoints_eq`.
* `TopComb.Polytopes.IsSimplicialFacetSystem.graph_adj_iff`: the graph.
* `TopComb.Polytopes.IsSimplicialFacetSystem.nonempty_orderIso`: a bijection of the indices that
  respects the families gives an isomorphism of the face lattices.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

/-- Points are affinely independent if for each of them some affine function is not zero there but
zero at all others. -/
theorem affineIndependent_of_separating {E κ : Type*} [AddCommGroup E] [Module ℝ E] {p : κ → E}
    (g : κ → E →ᵃ[ℝ] ℝ) (h0 : ∀ i j, j ≠ i → g i (p j) = 0) (h1 : ∀ i, g i (p i) ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff]
  intro s w hw hwp i hi
  have h2 : ∑ e ∈ s, w e * g i (p e) = 0 := by
    have h3 (e : κ) : w e * g i (p e) = (g i).linear (w e • p e) + w e * g i 0 := by
      have h4 : g i (p e) = (g i).linear (p e) + g i 0 := congrFun (g i).decomp (p e)
      rw [h4, map_smul, smul_eq_mul, mul_add]
    simp_rw [h3]
    rw [Finset.sum_add_distrib, ← map_sum, hwp, map_zero, ← Finset.sum_mul, hw, zero_mul, add_zero]
  rw [Finset.sum_eq_single i (fun e _ he => by rw [h0 i e he, mul_zero])
    (fun h => absurd hi h)] at h2
  exact (mul_eq_zero.1 h2).resolve_right (h1 i)

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A system of facets of a simplicial polytope**: a family `𝓕` of sets of `d` indices, where `d`
is the dimension of the space. For each `W ∈ 𝓕` some affine function is zero at the points `p i`
with `i ∈ W` and positive at the other points, and for `i ∈ W` some member of `𝓕` contains `W \ {i}`
but not `i`. Every index lies in some member of `𝓕`. -/
structure IsSimplicialFacetSystem (p : ι → E) (𝓕 : Finset (Finset ι)) : Prop where
  nonempty : 𝓕.Nonempty
  card_eq : ∀ W ∈ 𝓕, W.card = Module.finrank ℝ E
  exists_support : ∀ W ∈ 𝓕, ∃ g : E →ᵃ[ℝ] ℝ, (∀ i ∈ W, g (p i) = 0) ∧ ∀ i ∉ W, 0 < g (p i)
  exists_ridge : ∀ W ∈ 𝓕, ∀ i ∈ W, ∃ W' ∈ 𝓕, (∀ j ∈ W, j ≠ i → j ∈ W') ∧ i ∉ W'
  exists_mem : ∀ i, ∃ W ∈ 𝓕, i ∈ W

namespace IsSimplicialFacetSystem

variable {p : ι → E} {𝓕 : Finset (Finset ι)} {W : Finset ι}

/-- The points of a member of the family are affinely independent. -/
theorem affineIndependent (h : IsSimplicialFacetSystem p 𝓕) (hW : W ∈ 𝓕) :
    AffineIndependent ℝ fun i : W => p i := by
  choose W' hW' h1 h2 using h.exists_ridge W hW
  choose g hg0 hg1 using h.exists_support
  exact affineIndependent_of_separating (fun i : W => g _ (hW' i i.2))
    (fun i j hj => hg0 _ _ _ (h1 i i.2 j j.2 fun h => hj (Subtype.ext h)))
    fun i => (hg1 _ _ _ (h2 i i.2)).ne'

theorem injective (h : IsSimplicialFacetSystem p 𝓕) : Function.Injective p := by
  intro i j hij
  obtain ⟨W, hW, hi⟩ := h.exists_mem i
  obtain ⟨g, hg0, hg1⟩ := h.exists_support W hW
  have hj : j ∈ W := by
    by_contra hj
    exact (hg1 j hj).ne' (hij ▸ hg0 i hi)
  exact congrArg Subtype.val
    ((h.affineIndependent hW).injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)

theorem exists_notMem (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (hW : W ∈ 𝓕) : ∃ j, j ∉ W := by
  obtain ⟨i, hi⟩ : W.Nonempty := Finset.card_pos.1 (by rw [h.card_eq W hW]; exact hd)
  obtain ⟨W', hW', -, h2⟩ := h.exists_ridge W hW i hi
  by_contra! hall
  have h3 : W' ⊂ W := (Finset.ssubset_iff_of_subset fun j _ => hall j).2 ⟨i, hi, h2⟩
  have h4 := Finset.card_lt_card h3
  rw [h.card_eq W hW, h.card_eq W' hW'] at h4
  exact lt_irrefl _ h4

theorem coe_image_affineIndependent (h : IsSimplicialFacetSystem p 𝓕) (hW : W ∈ 𝓕) :
    AffineIndependent ℝ ((↑) : (p '' (W : Set ι)) → E) := by
  have h1 := (h.affineIndependent hW).range
  have h2 : range (fun i : W => p i) = p '' (W : Set ι) := by
    ext x
    simp
  rwa [h2] at h1

/-- The hull of the points of a member of the family has dimension `d - 1`. -/
theorem affineDim_convexHull (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (hW : W ∈ 𝓕) : affineDim (convexHull ℝ (p '' (W : Set ι))) + 1 = Module.finrank ℝ E := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
  have h1 : (W.image p).card = m + 1 := by
    rw [Finset.card_image_of_injective _ h.injective, h.card_eq W hW, hm]
  have h2 := finrank_vectorSpan_convexHull (τ := W.image p)
    (by rw [Finset.coe_image]; exact h.coe_image_affineIndependent hW) h1
  rw [Finset.coe_image] at h2
  rw [hm, affineDim, h2]

theorem mem_convexHull_iff (h : IsSimplicialFacetSystem p 𝓕) (hW : W ∈ 𝓕) {i : ι} :
    p i ∈ convexHull ℝ (p '' (W : Set ι)) ↔ i ∈ W := by
  refine ⟨fun hi => ?_, fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  obtain ⟨g, hg0, hg1⟩ := h.exists_support W hW
  by_contra hiW
  refine (hg1 i hiW).ne' (affine_eq_zero_of_mem_convexHull (g := g) ?_ hi)
  rintro _ ⟨j, hj, rfl⟩
  exact hg0 j hj

theorem subset_of_convexHull_subset (h : IsSimplicialFacetSystem p 𝓕) {V : Finset ι} (hW : W ∈ 𝓕)
    (hVW : convexHull ℝ (p '' (V : Set ι)) ⊆ convexHull ℝ (p '' (W : Set ι))) : V ⊆ W :=
  fun i hi => (h.mem_convexHull_iff hW).1 (hVW (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))

theorem injOn_convexHull (h : IsSimplicialFacetSystem p 𝓕) :
    InjOn (fun W : Finset ι => convexHull ℝ (p '' (W : Set ι))) 𝓕 := fun _ hV _ hW hVW =>
  (h.subset_of_convexHull_subset hW hVW.subset).antisymm
    (h.subset_of_convexHull_subset hV hVW.superset)

theorem convexHull_ne (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (hW : W ∈ 𝓕) : convexHull ℝ (p '' (W : Set ι)) ≠ convexHull ℝ (range p) := by
  obtain ⟨j, hj⟩ := h.exists_notMem hd hW
  intro heq
  exact hj ((h.mem_convexHull_iff hW).1 (heq ▸ subset_convexHull ℝ _ ⟨j, rfl⟩))

theorem convexHull_nonempty (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (hW : W ∈ 𝓕) : (convexHull ℝ (p '' (W : Set ι))).Nonempty := by
  obtain ⟨i, hi⟩ : W.Nonempty := Finset.card_pos.1 (by rw [h.card_eq W hW]; exact hd)
  exact ⟨_, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

variable [Finite ι]

variable [FiniteDimensional ℝ E]

/-- The members of the family give faces. -/
theorem isFace (h : IsSimplicialFacetSystem p 𝓕) (hW : W ∈ 𝓕) :
    IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' (W : Set ι))) := by
  obtain ⟨g, hg0, hg1⟩ := h.exists_support W hW
  let g' : E →ᴬ[ℝ] ℝ := ⟨-g, (-g).continuous_of_finiteDimensional⟩
  have hg' : ∀ x, g' x = -g x := fun _ => rfl
  have hle : ∀ x ∈ convexHull ℝ (range p), g' x ≤ 0 := by
    intro x hx
    rw [hg', neg_nonpos]
    refine convexHull_min (t := g ⁻¹' Ici 0) ?_ ((convex_Ici (0 : ℝ)).affine_preimage g) hx
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ W
    · exact (hg0 i hi).ge
    · exact (hg1 i hi).le
  have h1 := isFace_setOf_eq_zero g' hle
  have h2 : {x ∈ convexHull ℝ (range p) | g' x = 0} = convexHull ℝ (p '' (W : Set ι)) := by
    refine Subset.antisymm ?_ fun x hx => ⟨convexHull_mono (image_subset_range _ _) hx, ?_⟩
    · rw [Convex.IsFace.eq_convexHull_extremePoints (isPolytope_convexHull_range p) h1]
      refine convexHull_mono ?_
      rintro x ⟨hx, -, hx0⟩
      obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
      rw [hg', neg_eq_zero] at hx0
      by_contra hi
      exact (hg1 i fun hiW => hi ⟨i, hiW, rfl⟩).ne' hx0
    · rw [hg', neg_eq_zero]
      refine affine_eq_zero_of_mem_convexHull (g := g) ?_ hx
      rintro _ ⟨j, hj, rfl⟩
      exact hg0 j hj
  rwa [h2] at h1

/-- **The hull has the dimension of the space.** -/
theorem affineDim_eq (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) :
    affineDim (convexHull ℝ (range p)) = Module.finrank ℝ E := by
  obtain ⟨W, hW⟩ := h.nonempty
  have hP := isPolytope_convexHull_range p
  refine le_antisymm (Submodule.finrank_le _) ?_
  have hne := h.convexHull_nonempty hd hW
  have h1 := faceRank_lt hP (F := ⟨_, h.isFace hW⟩) (G := ⟨_, isFace_self _⟩)
    (lt_of_le_of_ne (h.isFace hW).subset fun heq =>
      h.convexHull_ne hd hW (congrArg Subtype.val heq))
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty (hne.mono (h.isFace hW).subset)] at h1
  have h2 := h.affineDim_convexHull hd hW
  omega

/-- The members of the family give facets. -/
theorem isFacet (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) (hW : W ∈ 𝓕) :
    IsFacet (convexHull ℝ (range p)) (convexHull ℝ (p '' (W : Set ι))) :=
  ⟨h.isFace hW, h.convexHull_nonempty hd hW, h.convexHull_ne hd hW, by
    rw [h.affineDim_eq hd]
    exact h.affineDim_convexHull hd hW⟩

/-- A facet that is adjacent to a facet of the list is in the list. -/
private theorem exists_of_adj (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    {F G : {F : Set E // IsFacet (convexHull ℝ (range p)) F}}
    (hFG : (facetGraph (convexHull ℝ (range p))).Adj F G)
    (hF : ∃ W ∈ 𝓕, F.1 = convexHull ℝ (p '' (W : Set ι))) :
    ∃ W ∈ 𝓕, G.1 = convexHull ℝ (p '' (W : Set ι)) := by
  obtain ⟨W, hW, hFW⟩ := hF
  have hP := isPolytope_convexHull_range p
  rw [facetGraph_adj] at hFG
  obtain ⟨hne, hr⟩ := hFG
  have hK : IsFace (convexHull ℝ (range p)) (F.1 ∩ G.1) := F.2.1.inter G.2.1
  -- some point of `W` is not in the common face
  obtain ⟨i, hi, hiK⟩ : ∃ i ∈ W, p i ∉ F.1 ∩ G.1 := by
    by_contra! hall
    have h1 : F.1 ⊆ G.1 := by
      conv_lhs => rw [hFW]
      refine convexHull_min ?_ (G.2.1.convex hP.convex)
      rintro _ ⟨i, hi, rfl⟩
      exact (hall i hi).2
    exact hne (Subtype.ext (F.2.eq_of_subset hP G.2.1 G.2.2.2.1 h1))
  obtain ⟨W', hW', h1, h2⟩ := h.exists_ridge W hW i hi
  have hKW' : F.1 ∩ G.1 ⊆ convexHull ℝ (p '' (W' : Set ι)) := by
    rw [Convex.IsFace.eq_convexHull_extremePoints hP hK]
    refine convexHull_mono ?_
    rintro x ⟨hx, hxK⟩
    obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
    have hj : j ∈ W := (h.mem_convexHull_iff hW).1 (hFW ▸ hxK.1)
    exact ⟨j, h1 j hj fun hji => hiK (hji ▸ hxK), rfl⟩
  have hFW' : F.1 ≠ convexHull ℝ (p '' (W' : Set ι)) := fun heq =>
    h2 ((h.mem_convexHull_iff hW').1 (heq ▸ hFW ▸ (h.mem_convexHull_iff hW).2 hi))
  rcases facet_eq_or_eq_of_ridge hP hK hr F.2 (h.isFacet hd hW') G.2 hFW' inter_subset_left hKW'
    inter_subset_right with h3 | h3
  · exact absurd (Subtype.ext h3.symm) hne
  · exact ⟨W', hW', h3⟩

/-- **The facets of the hull are the hulls of the members of the family.** -/
theorem isFacet_iff (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) {F : Set E} :
    IsFacet (convexHull ℝ (range p)) F ↔ ∃ W ∈ 𝓕, F = convexHull ℝ (p '' (W : Set ι)) := by
  refine ⟨fun hF => ?_, fun ⟨W, hW, hF⟩ => hF ▸ h.isFacet hd hW⟩
  have hP := isPolytope_convexHull_range p
  obtain ⟨W, hW⟩ := h.nonempty
  have h1 := (reachable_facets hP (by rw [h.affineDim_eq hd]; exact hd) (isFace_empty _)
    (F := ⟨_, h.isFacet hd hW⟩) (G := ⟨F, hF⟩) (empty_subset _) (empty_subset _)).map
      (SimpleGraph.Embedding.induce _).toHom
  obtain ⟨q⟩ := h1
  have key : ∀ (A B : {F : Set E // IsFacet (convexHull ℝ (range p)) F})
      (_ : (facetGraph (convexHull ℝ (range p))).Walk A B),
      (∃ W ∈ 𝓕, A.1 = convexHull ℝ (p '' (W : Set ι))) →
        ∃ W ∈ 𝓕, B.1 = convexHull ℝ (p '' (W : Set ι)) := by
    intro A B q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hA => ih (h.exists_of_adj hd hadj hA)
  exact key _ _ q ⟨W, hW, rfl⟩

/-- The number of facets is the number of members of the family. -/
theorem ncard_facets (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) :
    {F | IsFacet (convexHull ℝ (range p)) F}.ncard = 𝓕.card := by
  have h1 : {F | IsFacet (convexHull ℝ (range p)) F} =
      (fun W : Finset ι => convexHull ℝ (p '' (W : Set ι))) '' (𝓕 : Set (Finset ι)) := by
    ext F
    rw [mem_ofPred_eq, h.isFacet_iff hd]
    exact ⟨fun ⟨W, hW, hF⟩ => ⟨W, hW, hF.symm⟩, fun ⟨W, hW, hF⟩ => ⟨W, hW, hF.symm⟩⟩
  rw [h1, h.injOn_convexHull.ncard_image, ncard_coe_finset]

/-- **The hull is a simplicial polytope.** -/
theorem isSimplicial (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) :
    IsSimplicial (convexHull ℝ (range p)) := by
  classical
  refine ((isSimplicial_tfae (isPolytope_convexHull_range p)).out 1 2).2 fun F hF => ?_
  obtain ⟨W, hW, rfl⟩ := (h.isFacet_iff hd).1 hF
  rw [isSimplex_iff_exists]
  exact ⟨W.image p, by
    have := h.coe_image_affineIndependent hW
    rw [← Finset.coe_image] at this
    exact this, by rw [Finset.coe_image]⟩

/-- **All points are vertices.** -/
theorem extremePoints_eq (h : IsSimplicialFacetSystem p 𝓕) :
    (convexHull ℝ (range p)).extremePoints ℝ = range p := by
  refine extremePoints_convexHull_subset.antisymm ?_
  rintro _ ⟨i, rfl⟩
  have hP := isPolytope_convexHull_range p
  obtain ⟨W, hW, hi⟩ := h.exists_mem i
  have h1 : IsFace (convexHull ℝ (p '' (W : Set ι))) (convexHull ℝ {p i}) :=
    isExposed_convexHull_subset (h.coe_image_affineIndependent hW)
      (singleton_subset_iff.2 ⟨i, hi, rfl⟩)
  rw [convexHull_singleton] at h1
  exact (isFace_singleton_iff hP).1 ((h.isFace hW).trans hP h1)

theorem ncard_extremePoints (h : IsSimplicialFacetSystem p 𝓕) :
    ((convexHull ℝ (range p)).extremePoints ℝ).ncard = Nat.card ι := by
  rw [h.extremePoints_eq, ← image_univ, ncard_image_of_injective _ h.injective, ncard_univ]

/-- The faces of the boundary complex are the subsets of the members of the family. -/
theorem image_mem_boundaryComplex_iff [DecidableEq E] (h : IsSimplicialFacetSystem p 𝓕)
    (hd : 1 ≤ Module.finrank ℝ E) {σ : Finset ι} :
    σ.image p ∈ boundaryComplex (convexHull ℝ (range p)) ↔ σ.Nonempty ∧ ∃ W ∈ 𝓕, σ ⊆ W := by
  rw [mem_boundaryComplex_iff_isFacet (isPolytope_convexHull_range p), Finset.image_nonempty,
    h.extremePoints_eq, Finset.coe_image]
  refine and_congr_right fun _ => ⟨fun ⟨_, H, hH, hσ⟩ => ?_, fun ⟨W, hW, hσ⟩ =>
    ⟨image_subset_range _ _, _, h.isFacet hd hW, (image_mono hσ).trans (subset_convexHull ℝ _)⟩⟩
  obtain ⟨W, hW, rfl⟩ := (h.isFacet_iff hd).1 hH
  exact ⟨W, hW, fun i hi => (h.mem_convexHull_iff hW).1 (hσ ⟨i, hi, rfl⟩)⟩

/-- The number of the faces with `k + 1` vertices. -/
theorem augFaceCount_succ_eq (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (k : ℕ) : (boundaryComplex (convexHull ℝ (range p))).augFaceCount (k + 1) =
      {σ : Finset ι | σ.card = k + 1 ∧ ∃ W ∈ 𝓕, σ ⊆ W}.ncard := by
  classical
  rw [PreAbstractSimplicialComplex.augFaceCount_succ, PreAbstractSimplicialComplex.faceCount_def,
    ← ncard_image_of_injective _ (Finset.image_injective h.injective)]
  congr 1
  ext τ
  constructor
  · rintro ⟨hτ, hc⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : Finset ι, σ.image p = τ := by
      have h1 : (τ : Set E) ⊆ range p := by
        rw [← h.extremePoints_eq]
        exact hτ.2.1
      obtain ⟨S, hS⟩ := subset_range_iff_exists_image_eq.1 h1
      refine ⟨S.toFinite.toFinset, ?_⟩
      rw [← Finset.coe_inj, Finset.coe_image, Finite.coe_toFinset, hS]
    exact ⟨σ, ⟨by rw [← hc, Finset.card_image_of_injective _ h.injective],
      ((h.image_mem_boundaryComplex_iff hd).1 hτ).2⟩, rfl⟩
  · rintro ⟨σ, ⟨hc, hσ⟩, rfl⟩
    exact ⟨(h.image_mem_boundaryComplex_iff hd).2 ⟨Finset.card_pos.1 (by omega), hσ⟩, by
      rw [Finset.card_image_of_injective _ h.injective, hc]⟩

/-- **The graph of the hull**: two points are adjacent if and only if they lie in a common member of
the family. -/
theorem graph_adj_iff (h : IsSimplicialFacetSystem p 𝓕) (hd : 2 ≤ Module.finrank ℝ E)
    {u v : (convexHull ℝ (range p)).extremePoints ℝ} {i j : ι} (hu : (u : E) = p i)
    (hv : (v : E) = p j) :
    (graph (convexHull ℝ (range p))).Adj u v ↔ i ≠ j ∧ ∃ W ∈ 𝓕, i ∈ W ∧ j ∈ W := by
  classical
  have hP := isPolytope_convexHull_range p
  rw [graph_adj, hu, hv, ← convexHull_pair, Ne, Subtype.ext_iff, hu, hv, h.injective.eq_iff]
  refine and_congr_right fun hij => ?_
  have h1 : (({i, j} : Finset ι).image p : Set E) = {p i, p j} := by simp
  constructor
  · intro hF
    have h2 : ({i, j} : Finset ι).image p ∈ boundaryComplex (convexHull ℝ (range p)) := by
      refine ⟨by simp, ?_, convexHull ℝ {p i, p j}, hF, fun heq => ?_, ?_⟩
      · rw [h1, h.extremePoints_eq]
        exact insert_subset ⟨i, rfl⟩ (singleton_subset_iff.2 ⟨j, rfl⟩)
      · have h3 := h.affineDim_eq (by omega)
        rw [← heq, convexHull_pair, affineDim_segment (h.injective.ne hij)] at h3
        omega
      · rw [h1]
        exact subset_convexHull ℝ _
    obtain ⟨-, W, hW, hσ⟩ := (h.image_mem_boundaryComplex_iff (by omega)).1 h2
    exact ⟨W, hW, hσ (by simp), hσ (by simp)⟩
  · rintro ⟨W, hW, hi, hj⟩
    have h2 := (isFace_convexHull hP (h.isSimplicial (by omega))
      ((h.image_mem_boundaryComplex_iff (by omega) (σ := {i, j})).2 ⟨by simp, W, hW, by
        intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption⟩)).1
    rwa [h1] at h2

/-- The sets of indices that give facets are the members of the family. -/
theorem isFacet_image_iff (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    (S : Set ι) : IsFacet (convexHull ℝ (range p)) (convexHull ℝ (p '' S)) ↔
      S.toFinite.toFinset ∈ 𝓕 := by
  rw [h.isFacet_iff hd]
  constructor
  · rintro ⟨W, hW, hSW⟩
    have h1 : S.toFinite.toFinset = W := by
      ext i
      rw [Finite.mem_toFinset, ← h.mem_convexHull_iff hW, ← hSW]
      refine ⟨fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩, fun hi => ?_⟩
      have h2 : p i ∈ (convexHull ℝ (range p)).extremePoints ℝ := by
        rw [h.extremePoints_eq]
        exact ⟨i, rfl⟩
      obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset
          (convexHull_mono (image_subset_range p S)) ⟨hi, h2⟩)
      rwa [← h.injective hji]
    rwa [h1]
  · exact fun hS => ⟨_, hS, by rw [Finite.coe_toFinset]⟩

/-- **Combinatorial equivalence**: a bijection of the indices that maps one family to the other
gives an isomorphism of the face lattices. -/
theorem nonempty_orderIso {κ E' : Type*} [Finite κ] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {q : κ → E'} {𝓖 : Finset (Finset κ)}
    (h : IsSimplicialFacetSystem p 𝓕) (h' : IsSimplicialFacetSystem q 𝓖)
    (hd : 1 ≤ Module.finrank ℝ E) (hd' : 1 ≤ Module.finrank ℝ E') (σ : ι ≃ κ)
    (hσ : ∀ W, W ∈ 𝓕 ↔ W.map σ.toEmbedding ∈ 𝓖) :
    Nonempty (FaceLattice (convexHull ℝ (range p)) ≃o FaceLattice (convexHull ℝ (range q))) := by
  classical
  have hr : range (q ∘ σ) = range q := σ.surjective.range_comp q
  obtain ⟨e, -⟩ := exists_orderIso_of_isFacet_iff (p := p) (q := q ∘ σ)
    (isPolytope_convexHull_range p) (isPolytope_convexHull_range q) h.extremePoints_eq
    (h'.extremePoints_eq.trans hr.symm) h.injective (h'.injective.comp σ.injective) fun S => by
      rw [h.isFacet_image_iff hd, image_comp, h'.isFacet_image_iff hd', hσ]
      congr! 1
      ext x
      simp
  exact ⟨e⟩

end IsSimplicialFacetSystem

end TopComb.Polytopes
