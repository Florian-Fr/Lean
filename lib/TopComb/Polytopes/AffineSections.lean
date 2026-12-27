module

public import TopComb.Convex.VPolyhedron
public import TopComb.PLMfd.LinearSimplicial
public import TopComb.Polytope.Surjective
public import TopComb.Polytopes.Facets

/-!
# Sections of polytopes by affine subspaces

The faces of the section `P ∩ A` of a polytope `P` by an affine subspace `A` are the sections of
the faces of `P`. A face `G` of `P` is determined by `G ∩ A` if `A` meets its relative interior.

* `TopComb.Polytopes.isPolytope_inter_affineSubspace`: a section of a polytope is a polytope.
* `isFace_inter_affineSubspace_iff`: **the nonempty faces of `P ∩ A` are the sets `G ∩ A` for the
  faces `G` of `P` such that `A` meets the relative interior of `G`**.
* `subset_of_inter_affineSubspace_subset`: the inclusions of such faces can be seen in the section.
* `affineSpan_inter_affineSubspace`: the affine hull of `G ∩ A` is the intersection of the affine
  hull of `G` with `A`.
* `sectionFaceOrderIso`: the face lattice of `P ∩ A` as an ordered set of faces of `P`.
* `faceRank_eq_add_of_covBy`: a function on the faces above `F` that increases by one along cover
  relations is the difference of the ranks.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.1.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G H : Set E}
  {A : AffineSubspace ℝ E}

/-- A face of `P` gives a face of the section of `P` by an affine subspace. -/
theorem isFace_inter_affineSubspace (hG : IsFace P G) (A : AffineSubspace ℝ E) :
    IsFace (P ∩ A) (G ∩ A) := by
  rintro ⟨x, hxG, hxA⟩
  obtain ⟨l, hl⟩ := hG ⟨x, hxG⟩
  refine ⟨l, Subset.antisymm (fun y hy => ?_) fun y hy => ⟨?_, hy.1.2⟩⟩
  · have hy' := hy.1
    rw [hl] at hy'
    exact ⟨⟨hy'.1, hy.2⟩, fun z hz => hy'.2 z hz.1⟩
  · rw [hl] at hxG ⊢
    exact ⟨hy.1.1, fun z hz => (hxG.2 z hz).trans (hy.2 x ⟨hxG.1, hxA⟩)⟩

/-- If the affine subspace `A` meets the relative interior of `G ⊆ P`, then every face of `P` that
contains `G ∩ A` contains `G`. -/
theorem subset_of_inter_affineSubspace_subset (hGP : G ⊆ P)
    (hG : (intrinsicInterior ℝ G ∩ A).Nonempty) (hH : IsFace P H) (h : G ∩ A ⊆ H) : G ⊆ H := by
  obtain ⟨x, hx, hxA⟩ := hG
  exact Polytope.subset_of_isFace_of_mem_intrinsicInterior hH hGP
    (h ⟨intrinsicInterior_subset hx, hxA⟩) hx

/-- If the affine subspace `A` meets the relative interior of `G`, then the affine hull of `G ∩ A`
is the intersection of the affine hull of `G` with `A`. -/
theorem affineSpan_inter_affineSubspace (hG : (intrinsicInterior ℝ G ∩ A).Nonempty) :
    affineSpan ℝ (G ∩ A) = affineSpan ℝ G ⊓ A := by
  refine le_antisymm (le_inf (affineSpan_mono ℝ inter_subset_left)
    (affineSpan_le.2 inter_subset_right)) ?_
  rintro z ⟨hzG, hzA⟩
  obtain ⟨x, hx, hxA⟩ := hG
  have hxG := intrinsicInterior_subset hx
  have hzx : z - x ∈ (affineSpan ℝ G).direction :=
    AffineSubspace.vsub_mem_direction hzG (subset_affineSpan ℝ G hxG)
  obtain ⟨ε, hε, hε0⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hzx).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε0 : (0 : ℝ) < ε := hε0
  have h1 : AffineMap.lineMap x z ε = x + ε • (z - x) := by
    rw [AffineMap.lineMap_apply_module']
    abel
  have h2 : AffineMap.lineMap x z ε ∈ G ∩ A := ⟨h1 ▸ hε, AffineMap.lineMap_mem ε hxA hzA⟩
  have h3 := AffineMap.lineMap_mem ε⁻¹ (subset_affineSpan ℝ (G ∩ A) ⟨hxG, hxA⟩)
    (subset_affineSpan ℝ (G ∩ A) h2)
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hε0.ne', AffineMap.lineMap_apply_one] at h3

variable [FiniteDimensional ℝ E]

/-- A section of a polytope by an affine subspace is a polytope. -/
theorem isPolytope_inter_affineSubspace (hP : IsPolytope P) (A : AffineSubspace ℝ E) :
    IsPolytope (P ∩ A) := by
  rcases (P ∩ A).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isPolytope_empty
  · have h1 : Convex.IsCompactPolyhedron P :=
      isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨h.mono inter_subset_left, hP⟩
    have h2 := h1.isConvexPolyhedron.inter (isConvexPolyhedron_coe_affineSubspace A)
    exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.1
      ⟨h, hP.isCompact.of_isClosed_subset h2.isClosed inter_subset_left, h2⟩).2

/-- A section of a polytope by a hyperplane is a polytope. -/
theorem isPolytope_sep_eq (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsPolytope {x ∈ P | l x = c} := by
  have h := isPolytope_inter_affineSubspace hP ((AffineSubspace.mk' c ⊥).comap l.toAffineMap)
  convert h using 1
  ext x
  simp [sub_eq_zero]

/-- Every nonempty face of the section `P ∩ A` is `G ∩ A` for a face `G` of `P` such that `A` meets
the relative interior of `G`. -/
theorem exists_isFace_inter_affineSubspace (hP : IsPolytope P) (hH : IsFace (P ∩ A) H)
    (hne : H.Nonempty) :
    ∃ G, IsFace P G ∧ (intrinsicInterior ℝ G ∩ A).Nonempty ∧ H = G ∩ A := by
  obtain ⟨x, hx⟩ :=
    hne.intrinsicInterior ((isPolytope_inter_affineSubspace hP A).of_isFace hH).convex
  have hxH := intrinsicInterior_subset hx
  have hxP := hH.subset hxH
  have hG := isFace_minimalFace hP hxP.1
  have hxG := mem_intrinsicInterior_minimalFace hP hxP.1
  refine ⟨minimalFace P x, hG, ⟨x, hxG, hxP.2⟩, Subset.antisymm ?_ ?_⟩
  · exact Polytope.subset_of_isFace_of_mem_intrinsicInterior (isFace_inter_affineSubspace hG A)
      hH.subset ⟨intrinsicInterior_subset hxG, hxP.2⟩ hx
  · rintro y ⟨hyG, hyA⟩
    obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem hxG hyG).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hz : x + ε • (x - y) ∈ P ∩ A := ⟨hG.subset hε, by
      have h := AffineMap.lineMap_mem (-ε) hxP.2 hyA
      rw [AffineMap.lineMap_apply_module'] at h
      rwa [show -ε • (y - x) + x = x + ε • (x - y) by module] at h⟩
    exact hH.isExtreme.2 ⟨hG.subset hyG, hyA⟩ hz hxH (mem_openSegment_add_smul_sub hε0)

/-- **The faces of a section** (compare G. M. Ziegler, *Lectures on Polytopes*, Section 2.1): the
nonempty faces of `P ∩ A` are the sets `G ∩ A` for the faces `G` of `P` such that `A` meets the
relative interior of `G`. -/
theorem isFace_inter_affineSubspace_iff (hP : IsPolytope P) (hne : H.Nonempty) :
    IsFace (P ∩ A) H ↔
      ∃ G, IsFace P G ∧ (intrinsicInterior ℝ G ∩ A).Nonempty ∧ H = G ∩ A :=
  ⟨fun h => exists_isFace_inter_affineSubspace hP h hne,
    fun ⟨_, hG, _, h⟩ => h ▸ isFace_inter_affineSubspace hG A⟩

/-- The face lattice of the section `P ∩ A` is isomorphic to the ordered set of the faces of `P`
that are empty or have a relative interior point in `A`; the isomorphism maps `G` to `G ∩ A`. -/
noncomputable def sectionFaceOrderIso (hP : IsPolytope P) (A : AffineSubspace ℝ E) :
    {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ A).Nonempty} ≃o
      FaceLattice (P ∩ A) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun G => (⟨G.1.1 ∩ A, isFace_inter_affineSubspace G.1.2 A⟩ : FaceLattice (P ∩ A)))
    fun G G' => ⟨fun h => by
      rcases G.2 with hG | hG
      · exact (hG.le.trans bot_le : G.1 ≤ G'.1)
      · exact subset_of_inter_affineSubspace_subset G.1.2.subset hG G'.1.2
          (Subset.trans h inter_subset_left),
      fun h => inter_subset_inter_left _ h⟩) fun K => by
    rcases K.1.eq_empty_or_nonempty with h | h
    · exact ⟨⟨⊥, Or.inl rfl⟩, Subtype.ext ((empty_inter _).trans h.symm)⟩
    · obtain ⟨G, hG, hGA, hK⟩ := exists_isFace_inter_affineSubspace hP K.2 h
      exact ⟨⟨⟨G, hG⟩, Or.inr hGA⟩, Subtype.ext hK.symm⟩

@[simp] theorem coe_sectionFaceOrderIso (hP : IsPolytope P) (A : AffineSubspace ℝ E)
    (G : {G : FaceLattice P // G = ⊥ ∨ (intrinsicInterior ℝ G.1 ∩ A).Nonempty}) :
    (sectionFaceOrderIso hP A G).1 = G.1.1 ∩ A := rfl

/-! ### Ranks -/

/-- **Ranks from cover relations.** Let `r` be a function on the faces of a polytope that contain
the face `F`, with `r F = 0` and `r H = r G + 1` whenever `H` covers `G`. Then `r G` is the
difference of the ranks of `G` and `F`. -/
theorem faceRank_eq_add_of_covBy (hP : IsPolytope P) {F : FaceLattice P} (r : Set.Ici F → ℕ)
    (h0 : r ⊥ = 0) (h1 : ∀ G H, G ⋖ H → r H = r G + 1) (G : Set.Ici F) :
    faceRank G.1.1 = faceRank F.1 + r G := by
  have := Fact.mk hP
  induction hn : faceRank G.1.1 generalizing G with
  | zero =>
    have h : G.1 = ⊥ := Subtype.ext (faceRank_eq_zero_iff.1 hn)
    have hF : F = ⊥ := le_bot_iff.1 (h ▸ G.2)
    have hG : G = ⊥ := Subtype.ext (h.trans hF.symm)
    rw [hG, h0, hF]
    exact faceRank_empty.symm
  | succ n ih =>
    rcases eq_or_lt_of_le (show F ≤ G.1 from G.2) with h | h
    · have hG : G = ⊥ := Subtype.ext h.symm
      rw [hG, h0, h, hn]
    · obtain ⟨K, hFK, hK⟩ := exists_le_covBy_of_lt h
      have h2 := faceRank_covBy hP hK
      have h3 : (⟨K, hFK⟩ : Set.Ici F) ⋖ G :=
        ⟨hK.1, fun c hc hc' => hK.2 (show K < c.1 from hc) (show c.1 < G.1 from hc')⟩
      have h4 : n = faceRank F.1 + r ⟨K, hFK⟩ := ih ⟨K, hFK⟩ (by simp only; omega)
      rw [h1 _ _ h3]
      omega

end TopComb.Polytopes
