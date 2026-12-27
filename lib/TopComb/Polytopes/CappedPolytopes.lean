module

public import TopComb.Polytopes.FacetGluing

/-!
# The face lattice of two polytopes that are glued along a facet, and caps over a facet

* `TopComb.Polytopes.IsFacetGluing.exists_orderIso_union`: **the face lattice of `P ∪ Q` is
  determined by the face lattices of `P` and `Q` and the identification of the faces of the common
  facet.**
* `TopComb.Polytopes.IsBeyond.isFacetGluing_pyramid`: for a point `a` beyond the facet `F` of `Q`
  the pyramid over `F` with apex `a` fits together with `Q`, and the union is the convex hull of `Q`
  and `a` (`TopComb.Polytopes.IsBeyond.pyramid_union_eq`): a **cap over the facet** `F`.
* `TopComb.Polytopes.IsFacetGluing.exists_orderIso_cap`: if a pyramid over `F` is glued to `Q`, the
  result has the face lattice of a cap over the corresponding facet of any polytope with the face
  lattice of `Q`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 8.41.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P Q F G H : Set E}
  {P' Q' F' : Set E'}

namespace IsFacetGluing

theorem isFace_left (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hG : IsFace (P ∪ Q) G) (hGS : G ≠ P ∪ Q) (hGP : G ⊆ P) : IsFace P G ∧ G ≠ P ∧ G ≠ F := by
  rcases ((h.isFace_union_iff hP hQ).1 hG).resolve_left hGS with h1 | ⟨h1, h2, h3⟩
  · exact h1
  · have hGF : G ⊆ F := h.inter_eq ▸ subset_inter hGP h1.subset
    exact ⟨IsExposed.mono hG subset_union_left hGP,
      fun h4 => h.left.2.2.1 (h.left.1.subset.antisymm (h4 ▸ hGF)), h3⟩

theorem isFace_right (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hG : IsFace (P ∪ Q) G) (hGS : G ≠ P ∪ Q) (hGP : ¬G ⊆ P) :
    IsFace Q G ∧ G ≠ Q ∧ G ≠ F :=
  (((h.isFace_union_iff hP hQ).1 hG).resolve_left hGS).resolve_left fun h1 => hGP h1.1.subset

/-- The map of the faces of `P ∪ Q` that is given by maps of the faces of `P` and of `Q`. -/
private theorem exists_monotone_union (h : IsFacetGluing P Q F) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (h' : IsFacetGluing P' Q' F') (hP' : IsPolytope P') (hQ' : IsPolytope Q')
    (eP : FaceLattice P ≃o FaceLattice P') (eQ : FaceLattice Q ≃o FaceLattice Q')
    (hF : ∀ G : FaceLattice P, G.1 = F ↔ (eP G).1 = F')
    (hF' : ∀ G : FaceLattice Q, G.1 = F ↔ (eQ G).1 = F')
    (hc : ∀ (G : FaceLattice P) (H : FaceLattice Q), G.1 = H.1 → (eP G).1 = (eQ H).1) :
    ∃ φ : FaceLattice (P ∪ Q) → FaceLattice (P' ∪ Q'), Monotone φ ∧ φ ⊤ = ⊤ ∧
      (∀ (G : FaceLattice P) (K : FaceLattice (P ∪ Q)), K ≠ ⊤ → K.1 = G.1 →
        φ K ≠ ⊤ ∧ (φ K).1 = (eP G).1) ∧
      ∀ (G : FaceLattice Q) (K : FaceLattice (P ∪ Q)), K ≠ ⊤ → K.1 = G.1 →
        φ K ≠ ⊤ ∧ (φ K).1 = (eQ G).1 := by
  classical
  have hne : ∀ {K : FaceLattice (P ∪ Q)}, K ≠ ⊤ → K.1 ≠ P ∪ Q := fun hK h1 => hK (Subtype.ext h1)
  have h1 : ∀ K : FaceLattice (P ∪ Q), K ≠ ⊤ → ∃ K' : FaceLattice (P' ∪ Q'), K' ≠ ⊤ ∧
      (∀ G : FaceLattice P, K.1 = G.1 → K'.1 = (eP G).1) ∧
      ∀ G : FaceLattice Q, K.1 = G.1 → K'.1 = (eQ G).1 := by
    intro K hK
    by_cases hKP : K.1 ⊆ P
    · obtain ⟨h2, h3, h4⟩ := h.isFace_left hP hQ K.2 (hne hK) hKP
      have h5 : (eP ⟨K.1, h2⟩).1 ≠ P' := fun h6 => h3 (congrArg Subtype.val
        ((map_eq_top_iff eP).1 (Subtype.ext h6 : eP ⟨K.1, h2⟩ = ⊤)))
      have h6 : (eP ⟨K.1, h2⟩).1 ≠ F' := fun h7 => h4 ((hF _).2 h7)
      refine ⟨⟨_, h'.isFace_union hP' hQ' (eP ⟨K.1, h2⟩).2 h5 h6⟩, fun h7 => ?_, fun G hG => ?_,
        fun G hG => ?_⟩
      · exact h5 ((eP ⟨K.1, h2⟩).2.subset.antisymm
          (subset_union_left.trans (congrArg Subtype.val h7).ge))
      · exact congrArg (fun G => (eP G).1) (Subtype.ext hG : (⟨K.1, h2⟩ : FaceLattice P) = G)
      · exact hc _ _ hG
    · obtain ⟨h2, h3, h4⟩ := h.isFace_right hP hQ K.2 (hne hK) hKP
      have h5 : (eQ ⟨K.1, h2⟩).1 ≠ Q' := fun h6 => h3 (congrArg Subtype.val
        ((map_eq_top_iff eQ).1 (Subtype.ext h6 : eQ ⟨K.1, h2⟩ = ⊤)))
      have h6 : (eQ ⟨K.1, h2⟩).1 ≠ F' := fun h7 => h4 ((hF' _).2 h7)
      refine ⟨⟨_, union_comm Q' P' ▸ h'.symm.isFace_union hQ' hP' (eQ ⟨K.1, h2⟩).2 h5 h6⟩,
        fun h7 => ?_, fun G hG => ?_, fun G hG => ?_⟩
      · exact h5 ((eQ ⟨K.1, h2⟩).2.subset.antisymm
          (subset_union_right.trans (congrArg Subtype.val h7).ge))
      · exact absurd (hG ▸ G.2.subset) hKP
      · exact congrArg (fun G => (eQ G).1) (Subtype.ext hG : (⟨K.1, h2⟩ : FaceLattice Q) = G)
  choose φ hφ using h1
  refine ⟨fun K => if hK : K = ⊤ then ⊤ else φ K hK, fun K L hKL => ?_, dite_eq_left rfl,
    fun G K hK hG => ?_, fun G K hK hG => ?_⟩
  · dsimp only
    by_cases hL : L = ⊤
    · rw [dite_eq_left hL]
      exact le_top
    have hK : K ≠ ⊤ := fun h2 => hL (top_le_iff.1 (h2 ▸ hKL))
    rw [dite_eq_right hL, dite_eq_right hK]
    change (φ K hK).1 ⊆ (φ L hL).1
    by_cases hLP : L.1 ⊆ P
    · have h2 := (h.isFace_left hP hQ L.2 (hne hL) hLP).1
      have h3 := (h.isFace_left hP hQ K.2 (hne hK) (Subset.trans hKL hLP)).1
      rw [(hφ K hK).2.1 ⟨K.1, h3⟩ rfl, (hφ L hL).2.1 ⟨L.1, h2⟩ rfl]
      exact eP.monotone (show (⟨K.1, h3⟩ : FaceLattice P) ≤ ⟨L.1, h2⟩ from hKL)
    · have h2 := (h.isFace_right hP hQ L.2 (hne hL) hLP).1
      have h3 : IsFace Q K.1 := IsExposed.mono K.2 subset_union_right (Subset.trans hKL h2.subset)
      rw [(hφ K hK).2.2 ⟨K.1, h3⟩ rfl, (hφ L hL).2.2 ⟨L.1, h2⟩ rfl]
      exact eQ.monotone (show (⟨K.1, h3⟩ : FaceLattice Q) ≤ ⟨L.1, h2⟩ from hKL)
  · dsimp only
    rw [dite_eq_right hK]
    exact ⟨(hφ K hK).1, (hφ K hK).2.1 G hG⟩
  · dsimp only
    rw [dite_eq_right hK]
    exact ⟨(hφ K hK).1, (hφ K hK).2.2 G hG⟩

/-- **The face lattice of the union is glued from the two face lattices.** Let `P`, `Q` fit together
along `F`, and let `P'`, `Q'` fit together along `F'`. Isomorphisms of the face lattices of `P` and
`P'` and of `Q` and `Q'` that agree on the common faces and send `F` to `F'` give an isomorphism of
the face lattices of `P ∪ Q` and `P' ∪ Q'`. -/
theorem exists_orderIso_union (h : IsFacetGluing P Q F) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h' : IsFacetGluing P' Q' F') (hP' : IsPolytope P') (hQ' : IsPolytope Q')
    (eP : FaceLattice P ≃o FaceLattice P') (eQ : FaceLattice Q ≃o FaceLattice Q')
    (hF : (eP ⟨F, h.left.1⟩).1 = F')
    (hc : ∀ (G : FaceLattice P) (H : FaceLattice Q), G.1 = H.1 → (eP G).1 = (eQ H).1) :
    ∃ e : FaceLattice (P ∪ Q) ≃o FaceLattice (P' ∪ Q'),
      (∀ (G : FaceLattice P) (K : FaceLattice (P ∪ Q)), K ≠ ⊤ → K.1 = G.1 → (e K).1 = (eP G).1) ∧
      ∀ (G : FaceLattice Q) (K : FaceLattice (P ∪ Q)), K ≠ ⊤ → K.1 = G.1 →
        (e K).1 = (eQ G).1 := by
  have hFQ : (eQ ⟨F, h.right.1⟩).1 = F' := (hc ⟨F, h.left.1⟩ ⟨F, h.right.1⟩ rfl).symm.trans hF
  have h1 : ∀ G : FaceLattice P, G.1 = F ↔ (eP G).1 = F' := fun G => by
    rw [← hF, ← Subtype.ext_iff, eP.injective.eq_iff, Subtype.ext_iff]
  have h2 : ∀ G : FaceLattice Q, G.1 = F ↔ (eQ G).1 = F' := fun G => by
    rw [← hFQ, ← Subtype.ext_iff, eQ.injective.eq_iff, Subtype.ext_iff]
  -- the inverse maps agree on the common faces as well
  have hc' : ∀ (G : FaceLattice P') (H : FaceLattice Q'), G.1 = H.1 →
      (eP.symm G).1 = (eQ.symm H).1 := by
    intro G H hGH
    have h3 : G.1 ⊆ F' := h'.inter_eq ▸ subset_inter G.2.subset (hGH ▸ H.2.subset)
    have h4 : (eP.symm G).1 ⊆ F := by
      have h5 : eP.symm G ≤ ⟨F, h.left.1⟩ := by
        rw [eP.symm_apply_le]
        change G.1 ⊆ (eP ⟨F, h.left.1⟩).1
        rwa [hF]
      exact h5
    have h5 : IsFace Q (eP.symm G).1 := IsFace.trans hQ h.right.1
      (IsExposed.mono (eP.symm G).2 h.left.1.subset h4)
    have h6 := hc (eP.symm G) ⟨_, h5⟩ rfl
    rw [eP.apply_symm_apply, hGH] at h6
    have h7 : H = eQ ⟨_, h5⟩ := Subtype.ext h6
    rw [h7, eQ.symm_apply_apply]
  obtain ⟨φ, hφ, hφt, hφP, hφQ⟩ := h.exists_monotone_union hP hQ h' hP' hQ' eP eQ h1 h2 hc
  obtain ⟨ψ, hψ, hψt, hψP, hψQ⟩ := h'.exists_monotone_union hP' hQ' h hP hQ eP.symm eQ.symm
    (fun G => by rw [h1, eP.apply_symm_apply]) (fun G => by rw [h2, eQ.apply_symm_apply]) hc'
  have hψφ : ∀ K, ψ (φ K) = K := by
    intro K
    by_cases hK : K = ⊤
    · rw [hK, hφt, hψt]
    rcases ((h.isFace_union_iff hP hQ).1 K.2).resolve_left fun h3 => hK (Subtype.ext h3) with
      ⟨h3, -, -⟩ | ⟨h3, -, -⟩
    · obtain ⟨h4, h5⟩ := hφP ⟨K.1, h3⟩ K hK rfl
      have h6 := (hψP _ _ h4 h5).2
      rw [eP.symm_apply_apply] at h6
      exact Subtype.ext h6
    · obtain ⟨h4, h5⟩ := hφQ ⟨K.1, h3⟩ K hK rfl
      have h6 := (hψQ _ _ h4 h5).2
      rw [eQ.symm_apply_apply] at h6
      exact Subtype.ext h6
  have hφψ : ∀ K, φ (ψ K) = K := by
    intro K
    by_cases hK : K = ⊤
    · rw [hK, hψt, hφt]
    rcases ((h'.isFace_union_iff hP' hQ').1 K.2).resolve_left fun h3 => hK (Subtype.ext h3) with
      ⟨h3, -, -⟩ | ⟨h3, -, -⟩
    · obtain ⟨h4, h5⟩ := hψP ⟨K.1, h3⟩ K hK rfl
      have h6 := (hφP _ _ h4 h5).2
      rw [eP.apply_symm_apply] at h6
      exact Subtype.ext h6
    · obtain ⟨h4, h5⟩ := hψQ ⟨K.1, h3⟩ K hK rfl
      have h6 := (hφQ _ _ h4 h5).2
      rw [eQ.apply_symm_apply] at h6
      exact Subtype.ext h6
  exact ⟨{ toFun := φ
           invFun := ψ
           left_inv := hψφ
           right_inv := hφψ
           map_rel_iff' := fun {K L} => ⟨fun hKL => hψφ K ▸ hψφ L ▸ hψ hKL, fun hKL => hφ hKL⟩ },
    fun G K hK hG => (hφP G K hK hG).2, fun G K hK hG => (hφQ G K hK hG).2⟩

end IsFacetGluing

/-! ### Caps -/

/-- The base of a pyramid is a facet. -/
theorem isFacet_pyramid {a : E} (hF : IsPolytope F) (hne : F.Nonempty)
    (ha : a ∉ affineSpan ℝ F) : IsFacet (pyramid F a) F := by
  have h1 : IsFace (pyramid F a) F := by
    have h2 := (pyramidFaceOrderIso ha (⊤, false)).2
    rwa [coe_pyramidFaceOrderIso_false hF.convex] at h2
  have h2 := faceRank_pyramid ha
  rw [faceRank_of_nonempty hne, faceRank_of_nonempty (hne.mono h1.subset)] at h2
  refine ⟨h1, hne, fun h3 => ?_, by omega⟩
  rw [← h3] at h2
  omega

/-- **The cap over a facet**: for a point `a` beyond the facet `F` of `Q` the pyramid over `F` with
the apex `a` fits together with `Q` along `F`. -/
theorem IsBeyond.isFacetGluing_pyramid {a : E} (ha : IsBeyond Q F a) (hQ : IsPolytope Q)
    (hF : IsFacet Q F) : IsFacetGluing (pyramid F a) Q F := by
  obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
  have h1 : a ∉ affineSpan ℝ F := fun h2 =>
    (ha.lt_apply hl (hFl ▸ hF) fun x hx => (hFl.le hx).2).ne'
      (eq_of_mem_affineSpan (l := l.toLinearMap) (fun x hx => (hFl.le hx).2) h2)
  have h2 := isFacet_pyramid (hQ.of_isFace hF.1) hF.2.1 h1
  refine ((isFacetGluing_iff_isBeyond hQ hF h2).2 ?_).symm
  rintro y ⟨hy, hyF⟩
  rw [pyramid_def, convexHull_insert hF.2.1, (hQ.of_isFace hF.1).convex.convexHull_eq,
    mem_convexJoin] at hy
  obtain ⟨a', ha', x, hx, hy⟩ := hy
  obtain rfl := mem_singleton_iff.1 ha'
  rw [segment_symm, segment_eq_image'] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  refine ha.add_smul_sub hF.1.subset hx (ht.1.lt_of_ne ?_) ht.2
  rintro rfl
  exact hyF (by simpa using hx)

/-- The polytope with a cap over the facet `F` is the convex hull of the polytope and the apex. -/
theorem IsBeyond.pyramid_union_eq {a : E} (ha : IsBeyond Q F a) (hQ : IsPolytope Q)
    (hF : IsFacet Q F) : pyramid F a ∪ Q = convexHull ℝ (insert a Q) := by
  have h := ha.isFacetGluing_pyramid hQ hF
  refine Subset.antisymm (union_subset (convexHull_mono (insert_subset_insert hF.1.subset))
    ((subset_insert a Q).trans (subset_convexHull ℝ _))) ?_
  exact convexHull_min (insert_subset (Or.inl (subset_convexHull ℝ _ (mem_insert a F)))
    subset_union_right) (h.convex_union (convex_convexHull ℝ _) hQ.convex)

/-- **Glued pyramids are caps**: if a pyramid over the facet `F` of `Q` fits together with `Q`, and
if an isomorphism of the face lattices of `Q` and `Q'` sends `F` to `F'`, then the union has the
face lattice of the convex hull of `Q'` and a point beyond `F'`. -/
theorem IsFacetGluing.exists_orderIso_cap {x : E} {a : E'} (h : IsFacetGluing (pyramid F x) Q F)
    (hQ : IsPolytope Q) (hQ' : IsPolytope Q') (eQ : FaceLattice Q ≃o FaceLattice Q')
    (hF : (eQ ⟨F, h.right.1⟩).1 = F') (hF' : IsFacet Q' F') (ha : IsBeyond Q' F' a) :
    Nonempty (FaceLattice (pyramid F x ∪ Q) ≃o FaceLattice (convexHull ℝ (insert a Q'))) := by
  subst hF
  have hFP := hQ.of_isFace h.right.1
  have hFP' := hQ'.of_isFace hF'.1
  have h' := ha.isFacetGluing_pyramid hQ' hF'
  have hx : x ∉ affineSpan ℝ F := by
    intro hx
    have h1 : affineSpan ℝ (pyramid F x) = affineSpan ℝ F := by
      rw [pyramid_def, affineSpan_convexHull, affineSpan_insert_eq_affineSpan ℝ hx]
    exact h.left.2.2.1 (eq_of_affineSpan_eq h.left.1 (isFace_self _) h1.symm)
  have hx' : a ∉ affineSpan ℝ (eQ ⟨F, h.right.1⟩).1 := by
    intro hx
    have h1 : affineSpan ℝ (pyramid (eQ ⟨F, h.right.1⟩).1 a) =
        affineSpan ℝ (eQ ⟨F, h.right.1⟩).1 := by
      rw [pyramid_def, affineSpan_convexHull, affineSpan_insert_eq_affineSpan ℝ hx]
    exact h'.left.2.2.1 (eq_of_affineSpan_eq h'.left.1 (isFace_self _) h1.symm)
  -- the isomorphism of the face lattices of the facets
  let eF : FaceLattice F ≃o FaceLattice (eQ ⟨F, h.right.1⟩).1 :=
    ((iicFaceOrderIso hQ ⟨F, h.right.1⟩).symm.trans (orderIsoIic eQ ⟨F, h.right.1⟩)).trans
      (iicFaceOrderIso hQ' (eQ ⟨F, h.right.1⟩))
  have heF : ∀ (G : FaceLattice F) (H : FaceLattice Q), G.1 = H.1 → (eF G).1 = (eQ H).1 := by
    intro G H hGH
    exact congrArg (fun K => (eQ K).1)
      (Subtype.ext hGH : (⟨G.1, IsFace.trans hQ h.right.1 G.2⟩ : FaceLattice Q) = H)
  let eP := ((pyramidFaceOrderIso hx).symm.trans (eF.prodCongr (OrderIso.refl Bool))).trans
    (pyramidFaceOrderIso hx')
  have heP : ∀ (G : FaceLattice (pyramid F x)) (hG : IsFace F G.1),
      (eP G).1 = (eF ⟨G.1, hG⟩).1 := by
    intro G hG
    have h1 : G = pyramidFaceOrderIso hx (⟨G.1, hG⟩, false) :=
      Subtype.ext (coe_pyramidFaceOrderIso_false hFP.convex hx ⟨G.1, hG⟩).symm
    have h2 : (pyramidFaceOrderIso hx).symm G = (⟨G.1, hG⟩, false) := by
      rw [OrderIso.symm_apply_eq]
      exact h1
    change (pyramidFaceOrderIso hx' (eF ((pyramidFaceOrderIso hx).symm G).1,
      ((pyramidFaceOrderIso hx).symm G).2)).1 = _
    rw [h2]
    exact coe_pyramidFaceOrderIso_false hFP'.convex hx' _
  have hPP : IsPolytope (pyramid F x) := by
    rw [pyramid_eq_convexHull_union]
    exact isPolytope_convexHull_union hFP (isPolytope_singleton _)
  have hPP' : IsPolytope (pyramid (eQ ⟨F, h.right.1⟩).1 a) := by
    rw [pyramid_eq_convexHull_union]
    exact isPolytope_convexHull_union hFP' (isPolytope_singleton _)
  obtain ⟨e, -⟩ := h.exists_orderIso_union hPP hQ h' hPP' hQ' eP eQ
    ((heP ⟨F, h.left.1⟩ (isFace_self F)).trans (heF ⊤ ⟨F, h.right.1⟩ rfl)) fun G H hGH => by
      have h2 : G.1 ⊆ Q := hGH.subset.trans H.2.subset
      have h1 : IsFace F G.1 := IsExposed.mono G.2 h.left.1.subset
        ((subset_inter G.2.subset h2).trans h.inter_eq.subset)
      rw [heP G h1]
      exact heF _ H hGH
  exact ⟨e.trans (FaceLattice.congr (ha.pyramid_union_eq hQ' hF'))⟩

end TopComb.Polytopes
