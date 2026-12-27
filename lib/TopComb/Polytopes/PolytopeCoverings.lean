module

public import TopComb.Polytopes.ComplexConstructions
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.PolarPairing

/-!
# A criterion for coverings by polytopes

* `TopComb.Polytopes.sUnion_eq_of_facets`: **finitely many full-dimensional polytopes with pairwise
  disjoint interiors in a closed convex set `Q` cover `Q` if every facet of one of them either lies
  in the boundary of `Q` or is a facet of another one.**
* `TopComb.Polytopes.sUnion_cells_generated_of_facets`: if in addition the intersection of any two
  of the polytopes is a face of both, then the polytopes with all their faces form a polyhedral
  complex that subdivides `Q`.

A finite list of polytopes with coordinates can be checked in this way: the first condition concerns
pairs of polytopes, the second one the lists of their facets.

For the proof, a point `p` of one of the polytopes is joined by a segment to an interior point `q`
of `Q` that is not covered. If `p` is chosen outside finitely many proper affine subspaces, then the
last covered point of the segment lies in exactly one facet of each polytope that contains it, and
the two polytopes with this facet cover a neighbourhood of the point.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex Topology Filter

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A B F Q : Set E} {x : E}

/-- Near a point of a facet that lies in no other facet, a polytope is a half-space. -/
private theorem exists_eventually_mem (hA : IsPolytope A) (hint : (interior A).Nonempty)
    (hF : IsFacet A F) (hx : x ∈ F) (hx' : ∀ H, IsFacet A H → x ∈ H → H = F) :
    ∃ h : E →ᴬ[ℝ] ℝ, (∀ y ∈ A, h y ≤ 0) ∧ F = {y ∈ A | h y = 0} ∧ ∀ᶠ y in 𝓝 x, h y ≤ 0 → y ∈ A := by
  obtain ⟨l, c, h1, h2⟩ := exists_facet_inequalities_of_interior
    (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 hA).1 hint
  have hle : ∀ H, ∀ y ∈ A, l H y ≤ c H := fun H y hy => (h2.subset hy) H
  refine ⟨functionalSub (l ⟨F, hF⟩) (c ⟨F, hF⟩), fun y hy => ?_, ?_, ?_⟩
  · exact sub_nonpos.2 (hle _ y hy)
  · simpa [sub_eq_zero] using h1 ⟨F, hF⟩
  · have hfin : Finite {H // IsFacet A H} :=
      (hA.finite_faces.subset (t := {H | IsFacet A H}) fun _ hH => hH.1).to_subtype
    have h3 : ∀ H : {H // IsFacet A H}, ∀ᶠ y in 𝓝 x, H.1 ≠ F → l H y ≤ c H := by
      intro H
      by_cases hH : H.1 = F
      · exact Eventually.of_forall fun y h => absurd hH h
      · have hxA := hF.1.subset hx
        have h4 : l H x < c H := (hle H x hxA).lt_of_ne fun h =>
          hH (hx' H.1 H.2 ((h1 H).symm.subset ⟨hxA, h⟩))
        filter_upwards [(l H).continuous.continuousAt.eventually_lt_const h4] with y hy _
        exact hy.le
    filter_upwards [eventually_all.2 h3] with y hy hy'
    rw [h2]
    intro H
    by_cases hH : H.1 = F
    · obtain ⟨H, hH'⟩ := H
      obtain rfl : H = F := hH
      exact sub_nonpos.1 hy'
    · exact hy H hH

/-- Two polytopes with disjoint interiors and a common facet cover a neighbourhood of every point of
the facet that lies in no other facet of the two polytopes. -/
theorem union_mem_nhds_of_common_facet (hA : IsPolytope A) (hB : IsPolytope B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hAB : Disjoint (interior A) (interior B)) (hFA : IsFacet A F) (hFB : IsFacet B F)
    (hx : x ∈ F) (hxA : ∀ H, IsFacet A H → x ∈ H → H = F)
    (hxB : ∀ H, IsFacet B H → x ∈ H → H = F) : A ∪ B ∈ 𝓝 x := by
  obtain ⟨g, hg, hgF, hgx⟩ := exists_eventually_mem hA hAi hFA hx hxA
  obtain ⟨h, hh, hhF, hhx⟩ := exists_eventually_mem hB hBi hFB hx hxB
  obtain ⟨p, hp, hpF⟩ : ∃ p ∈ A, p ∉ F := by
    by_contra hcon
    push Not at hcon
    exact hFA.2.2.1 (hFA.1.subset.antisymm hcon)
  have hgp : g p < 0 := (hg p hp).lt_of_ne fun h0 => hpF (hgF.symm.subset ⟨hp, h0⟩)
  have htop : affineSpan ℝ (insert p F) = ⊤ := by
    rw [affineSpan_insert_facet hFA hp hpF]
    exact affineSpan_eq_top_of_nonempty_interior (hAi.mono (interior_mono (subset_convexHull ℝ A)))
  -- the two functions are proportional
  have hprop : ∀ y, h y = h p / g p * g y := fun y => by
    have h3 := eq_zero_of_mem_affineSpan (h - (h p / g p) • g) (S := insert p F) (fun y hy => ?_)
      (htop.symm ▸ AffineSubspace.mem_top ℝ E y)
    · have h4 : h y - h p / g p * g y = 0 := h3
      linarith
    · change h y - h p / g p * g y = 0
      rcases mem_insert_iff.1 hy with rfl | hy
      · rw [div_mul_cancel₀ _ hgp.ne, sub_self]
      · rw [(hgF.subset hy).2, (hhF.subset hy).2, mul_zero, sub_zero]
  rcases lt_or_ge 0 (h p / g p) with hk | hk
  · -- both polytopes lie on the same side
    exfalso
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hhx
    have hxcl : x ∈ closure (interior A) := by
      rw [hA.convex.closure_interior_eq_closure_of_nonempty_interior hAi]
      exact subset_closure (hFA.1.subset hx)
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.1 hxcl U hUo hxU
    have hsub : U ∩ interior A ⊆ B := fun z hz => hU z hz.1 (by
      rw [hprop z]
      exact mul_nonpos_of_nonneg_of_nonpos hk.le (hg z (interior_subset hz.2)))
    exact disjoint_left.1 hAB hyA
      (interior_maximal hsub (hUo.inter isOpen_interior) ⟨hyU, hyA⟩)
  · filter_upwards [hgx, hhx] with y h1 h2
    rcases le_total (g y) 0 with h3 | h3
    · exact .inl (h1 h3)
    · refine .inr (h2 ?_)
      rw [hprop y]
      exact mul_nonpos_of_nonpos_of_nonneg hk h3

/-- The affine hull of a point and the intersection of two facets is a proper subspace. -/
private theorem affineSpan_insert_inter_ne_top (hA : IsPolytope A) (hint : (interior A).Nonempty)
    {F₁ F₂ : Set E} (h₁ : IsFacet A F₁) (h₂ : IsFacet A F₂) (hne : F₁ ≠ F₂) (q : E) :
    affineSpan ℝ (insert q (F₁ ∩ F₂)) ≠ ⊤ := by
  intro htop
  have hd := affineDim_eq_finrank hint
  have h1 : Module.finrank ℝ (vectorSpan ℝ (insert q (F₁ ∩ F₂))) = Module.finrank ℝ E := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
  have h2 := finrank_vectorSpan_insert_le_set ℝ (F₁ ∩ F₂) q
  have h3 := h₁.2.2.2
  have h4 := h₂.2.2.2
  rcases (F₁ ∩ F₂).eq_empty_or_nonempty with h0 | h0
  · rw [h0, insert_empty_eq, vectorSpan_singleton, finrank_bot] at h1
    omega
  · have h5 : F₁ ∩ F₂ ≠ F₁ := fun h => by
      have h6 : IsFace F₂ F₁ := isFace_of_subset h₁.1 h₂.1 (inter_eq_left.1 h)
      have h7 := affineDim_lt_of_isFace_ne (hA.of_isFace h₂.1).convex h6 h₁.2.1 hne
      omega
    have h6 := affineDim_lt_of_isFace_ne (hA.of_isFace h₁.1).convex
      (isFace_of_subset (h₁.1.inter h₂.1) h₁.1 inter_subset_left) h0 h5
    rw [affineDim_eq_finrank_direction_affineSpan, direction_affineSpan] at h6
    omega

/-- **Coverings by polytopes.** Let `𝒜` be a finite nonempty family of polytopes with interior
points in a closed convex set `Q`, with pairwise disjoint interiors. If every facet of a member of
`𝒜` lies in the boundary of `Q` or is a facet of another member, then the family covers `Q`. -/
theorem sUnion_eq_of_facets (hQ : Convex ℝ Q) (hQc : IsClosed Q) {𝒜 : Set (Set E)}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (h𝒜 : ∀ A ∈ 𝒜, IsPolytope A)
    (hint : ∀ A ∈ 𝒜, (interior A).Nonempty) (hsub : ∀ A ∈ 𝒜, A ⊆ Q)
    (hdisj : 𝒜.Pairwise fun A B => Disjoint (interior A) (interior B))
    (hfacet : ∀ A ∈ 𝒜, ∀ F, IsFacet A F → F ⊆ frontier Q ∨ ∃ B ∈ 𝒜, B ≠ A ∧ IsFacet B F) :
    ⋃₀ 𝒜 = Q := by
  refine (sUnion_subset hsub).antisymm ?_
  have hUc : IsClosed (⋃₀ 𝒜) := hfin.isClosed_sUnion fun A hA => (h𝒜 A hA).isCompact.isClosed
  obtain ⟨A₀, hA₀⟩ := hne
  have hQi : (interior Q).Nonempty := (hint A₀ hA₀).mono (interior_mono (hsub A₀ hA₀))
  suffices h : interior Q ⊆ ⋃₀ 𝒜 by
    calc Q = closure (interior Q) := by
          rw [hQ.closure_interior_eq_closure_of_nonempty_interior hQi, hQc.closure_eq]
      _ ⊆ ⋃₀ 𝒜 := hUc.closure_subset_iff.2 h
  intro q hq
  by_contra hqU
  -- a general point of the first polytope
  have hSfin : {S : AffineSubspace ℝ E | ∃ A ∈ 𝒜, ∃ F₁, IsFacet A F₁ ∧ ∃ F₂, IsFacet A F₂ ∧
      F₁ ≠ F₂ ∧ affineSpan ℝ (insert q (F₁ ∩ F₂)) = S}.Finite := by
    have h1 : (⋃ A ∈ 𝒜, (fun G : Set E × Set E => affineSpan ℝ (insert q (G.1 ∩ G.2))) ''
        ({F | IsFace A F} ×ˢ {F | IsFace A F})).Finite :=
      hfin.biUnion fun A hA => ((h𝒜 A hA).finite_faces.prod (h𝒜 A hA).finite_faces).image _
    refine h1.subset ?_
    rintro S ⟨A, hA, F₁, h₁, F₂, h₂, -, rfl⟩
    exact mem_iUnion₂.2 ⟨A, hA, (F₁, F₂), ⟨h₁.1, h₂.1⟩, rfl⟩
  have htop₀ : affineSpan ℝ A₀ = ⊤ := affineSpan_eq_top_of_nonempty_interior
    ((hint A₀ hA₀).mono (interior_mono (subset_convexHull ℝ A₀)))
  obtain ⟨p, hp, hpS⟩ := exists_mem_intrinsicInterior_not_mem_biUnion
    ((hint A₀ hA₀).mono interior_subset) (h𝒜 A₀ hA₀).convex hSfin.toFinset (fun S hS hle => by
      obtain ⟨A, hA, F₁, h₁, F₂, h₂, h12, rfl⟩ := hSfin.mem_toFinset.1 hS
      exact affineSpan_insert_inter_ne_top (h𝒜 A hA) (hint A hA) h₁ h₂ h12 q
        (top_le_iff.1 (htop₀ ▸ hle)))
  rw [intrinsicInterior_eq_interior htop₀] at hp
  -- the last covered point of the segment
  let γ : ℝ → E := AffineMap.lineMap p q
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hγ0 : γ 0 = p := AffineMap.lineMap_apply_zero p q
  have hγ1 : γ 1 = q := AffineMap.lineMap_apply_one p q
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' ⋃₀ 𝒜) := isCompact_Icc.inter_right (hUc.preimage hγ)
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htU⟩, htmax⟩ := hK.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hγ0]; exact ⟨A₀, hA₀, interior_subset hp⟩⟩
  have ht : t < 1 := ht1.lt_of_ne fun h => hqU (by rw [mem_preimage, h, hγ1] at htU; exact htU)
  have hnhds : ⋃₀ 𝒜 ∉ 𝓝 (γ t) := fun h => by
    have h1 : ∀ᶠ s in 𝓝[>] t, γ s ∈ ⋃₀ 𝒜 :=
      (hγ.continuousAt.eventually h).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs1, hs2⟩ := (h1.and (Ioo_mem_nhdsGT ht)).exists
    exact absurd (htmax ⟨⟨ht0.trans hs1.le, hs2.le⟩, hs⟩) (not_le.2 hs1)
  have hxQ : γ t ∈ interior Q := by
    have h1 : p ∈ interior Q := interior_mono (hsub A₀ hA₀) hp
    exact hQ.interior.lineMap_mem h1 hq ⟨ht0, ht1⟩
  have huniq : ∀ A ∈ 𝒜, ∀ F₁ F₂, IsFacet A F₁ → IsFacet A F₂ → γ t ∈ F₁ → γ t ∈ F₂ → F₁ = F₂ := by
    intro A hA F₁ F₂ h₁ h₂ hx₁ hx₂
    by_contra h12
    refine hpS _ (hSfin.mem_toFinset.2 ⟨A, hA, F₁, h₁, F₂, h₂, h12, rfl⟩) ?_
    have h3 : p = AffineMap.lineMap q (γ t) (1 - t)⁻¹ := by
      have h4 : 1 - t ≠ 0 := by linarith
      have h5 : γ t - q = (1 - t) • (p - q) := by
        change AffineMap.lineMap p q t - q = _
        rw [AffineMap.lineMap_apply_module]
        module
      rw [AffineMap.lineMap_apply, vsub_eq_sub, h5, inv_smul_smul₀ h4, vadd_eq_add, sub_add_cancel]
    rw [h3]
    exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ (mem_insert _ _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem _ ⟨hx₁, hx₂⟩))
  obtain ⟨B, hB, hxB⟩ := htU
  have hxfr : γ t ∈ frontier B := by
    rw [frontier, (h𝒜 B hB).isCompact.isClosed.closure_eq]
    exact ⟨hxB, fun h => hnhds (mem_of_superset (mem_interior_iff_mem_nhds.1 h)
      (subset_sUnion_of_mem hB))⟩
  rw [frontier_eq_sUnion_facets (h𝒜 B hB) (hint B hB)] at hxfr
  obtain ⟨F, hF, hxF⟩ := hxfr
  rcases hfacet B hB F hF with h | ⟨C, hC, hCB, hFC⟩
  · exact (h hxF).2 hxQ
  · refine hnhds (mem_of_superset (union_mem_nhds_of_common_facet (h𝒜 B hB) (h𝒜 C hC) (hint B hB)
      (hint C hC) (hdisj hB hC hCB.symm) hF hFC hxF
      (fun H hH hx => huniq B hB H F hH hF hx hxF) fun H hH hx => huniq C hC H F hH hFC hx hxF) ?_)
    exact union_subset (subset_sUnion_of_mem hB) (subset_sUnion_of_mem hC)

/-- **A criterion for subdivisions.** Let `𝒜` be a finite nonempty family of polytopes with interior
points in a polytope `Q` such that the intersection of any two members is a face of both. If every
facet of a member lies in the boundary of `Q` or is a facet of another member, then the members of
`𝒜` and their faces form a polyhedral complex with the underlying set `Q`. -/
theorem sUnion_cells_generated_of_facets (hQ : IsPolytope Q) {𝒜 : Set (Set E)}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (h𝒜 : ∀ A ∈ 𝒜, IsPolytope A)
    (hint : ∀ A ∈ 𝒜, (interior A).Nonempty) (hsub : ∀ A ∈ 𝒜, A ⊆ Q)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, IsFace A (A ∩ B))
    (hfacet : ∀ A ∈ 𝒜, ∀ F, IsFacet A F → F ⊆ frontier Q ∨ ∃ B ∈ 𝒜, B ≠ A ∧ IsFacet B F) :
    ⋃₀ (GeometricPolyhedralComplex.generated 𝒜 h𝒜 hinter).cells = Q := by
  rw [GeometricPolyhedralComplex.sUnion_cells_generated]
  refine sUnion_eq_of_facets hQ.convex hQ.isCompact.isClosed hfin hne h𝒜 hint hsub ?_ hfacet
  intro A hA B hB hAB
  refine disjoint_left.2 fun y hyA hyB => hAB ?_
  have key : ∀ {A B : Set E}, A ∈ 𝒜 → B ∈ 𝒜 → y ∈ interior A → y ∈ interior B → A ⊆ B := by
    intro A B hA hB hyA hyB
    have h1 := (mem_intrinsicInterior_iff (h𝒜 A hA) (interior_subset hyA)).1
      (interior_subset_intrinsicInterior hyA) _ (hinter A hA B hB)
      ⟨interior_subset hyA, interior_subset hyB⟩
    exact inter_eq_left.1 h1
  exact (key hA hB hyA hyB).antisymm (key hB hA hyB hyA)

end TopComb.Polytopes
