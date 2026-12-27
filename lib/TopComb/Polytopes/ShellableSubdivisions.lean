module

public import TopComb.Polytopes.DiagramLattices
public import TopComb.Polytopes.LineShellingExistence
public import TopComb.Shelling.PartialShellings

/-!
# Shellability of Schlegel diagrams and of regular subdivisions

A finite complex `Γ` is shellable if its face poset, which contains the empty set, is shellable in
the sense of `TopComb.CellShelling.IsShellable`.

* `TopComb.Polytopes.exists_isShelling_schlegelDiagram`: **a shelling of the boundary of `P` with
  the last facet `F` is a shelling of the Schlegel diagram based at `F`**, without the last facet.
  Such shellings exist (`TopComb.Polytopes.exists_isShelling_facet_last`).
* `TopComb.GeometricPolyhedralComplex.IsRegular.isShellable`: **regular subdivisions of polytopes
  are shellable.** The lower facets of a polytope form the beginning of a line shelling for the
  direction that points downwards.
* `TopComb.GeometricPolyhedralComplex.IsSchlegel.isShellable`: **Schlegel diagrams are shellable.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Corollary 8.14.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.CellShelling

namespace TopComb.Polytopes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P F : Set V}

/-- **The boundary of a polytope has a shelling in which a given facet is the last one.** -/
theorem exists_isShelling_facet_last (hP : IsPolytope P) (hF : IsFacet P F) :
    ∃ l : List (FaceLattice P), IsShelling (Iio ⊤) (l ++ [⟨F, hF.1⟩]) := by
  have hFc : (⟨F, hF.1⟩ : FaceLattice P) ⋖ ⊤ :=
    ((isCoatom_iff_isFacet hP hF.affineDim_pos).2 hF).covBy_top
  obtain ⟨u, v, h, hv⟩ := exists_isShelling_face_last hP ⟨F, hF.1⟩
  have h1 : ∀ G, G ∈ v ↔ G = ⟨F, hF.1⟩ := fun G => by
    rw [hv]
    constructor
    · rintro ⟨hG, hFG⟩
      exact (hFc.eq_or_eq hFG hG.le).resolve_right hG.ne
    · rintro rfl
      exact ⟨hFc, le_rfl⟩
  have h2 : v = [⟨F, hF.1⟩] := by
    have h3 : v.Nodup := (List.nodup_append.1 h.nodup).2.1
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup h3 (List.nodup_singleton _)).2 ?_)
    exact fun G => (h1 G).trans List.mem_singleton.symm
  exact ⟨u, h2 ▸ h⟩

/-- A polytope with all its faces is shellable. -/
theorem isShellable_univ_faceLattice (hP : IsPolytope P) :
    IsShellable (univ : Set (FaceLattice P)) := by
  obtain ⟨l, hl⟩ := isShellable_boundary_polytope hP
  have hmax : ∀ a : FaceLattice P, Maximal (· ∈ univ) a ↔ a = ⊤ := fun a =>
    ⟨fun h => top_le_iff.1 (h.2 (mem_univ _) le_top), fun h => ⟨mem_univ _, fun _ _ _ =>
      h ▸ le_top⟩⟩
  refine ⟨[⊤], .intro (fun _ => l) (List.nodup_singleton _) (fun a => ?_) (fun a ha => ?_)
    fun u a v h => ?_⟩
  · rw [hmax, List.mem_singleton]
  · rwa [(hmax a).1 ha]
  · obtain rfl : u = [] := by
      cases u with
      | nil => rfl
      | cons b u => simp at h
    exact ⟨[], l, rfl, by simp⟩

/-- The elements below the facets `G ≠ F` are all faces except `P` and `F`. -/
theorem exists_facet_ne_iff (hP : IsPolytope P) (hF : IsFacet P F) (G : FaceLattice P) :
    (∃ H : FaceLattice P, H ⋖ ⊤ ∧ H.1 ≠ F ∧ G ≤ H) ↔ G ≠ ⊤ ∧ G.1 ≠ F := by
  have hFc := (isCoatom_iff_isFacet hP hF.affineDim_pos (F := ⟨F, hF.1⟩)).2 hF
  constructor
  · rintro ⟨H, hH, hHF, hGH⟩
    refine ⟨fun h => hH.ne (top_le_iff.1 (h ▸ hGH)), fun h => ?_⟩
    have h1 : (⟨F, hF.1⟩ : FaceLattice P) ≤ H := (Subtype.ext h : G = ⟨F, hF.1⟩) ▸ hGH
    exact hHF (congrArg Subtype.val
      ((hFc.covBy_top.eq_or_eq h1 hH.le).resolve_right hH.ne))
  · rintro ⟨h1, h2⟩
    by_contra! h
    have := Fact.mk hP
    obtain ⟨s, hs, hs'⟩ := IsCoatomistic.isGLB_coatoms G
    have h3 : ∀ H ∈ s, H = ⟨F, hF.1⟩ := fun H hH => by
      by_contra hne
      exact h H (hs' H hH).covBy_top (fun h' => hne (Subtype.ext h')) (hs.1 hH)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact h1 (isGLB_empty_iff.1 hs).eq_top
    · rw [(eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, h3⟩ : s = {⟨F, hF.1⟩})] at hs
      exact h2 (congrArg Subtype.val (hs.unique isGLB_singleton))

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex V}
  {P : Set V}

/-- The face poset of a complex as a part of the face lattice of a diagram. -/
def DiagramLattice.ofFaceEmbedding (Γ : GeometricPolyhedralComplex E) :
    Γ.FacePoset ↪o DiagramLattice Γ :=
  OrderEmbedding.ofMapLEIff ofFace fun _ _ => Iff.rfl

/-- Shellability is invariant under combinatorial equivalence. -/
theorem CombinatoriallyEquivalent.isShellable_iff (h : Γ.CombinatoriallyEquivalent Δ) :
    IsShellable (univ : Set Γ.FacePoset) ↔ IsShellable (univ : Set Δ.FacePoset) :=
  isShellable_univ_congr h.some

/-- The face poset of a complex whose cells are faces of `P`, as a part of the face lattice. -/
def facePosetEmbedding (h : ∀ C ∈ Δ.cells, IsFace P C) : Δ.FacePoset ↪o FaceLattice P :=
  OrderEmbedding.ofMapLEIff (fun G => ⟨G.1, by
    rcases G.2 with h0 | hG
    · rw [h0]
      exact isFace_empty P
    · exact h _ hG⟩) fun _ _ => Iff.rfl

/-- A complex whose cells are faces of `P` is shellable if and only if it is shellable as a part of
the face lattice of `P`. -/
theorem isShellable_iff_of_isFace (h : ∀ C ∈ Δ.cells, IsFace P C) :
    IsShellable (univ : Set Δ.FacePoset) ↔
      IsShellable {G : FaceLattice P | G.1 = ∅ ∨ G.1 ∈ Δ.cells} := by
  refine (isShellable_congr_of_image (facePosetEmbedding h) isLowerSet_univ ?_ ?_).symm
  · ext G
    constructor
    · rintro ⟨H, -, rfl⟩
      exact H.2
    · exact fun hG => ⟨⟨G.1, hG⟩, mem_univ _, rfl⟩
  · intro G H hHG hG
    exact FacePoset.mem_of_isFace (Γ := Δ) ⟨G.1, hG⟩
      (Polytopes.isFace_of_subset H.2 G.2 hHG)

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

open GeometricPolyhedralComplex DiagramLattice

section Schlegel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P F : Set V}
  {y : V}

/-- **Shellings of Schlegel diagrams from shellings of the polytope** (G. M. Ziegler, *Lectures on
Polytopes*, Corollary 8.14): if the facets in the list `l`, followed by `F`, form a shelling of the
boundary of `P`, then the corresponding cells form a shelling of the Schlegel diagram based at `F`,
in the same order. -/
theorem exists_isShelling_schlegelDiagram (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) {l : List (FaceLattice P)}
    (hl : IsShelling (Iio ⊤) (l ++ [⟨F, hF.1⟩])) :
    ∃ l' : List (schlegelDiagram hP hF hy).FacePoset, IsShelling univ l' ∧
      l'.map (fun G => schlegelLatticeIso hP hF hy (ofFace G)) = l := by
  have h1 := hl.of_append
  have hmem : ∀ G, G ∈ l ↔ G ⋖ ⊤ ∧ G.1 ≠ F := fun G => by
    have h2 := hl.mem_iff_covBy (a := G)
    rw [List.mem_append, List.mem_singleton] at h2
    constructor
    · intro hG
      refine ⟨h2.1 (.inl hG), fun h => ?_⟩
      exact (List.nodup_append.1 hl.nodup).2.2 G hG _ (List.mem_singleton_self _) (Subtype.ext h)
    · rintro ⟨hG, hGF⟩
      exact (h2.2 hG).resolve_right fun h => hGF (congrArg Subtype.val h)
  have hset : {c | ∃ b ∈ l, c ≤ b} = {G : FaceLattice P | G ≠ ⊤ ∧ G.1 ≠ F} := by
    ext G
    rw [mem_ofPred_eq, mem_ofPred_eq, ← exists_facet_ne_iff hP hF]
    exact exists_congr fun H => by rw [hmem, and_assoc]
  let φ : (schlegelDiagram hP hF hy).FacePoset ↪o FaceLattice P :=
    (ofFaceEmbedding _).trans (schlegelLatticeIso hP hF hy).toOrderEmbedding
  have himage : φ '' univ = {c | ∃ b ∈ l, c ≤ b} := by
    rw [hset]
    ext G
    constructor
    · rintro ⟨H, -, rfl⟩
      refine ⟨fun h => face_ne_top H ((map_eq_top_iff (schlegelLatticeIso hP hF hy)).1 h),
        fun h => ?_⟩
      have h2 : schlegelLatticeIso hP hF hy (ofFace H) = schlegelLatticeIso hP hF hy base :=
        Subtype.ext h
      exact nomatch (schlegelLatticeIso hP hF hy).injective h2
    · rintro ⟨hG, hGF⟩
      obtain ⟨x, rfl⟩ := (schlegelLatticeIso hP hF hy).surjective G
      cases x with
      | ofFace H => exact ⟨H, mem_univ _, rfl⟩
      | base => exact (hGF rfl).elim
      | top => exact (hG rfl).elim
  obtain ⟨l', hl', h3⟩ := h1.exists_map_eq φ
    (fun a b hba ⟨c, hc, hac⟩ => ⟨c, hc, hba.trans hac⟩) himage isLowerSet_univ
  exact ⟨l', h3, hl'⟩

end Schlegel

section Lower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set (E × ℝ)}

/-- If the vertical direction is parallel to the affine hull of `P`, then the projection reduces the
dimension by one. -/
theorem affineDim_fst_image_add_one (h : ((0 : E), (1 : ℝ)) ∈ vectorSpan ℝ P) :
    affineDim (Prod.fst '' P) + 1 = affineDim P := by
  have h1 : vectorSpan ℝ (Prod.fst '' P) = (vectorSpan ℝ P).map (LinearMap.fst ℝ E ℝ) :=
    ((LinearMap.fst ℝ E ℝ).toAffineMap.map_vectorSpan (s := P)).symm
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.fst ℝ E ℝ).domRestrict (vectorSpan ℝ P))
  rw [LinearMap.range_domRestrict, ← h1] at h2
  have h3 : LinearMap.ker ((LinearMap.fst ℝ E ℝ).domRestrict (vectorSpan ℝ P)) =
      Submodule.span ℝ {(⟨(0, 1), h⟩ : vectorSpan ℝ P)} := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hz
      have hz' : z.1.1 = 0 := hz
      exact ⟨z.1.2, Subtype.ext (Prod.ext (by simp [hz']) (by simp))⟩
    · rintro ⟨a, rfl⟩
      simp
  rw [h3, finrank_span_singleton fun h' => one_ne_zero
    (congrArg (fun z : vectorSpan ℝ P => z.1.2) h')] at h2
  exact h2

/-- **The complex of the lower faces of a polytope is shellable.** -/
theorem isShellable_lowerFaces (hP : IsPolytope P) :
    IsShellable {G : FaceLattice P | G.1 = ∅ ∨ IsLowerFace P G.1} := by
  by_cases hc : ((0 : E), (1 : ℝ)) ∈ vectorSpan ℝ P
  · have hne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hc
    have hdim := affineDim_fst_image_add_one hc
    have hdP : 1 ≤ affineDim P := by omega
    have hU := sUnion_cells_lowerComplex hP
    have hfin := finite_cells_lowerComplex hP
    have hconv : Convex ℝ (⋃₀ (lowerComplex hP).cells) :=
      hU.symm ▸ hP.convex.linear_image (LinearMap.fst ℝ E ℝ)
    -- every lower face lies in a lower facet
    have hfacet : ∀ G, IsLowerFace P G → ∃ H, IsLowerFace P H ∧ IsFacet P H ∧ G ⊆ H := by
      intro G hG
      obtain ⟨C, hC, hGC, hdC⟩ := exists_superset_affineDim_eq hfin hconv rfl
        (lowerFaceOrderIso hP ⟨G, hG⟩).2
      obtain ⟨H, hH⟩ := (lowerFaceOrderIso hP).surjective ⟨C, hC⟩
      have h1 : affineDim H.1 = affineDim C := by
        have h2 := GeometricPolyhedralComplex.affineDim_orderIso (Γ := lowerFaceComplex hP)
          (Δ := lowerComplex hP) (lowerFaceOrderIso hP) H
        exact h2.symm.trans (congrArg affineDim (congrArg Subtype.val hH :))
      have h2 : affineDim H.1 + 1 = affineDim P := by
        rw [h1, hdC, hU, hdim]
      refine ⟨H.1, H.2, ⟨H.2.1, H.2.2.1, fun h => by rw [h] at h2; omega, h2⟩, ?_⟩
      exact (lowerFaceOrderIso hP).le_iff_le.1 (show lowerFaceOrderIso hP ⟨G, hG⟩ ≤
        lowerFaceOrderIso hP H from hH ▸ hGC)
    have hc' : ((0 : E), (-1 : ℝ)) ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]
      simpa using Submodule.neg_mem _ hc
    obtain ⟨u, v, h, hu⟩ := exists_isShelling_direction hP hc'
    have hu' : ∀ H, H ∈ u ↔ IsFacet P H.1 ∧ IsLowerFace P H.1 := fun H => by
      rw [hu, covBy_top_iff, isCoatom_iff_isFacet hP hdP, isLowerFace_iff_functional hP]
      have hneg : ∀ f : StrongDual ℝ (E × ℝ), f (0, -1) = -f (0, 1) := fun f => by
        rw [← map_neg]
        simp
      refine and_congr_right fun hH => ⟨?_, ?_⟩
      · rintro ⟨f, b, h1, h2, h3⟩
        exact ⟨hH.2.1, f, b, by linarith [hneg f], h1, h2⟩
      · rintro ⟨-, f, b, h1, h2, h3⟩
        exact ⟨f, b, h2, h3, by linarith [hneg f]⟩
    have hset : {c | ∃ b ∈ u, c ≤ b} = {G : FaceLattice P | G.1 = ∅ ∨ IsLowerFace P G.1} := by
      ext G
      constructor
      · rintro ⟨H, hH, hGH⟩
        refine G.1.eq_empty_or_nonempty.imp_right fun hG => ⟨G.2, hG, fun p hp => ?_⟩
        exact ((hu' H).1 hH).2.2.2 p (hGH hp)
      · rintro (hG | hG)
        · obtain ⟨C, hC⟩ : (lowerComplex hP).cells.Nonempty := by
            have h1 : (⋃₀ (lowerComplex hP).cells).Nonempty := hU.symm ▸ hne.image _
            obtain ⟨x, C, hC, -⟩ := h1
            exact ⟨C, hC⟩
          obtain ⟨K, hK, -⟩ := hC
          obtain ⟨H, hH, hH', -⟩ := hfacet K hK
          refine ⟨⟨H, hH.1⟩, (hu' _).2 ⟨hH', hH⟩, ?_⟩
          exact (hG.subset.trans (empty_subset H) : G.1 ⊆ H)
        · obtain ⟨H, hH, hH', hGH⟩ := hfacet _ hG
          exact ⟨⟨H, hH.1⟩, (hu' _).2 ⟨hH', hH⟩, hGH⟩
    exact ⟨u, hset ▸ h.of_append⟩
  · -- every nonempty face is a lower face
    have h1 : {G : FaceLattice P | G.1 = ∅ ∨ IsLowerFace P G.1} = univ := by
      refine eq_univ_of_forall fun G => G.1.eq_empty_or_nonempty.imp_right fun hG =>
        ⟨G.2, hG, fun p hp t ht hpt => hc ?_⟩
      have h2 := vsub_mem_vectorSpan ℝ (G.2.subset hp) hpt
      have h3 : ((0 : E), (1 : ℝ)) = t⁻¹ • (p -ᵥ (p.1, p.2 - t)) := by
        ext
        · simp
        · simp [ht.ne']
      rw [h3]
      exact Submodule.smul_mem _ _ h2
    rw [h1]
    exact isShellable_univ_faceLattice hP

end Lower

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E}

/-- **Regular subdivisions of polytopes are shellable** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 8.14). -/
theorem IsRegular.isShellable (h : Γ.IsRegular) : IsShellable (univ : Set Γ.FacePoset) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact (isShellable_univ_congr (FacePoset.congr (mapOrderIso (preservesFaces_fst hP)))).1
    ((isShellable_iff_of_isFace (Δ := lowerFaceComplex hP) (P := P) fun C hC => hC.1).2
      (isShellable_lowerFaces hP))

/-- **Schlegel diagrams are shellable** (G. M. Ziegler, *Lectures on Polytopes*, Corollary 8.14). -/
theorem IsSchlegel.isShellable (h : Γ.IsSchlegel) : IsShellable (univ : Set Γ.FacePoset) :=
  h.isRegular.isShellable

/-- Complexes that are combinatorially equivalent to Schlegel diagrams are shellable. -/
theorem IsCombinatoriallySchlegel.isShellable (h : Γ.IsCombinatoriallySchlegel) :
    IsShellable (univ : Set Γ.FacePoset) :=
  let ⟨_, hΔ, h'⟩ := h
  h'.isShellable_iff.2 hΔ.isShellable

end TopComb.GeometricPolyhedralComplex
