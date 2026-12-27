module

public import TopComb.Polytopes.ComplexConstructions

/-!
# Maps of polyhedral complexes

* `TopComb.GeometricPolyhedralComplex.PreservesFaces Γ f`: the map `f` is injective on the
  underlying set of `Γ`, maps cells onto polytopes, and identifies the faces of a cell with the
  faces of its image. Then the images of the cells form a complex
  `TopComb.GeometricPolyhedralComplex.map`, with an isomorphic poset of cells
  (`TopComb.GeometricPolyhedralComplex.mapOrderIso`).
* `TopComb.GeometricPolyhedralComplex.IsCellwiseAffine Γ f`: the restriction of `f` to every cell of
  `Γ` is affine. An injective map of this kind preserves faces
  (`TopComb.GeometricPolyhedralComplex.IsCellwiseAffine.preservesFaces`).
* `TopComb.GeometricPolyhedralComplex.AffinelyIsomorphic Γ Δ`: there is a cellwise affine map such
  that `P ↦ f '' P` is a bijection of the cells of `Γ` and the cells of `Δ`. Equivalently
  (`TopComb.GeometricPolyhedralComplex.IsCellwiseAffine.bijOn_cells_iff`), **`f` is a bijection of
  the underlying sets that maps cells to cells**. Affinely isomorphic complexes are combinatorially
  equivalent (`TopComb.GeometricPolyhedralComplex.AffinelyIsomorphic.combinatoriallyEquivalent`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex F} {f : E → F} {P : Set E}

/-! ### Images of complexes -/

/-- The map `f` is injective on the underlying set of `Γ`, the image of every cell is a polytope,
and the faces of the image of a cell are the images of the faces of the cell. -/
structure PreservesFaces (Γ : GeometricPolyhedralComplex E) (f : E → F) : Prop where
  injOn : InjOn f (⋃₀ Γ.cells)
  isPolytope : ∀ P ∈ Γ.cells, IsPolytope (f '' P)
  isFace_image : ∀ P ∈ Γ.cells, ∀ K, IsFace P K → IsFace (f '' P) (f '' K)
  isFace_preimage : ∀ P ∈ Γ.cells, ∀ K, IsFace (f '' P) K → IsFace P (P ∩ f ⁻¹' K)

/-- **The image of a complex under a map that preserves faces.** -/
def map (Γ : GeometricPolyhedralComplex E) (f : E → F) (h : Γ.PreservesFaces f) :
    GeometricPolyhedralComplex F where
  cells := (f '' ·) '' Γ.cells
  nonempty := by
    rintro _ ⟨P, hP, rfl⟩
    exact (Γ.nonempty hP).image f
  isPolytope := by
    rintro _ ⟨P, hP, rfl⟩
    exact h.isPolytope P hP
  mem_of_isFace := by
    rintro _ K ⟨P, hP, rfl⟩ hK hne
    have hKP : f '' (P ∩ f ⁻¹' K) = K := by
      rw [image_inter_preimage, inter_eq_right.2 hK.subset]
    refine ⟨P ∩ f ⁻¹' K, Γ.mem_of_isFace hP (h.isFace_preimage P hP K hK) ?_, hKP⟩
    rw [← hKP] at hne
    exact hne.of_image
  isFace_inter := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    change IsFace (f '' P) (f '' P ∩ f '' Q)
    rw [← h.injOn.image_inter (subset_sUnion_of_mem hP) (subset_sUnion_of_mem hQ)]
    exact h.isFace_image P hP _ (Γ.isFace_inter hP hQ)

theorem mem_cells_map (h : Γ.PreservesFaces f) {Q : Set F} :
    Q ∈ (Γ.map f h).cells ↔ ∃ P ∈ Γ.cells, f '' P = Q := Iff.rfl

theorem sUnion_cells_map (h : Γ.PreservesFaces f) : ⋃₀ (Γ.map f h).cells = f '' ⋃₀ Γ.cells := by
  change ⋃₀ ((f '' ·) '' Γ.cells) = _
  rw [sUnion_image, sUnion_eq_biUnion, image_iUnion₂]

theorem finite_cells_map (h : Γ.PreservesFaces f) (hfin : Γ.cells.Finite) :
    (Γ.map f h).cells.Finite := hfin.image _

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- If `f` is injective on the underlying set, then inclusions of images of cells come from
inclusions of cells. -/
theorem image_subset_image_iff_of_injOn (h : InjOn f (⋃₀ Γ.cells)) {Q : Set E} (hP : P ∈ Γ.cells)
    (hQ : Q ∈ Γ.cells) : f '' P ⊆ f '' Q ↔ P ⊆ Q :=
  h.image_subset_image_iff (subset_sUnion_of_mem hP) (subset_sUnion_of_mem hQ)

/-- An injective map such that `P ↦ f '' P` is a bijection of the cells induces an isomorphism of
the posets of cells. -/
noncomputable def imageOrderIso (h : InjOn f (⋃₀ Γ.cells))
    (h' : BijOn (f '' ·) Γ.cells Δ.cells) : Γ.cells ≃o Δ.cells where
  toEquiv := h'.equiv
  map_rel_iff' {P Q} := image_subset_image_iff_of_injOn h P.2 Q.2

@[simp] theorem coe_imageOrderIso (h : InjOn f (⋃₀ Γ.cells))
    (h' : BijOn (f '' ·) Γ.cells Δ.cells) (P : Γ.cells) :
    (imageOrderIso h h' P).1 = f '' P.1 := rfl

/-- The cells of the image correspond to the cells of the complex. -/
theorem bijOn_cells_map (h : Γ.PreservesFaces f) :
    BijOn (f '' ·) Γ.cells (Γ.map f h).cells := by
  refine ⟨mapsTo_image _ _, fun P hP Q hQ hPQ => ?_, surjOn_image _ _⟩
  exact ((image_subset_image_iff_of_injOn h.injOn hP hQ).1 hPQ.subset).antisymm
    ((image_subset_image_iff_of_injOn h.injOn hQ hP).1 hPQ.symm.subset)

/-- **The poset of cells of the image is isomorphic to the poset of cells of the complex.** -/
noncomputable def mapOrderIso (h : Γ.PreservesFaces f) : Γ.cells ≃o (Γ.map f h).cells :=
  imageOrderIso h.injOn (bijOn_cells_map h)

@[simp] theorem coe_mapOrderIso (h : Γ.PreservesFaces f) (P : Γ.cells) :
    (mapOrderIso h P).1 = f '' P.1 := rfl

/-! ### Cellwise affine maps -/

/-- **A cellwise affine map**: the restriction to every cell is affine. The maps of a polyhedral
complex `Γ` to a polyhedral complex `Δ` are the cellwise affine maps with
`MapsTo f (⋃₀ Γ.cells) (⋃₀ Δ.cells)`. -/
def IsCellwiseAffine (Γ : GeometricPolyhedralComplex E) (f : E → F) : Prop :=
  ∀ P ∈ Γ.cells, ∃ A : E →ᵃ[ℝ] F, EqOn f A P

theorem isCellwiseAffine_affineMap (Γ : GeometricPolyhedralComplex E) (A : E →ᵃ[ℝ] F) :
    Γ.IsCellwiseAffine A := fun _ _ => ⟨A, fun _ _ => rfl⟩

/-- An affine map that does not decrease the dimension of a set is injective on the set. -/
theorem injOn_of_affineDim_le [FiniteDimensional ℝ E] {A : E →ᵃ[ℝ] F}
    (h : affineDim P ≤ affineDim (A '' P)) : InjOn A P := by
  rw [affineDim_def, affineDim_def, ← A.map_vectorSpan] at h
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.linear.domRestrict (vectorSpan ℝ P))
  rw [LinearMap.range_domRestrict] at h1
  have h2 : LinearMap.ker (A.linear.domRestrict (vectorSpan ℝ P)) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  intro x hx y hy hxy
  have h3 : (⟨x -ᵥ y, vsub_mem_vectorSpan ℝ hx hy⟩ : vectorSpan ℝ P) ∈
      LinearMap.ker (A.linear.domRestrict (vectorSpan ℝ P)) := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, A.linear_apply_vsub, hxy, vsub_self]
  rw [h2, Submodule.mem_bot] at h3
  exact vsub_eq_zero_iff_eq.1 (congrArg Subtype.val h3)

namespace IsCellwiseAffine

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **An injective cellwise affine map preserves faces.** -/
theorem preservesFaces (h : Γ.IsCellwiseAffine f) (hinj : InjOn f (⋃₀ Γ.cells)) :
    Γ.PreservesFaces f where
  injOn := hinj
  isPolytope P hP := by
    classical
    obtain ⟨A, hA⟩ := h P hP
    obtain ⟨S, hS⟩ := Γ.isPolytope hP
    refine ⟨S.image A, ?_⟩
    rw [hA.image_eq, ← hS, A.image_convexHull, Finset.coe_image]
  isFace_image P hP K hK := by
    obtain ⟨A, hA⟩ := h P hP
    have h1 : InjOn A P := (hinj.mono (subset_sUnion_of_mem hP)).congr hA
    rw [hA.image_eq, (hA.mono hK.subset).image_eq]
    exact (isFace_image_iff_of_injOn (injOn_affineSpan_of_convex (convex_of_mem hP) h1)
      hK.subset).2 hK
  isFace_preimage P hP K hK := by
    obtain ⟨A, hA⟩ := h P hP
    rw [hA.image_eq] at hK
    have h1 : P ∩ f ⁻¹' K = P ∩ A ⁻¹' K := by
      ext x
      exact and_congr_right fun hx => by rw [mem_preimage, mem_preimage, hA hx]
    rw [h1]
    exact isFace_preimage_of_image hK

omit [FiniteDimensional ℝ F] in
/-- If the image of a point of the relative interior of `P` lies in a cell `Q`, and the image of `P`
is a cell, then the image of `P` lies in `Q`. -/
private theorem image_subset (h : Γ.IsCellwiseAffine f) (hP : P ∈ Γ.cells)
    (hfP : f '' P ∈ Δ.cells) {Q : Set F} (hQ : Q ∈ Δ.cells) {x : E}
    (hx : x ∈ intrinsicInterior ℝ P) (hxQ : f x ∈ Q) : f '' P ⊆ Q := by
  obtain ⟨A, hA⟩ := h P hP
  have hxP := intrinsicInterior_subset hx
  have h1 : IsFace (A '' P) (f '' P ∩ Q) := hA.image_eq ▸ Δ.isFace_inter hfP hQ
  have h2 := (mem_intrinsicInterior_iff (Γ.isPolytope hP) hxP).1 hx _
    (isFace_preimage_of_image h1) ⟨hxP, by
      rw [mem_preimage, ← hA hxP]
      exact ⟨mem_image_of_mem f hxP, hxQ⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  have h3 := (h2.symm.subset hy).2
  rw [mem_preimage, ← hA hy] at h3
  exact h3.2

/-- A cellwise affine map that induces a bijection of the cells is injective. -/
theorem injOn_of_bijOn_cells (h : Γ.IsCellwiseAffine f)
    (hf : BijOn (f '' ·) Γ.cells Δ.cells) : InjOn f (⋃₀ Γ.cells) := by
  -- the dimensions of the cells do not decrease
  have hdim : ∀ n, ∀ P ∈ Γ.cells, affineDim P = n → n ≤ affineDim (f '' P) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ n ih =>
      intro P hP hd
      obtain ⟨H, hH, -⟩ := exists_isFacet_notMem_of_affineDim_pos (Γ.isPolytope hP) (by omega) 0
      have hHΓ := Γ.mem_of_isFace hP hH.1 hH.2.1
      have h1 := ih H hHΓ (by have := hH.2.2.2; omega)
      have h2 := affineDim_lt_of_isFace_ne (convex_of_mem (hf.mapsTo hP))
        (isFace_of_subset (hf.mapsTo hHΓ) (hf.mapsTo hP) (image_mono hH.1.subset))
        (hH.2.1.image f) fun h' => hH.2.2.1 (hf.injOn hHΓ hP h')
      exact Nat.succ_le_of_lt (h1.trans_lt h2)
  have hinj : ∀ P ∈ Γ.cells, InjOn f P := fun P hP => by
    obtain ⟨A, hA⟩ := h P hP
    exact (injOn_of_affineDim_le (hA.image_eq ▸ hdim _ P hP rfl)).congr hA.symm
  intro x hx y hy hxy
  obtain ⟨P, hP, hxP⟩ := exists_mem_intrinsicInterior hx
  obtain ⟨Q, hQ, hyQ⟩ := exists_mem_intrinsicInterior hy
  have h1 := h.image_subset hP (hf.mapsTo hP) (hf.mapsTo hQ) hxP
    (hxy ▸ mem_image_of_mem f (intrinsicInterior_subset hyQ))
  have h2 := h.image_subset hQ (hf.mapsTo hQ) (hf.mapsTo hP) hyQ
    (hxy ▸ mem_image_of_mem f (intrinsicInterior_subset hxP))
  obtain rfl := hf.injOn hP hQ (h1.antisymm h2)
  exact hinj P hP (intrinsicInterior_subset hxP) (intrinsicInterior_subset hyQ) hxy

/-- **Two descriptions of affine isomorphisms** (G. M. Ziegler, *Lectures on Polytopes*,
Section 5.1): a cellwise affine map `f` induces a bijection of the cells of `Γ` and `Δ` if and only
if it is a bijection of the underlying sets and maps every cell of `Γ` onto a cell of `Δ`. -/
theorem bijOn_cells_iff (h : Γ.IsCellwiseAffine f) :
    BijOn (f '' ·) Γ.cells Δ.cells ↔
      BijOn f (⋃₀ Γ.cells) (⋃₀ Δ.cells) ∧ ∀ P ∈ Γ.cells, f '' P ∈ Δ.cells := by
  constructor
  · intro hf
    refine ⟨⟨?_, h.injOn_of_bijOn_cells hf, ?_⟩, hf.mapsTo⟩
    · rintro x ⟨P, hP, hx⟩
      exact ⟨_, hf.mapsTo hP, mem_image_of_mem f hx⟩
    · rintro y ⟨Q, hQ, hy⟩
      obtain ⟨P, hP, rfl⟩ := hf.surjOn hQ
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨P, hP, hx⟩, rfl⟩
  · rintro ⟨hf, hcells⟩
    refine ⟨hcells, fun P hP Q hQ hPQ => ?_, fun Q hQ => ?_⟩
    · exact ((image_subset_image_iff_of_injOn hf.injOn hP hQ).1 hPQ.subset).antisymm
        ((image_subset_image_iff_of_injOn hf.injOn hQ hP).1 hPQ.symm.subset)
    · obtain ⟨y, hy⟩ := (Δ.nonempty hQ).intrinsicInterior (convex_of_mem hQ)
      obtain ⟨x, hx, rfl⟩ := hf.surjOn ⟨Q, hQ, intrinsicInterior_subset hy⟩
      obtain ⟨P, hP, hxP⟩ := exists_mem_intrinsicInterior hx
      refine ⟨P, hP, (h.image_subset hP (hcells P hP) hQ hxP
        (intrinsicInterior_subset hy)).antisymm ?_⟩
      exact subset_of_mem_intrinsicInterior hQ (hcells P hP) hy
        (mem_image_of_mem f (intrinsicInterior_subset hxP))

end IsCellwiseAffine

/-- **Affinely isomorphic complexes**: there is a cellwise affine map that induces a bijection of
the cells. -/
def AffinelyIsomorphic (Γ : GeometricPolyhedralComplex E) (Δ : GeometricPolyhedralComplex F) :
    Prop := ∃ f : E → F, Γ.IsCellwiseAffine f ∧ BijOn (f '' ·) Γ.cells Δ.cells

namespace AffinelyIsomorphic

theorem refl (Γ : GeometricPolyhedralComplex E) : Γ.AffinelyIsomorphic Γ :=
  ⟨id, Γ.isCellwiseAffine_affineMap (.id ℝ E),
    (bijOn_id Γ.cells).congr fun P _ => (image_id P).symm⟩

theorem trans {Θ : GeometricPolyhedralComplex G} (h : Γ.AffinelyIsomorphic Δ)
    (h' : Δ.AffinelyIsomorphic Θ) : Γ.AffinelyIsomorphic Θ := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, hb'⟩ := h'
  refine ⟨g ∘ f, fun P hP => ?_, (hb'.comp hb).congr fun P _ => (image_comp g f P).symm⟩
  obtain ⟨A, hA⟩ := hf P hP
  obtain ⟨B, hB⟩ := hg _ (hb.mapsTo hP)
  exact ⟨B.comp A, fun x hx => (hB (mem_image_of_mem f hx)).trans (congrArg B (hA hx))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem symm (h : Γ.AffinelyIsomorphic Δ) : Δ.AffinelyIsomorphic Γ := by
  obtain ⟨f, hf, hb⟩ := h
  have hinj := hf.injOn_of_bijOn_cells hb
  have hleft := hinj.leftInvOn_invFunOn
  have him : ∀ P ∈ Γ.cells, Function.invFunOn f (⋃₀ Γ.cells) '' (f '' P) = P := fun P hP =>
    (hleft.mono (subset_sUnion_of_mem hP)).image_image
  refine ⟨Function.invFunOn f (⋃₀ Γ.cells), fun Q hQ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨P, hP, rfl⟩ := hb.surjOn hQ
    obtain ⟨A, hA⟩ := hf P hP
    obtain ⟨B, hB⟩ := exists_affineMap_leftInvOn (injOn_affineSpan_of_convex (convex_of_mem hP)
      ((hinj.mono (subset_sUnion_of_mem hP)).congr hA))
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft ⟨P, hP, hx⟩, hA hx, hB (subset_affineSpan ℝ P hx)]
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := hb.surjOn hQ
    change Function.invFunOn f (⋃₀ Γ.cells) '' (f '' P) ∈ _
    rwa [him P hP]
  · intro Q hQ Q' hQ' h
    obtain ⟨P, hP, rfl⟩ := hb.surjOn hQ
    obtain ⟨P', hP', rfl⟩ := hb.surjOn hQ'
    have : P = P' := (him P hP).symm.trans (h.trans (him P' hP'))
    rw [this]
  · exact fun P hP => ⟨f '' P, hb.mapsTo hP, him P hP⟩

/-- **Affinely isomorphic complexes are combinatorially equivalent.** -/
theorem combinatoriallyEquivalent (h : Γ.AffinelyIsomorphic Δ) : Γ.CombinatoriallyEquivalent Δ := by
  obtain ⟨f, hf, hb⟩ := h
  exact combinatoriallyEquivalent_iff.2 ⟨imageOrderIso (hf.injOn_of_bijOn_cells hb) hb⟩

end AffinelyIsomorphic

end TopComb.GeometricPolyhedralComplex
