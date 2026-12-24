module

public import TopComb.Cech.Pullback

@[expose] public section

/-!
# Product coverings of a product of compact spaces

For open coverings `𝒰` of `X` and `𝒱` of `Y`, the *product covering* `𝒰 × 𝒱` of `X × Y` has the
members `U × V`, `U ∈ 𝒰`, `V ∈ 𝒱` (`Cech.GCovering.prodCovering`). Its nonempty members are the
products of nonempty members, so its vertices project to vertices of `𝒰` and of `𝒱`
(`Cech.GCovering.prodFst`, `Cech.GCovering.prodSnd`) and pairs of vertices give vertices
(`Cech.GCovering.prodPair`). A set of vertices is a face of the nerve, or of `K(𝒰 × 𝒱|A × B)`,
exactly when its two projections are faces (`Cech.GCovering.mem_nerve_prodCovering_iff`,
`Cech.GCovering.mem_nerveRel_prodCovering_iff`).

For compact `X` and `Y` the product coverings with `𝒰` finite are cofinal among the open
coverings of `X × Y` (`Cech.GCovering.exists_prodCovering_refines`), by the tube argument: a
covering of `{x} × Y` by boxes inside members of a covering `𝒲` has a finite subcovering, and the
intersection of the first factors is a neighbourhood `U` of `x` with `U × Y` covered by boxes of
the form `U × V`.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u

namespace GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The product covering** `𝒰 × 𝒱` of `X × Y`: the products `U × V` of members. -/
def prodCovering (𝒰 : Covering X) (𝒱 : Covering Y) : Covering (X × Y) :=
  ofSets (image2 (· ×ˢ ·) 𝒰.sets 𝒱.sets)
    (by
      rintro _ ⟨U, hU, V, hV, rfl⟩
      exact (𝒰.isOpen U hU).prod (𝒱.isOpen V hV))
    (eq_univ_of_forall fun p => by
      obtain ⟨U, hU, hpU⟩ := 𝒰.exists_mem p.1
      obtain ⟨V, hV, hpV⟩ := 𝒱.exists_mem p.2
      exact mem_sUnion.2 ⟨U ×ˢ V, mem_image2_of_mem hU hV, hpU, hpV⟩)

variable {𝒰 : Covering X} {𝒱 : Covering Y}

theorem mem_prodCovering_sets {W : Set (X × Y)} :
    W ∈ (prodCovering 𝒰 𝒱).sets ↔ ∃ U ∈ 𝒰.sets, ∃ V ∈ 𝒱.sets, U ×ˢ V = W :=
  Iff.rfl

/-- The first factor of a nonempty member of `𝒰 × 𝒱` is a member of `𝒰`. -/
theorem fst_image_mem (W : (prodCovering 𝒰 𝒱).Vertex) : Prod.fst '' W.val ∈ 𝒰.sets := by
  obtain ⟨U, hU, V, hV, e⟩ := mem_prodCovering_sets.1 W.mem
  have hne := W.nonempty
  rw [← e] at hne ⊢
  rwa [fst_image_prod _ hne.snd]

/-- The second factor of a nonempty member of `𝒰 × 𝒱` is a member of `𝒱`. -/
theorem snd_image_mem (W : (prodCovering 𝒰 𝒱).Vertex) : Prod.snd '' W.val ∈ 𝒱.sets := by
  obtain ⟨U, hU, V, hV, e⟩ := mem_prodCovering_sets.1 W.mem
  have hne := W.nonempty
  rw [← e] at hne ⊢
  rwa [snd_image_prod hne.fst]

/-- **The first projection of vertices** `K(𝒰 × 𝒱) → K(𝒰)`, `U × V ↦ U`. -/
def prodFst (W : (prodCovering 𝒰 𝒱).Vertex) : 𝒰.Vertex :=
  ⟨Prod.fst '' W.val, fst_image_mem W, W.nonempty.image _⟩

/-- **The second projection of vertices** `K(𝒰 × 𝒱) → K(𝒱)`, `U × V ↦ V`. -/
def prodSnd (W : (prodCovering 𝒰 𝒱).Vertex) : 𝒱.Vertex :=
  ⟨Prod.snd '' W.val, snd_image_mem W, W.nonempty.image _⟩

/-- A vertex of `K(𝒰 × 𝒱)` is the product of its projections. -/
theorem prodFst_prod_prodSnd (W : (prodCovering 𝒰 𝒱).Vertex) :
    (prodFst W).val ×ˢ (prodSnd W).val = W.val := by
  obtain ⟨U, hU, V, hV, e⟩ := mem_prodCovering_sets.1 W.mem
  have hne := W.nonempty
  change (Prod.fst '' W.val) ×ˢ (Prod.snd '' W.val) = W.val
  rw [← e] at hne ⊢
  rw [fst_image_prod _ hne.snd, snd_image_prod hne.fst]

/-- **The vertex `U × V`** of `K(𝒰 × 𝒱)`. -/
def prodPair (U : 𝒰.Vertex) (V : 𝒱.Vertex) : (prodCovering 𝒰 𝒱).Vertex :=
  ⟨U.val ×ˢ V.val, mem_image2_of_mem U.mem V.mem, U.nonempty.prod V.nonempty⟩

@[simp]
theorem prodFst_prodPair (U : 𝒰.Vertex) (V : 𝒱.Vertex) : prodFst (prodPair U V) = U :=
  Vertex.ext (fst_image_prod _ V.nonempty)

@[simp]
theorem prodSnd_prodPair (U : 𝒰.Vertex) (V : 𝒱.Vertex) : prodSnd (prodPair U V) = V :=
  Vertex.ext (snd_image_prod U.nonempty _)

theorem prodPair_prodFst_prodSnd (W : (prodCovering 𝒰 𝒱).Vertex) :
    prodPair (prodFst W) (prodSnd W) = W :=
  Vertex.ext (prodFst_prod_prodSnd W)

/-- The intersection of a set of vertices of `K(𝒰 × 𝒱)` is the product of the intersections of
its projections. -/
theorem iInter_prodCovering (s : Finset (prodCovering 𝒰 𝒱).Vertex) :
    (⋂ W ∈ s, W.val) =
      (⋂ U ∈ s.image prodFst, U.val) ×ˢ (⋂ V ∈ s.image prodSnd, V.val) := by
  classical
  ext p
  simp only [set_biInter_finset_image, mem_prod, mem_iInter₂]
  refine ⟨fun h => ⟨fun W hW => ?_, fun W hW => ?_⟩, fun h W hW => ?_⟩
  · have := h W hW
    rw [← prodFst_prod_prodSnd W] at this
    exact this.1
  · have := h W hW
    rw [← prodFst_prod_prodSnd W] at this
    exact this.2
  · rw [← prodFst_prod_prodSnd W]
    exact ⟨h.1 W hW, h.2 W hW⟩

/-- **Faces of the nerve of a product covering**: a nonempty set of vertices of `K(𝒰 × 𝒱)` is a
face exactly when its projections are faces of `K(𝒰)` and `K(𝒱)`. -/
theorem mem_nerve_prodCovering_iff {s : Finset (prodCovering 𝒰 𝒱).Vertex} :
    s ∈ (prodCovering 𝒰 𝒱).nerve ↔
      s.Nonempty ∧ s.image prodFst ∈ 𝒰.nerve ∧ s.image prodSnd ∈ 𝒱.nerve := by
  classical
  rw [mem_nerve, mem_nerve, mem_nerve, iInter_prodCovering, prod_nonempty_iff,
    Finset.image_nonempty, Finset.image_nonempty]
  tauto

/-- **Faces of `K(𝒰 × 𝒱|A × B)`**: a nonempty set of vertices lies in it exactly when its
projections lie in `K(𝒰|A)` and `K(𝒱|B)`. -/
theorem mem_nerveRel_prodCovering_iff {A : Set X} {B : Set Y}
    {s : Finset (prodCovering 𝒰 𝒱).Vertex} :
    s ∈ (prodCovering 𝒰 𝒱).nerveRel (A ×ˢ B) ↔
      s.Nonempty ∧ s.image prodFst ∈ 𝒰.nerveRel A ∧ s.image prodSnd ∈ 𝒱.nerveRel B := by
  classical
  rw [mem_nerveRel, mem_nerveRel, mem_nerveRel, iInter_prodCovering, prod_inter_prod,
    prod_nonempty_iff, Finset.image_nonempty, Finset.image_nonempty]
  tauto

/-- **The tube argument**: for an open covering `𝒲` of `X × Y` with `Y` compact and `x : X`,
there are an open neighbourhood `U` of `x` and an open covering `𝒱` of `Y` such that every
`U × V`, `V ∈ 𝒱`, lies in a member of `𝒲`. -/
theorem exists_tube [CompactSpace Y] (𝒲 : Covering (X × Y)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ 𝒱 : Covering Y,
      ∀ V ∈ 𝒱.sets, ∃ W ∈ 𝒲.sets, U ×ˢ V ⊆ W := by
  classical
  have h : ∀ y : Y, ∃ B : Set X × Set Y, IsOpen B.1 ∧ IsOpen B.2 ∧ x ∈ B.1 ∧ y ∈ B.2 ∧
      ∃ W ∈ 𝒲.sets, B.1 ×ˢ B.2 ⊆ W := fun y => by
    obtain ⟨W, hW, hxy⟩ := 𝒲.exists_mem (x, y)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 (𝒲.isOpen W hW) x y hxy
    exact ⟨(U, V), hU, hV, hxU, hyV, W, hW, hUV⟩
  choose B hU hV hxU hyV hB using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (B y).2) hV
    fun y _ => mem_iUnion.2 ⟨y, hyV y⟩
  refine ⟨⋂ y ∈ t, (B y).1, isOpen_biInter_finset fun y _ => hU y,
    mem_iInter₂.2 fun y _ => hxU y, ofSets ((fun y => (B y).2) '' t) ?_ ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hV y
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact mem_sUnion.2 ⟨_, ⟨y, hy, rfl⟩, hz⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨W, hW, hsub⟩ := hB y
    exact ⟨W, hW, (prod_mono (biInter_subset_of_mem hy) subset_rfl).trans hsub⟩

/-- **Product coverings are cofinal** for compact `X` and `Y`: every open covering of `X × Y` is
refined by a product covering `𝒰 × 𝒱` with `𝒰` finite. -/
theorem exists_prodCovering_refines [CompactSpace X] [CompactSpace Y] (𝒲 : Covering (X × Y)) :
    ∃ 𝒰 : Covering X, 𝒰.sets.Finite ∧ ∃ 𝒱 : Covering Y, (prodCovering 𝒰 𝒱).Refines 𝒲 := by
  classical
  choose U hU hxU 𝒱 h𝒱 using exists_tube 𝒲
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have : Nonempty (Covering Y) := ⟨ofSets {univ} (by simp) (by simp)⟩
  obtain ⟨𝒱₀, h𝒱₀⟩ := Finset.exists_le (t.image 𝒱)
  refine ⟨ofSets (U '' t) ?_ ?_, (t.finite_toSet.image U), 𝒱₀, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hU x
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact mem_sUnion.2 ⟨_, ⟨x, hx, rfl⟩, hz⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, V, hV, rfl⟩
    obtain ⟨V', hV', hVV'⟩ := h𝒱₀ (𝒱 x) (Finset.mem_image_of_mem _ hx) V hV
    obtain ⟨W, hW, hsub⟩ := h𝒱 x V' hV'
    exact ⟨W, hW, (prod_mono subset_rfl hVV').trans hsub⟩

/-- The vertices of a covering with finitely many members form a finite type. -/
theorem finite_vertex_of_finite {Z : Type u} [TopologicalSpace Z] {𝒰 : Covering Z}
    (h : 𝒰.sets.Finite) : Finite 𝒰.Vertex :=
  haveI := h.to_subtype
  Finite.of_injective (fun V : 𝒰.Vertex => (⟨V.val, V.mem⟩ : 𝒰.sets)) fun _ _ e =>
    Vertex.ext (congrArg Subtype.val e)

end GCovering

end TopComb.Cech
