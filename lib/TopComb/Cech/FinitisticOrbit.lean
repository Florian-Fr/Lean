module

public import TopComb.Cech.Regular
public import TopComb.Cech.OrbitCovering

@[expose] public section

/-!
# Orbit spaces of finitistic spaces

Bredon, *Introduction to Compact Transformation Groups*, Section III.6. For a finite group `G`
acting on a finitistic paracompact Hausdorff space `X`, the orbit space `X/G` is finitistic: a
covering `𝒲` of `X/G` is refined by the images `π(V)` of the members of a finite-dimensional
`G`-covering `𝒱` refining `π⁻¹𝒲` (Theorem III.6.1), and the covering `{π(V)}` has dimension at
most that of `𝒱`, since a point `π x` common to `π(V₀), …, π(Vₖ)` gives the face
`{g₀V₀, …, gₖVₖ}` of `K(𝒱)` with `x` in each `gᵢVᵢ`.

* `Cech.GCovering.imageOrbitCovering 𝒱`: the open covering `{π(V)}` of `X/G`.
* `Cech.GCovering.dimLE_imageOrbitCovering`: its dimension is at most that of `𝒱`.
* `Cech.finitistic_orbitRel_quotient`: `X/G` is finitistic.
-/

noncomputable section

open Set Finset
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The covering `{π(V)}` of the orbit space** by the images of the members of a `G`-covering
(the self-indexed covering of the sets of `𝒱_G`). -/
def imageOrbitCovering [ContinuousConstSMul G X] (𝒱 : GCovering G X) :
    Covering (MulAction.orbitRel.Quotient G X) :=
  ofSets ((Quotient.mk (MulAction.orbitRel G X) '' ·) '' 𝒱.sets)
    (by
      rintro _ ⟨V, hV, rfl⟩
      exact isOpenMap_quotient_mk'_mul _ (𝒱.isOpen V hV))
    (by
      refine eq_univ_of_forall fun q => Quotient.inductionOn q fun x => ?_
      obtain ⟨V, hV, hxV⟩ := 𝒱.exists_mem x
      exact mem_sUnion.mpr ⟨_, ⟨V, hV, rfl⟩, x, hxV, rfl⟩)

variable [ContinuousConstSMul G X]

/-- **The dimension of `{π(V)}`** is at most the dimension of `𝒱`. -/
theorem dimLE_imageOrbitCovering {𝒱 : GCovering G X} {n : ℕ} (h𝒱 : 𝒱.DimLE n) :
    𝒱.imageOrbitCovering.DimLE n := by
  classical
  intro s hs
  obtain ⟨q, hq⟩ := hs.2
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  -- every vertex of the face is the image of a member containing `x`
  have hlift : ∀ Y ∈ s, ∃ V : 𝒱.Vertex, x ∈ V.val ∧
      Quotient.mk (MulAction.orbitRel G X) '' V.val = Y.val := by
    intro Y hY
    obtain ⟨V, hV, hVY⟩ := Y.mem
    simp only at hVY
    obtain ⟨y, hyV, hy⟩ : Quotient.mk _ x ∈ Quotient.mk (MulAction.orbitRel G X) '' V := by
      rw [hVY]; exact mem_iInter₂.mp hq Y hY
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hy.symm)
    have hx : x ∈ g • V := hg ▸ smul_mem_smul_set hyV
    refine ⟨⟨g • V, 𝒱.smul_mem g V hV, x, hx⟩, hx, ?_⟩
    rw [image_mk_smul_set, hVY]
  have : Nonempty 𝒱.Vertex :=
    let ⟨U, hU, hxU⟩ := 𝒱.exists_mem x
    ⟨⟨U, hU, x, hxU⟩⟩
  choose! f hfx hfY using hlift
  have hinj : Set.InjOn f s := fun Y hY Y' hY' h =>
    Vertex.ext (by rw [← hfY Y hY, ← hfY Y' hY', h])
  rw [← Finset.card_image_of_injOn hinj]
  refine h𝒱 _ ⟨hs.1.image f, x, mem_iInter₂.mpr fun V hV => ?_⟩
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hV
  exact hfx Y hY

/-- `{π(V)}` refines a covering `𝒲` of the orbit space if `𝒱` refines `π⁻¹𝒲`. -/
theorem imageOrbitCovering_refines {𝒱 : GCovering G X}
    {𝒲 : Covering (MulAction.orbitRel.Quotient G X)} (h : 𝒱.Refines (orbitComap 𝒲)) :
    𝒱.imageOrbitCovering.Refines 𝒲 := by
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hVW⟩ := h V hV
  exact ⟨W, hW, Set.image_subset_iff.mpr hVW⟩

end GCovering

/-- **Orbit spaces of finitistic spaces are finitistic** (Bredon, Section III.6): for a finite
group `G` acting on a finitistic paracompact Hausdorff space `X`, the orbit space `X/G` is
finitistic. -/
theorem finitistic_orbitRel_quotient {G : Type*} [Group G] [Finite G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hX : Finitistic X) : Finitistic (MulAction.orbitRel.Quotient G X) := by
  intro 𝒲
  let 𝒰 : Covering X := GCovering.ofSets (GCovering.orbitComap (G := G) 𝒲).sets
    (GCovering.orbitComap 𝒲).isOpen (GCovering.orbitComap 𝒲).sUnion_eq
  obtain ⟨𝒱, -, -, href, n, hn⟩ := exists_regular_refinement_of_finitistic (G := G) hX 𝒰
  exact ⟨𝒱.imageOrbitCovering, GCovering.imageOrbitCovering_refines href, n,
    GCovering.dimLE_imageOrbitCovering hn⟩

end TopComb.Cech
