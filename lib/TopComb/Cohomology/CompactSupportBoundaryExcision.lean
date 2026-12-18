module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

@[expose] public section

/-!
# Excision in the compact-support Mayer–Vietoris boundary

For compact sets contained in the two members of an open cover, their
intersection pulls back to a compact set of the overlap. Using exactly this
compact set in the colimit formula for the boundary identifies the relative
cohomology comparison with the excision map of the overlap.
-/

noncomputable section

open CategoryTheory Limits TopCat TopologicalSpace Topology

universe v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X]

/-- On a compact support covered by compact sets `K ⊆ U` and `L ⊆ V`, the
compact-support Mayer–Vietoris boundary is the relative complement boundary
followed by excision to `U ∩ V` and its compact-support colimit map. -/
theorem compactSupportCohomologyι_mayerVietorisδ_eq_excision
    (U V : Opens X) (hUV : U ⊔ V = ⊤) (C₀ : Compacts X)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (hC₀ : (C₀ : Set X) ⊆ K ∪ L)
    (p q : ℕ) (hpq : p + 1 = q) :
    let W : Set X := (U ⊓ V : Opens X)
    let D : Set W := Subtype.val ⁻¹' (K ∩ L)
    let Dcomp : Compacts (TopCat.of W) := ⟨D,
      IsInducing.subtypeVal.isCompact_preimage' (hK.inter hL)
        (fun x hx => ⟨⟨x, hKU hx.1, hLV hx.2⟩, rfl⟩)⟩
    compactSupportCohomologyι p C₀ ≫ compactSupportCohomologyMayerVietorisδ R k M U V hUV p q hpq =
      singularCohomologyComplRestrict R k M hC₀ p ≫
        singularCohomologyComplMayerVietorisδ R k M hK.isClosed hL.isClosed p q hpq ≫
          TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
            (TopPair.excisionMap W (K ∩ L)ᶜ) q ≫ compactSupportCohomologyι q Dcomp := by
  intro W D Dcomp
  let j := Opens.inclusion' (U ⊓ V)
  let N := Dcomp.map j j.hom.continuous
  have hN : K ∩ L ⊆ (N : Set X) := by
    intro x hx
    exact ⟨⟨x, hKU hx.1, hLV hx.2⟩, hx, rfl⟩
  let f := TopPair.ofSubsetMap j (mapsTo_compl_compacts_map (U ⊓ V).isOpenEmbedding.injective Dcomp)
  let g := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl hN)
  have hp : f ≫ g = TopPair.excisionMap W (K ∩ L)ᶜ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    refine (Category.comp_id j).trans ?_
    ext x
    exact (TopPair.excisionMap_fst_apply W (K ∩ L)ᶜ x).symm
  have he : singularCohomologyComplRestrict R k M hN q ≫
      singularCohomologyComplCompactsMap (R := R) (k := k) (M := M)
        (U ⊓ V).isOpenEmbedding.injective Dcomp q =
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.excisionMap W (K ∩ L)ᶜ) q := by
    change TopPair.singularCohomologyMap g q ≫ TopPair.singularCohomologyMap f q = _
    exact (TopPair.singularCohomologyMap_comp f g q).symm.trans
      (congrArg (fun h => TopPair.singularCohomologyMap h q) hp)
  rw [TopCat.compactSupportCohomologyι_compactSupportCohomologyMayerVietorisδ
    R k M U V hUV C₀ hK hL hKU hLV hC₀ Dcomp hN p q hpq]
  rw [← Category.assoc (singularCohomologyComplRestrict R k M hN q), he]
  rfl

/-- The boundary on the union of two compact supports is the closed-support boundary
followed by excision and the compact-support colimit map for their intersection. -/
theorem compactSupportCohomologyι_compact_union_mayerVietorisδ_eq_excision
    (U V : Opens X) (hUV : U ⊔ V = ⊤) {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (p q : ℕ) (hpq : p + 1 = q) :
    let W : Set X := (U ⊓ V : Opens X)
    let D : Set W := Subtype.val ⁻¹' (K ∩ L)
    let Dcomp : Compacts (TopCat.of W) := ⟨D,
      IsInducing.subtypeVal.isCompact_preimage' (hK.inter hL)
        (fun x hx => ⟨⟨x, hKU hx.1, hLV hx.2⟩, rfl⟩)⟩
    compactSupportCohomologyι p (⟨K ∪ L, hK.union hL⟩ : Compacts X) ≫
        compactSupportCohomologyMayerVietorisδ R k M U V hUV p q hpq =
      singularCohomologyComplMayerVietorisδ R k M hK.isClosed hL.isClosed p q hpq ≫
        TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
          (TopPair.excisionMap W (K ∩ L)ᶜ) q ≫ compactSupportCohomologyι q Dcomp := by
  intro W D Dcomp
  have hC₀ : K ∪ L ⊆ K ∪ L := fun _ h => h
  have hm := compactSupportCohomologyι_mayerVietorisδ_eq_excision R k M U V hUV
    ⟨K ∪ L, hK.union hL⟩ hK hL hKU hLV hC₀ p q hpq
  have hi : singularCohomologyComplRestrict R k M hC₀ p = 𝟙 _ := by
    change TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl hC₀)) p = _
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
  simpa only [hi, Category.id_comp] using hm

end TopComb
