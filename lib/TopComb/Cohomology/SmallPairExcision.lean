module

public import TopComb.Cohomology.RelativeExcisionChains
public import TopComb.Cohomology.CapDualitySupports

@[expose] public section

/-! # Restriction to a preimage of a small singular pair -/

noncomputable section

open CategoryTheory Limits Simplicial TopCat

universe w v u

namespace TopComb

/-- The map into a small singular pair from the pair formed by pulling its
two subspaces back along a continuous map. -/
abbrev smallSingularPairPreimageMap {X Y : TopCat.{w}} (f : X ⟶ Y) (A B : Set Y) :
    (X.smallSingularSubcomplex ![f ⁻¹' A, f ⁻¹' B]).pair ⟶ (Y.smallSingularSubcomplex ![A, B]).pair :=
  smallSingularSubcomplexPairMap f (Set.mapsTo_preimage f A) (Set.mapsTo_preimage f B)

/-- Pulling back both members of a small pair along an embedding gives a
degreewise split monomorphism on relative chains. -/
theorem isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    {X Y : TopCat.{w}} (f : X ⟶ Y) [Mono f] (A B : Set Y) (R : C) (n : ℕ) :
    IsSplitMono ((SSetPair.chainComplexMap (smallSingularPairPreimageMap f A B) R).f n) := by
  have hright : (smallSingularPairPreimageMap f A B).right = toSSet.map f :=
    smallSingularSubcomplexPairMap_right f _ _
  have hmono : Mono (smallSingularPairPreimageMap f A B).right :=
    hright.symm ▸ CategoryTheory.Functor.map_mono TopCat.toSSet f
  apply isSplitMono_chainComplexMap_of_reflects_subspace (smallSingularPairPreimageMap f A B) _ R n
  intro j x hx
  obtain ⟨y, hy⟩ := hx
  have hy' : y.val = (toSSet.map f).app j x :=
    hy.trans (congrArg (fun e => e.app j x) hright)
  have hsmall : (toSSet.map f).app j x ∈ (Y.smallSingularSubcomplex ![A, B]).obj j :=
    hy' ▸ y.property
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff _ _ _).1 hsmall
  have hfamily : ∀ i : Fin 2, ![f ⁻¹' A, f ⁻¹' B] i = f ⁻¹' (![A, B] i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hrange : Set.range (Y.toSSetObjEquiv j ((toSSet.map f).app j x)) =
      f '' (Set.range (X.toSSetObjEquiv j x)) :=
    (congrArg (fun e : C(_, Y) => Set.range e) (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app f x)).trans
      ((congrArg Set.range (ContinuousMap.coe_comp _ _)).trans (Set.range_comp f (X.toSSetObjEquiv j x)))
  have hx' : x ∈ (X.smallSingularSubcomplex ![f ⁻¹' A, f ⁻¹' B]).obj j :=
    (mem_smallSingularSubcomplex_iff _ _ _).2
      ⟨i, (hfamily i).symm ▸ Set.image_subset_iff.1 (hrange ▸ hi)⟩
  exact ⟨⟨x, hx'⟩, rfl⟩

/-- The comparison from small chains to the full complement commutes with
restriction to the preimage pair. -/
theorem smallSingularPairToComplement_preimage_naturality {X Y : TopCat.{0}}
    (f : X ⟶ Y) {A B D : Set Y} (h : A ∪ B ⊆ Dᶜ) :
    smallSingularPairPreimageMap f A B ≫ smallSingularPairToComplement h =
      smallSingularPairToComplement (K := f ⁻¹' D)
        (by
          intro x hx
          rcases hx with hx | hx
          · exact h (Or.inl hx)
          · exact h (Or.inr hx)) ≫
        TopPair.toSSetPair.map (TopPair.ofSubsetMap f (Set.mapsTo_preimage f Dᶜ)) := by
  let hA := Set.mapsTo_preimage f A
  let hB := Set.mapsTo_preimage f B
  let hD : f ⁻¹' A ∪ f ⁻¹' B ⊆ (f ⁻¹' D)ᶜ := fun _ hx => h (hx.elim Or.inl Or.inr)
  let g₁ := TopPair.ofSubsetMap (𝟙 X) (fun _ hx => hD hx)
  let g₂ := TopPair.ofSubsetMap (𝟙 Y) (fun _ hx => h hx)
  let e₁ := TopPair.ofSubsetMap f (hA.union_union hB)
  let e₂ := TopPair.ofSubsetMap f (Set.mapsTo_preimage f Dᶜ)
  have hs : e₁ ≫ g₂ = g₁ ≫ e₂ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    have h₁ : TopPair.Hom.fst e₁ = f := TopPair.ofSubsetMap_fst _ _
    have h₂ : TopPair.Hom.fst e₂ = f := TopPair.ofSubsetMap_fst _ _
    have hg₁ : TopPair.Hom.fst g₁ = 𝟙 X := TopPair.ofSubsetMap_fst _ _
    have hg₂ : TopPair.Hom.fst g₂ = 𝟙 Y := TopPair.ofSubsetMap_fst _ _
    rw [h₁, h₂, hg₁, hg₂]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  change smallSingularPairPreimageMap f A B ≫ smallSingularSubcomplexPairToUnion A B ≫
      TopPair.toSSetPair.map g₂ =
    (smallSingularSubcomplexPairToUnion (f ⁻¹' A) (f ⁻¹' B) ≫ TopPair.toSSetPair.map g₁) ≫
      TopPair.toSSetPair.map e₂
  rw [← Category.assoc, ← smallSingularSubcomplexPairToUnion_comp_ofSubsetMap f hA hB,
    Category.assoc, ← CategoryTheory.Functor.map_comp, hs,
    CategoryTheory.Functor.map_comp, Category.assoc]

end TopComb
