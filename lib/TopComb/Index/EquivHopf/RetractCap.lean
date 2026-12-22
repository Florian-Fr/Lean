module

public import TopComb.Index.EquivHopf.SupportedCap

/-!
# Projecting a supported cap along a retraction

Given a continuous projection `π : M → N` and section `i : N → M`, a class
relative to the complement of the section caps a cycle supported on `i '' A`
to one relative to `π ⁻¹' Aᶜ`. Projection of this cap commutes with restriction
to any smaller closed support. A fibrewise homotopy from `i ∘ π` to the
identity identifies the resulting relative homology with that of the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set TauCeti

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (π : C(M, N)) (i : C(N, M)) (hi : Function.LeftInverse π i)
  {p q n : ℕ}

/-- The pair over the base support `A`. -/
abbrev retractBasePair (A : Set N) : TopPair.{0} :=
  ofSubset (X := TopCat.of M) (π ⁻¹' Aᶜ)

/-- Projection from the pair over `A` to the base pair. -/
abbrev retractProjection (A : Set N) :
    retractBasePair π A ⟶ ofSubset (X := TopCat.of N) Aᶜ :=
  ofSubsetMap (TopCat.ofHom π) (mapsTo_preimage _ Aᶜ)

/-- Section from the base pair back to the pair over `A`. -/
abbrev retractSection (A : Set N) :
    ofSubset (X := TopCat.of N) Aᶜ ⟶ retractBasePair π A :=
  ofSubsetMap (TopCat.ofHom i) fun x hx => (show π (i x) ∈ Aᶜ from (hi x).symm ▸ hx)

include hi

/-- The two relative sets cover the complement of the image of the support. -/
theorem retractCap_compl_subset (A : Set N) :
    (i '' A)ᶜ ⊆ (range i)ᶜ ∪ π ⁻¹' Aᶜ := by
  intro y hy
  by_cases h : y ∈ range i
  · obtain ⟨x, rfl⟩ := h
    exact Or.inr fun hx => hy ⟨x, (hi x) ▸ (show π (i x) ∈ A from hx), rfl⟩
  exact Or.inl h

/-- The support at a single point of the section. -/
theorem retractCap_point_compl_subset (x : N) :
    {i x}ᶜ ⊆ (range i)ᶜ ∪ π ⁻¹' {x}ᶜ := by
  simpa only [image_singleton] using retractCap_compl_subset π i hi {x}

section Cap

variable [T2Space M] {A : Set N}

/-- A section into a Hausdorff space has closed range, so the two open
complements give an excisive triad for each closed support. -/
theorem retractCapExcisive (hA : IsClosed A) :
    IsExcisiveTriad (X := TopCat.of M) intCoeff (range i)ᶜ (π ⁻¹' Aᶜ) :=
  isExcisiveTriad_of_isOpen intCoeff (hi.isClosed_range π.continuous i.continuous).isOpen_compl
    (hA.isOpen_compl.preimage π.continuous)

/-- Cap along the image of a closed base support by any normal class. -/
abbrev retractCap (hA : IsClosed A) (h : p + q = n)
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff p) :
    localHomology intCoeff (i '' A) n ⟶ (retractBasePair π A).singularHomology intCoeff q :=
  capOnSupport (retractCapExcisive π i hi hA) (retractCap_compl_subset π i hi A) h a

/-- Project the cap of a cycle supported at a point of the section. -/
abbrev retractPointCapProj [T1Space N] (x : N) (h : p + q = n)
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff {i x} n : ModuleCat ℤ)) :
    (localHomology intCoeff {x} q : ModuleCat ℤ) :=
  TopPair.singularHomologyMap (retractProjection π {x}) intCoeff q
    (capOnSupport (retractCapExcisive π i hi isClosed_singleton)
      (retractCap_point_compl_subset π i hi x) h a z)

end Cap

section Contraction

variable (H : (i.comp π).Homotopy (ContinuousMap.id M))
  (hH : ∀ t x, π (H (t, x)) = π x) (A : Set N)

/-- The given fibrewise deformation respects the pair over every support. -/
def retractProjectionHomotopy :
    TopPair.Homotopy (retractProjection π A ≫ retractSection π i hi A)
      (𝟙 (retractBasePair π A)) := by
  let V : Set (TopCat.of M) := π ⁻¹' Aᶜ
  let r := TopCat.ofHom (i.comp π)
  have hr : MapsTo r V V := fun x hx => (show π (i (π x)) ∈ Aᶜ from (hi (π x)).symm ▸ hx)
  have he : retractProjection π A ≫ retractSection π i hi A = ofSubsetMap r hr :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  rw [he, ← ofSubsetMap_id (B := V) fun _ hx => hx]
  refine ofSubsetHomotopy (g₀ := r) (g₁ := 𝟙 (TopCat.of M)) (B := V) (B' := V) H ?_
  intro t x hx
  change π (H (t, x)) ∈ Aᶜ
  rw [hH]
  exact hx

/-- Projection identifies homology relative to the inverse image of `Aᶜ`
with homology of the base supported on `A`. Its inverse is the section. -/
def retractProjectionIso (q : ℕ) :
    (retractBasePair π A).singularHomology intCoeff q ≅ localHomology intCoeff A q where
  hom := TopPair.singularHomologyMap (retractProjection π A) intCoeff q
  inv := TopPair.singularHomologyMap (retractSection π i hi A) intCoeff q
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp,
      (retractProjectionHomotopy π i hi H hH A).congr_singularHomologyMap,
      TopPair.singularHomologyMap_id]
  inv_hom_id := by
    have he : retractSection π i hi A ≫ retractProjection π A =
        𝟙 (ofSubset (X := TopCat.of N) Aᶜ) := by
      rw [← ofSubsetMap_id (B := (Aᶜ : Set (TopCat.of N))) fun _ hx => hx]
      exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; exact hi x)
    rw [← TopPair.singularHomologyMap_comp, he, TopPair.singularHomologyMap_id]

end Contraction

section Restriction

variable {A B : Set N}

omit hi in
/-- The cap projected by a continuous map commutes with shrinking both
supports. No section or bundle structure is needed for this comparison. -/
theorem project_capOnSupport_restrict {K L U : Set M}
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff U (π ⁻¹' Aᶜ))
    (he' : IsExcisiveTriad (X := TopCat.of M) intCoeff U (π ⁻¹' Bᶜ))
    (hs : Kᶜ ⊆ U ∪ π ⁻¹' Aᶜ) (hs' : Lᶜ ⊆ U ∪ π ⁻¹' Bᶜ)
    (hBA : B ⊆ A) (hLK : L ⊆ K) (h : p + q = n)
    (a : (ofSubset (X := TopCat.of M) U).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff K n : ModuleCat ℤ)) :
    localHomologyRestriction intCoeff hBA q
        (TopPair.singularHomologyMap (retractProjection π A) intCoeff q
          (capOnSupport he hs h a z)) =
      TopPair.singularHomologyMap (retractProjection π B) intCoeff q
        (capOnSupport he' hs' h a (localHomologyRestriction intCoeff hLK n z)) := by
  have hv : π ⁻¹' Aᶜ ⊆ π ⁻¹' Bᶜ := preimage_mono (compl_subset_compl.mpr hBA)
  have hu : MapsTo (ContinuousMap.id M) U U := fun _ hx => hx
  have hr := capOnSupport_naturality he he' hs hs' (ContinuousMap.id M) hu hv hLK h a
  have hid : ofSubsetMap (TopCat.ofHom (ContinuousMap.id M)) hu =
      𝟙 (ofSubset (X := TopCat.of M) U) := ofSubsetMap_id hu
  erw [hid, TopPair.singularCohomologyMap_id, localHomologyMap_id] at hr
  have sq : retractProjection π A ≫ ofSubsetMap (𝟙 (TopCat.of N)) (compl_subset_compl.mpr hBA) =
      ofSubsetMap (TopCat.ofHom (ContinuousMap.id M)) hv ≫ retractProjection π B :=
    ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl
  have hc : capOnSupport he hs h a ≫
          TopPair.singularHomologyMap (retractProjection π A) intCoeff q ≫
          localHomologyRestriction intCoeff hBA q =
        localHomologyRestriction intCoeff hLK n ≫ capOnSupport he' hs' h a ≫
          TopPair.singularHomologyMap (retractProjection π B) intCoeff q := by
    rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp, sq,
      TopPair.singularHomologyMap_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun f => f ≫ TopPair.singularHomologyMap (retractProjection π B) intCoeff q) hr
  exact ConcreteCategory.congr_hom hc z

variable [T2Space M]

/-- Projecting the cap class along the retraction commutes with restriction
from any closed support to a smaller closed support on the base. -/
theorem project_retractCap_restrict (hA : IsClosed A) (hB : IsClosed B) (hBA : B ⊆ A)
    (h : p + q = n)
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff (i '' A) n : ModuleCat ℤ)) :
    localHomologyRestriction intCoeff hBA q
        (TopPair.singularHomologyMap (retractProjection π A) intCoeff q
          (retractCap π i hi hA h a z)) =
      TopPair.singularHomologyMap (retractProjection π B) intCoeff q
        (retractCap π i hi hB h a (localHomologyRestriction intCoeff (image_mono hBA) n z)) :=
  project_capOnSupport_restrict π (retractCapExcisive π i hi hA) (retractCapExcisive π i hi hB)
    (retractCap_compl_subset π i hi A) (retractCap_compl_subset π i hi B)
    hBA (image_mono hBA) h a z

/-- Pointwise restriction, expressed directly on the local class at `i x`. -/
theorem project_retractCap_point [T1Space N] (hA : IsClosed A) {x : N} (hx : x ∈ A)
    (h : p + q = n)
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff (i '' A) n : ModuleCat ℤ)) :
    localHomologyRestriction intCoeff (singleton_subset_iff.mpr hx) q
        (TopPair.singularHomologyMap (retractProjection π A) intCoeff q
          (retractCap π i hi hA h a z)) =
      retractPointCapProj π i hi x h a
      (localHomologyRestriction intCoeff (singleton_subset_iff.mpr (mem_image_of_mem i hx)) n z) :=
  project_capOnSupport_restrict π (retractCapExcisive π i hi hA)
    (retractCapExcisive π i hi isClosed_singleton)
    (retractCap_compl_subset π i hi A) (retractCap_point_compl_subset π i hi x)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr (mem_image_of_mem i hx)) h a z

end Restriction

end TopComb.EquivHopf
