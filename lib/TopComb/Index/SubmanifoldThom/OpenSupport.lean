module

public import TopComb.Index.EquivHopf.RetractCap
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# The supported cap product relative to an arbitrary open set

Let `π : M → N` be a retraction with section `i`, together with a homotopy from `i ∘ π` to the
identity that fixes the section. Let `A ⊆ N` be compact and let `W ⊆ M` be open with
`i (N ∖ A) ⊆ W`. The cap product of a class supported on `i(A)` with a class relative to the
complement of the section lies in the homology of `(M, W)`. This file computes it by projection to
the base and applies the result to fundamental classes.

The set `W` need not contain the part of `M` over `N ∖ A`, nor any neighbourhood of the section
of constant width: near the frontier of `A` it may become arbitrarily thin. The proof replaces
`A` by a compact neighbourhood `A'` and `M` by the open set of the points whose whole track under
the homotopy lies in `W`, unless they project to the interior of `A'`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  (π : C(M, N)) (i : C(N, M)) (hi : Function.LeftInverse π i)
  {p q n : ℕ}

/-- The section as a map of pairs into an ambient pair. -/
abbrev sectionPairMap (i : C(N, M)) {A : Set N} {W : Set M} (hW : MapsTo i Aᶜ W) :
    ofSubset (X := TopCat.of N) Aᶜ ⟶ ofSubset (X := TopCat.of M) W :=
  ofSubsetMap (TopCat.ofHom i) hW

omit [TopologicalSpace N] [T2Space N] [TopologicalSpace M] [T2Space M] in
/-- The two relative sets cover the complement of the support. -/
theorem compl_image_subset {i : N → M} {A : Set N} {W : Set M} (hW : MapsTo i Aᶜ W) :
    (i '' A)ᶜ ⊆ (range i)ᶜ ∪ W := by
  intro y hy
  by_cases h : y ∈ range i
  · obtain ⟨x, rfl⟩ := h
    exact Or.inr (hW fun hx => hy ⟨x, hx, rfl⟩)
  exact Or.inl h

/-- The points whose track under the homotopy stays in `W`, or which project into `B`. -/
def trackSet {f g : C(M, M)} (H : f.Homotopy g) (B : Set N) (W : Set M) : Set M :=
  {u | ∀ t, π u ∈ B ∨ H (t, u) ∈ W}

omit [T2Space M] [T2Space N] in
/-- The track set of two open sets is open, the interval being compact. -/
theorem isOpen_trackSet {f g : C(M, M)} (H : f.Homotopy g) {B : Set N} {W : Set M}
    (hB : IsOpen B) (hW : IsOpen W) : IsOpen (trackSet π H B W) := by
  have hc : IsClosed {z : unitInterval × M | π z.2 ∉ B ∧ H z ∉ W} :=
    (hB.isClosed_compl.preimage (π.continuous.comp continuous_snd)).inter
      (hW.isClosed_compl.preimage H.continuous)
  have he : (trackSet π H B W)ᶜ =
      Prod.snd '' {z : unitInterval × M | π z.2 ∉ B ∧ H z ∉ W} := by
    ext u
    simp only [trackSet, mem_compl_iff, mem_ofPred_eq, not_forall, not_or, mem_image, Prod.exists,
      exists_eq_right]
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_snd_of_compactSpace _ hc

include hi in
/-- **The cap product relative to an arbitrary open set, by projection.** For a class `z`
supported on `i(A')`, where `A'` is a compact neighbourhood of `A`, the cap product of its
restriction to `i(A)` in the homology of `(M, W)` is the image under the section of the projected
cap product over `A'`. -/
theorem capOnSupport_eq_section
    (H : (i.comp π).Homotopy (ContinuousMap.id M)) (hH : ∀ t x, H (t, i x) = i x)
    {A A' : Set N} (hA' : IsCompact A') (hAA' : A ⊆ interior A')
    {W : Set M} (hWo : IsOpen W) (hW : MapsTo i Aᶜ W) (h : p + q = n)
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff (range i)ᶜ W)
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff (i '' A') n : ModuleCat ℤ)) :
    capOnSupport he (compl_image_subset hW) h a
        (localHomologyRestriction intCoeff
          (image_mono (hAA'.trans interior_subset)) n z) =
      TopPair.singularHomologyMap (sectionPairMap i hW) intCoeff q
        (localHomologyRestriction intCoeff (hAA'.trans interior_subset) q
          (TopPair.singularHomologyMap (retractProjection π A') intCoeff q
            (retractCap π i hi hA'.isClosed h a z))) := by
  have hsub : A ⊆ A' := hAA'.trans interior_subset
  let O : Set M := trackSet π H (interior A') W
  have hO : IsOpen O := isOpen_trackSet π H isOpen_interior hWo
  let ι : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hO.isOpenEmbedding_subtypeVal
  have hT : IsClosed (i '' A') := (hA'.image i.continuous).isClosed
  have hTO : i '' A' ⊆ range ι := by
    rintro _ ⟨y, -, rfl⟩
    refine ⟨⟨i y, fun t => ?_⟩, rfl⟩
    by_cases hy : y ∈ interior A'
    · exact Or.inl ((hi y).symm ▸ hy)
    · refine Or.inr ?_
      rw [hH]
      exact hW fun hyA => hy (hAA' hyA)
  have := isIso_localHomologyMap (A := ModuleCat.{0} ℤ) intCoeff ι hι
    (S := ι ⁻¹' (i '' A')) rfl hT hTO n
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (localHomologyMap intCoeff ι
    (subset_refl (ι ⁻¹' (i '' A'))) n)).2 z
  -- The part of the track set over the complement of `A'`.
  let V : Set O := ι ⁻¹' (π ⁻¹' A'ᶜ)
  have hVW (t : unitInterval) (u : O) (hu : u ∈ V) : H (t, ι u) ∈ W :=
    (u.2 t).resolve_left fun hx => hu (interior_subset hx)
  have hv : MapsTo ι V W := fun u hu => by
    have h1 := hVW 1 u hu
    rwa [H.apply_one] at h1
  have heO : IsExcisiveTriad (X := TopCat.of O) intCoeff (ι ⁻¹' (range i)ᶜ) V :=
    isExcisiveTriad_of_isOpen intCoeff
      ((hi.isClosed_range π.continuous i.continuous).isOpen_compl.preimage ι.continuous)
      ((hA'.isClosed.isOpen_compl.preimage π.continuous).preimage ι.continuous)
  have hsO : (ι ⁻¹' (i '' A'))ᶜ ⊆ ι ⁻¹' (range i)ᶜ ∪ V := fun u hu =>
    retractCap_compl_subset π i hi A' hu
  let b := TopPair.singularCohomologyMap (R := intCoeff) (k := ℤ) (M := intCoeff)
    (ofSubsetMap (TopCat.ofHom ι) (mapsTo_preimage ι (range i)ᶜ)) p a
  let c := capOnSupport heO hsO h b y
  -- The projection formula for the two pairs in the ambient space.
  have h₁ := ConcreteCategory.congr_hom (capOnSupport_naturality heO he hsO
    (compl_image_subset hW) ι (mapsTo_preimage ι _) hv
    (preimage_mono (image_mono hsub)) h a) y
  have h₂ := ConcreteCategory.congr_hom (capOnSupport_naturality heO
    (retractCapExcisive π i hi hA'.isClosed) hsO (retractCap_compl_subset π i hi A') ι
    (mapsTo_preimage ι _) (mapsTo_preimage ι (π ⁻¹' A'ᶜ)) (subset_refl _) h a) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₁ h₂
  -- The inclusion of the track set is homotopic to the projection followed by the section.
  let G : (i.comp (π.comp ι)).Homotopy ι :=
    { toFun := fun z => H (z.1, ι z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun u => H.apply_zero (ι u)
      map_one_left := fun u => H.apply_one (ι u) }
  have hG := ofSubsetHomotopy (X := TopCat.of O) (Y := TopCat.of M)
    (g₀ := TopCat.ofHom (i.comp (π.comp ι))) (g₁ := TopCat.ofHom ι) (B := V) (B' := W) G
    fun t u hu => hVW t u hu
  have hh := hG.congr_singularHomologyMap intCoeff q
  have hc := compl_subset_compl.mpr hsub
  have hπι : MapsTo (π.comp ι) V A'ᶜ := fun _ hu => hu
  have e₁ : ofSubsetMap (TopCat.ofHom ι) (mapsTo_preimage ι (π ⁻¹' A'ᶜ)) ≫
      retractProjection π A' = ofSubsetMap (X := TopCat.of O) (Y := TopCat.of N)
        (B := V) (B' := A'ᶜ) (TopCat.ofHom (π.comp ι)) hπι :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have e₂ : ofSubsetMap (𝟙 (TopCat.of N)) hc ≫ sectionPairMap i hW =
      sectionPairMap i (hW.mono_left hc) :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have e₃ : ofSubsetMap (X := TopCat.of O) (Y := TopCat.of N)
        (B := V) (B' := A'ᶜ) (TopCat.ofHom (π.comp ι)) hπι ≫
      sectionPairMap i (hW.mono_left hc) =
      ofSubsetMap (X := TopCat.of O) (Y := TopCat.of M) (TopCat.ofHom (i.comp (π.comp ι)))
        (fun u hu => G.apply_zero u ▸ hVW 0 u hu : MapsTo (i.comp (π.comp ι)) V W) :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have key : TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom ι) hv) intCoeff q =
      TopPair.singularHomologyMap
          (ofSubsetMap (TopCat.ofHom ι) (mapsTo_preimage ι (π ⁻¹' A'ᶜ))) intCoeff q ≫
        TopPair.singularHomologyMap (retractProjection π A') intCoeff q ≫
        localHomologyRestriction intCoeff hsub q ≫
        TopPair.singularHomologyMap (sectionPairMap i hW) intCoeff q := by
    rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp, e₂, ← Category.assoc,
      ← TopPair.singularHomologyMap_comp, e₁, ← TopPair.singularHomologyMap_comp, e₃]
    exact hh.symm
  have h₃ : localHomologyRestriction intCoeff (image_mono hsub) n
      (localHomologyMap intCoeff ι (subset_refl (ι ⁻¹' (i '' A'))) n y) =
      localHomologyMap intCoeff ι (preimage_mono (image_mono hsub)) n y := by
    rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction]
  rw [h₃, ← h₁, key]
  simp only [ConcreteCategory.comp_apply]
  rw [h₂]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E N] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace (F × E) M]

/-- **The cap product with the fundamental class relative to an arbitrary open set.** Suppose the
class `a` caps the ambient orientation at each point of the section to the orientation of the
base. Then for every compact `A ⊆ N` and every open `W ⊆ M` containing `i (N ∖ A)` the cap
product of the fundamental class of `M` along `i(A)` with `a` in the homology of `(M, W)` is the
image of the fundamental class of `N` along `A`. -/
theorem capOnSupport_fundamentalClassOn
    (H : (i.comp π).Homotopy (ContinuousMap.id M)) (hH : ∀ t x, H (t, i x) = i x)
    (o : HomologicalOrientation N E (finrank ℝ E))
    (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))
    (a : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F))
    (ha : ∀ x, retractPointCapProj π i hi x Module.finrank_prod.symm a (w (i x)).val = (o x).val)
    {A : Set N} (hA : IsCompact A) {W : Set M} (hWo : IsOpen W) (hW : MapsTo i Aᶜ W)
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff (range i)ᶜ W) :
    capOnSupport he (compl_image_subset hW) Module.finrank_prod.symm a
        (w.fundamentalClassOn rfl (hA.image i.continuous)) =
      TopPair.singularHomologyMap (sectionPairMap i hW) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  obtain ⟨A', hA', hAA'⟩ := exists_compact_superset hA
  have hp : TopPair.singularHomologyMap (retractProjection π A') intCoeff (finrank ℝ E)
      (retractCap π i hi hA'.isClosed Module.finrank_prod.symm a
        (w.fundamentalClassOn rfl (hA'.image i.continuous))) = o.fundamentalClassOn rfl hA' := by
    apply o.eq_fundamentalClassOn rfl hA'
    intro x hx
    rw [project_retractCap_point π i hi hA'.isClosed hx,
      w.localHomologyRestriction_fundamentalClassOn rfl _ (mem_image_of_mem i hx)]
    exact ha x
  have h := capOnSupport_eq_section π i hi H hH hA' hAA' hWo hW Module.finrank_prod.symm he a
    (w.fundamentalClassOn rfl (hA'.image i.continuous))
  rwa [hp, w.localHomologyRestriction_fundamentalClassOn_of_subset,
    o.localHomologyRestriction_fundamentalClassOn_of_subset] at h

end TopComb.SubmanifoldThom
