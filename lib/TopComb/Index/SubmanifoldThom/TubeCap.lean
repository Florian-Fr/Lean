module

public import TopComb.Index.SubmanifoldThom.ThomClass
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# The cap product with the Thom class of an oriented submanifold

Let `N` be a closed smooth oriented submanifold of positive dimension and positive codimension of
an oriented second countable manifold `M`. The Thom class of `N` exists and is unique. Its cap
product with the fundamental class of `M` along a compact set `A ⊆ N` is the image of the
fundamental class of `N` along `A`, in the homology of `(M, W)` for every open `W ⊆ M` containing
`N ∖ A`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory
open scoped Manifold ContDiff

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]

/-- For a retraction onto the submanifold the projected cap product of the local orientation with
the Thom class is the local orientation of the submanifold. -/
theorem retractPointCapProj_of_isThomClass (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {i : C(N, M)} {q : C(M, N)} (hq : Function.LeftInverse q i)
    {o : HomologicalOrientation N E (finrank ℝ E)}
    {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))}
    {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F)} {x : N} (c : AdaptedChart i o w x) (hc : c.value t = 1) :
    retractPointCapProj q i hq x Module.finrank_prod.symm t (w (i x)).val = (o x).val := by
  have hW : MapsTo i {x}ᶜ (q ⁻¹' {x}ᶜ) := fun y hy => by
    change q (i y) ≠ x
    rw [hq y]
    exact hy
  have h₁ := c.capOnSupport_point t hE hF
    (isClosed_singleton.isOpen_compl.preimage q.continuous) hW
    (retractCapExcisive q i hq isClosed_singleton)
  rw [hc, one_smul] at h₁
  have hK : ∀ (K : Set M) (hK : IsCompact K) (hs : Kᶜ ⊆ (range i)ᶜ ∪ q ⁻¹' {x}ᶜ), K = {i x} →
      capOnSupport (retractCapExcisive q i hq isClosed_singleton) hs
          (Module.finrank_prod (R := ℝ) (M := F) (M' := E)).symm t (w.fundamentalClassOn rfl hK) =
        capOnSupport (retractCapExcisive q i hq isClosed_singleton)
          (retractCap_point_compl_subset q i hq x)
          (Module.finrank_prod (R := ℝ) (M := F) (M' := E)).symm t (w (i x)).val := by
    rintro _ hK hs rfl
    rw [← w.fundamentalClassOn_singleton]
  rw [hK _ _ _ image_singleton] at h₁
  have h₂ := congrArg (TopPair.singularHomologyMap (retractProjection q {x}) intCoeff
    (finrank ℝ E)) h₁
  have hid : sectionPairMap i hW ≫ retractProjection q {x} =
      𝟙 (ofSubset (X := TopCat.of N) {x}ᶜ) := by
    rw [← ofSubsetMap_id (B := ({x}ᶜ : Set (TopCat.of N))) fun _ hx => hx]
    exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext y; exact hq y)
  rw [← ConcreteCategory.comp_apply (TopPair.singularHomologyMap (sectionPairMap i hW) _ _),
    ← TopPair.singularHomologyMap_comp, hid, TopPair.singularHomologyMap_id,
    ConcreteCategory.id_apply, o.fundamentalClassOn_singleton] at h₂
  exact h₂

section Tube

variable {Z : N → Type} [TopologicalSpace (TotalSpace F Z)]
  [∀ b, AddCommMonoid (Z b)] [∀ b, Module ℝ (Z b)] [∀ b, TopologicalSpace (Z b)]
  [FiberBundle F Z] [VectorBundle ℝ F Z]
  {i : C(N, M)} {Φ : C(TotalSpace F Z, M)}
  {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))}

/-- The cap product with the Thom class for a submanifold with a tube. -/
theorem IsTube.capOnSupport_fundamentalClassOn (h : IsTube i Φ) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F)
    {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F)} (ht : IsThomClass i o w t) {A : Set N} (hA : IsCompact A) {W : Set M}
    (hWo : IsOpen W) (hW : MapsTo i Aᶜ W)
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff (range i)ᶜ W) :
    capOnSupport he (compl_image_subset hW) Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (hA.image i.continuous)) =
      TopPair.singularHomologyMap (sectionPairMap i hW) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  let O : TopologicalSpace.Opens M := ⟨range Φ, h.isOpenEmbedding.isOpen_range⟩
  let Ψ : TotalSpace F Z ≃ₜ O := h.isOpenEmbedding.toIsEmbedding.toHomeomorph
  let b : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb : IsOpenEmbedding b := O.isOpen.isOpenEmbedding_subtypeVal
  let i' : C(N, O) := (Ψ : C(TotalSpace F Z, O)).comp (bundleZeroSection F Z)
  let q : C(O, N) := (bundleProjection F Z).comp (Ψ.symm : C(O, TotalSpace F Z))
  have hq : Function.LeftInverse q i' := fun x =>
    congrArg TotalSpace.proj (Ψ.symm_apply_apply (zeroSection F Z x))
  let H : (i'.comp q).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => Ψ (bundleContraction F Z (z.1, Ψ.symm z.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg Ψ ((bundleContraction F Z).map_zero_left _)
      map_one_left := fun z => (congrArg Ψ ((bundleContraction F Z).map_one_left _)).trans
        (Ψ.apply_symm_apply z) }
  have hH : ∀ s x, H (s, i' x) = i' x := fun s x => by
    change Ψ (bundleContraction F Z (s, Ψ.symm (Ψ (zeroSection F Z x)))) = _
    rw [Ψ.symm_apply_apply]
    exact congrArg Ψ (bundleContraction_zeroSection F Z s x)
  have hib : ∀ x, i x = b (i' x) := fun x => (h.zero x).symm
  have hr : MapsTo b (range i')ᶜ (range i)ᶜ := by
    rintro z hz ⟨x, hx⟩
    exact hz ⟨x, Subtype.ext ((hib x).symm.trans hx)⟩
  have hT : IsTube i' (Ψ : C(TotalSpace F Z, O)) := ⟨Ψ.isOpenEmbedding, fun _ => rfl⟩
  have ht' := ht.comap (a := ContinuousMap.id N) IsOpenEmbedding.id hb hib hr
  rw [show o.comap (j := ContinuousMap.id N) IsOpenEmbedding.id = o from o.comap_id] at ht'
  have hW' : MapsTo i' Aᶜ (b ⁻¹' W) := fun y hy => by
    change b (i' y) ∈ W
    rw [← hib]
    exact hW hy
  have he' : IsExcisiveTriad (X := TopCat.of O) intCoeff (range i')ᶜ (b ⁻¹' W) :=
    isExcisiveTriad_of_isOpen intCoeff (hq.isClosed_range q.continuous i'.continuous).isOpen_compl
      (hWo.preimage b.continuous)
  have hm := SubmanifoldThom.capOnSupport_fundamentalClassOn q i' hq H hH o
    (w.comap hb) _ (fun x => by
    obtain ⟨c, -⟩ := hT.exists_chart (o := o) (w := w.comap hb) hE hF
      (trivializationAt F Z x) (mem_baseSet_trivializationAt F Z x)
    exact retractPointCapProj_of_isThomClass hE hF hq c (ht' x c)) hA
    (hWo.preimage b.continuous) hW' he'
  have himg : i '' A = b '' (i' '' A) := by
    rw [image_image]
    exact image_congr fun x _ => hib x
  have hk : b ⁻¹' (i '' A) ⊆ i' '' A := by
    rw [himg, hb.injective.preimage_image]
  have hn := ConcreteCategory.congr_hom (capOnSupport_naturality he' he
    (compl_image_subset hW') (compl_image_subset hW) b hr
    (mapsTo_preimage b W) hk (Module.finrank_prod (R := ℝ) (M := F) (M' := E)).symm t)
    ((w.comap hb).fundamentalClassOn rfl (hA.image i'.continuous))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    localHomologyMap_fundamentalClassOn_of_eq hb w _ (hA.image i.continuous) himg hk, hm] at hn
  have hbi : TopCat.ofHom i' ≫ TopCat.ofHom b = TopCat.ofHom i := by
    ext y
    exact (hib y).symm
  have hp : sectionPairMap i hW = sectionPairMap i' hW' ≫
      ofSubsetMap (TopCat.ofHom b) (mapsTo_preimage b W) :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ hbi).symm
  rw [← hn, hp, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]

end Tube

/-! ### Smooth submanifolds -/

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F × E) ∞ M] [SecondCountableTopology M]
  (f : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F × E) ∞ N M)

/-- The embedding as a continuous map. -/
def inclusion : C(N, M) := ⟨f, f.contMDiff.continuous⟩

omit [T2Space N] in
/-- A smooth submanifold has a tube. -/
theorem exists_isTube : ∃ (Z : N → Type) (_ : TopologicalSpace (TotalSpace F Z))
    (_ : ∀ b, AddCommMonoid (Z b)) (_ : ∀ b, Module ℝ (Z b)) (_ : ∀ b, TopologicalSpace (Z b))
    (_ : FiberBundle F Z) (_ : VectorBundle ℝ F Z) (Φ : C(TotalSpace F Z, M)),
    IsTube (inclusion f) Φ := by
  have hdim : finrank ℝ F = finrank ℝ (F × E) - finrank ℝ E := by simp
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨W, -, Φ, hΦ⟩ := f.exists_diffeomorph_normalBundle_subset (P := F) hdim isOpen_univ
    (subset_univ _)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact ⟨fun x => f.NormalSpace x hn, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨fun v => (Φ v : M), continuous_subtype_val.comp Φ.continuous⟩,
    W.isOpen.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding, hΦ⟩

variable (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))

/-- **Existence and uniqueness of the Thom class** of a closed smooth oriented submanifold. -/
theorem existsUnique_isThomClass (hf : IsClosed (range f)) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F) :
    ∃! t : (ofSubset (X := TopCat.of M) (range (inclusion f))ᶜ).singularCohomology intCoeff ℤ
      intCoeff (finrank ℝ F), IsThomClass (inclusion f) o w t := by
  obtain ⟨Z, _, _, _, _, _, _, Φ, h⟩ := exists_isTube f
  obtain ⟨t, ht⟩ := h.exists_isThomClass (o := o) (w := w) hf hE hF
  exact ⟨t, ht, fun t' ht' => h.eq_of_isThomClass hf hE hF ht' ht⟩

variable {o w}

/-- **The cap product with the Thom class.** For a compact set `A ⊆ N` and an open set `W ⊆ M`
containing `N ∖ A`, the cap product of the fundamental class of `M` along `A` with the Thom class
of `N` is the image of the fundamental class of `N` along `A` in the homology of `(M, W)`. -/
theorem IsThomClass.capOnSupport_fundamentalClassOn
    {t : (ofSubset (X := TopCat.of M) (range (inclusion f))ᶜ).singularCohomology intCoeff ℤ
      intCoeff (finrank ℝ F)} (ht : IsThomClass (inclusion f) o w t) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F) {A : Set N} (hA : IsCompact A) {W : Set M} (hWo : IsOpen W)
    (hW : MapsTo (inclusion f) Aᶜ W)
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff (range (inclusion f))ᶜ W) :
    capOnSupport he (compl_image_subset hW) Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (hA.image (inclusion f).continuous)) =
      TopPair.singularHomologyMap (sectionPairMap (inclusion f) hW) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  obtain ⟨Z, _, _, _, _, _, _, Φ, h⟩ := exists_isTube f
  exact h.capOnSupport_fundamentalClassOn hE hF ht hA hWo hW he

end Smooth

end TopComb.SubmanifoldThom
