import SphericalRips.RipsAttHomPair

/-!
# Relative isomorphisms from one attachment

Manuscript, proof of Theorem `thm:marked` ("by excision on both sides"). Let `Y` be obtained from a
closed subset `Q` by attaching a space `D` along `S` through `Φ : D → Y`
(`SphericalRips.AttHom.IsAttachment`), and let `Λ : Y → Y'` be a continuous map into a compact
Hausdorff space carrying `Q` into a closed subset `Q'` and restricting to a bijection
`Y ∖ Q → Y' ∖ Q'`. Then `Y'` is obtained from `Q'` by attaching `D` along `S` through `Λ ∘ Φ`
(`isAttachment_comp`), so the same disk bundle is attached on both sides, and when `D` is an
associated disk bundle `G ×_H P` the relative map `Λ_* : Hₙ(Y, Q) → Hₙ(Y', Q')` is an isomorphism in
every degree (`isIso_rel_of_attach`): both `Φ_*` and `(Λ ∘ Φ)_*` are isomorphisms by
`SphericalRips.AttHom.isIso_attach_attPair`.
-/

noncomputable section

open CategoryTheory Topology Set TauCeti

namespace SphericalRips.MarkRel

open SphericalRips.AttHom

section Comp

variable {D Y Y' : Type} [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace Y']
  {S : Set D} {Q : Set Y} {Q' : Set Y'} {Φ : D → Y}

/-- **Attachments push forward along relative homeomorphisms.** If `Y = Q ∪_Φ D` and `Λ : Y → Y'`
carries `Q` into the closed set `Q'`, `Y ∖ Q` injectively into `Y' ∖ Q'` and onto `Y' ∖ Q'`, then
`Y' = Q' ∪_{Λ ∘ Φ} D` (for `D` and `Y'` compact, `Y'` Hausdorff). -/
theorem isAttachment_comp [CompactSpace D] [CompactSpace Y'] [T2Space Y']
    (hA : IsAttachment S Q Φ) {Λ : Y → Y'} (hΛ : Continuous Λ) (hQ' : IsClosed Q')
    (hmaps : MapsTo Λ Q Q') (hnot : ∀ y, y ∉ Q → Λ y ∉ Q') (hinj : InjOn Λ Qᶜ)
    (hcov : ∀ z, z ∉ Q' → ∃ y, Λ y = z) : IsAttachment S Q' (Λ ∘ Φ) := by
  have hc : Continuous (Λ ∘ Φ) := hΛ.comp hA.continuous
  have hcov' : ∀ z, z ∉ Q' → ∃ x, (Λ ∘ Φ) x = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hcov z hz
    have hy : y ∉ Q := fun h => hz (hmaps h)
    obtain ⟨x, rfl⟩ := hA.cover y hy
    exact ⟨x, rfl⟩
  refine ⟨hQ', fun x hx => hmaps (hA.mapsTo hx), fun x hx => hnot _ (hA.not_mem x hx),
    fun x hx x' hx' h => ?_, hcov', ?_⟩
  · exact hA.injOn hx hx' (hinj (hA.not_mem x hx) (hA.not_mem x' hx') h)
  · have : CompactSpace Q' := isCompact_iff_compactSpace.1 hQ'.isCompact
    have hsc := Continuous.sumElim (f := (Subtype.val : Q' → Y')) continuous_subtype_val hc
    have hsurj : Function.Surjective (Sum.elim (Subtype.val : Q' → Y') (Λ ∘ Φ)) := by
      intro z
      by_cases hz : z ∈ Q'
      · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
      · obtain ⟨x, hx⟩ := hcov' z hz
        exact ⟨Sum.inr x, hx⟩
    exact IsClosedMap.isQuotientMap hsc.isClosedMap hsc hsurj

end Comp

section Rel

variable {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F))
  (hρ : ∀ h v, μ (ρ h v) = μ v) (hμ : IsDiskGauge μ)

include hμ in
/-- **Relative isomorphisms from one attachment.** If `Y = Q ∪_Φ D` for the associated disk bundle
`D = G ×_H P` and `Λ : Y → Y'` is a relative homeomorphism onto `(Y', Q')` (as in
`isAttachment_comp`), then `Λ_* : Hₙ(Y, Q) → Hₙ(Y', Q')` is an isomorphism in every degree. -/
theorem isIso_rel_of_attach [CompactSpace (AttDisk H ρ hρ)] {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y'] {Q : Set Y} {Q' : Set Y'}
    (Φ : C(AttDisk H ρ hρ, Y)) (hA : IsAttachment (attSphere H ρ hρ) Q Φ) (Λ : C(Y, Y'))
    (hQ' : IsClosed Q') (hmaps : MapsTo Λ Q Q') (hnot : ∀ y, y ∉ Q → Λ y ∉ Q')
    (hinj : InjOn Λ Qᶜ) (hcov : ∀ z, z ∉ Q' → ∃ y, Λ y = z) (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (Y := TopCat.of Y')
      (TopCat.ofHom Λ) hmaps) R n) := by
  have hA' : IsAttachment (attSphere H ρ hρ) Q' (Λ.comp Φ) :=
    isAttachment_comp hA Λ.continuous hQ' hmaps hnot hinj hcov
  have i1 := isIso_attach_attPair H ρ hρ hμ (Y := TopCat.of Y) (Φ := TopCat.ofHom Φ) hA R n
  have i2 := isIso_attach_attPair H ρ hρ hμ (Y := TopCat.of Y') (Φ := TopCat.ofHom (Λ.comp Φ))
    hA' R n
  have hcomp : TopPair.ofSubsetMap (TopCat.ofHom (Λ.comp Φ)) hA'.mapsTo =
      TopPair.ofSubsetMap (TopCat.ofHom Φ) hA.mapsTo ≫
        TopPair.ofSubsetMap (Y := TopCat.of Y') (TopCat.ofHom Λ) hmaps :=
    TopPair.ofSubsetMap_comp _ _ _ _ _
  rw [hcomp, TopPair.singularHomologyMap_comp] at i2
  exact IsIso.of_isIso_comp_left
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom Φ) hA.mapsTo) R n) _

end Rel

end SphericalRips.MarkRel
