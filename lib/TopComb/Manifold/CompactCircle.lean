module

public import TopComb.Manifold.OneManifold

/-!
# Compact one-manifolds without boundary

After Z. Frolík, *On the classification of 1-dimensional manifolds* (1962).
A compact connected Hausdorff space locally homeomorphic to the real line is a circle.
A finite subcover by open chart targets supplies the second countability needed for the
classification of connected one-manifolds.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb.OneManifold

variable {Y : Type*} [TopologicalSpace Y]

/-- A neighbourhood homeomorphic to the real line gives an open interval chart at the point.
The neighbourhood itself need not be open. -/
theorem exists_arc_of_nhds_homeomorph_real {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (e : U ≃ₜ ℝ) :
    ∃ (ψ : OpenPartialHomeomorph ℝ Y) (a b : ℝ), ψ.source = Ioo a b ∧ y ∈ ψ.target := by
  let f : ℝ → Y := Subtype.val ∘ e.symm
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hy : y ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have hrange : interior U ⊆ range f := by
    intro z hz
    exact ⟨e ⟨z, interior_subset hz⟩, by simp [f]⟩
  obtain ⟨x, hx⟩ := hrange hy
  have hmem : x ∈ f ⁻¹' interior U := by rwa [mem_preimage, hx]
  obtain ⟨a, b, hxab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage hf.continuous).mem_nhds hmem)
  refine ⟨mkArc f isOpen_Ioo hf.injective.injOn hf.continuous.continuousOn ?_,
    a, b, rfl, ⟨x, hxab, hx⟩⟩
  intro O hO hOab
  obtain ⟨V, hV, hVO⟩ := hf.isInducing.isOpen_iff.mp hO
  have hOU : f '' O ⊆ interior U := image_subset_iff.mpr (hOab.trans hsub)
  rw [← inter_eq_self_of_subset_left hOU, ← hVO, image_preimage_eq_inter_range,
    inter_assoc, inter_eq_self_of_subset_right hrange]
  exact hV.inter isOpen_interior

/-- A compact space covered by open chart targets modelled on a second countable space
is second countable. -/
theorem secondCountable_of_compact_charts [CompactSpace Y] {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (ψ : Y → OpenPartialHomeomorph X Y)
    (hψ : ∀ y, y ∈ (ψ y).target) : SecondCountableTopology Y := by
  obtain ⟨s, hs⟩ := finite_cover_nhds fun y => (ψ y).open_target.mem_nhds (hψ y)
  have : ∀ y : s, SecondCountableTopology (ψ y).target :=
    fun y => (ψ y).symm.secondCountableTopology_source
  change ⋃ y ∈ (s : Set Y), (ψ y).target = univ at hs
  rw [biUnion_eq_iUnion] at hs
  exact secondCountableTopology_of_countable_cover (fun y : s => (ψ y).open_target) hs

variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- A compact connected Hausdorff space covered by open interval charts is a circle. -/
theorem nonempty_homeomorph_circle_of_compactSpace
    (hY : ∀ y : Y, ∃ (ψ : OpenPartialHomeomorph ℝ Y) (a b : ℝ), ψ.source = Ioo a b ∧
      y ∈ ψ.target) :
    Nonempty (Y ≃ₜ Circle) := by
  have : SecondCountableTopology Y := by
    choose ψ a b _ hmem using hY
    exact secondCountable_of_compact_charts ψ hmem
  rcases nonempty_homeomorph_real_or_circle hY with hr | hc
  · obtain ⟨e⟩ := hr
    exact absurd e.compactSpace (not_compactSpace_iff.mpr inferInstance)
  · exact hc

/-- **After Frolík (1962).** A compact connected Hausdorff space in which every
point has a neighbourhood homeomorphic to the real line is homeomorphic to the circle. -/
theorem compact_one_manifold_circle
    (hY : ∀ y : Y, ∃ U ∈ 𝓝 y, Nonempty (U ≃ₜ ℝ)) : Nonempty (Y ≃ₜ Circle) := by
  apply nonempty_homeomorph_circle_of_compactSpace
  intro y
  obtain ⟨U, hU, ⟨e⟩⟩ := hY y
  exact exists_arc_of_nhds_homeomorph_real hU e

end TopComb.OneManifold
