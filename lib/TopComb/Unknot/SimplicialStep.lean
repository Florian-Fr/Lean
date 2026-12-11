module

public import TopComb.PLMfd.Collapse

@[expose] public section

/-!
# Simplicial elementary collapses as linear collapse steps

An elementary simplicial collapse of a geometric complex `K` deletes a free pair `σ ⋖ τ` (TauCeti's
`IsFreePair`). Geometrically:

* `TopComb.space_eq_union_of_isFreePair`: `|K| = |L| ∪ conv τ`;
* `TopComb.convexHull_inter_space_of_isFreePair`: `conv τ ∩ |L| = ⋃_{x ∈ σ} conv(τ \ {x})`, the
  union of the facets of `τ` other than `σ`. These are the facets through the apex `τ \ σ`.

These are the `step` and `cell`/`facets` data of a linear collapse sequence
(`TopComb.IsSunnySeq`).
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section FreePair

variable {K L : SimplicialComplex ℝ E} {σ τ : Finset E}
  (h : K.toPreAbstractSimplicialComplex.IsFreePair σ τ)
  (hL : L.toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.deletion σ)

include hL in
theorem mem_faces_of_deletion {ω : Finset E} : ω ∈ L.faces ↔ ω ∈ K.faces ∧ ¬σ ⊆ ω := by
  change ω ∈ L.toPreAbstractSimplicialComplex ↔ _
  rw [hL]
  exact PreAbstractSimplicialComplex.mem_deletion

include h hL in
/-- `|K| = |L| ∪ conv τ`. -/
theorem space_eq_union_of_isFreePair : K.space = L.space ∪ convexHull ℝ (τ : Set E) := by
  ext x
  simp only [mem_union, SimplicialComplex.mem_space_iff, mem_faces_of_deletion hL]
  constructor
  · rintro ⟨ω, hω, hx⟩
    by_cases hσω : σ ⊆ ω
    · rcases h.eq_lower_or_eq_upper hω hσω with rfl | rfl
      · exact Or.inr (convexHull_mono (Finset.coe_subset.2 h.lower_ssubset_upper.subset) hx)
      · exact Or.inr hx
    · exact Or.inl ⟨ω, ⟨hω, hσω⟩, hx⟩
  · rintro (⟨ω, ⟨hω, -⟩, hx⟩ | hx)
    · exact ⟨ω, hω, hx⟩
    · exact ⟨τ, h.upper_mem, hx⟩

include h hL in
/-- `conv τ ∩ |L|` is the union of the facets of `τ` other than `σ`. -/
theorem convexHull_inter_space_of_isFreePair [DecidableEq E] :
    convexHull ℝ (τ : Set E) ∩ L.space = ⋃ x ∈ σ, convexHull ℝ ((τ.erase x : Finset E) : Set E) := by
  ext p
  simp only [mem_inter_iff, mem_iUnion, SimplicialComplex.mem_space_iff,
    mem_faces_of_deletion hL]
  constructor
  · rintro ⟨hpτ, ω, ⟨hω, hσω⟩, hpω⟩
    have hp := K.inter_subset_convexHull h.upper_mem hω ⟨hpτ, hpω⟩
    -- `τ ∩ ω` misses some vertex of `σ`
    obtain ⟨x, hxσ, hxω⟩ : ∃ x ∈ σ, x ∉ ω := by
      by_contra hcon
      push Not at hcon
      exact hσω hcon
    refine ⟨x, hxσ, convexHull_mono ?_ hp⟩
    intro y ⟨hyτ, hyω⟩
    simp only [Finset.coe_erase, mem_sdiff, mem_singleton_iff]
    exact ⟨hyτ, fun hyx => hxω (hyx ▸ hyω)⟩
  · rintro ⟨x, hxσ, hp⟩
    have hsub : (τ.erase x : Finset E) ⊆ τ := Finset.erase_subset x τ
    refine ⟨convexHull_mono (Finset.coe_subset.2 hsub) hp, τ.erase x, ⟨?_, ?_⟩, hp⟩
    · have hne : (τ.erase x).Nonempty := by
        obtain ⟨y, hyτ, hyσ⟩ := Finset.exists_of_ssubset h.lower_ssubset_upper
        exact ⟨y, Finset.mem_erase.2 ⟨fun hyx => hyσ (hyx ▸ hxσ), hyτ⟩⟩
      exact K.down_closed h.upper_mem hsub hne
    · intro hσ
      exact (Finset.notMem_erase x τ) (hσ hxσ)

end FreePair

end TopComb
