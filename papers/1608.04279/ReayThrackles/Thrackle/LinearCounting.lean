module

public import ReayThrackles.Thrackle.LinearBasic

@[expose] public section

/-!
# Deletion and ridge counting

The combinatorial induction in Theorem 5.1 of arXiv:1608.04279 removes a facet with at least
`d - 1` private ridges whenever a ridge belongs to three or more facets.
-/

noncomputable section

open Finset

namespace ReayThrackles

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- A facet whose other ridges have no neighboring facet loses at least `d - 1` ridges when
deleted. -/
lemma private_ridges_card_lower {F : Finset (Finset V)} {σ τ : Finset V}
    (hd : 1 ≤ d) (hσ : σ ∈ F) (hcard : σ.card = d)
    (hτσ : τ ⊆ σ) (hτcard : τ.card = d - 1)
    (hunique : ∀ ρ ⊆ σ, ρ.card = d - 1 → ρ ≠ τ →
      ∀ γ ∈ F, ρ ⊆ γ → γ = σ) :
    d - 1 ≤ (facetRidges d F \ facetRidges d (F.erase σ)).card := by
  have hτmem : τ ∈ σ.powersetCard (d - 1) := mem_powersetCard.mpr ⟨hτσ, hτcard⟩
  have hsub : (σ.powersetCard (d - 1)).erase τ ⊆
      facetRidges d F \ facetRidges d (F.erase σ) := by
    intro ρ hρ
    obtain ⟨hρτ, hρ⟩ := mem_erase.mp hρ
    obtain ⟨hρσ, hρcard⟩ := mem_powersetCard.mp hρ
    refine mem_sdiff.mpr ⟨mem_facetRidges.mpr ⟨σ, hσ, hρσ, hρcard⟩, ?_⟩
    intro hmem
    obtain ⟨γ, hγ, hργ, _⟩ := mem_facetRidges.mp hmem
    exact (mem_erase.mp hγ).1 (hunique ρ hρσ hρcard hρτ γ (mem_of_mem_erase hγ) hργ)
  have hcount := card_le_card hsub
  rwa [card_erase_of_mem hτmem, card_ridges_of_facet hd hcard] at hcount

/-- A hereditary deletion criterion for the facet-ridge inequality.
This is the counting induction in Theorem 5.1 of arXiv:1608.04279. -/
theorem facet_card_mul_le_two_mul_ridges_of_deletion {F : Finset (Finset V)}
    (hd : 2 ≤ d) (hcard : ∀ σ ∈ F, σ.card = d)
    (hdelete : ∀ G ⊆ F, ∀ τ ∈ facetRidges d G,
      2 < (G.filter fun σ => τ ⊆ σ).card →
      ∃ σ ∈ G, d - 1 ≤ (facetRidges d G \ facetRidges d (G.erase σ)).card) :
    d * F.card ≤ 2 * (facetRidges d F).card := by
  suffices h : ∀ G : Finset (Finset V), G ⊆ F →
      d * G.card ≤ 2 * (facetRidges d G).card from h F Subset.rfl
  intro G
  refine Finset.strongInductionOn G ?_
  intro G ih hGF
  by_cases hdegree : ∀ τ ∈ facetRidges d G, (G.filter fun σ => τ ⊆ σ).card ≤ 2
  · exact facet_card_mul_le_two_mul_ridges_of_degree_le_two (by omega)
      (fun σ hσ => hcard σ (hGF hσ)) hdegree
  push Not at hdegree
  obtain ⟨τ, hτ, hdegree⟩ := hdegree
  obtain ⟨σ, hσ, hprivate⟩ := hdelete G hGF τ hτ hdegree
  have hind := ih (G.erase σ) (erase_ssubset hσ) ((erase_subset σ G).trans hGF)
  have hsub := facetRidges_mono (d := d) (erase_subset σ G)
  have hrcard := card_sdiff_add_card_eq_card hsub
  have hgcard := card_erase_add_one hσ
  have hdsub : d - 1 + 1 = d := by omega
  nlinarith

end ReayThrackles
