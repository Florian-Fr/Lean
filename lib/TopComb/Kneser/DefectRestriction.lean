module

public import TopComb.Kneser.ColorabilityDefect
public import TopComb.Kneser.Restriction

@[expose] public section

/-!
# Colorability defect on a restricted ground set

Renumbering a finite ground set in increasing order preserves the colorability defect.
This identifies the restricted families used in the product argument of Theorem 4.2 of
arXiv:1710.09434 with families on `Fin E.card`.
-/

noncomputable section

open Finset

namespace TopComb

/-- Mapping the preimage of a subset of `E` recovers that subset. -/
theorem map_preimage_orderEmbOfFin {n : ℕ} (E : Finset (Fin n))
    (σ : Finset (Fin n)) (hσ : σ ⊆ E) :
    (σ.preimage (E.orderEmbOfFin rfl).toEmbedding
      (E.orderEmbOfFin rfl).injective.injOn).map
        (E.orderEmbOfFin rfl).toEmbedding = σ := by
  classical
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    have hx' : x ∈ Set.range (E.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hσ hx
    obtain ⟨a, ha⟩ := hx'
    refine ⟨a, ?_, ha⟩
    change E.orderEmbOfFin rfl a ∈ σ
    rwa [ha]

/-- Renumbering the restriction preserves family colorability. -/
theorem familyColorable_restrict_iff {n r c : ℕ} (F : Set (Finset (Fin n)))
    (E : Finset (Fin n)) :
    FamilyColorable r c (restrictFamily F E) ↔ FamilyColorable r c {σ ∈ F | σ ⊆ E} := by
  classical
  let e := (E.orderEmbOfFin rfl).toEmbedding
  constructor
  · intro h
    apply (h.map e).mono
    intro σ hσ
    let τ := σ.preimage e e.injective.injOn
    have hmap : τ.map e = σ := map_preimage_orderEmbOfFin E σ hσ.2
    refine ⟨τ, ?_, hmap⟩
    change τ.map e ∈ F
    rw [hmap]
    exact hσ.1
  · intro h
    apply (h.restrict E).mono
    intro σ hσ
    exact ⟨hσ, map_orderEmbOfFin_subset E σ⟩

/-- Colorability defect is preserved by renumbering a restriction in its induced order.
The restriction convention in the proof of Theorem 4.2 of arXiv:1710.09434. -/
theorem colorabilityDefect_restrictFamily {n r : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (E : Finset (Fin n)) :
    colorabilityDefect r (restrictFamily F E) = colorabilityDefectOn r E F := by
  classical
  let e := (E.orderEmbOfFin rfl).toEmbedding
  have hF' := empty_not_mem_restrictFamily hF E
  apply le_antisymm
  · obtain ⟨A, hAE, hAd, hAF, hcard⟩ :=
      (colorabilityDefectOn_le_iff hF).mp (le_refl (colorabilityDefectOn r E F))
    let B : Fin r → Finset (Fin E.card) := fun i => (A i).preimage e e.injective.injOn
    have hmap (i : Fin r) : (B i).map e = A i := map_preimage_orderEmbOfFin E _ (hAE i)
    apply (colorabilityDefect_le_iff hF').mpr
    refine ⟨B, ?_, ?_, ?_⟩
    · intro i j hij
      apply (disjoint_map e).mp
      rw [hmap, hmap]
      exact hAd i j hij
    · intro i σ hσ hsub
      apply hAF i (σ.map e) hσ
      rw [← hmap]
      exact map_subset_map.mpr hsub
    · have heq : ∑ i, (B i).card = ∑ i, (A i).card := by
        apply sum_congr rfl
        intro i _
        rw [← card_map e, hmap]
      simpa only [Fintype.card_fin, heq] using hcard
  · obtain ⟨B, hBd, hBF, hcard⟩ :=
      (colorabilityDefect_le_iff hF').mp
        (le_refl (colorabilityDefect r (restrictFamily F E)))
    apply (colorabilityDefectOn_le_iff hF).mpr
    refine ⟨fun i => (B i).map e, fun i => map_orderEmbOfFin_subset E (B i),
      fun i j hij => (disjoint_map e).mpr (hBd i j hij), ?_, ?_⟩
    · intro i σ hσ hsub
      have hσE : σ ⊆ E := hsub.trans (map_orderEmbOfFin_subset E (B i))
      let τ := σ.preimage e e.injective.injOn
      have hmap : τ.map e = σ := map_preimage_orderEmbOfFin E σ hσE
      have hτ : τ ∈ restrictFamily F E := by
        change τ.map e ∈ F
        rwa [hmap]
      apply hBF i τ hτ
      apply map_subset_map.mp
      rwa [hmap]
    · simpa only [card_map, Fintype.card_fin] using hcard

end TopComb
