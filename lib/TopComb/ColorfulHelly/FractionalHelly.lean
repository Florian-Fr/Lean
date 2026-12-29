module

public import TopComb.ColorfulHelly.Basic
public import TopComb.Piercing.FractionalHellyProperty
import TopComb.Combinatorics.CompleteMissingTuples

/-!
# A fractional Helly theorem for families without large comatchings

`exists_hasFractionalHelly_of_comatchingNumberWithInter_le`: a family with `τ' ≤ τ` has the
fractional Helly property for `(τ + 1)`-tuples. By the colorful Helly theorem the hypergraph of the
`(τ + 1)`-tuples with a common point has no complete tuple of missing edges, so the theorem of
Holmsen on large cliques applies.

## References

* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
* A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245.
-/

public section

open Finset TopComb.AbstractConvexity TopComb.Piercing

namespace TopComb.ColorfulHelly

/-- **The fractional Helly theorem for comatchings** (Corollary 1.4 of arXiv:2501.17149, there with
`τ` in place of `τ'`). For `τ` and `α > 0` there is `β ∈ (0, 1)` with the following property. Let
`𝓕` be a family of sets with `τ' ≤ τ`, for example with comatching number at most `τ`. If at least
`α C(n, τ + 1)` of the `(τ + 1)`-tuples from `n ≥ τ + 1` members of `𝓕` have a common point, then
some point lies in at least `β n` of the members. -/
theorem exists_hasFractionalHelly_of_comatchingNumberWithInter_le (τ : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ {X : Type*} {𝓕 : Set (Set X)}, comatchingNumberWithInter 𝓕 ≤ τ →
      HasFractionalHelly 𝓕 (τ + 1) α β := by
  classical
  obtain ⟨β, hβ, h⟩ := exists_isUniformClique_card_ge (τ + 1) (τ + 1) hα
  refine ⟨min β (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun {X 𝓕} hτ => HasFractionalHelly.mono (β := β) (fun N U hU hN hAc => ?_) subset_rfl le_rfl
      (min_le_left _ _)⟩
  have hch := hasColorfulHelly_of_not_hasComatchingWithInter (comatchingNumberWithInter_le_iff.1 hτ)
  let E : Set (Finset (Fin N)) := {e | (⋂ i ∈ e, U i).Nonempty}
  let A : Finset (Finset (Fin N)) := {s | #s = τ + 1 ∧ s ∈ E}
  have hA : {s : Finset (Fin N) | #s = τ + 1 ∧ (⋂ i ∈ s, U i).Nonempty} = (A : Set _) := by
    ext s
    simp [A, E]
  rw [hA, Set.ncard_coe_finset] at hAc
  have hE : ¬ ∃ F : Fin (τ + 1) → Finset (Fin N), IsCompleteMissingTuple E (τ + 1) F := by
    rintro ⟨F, hF⟩
    obtain ⟨T, hT, hT0⟩ := hch (fun i => (F i).image U)
      (fun i => by simpa [Set.subset_def] using fun j _ => hU j)
      (fun i => (card_pos.1 (by rw [hF.card_eq]; omega)).image U)
      fun i => Set.not_nonempty_iff_eq_empty.1 (by simpa [E, Set.sInter_image] using hF.notMem i)
    choose t ht htT using fun i => mem_image.1 (hT i)
    have ht' : Function.Injective t := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hF.disjoint i j hne) (ht i) (hij ▸ ht j)
    have h1 := hF.isUniformClique t ht (univ.image t) (by simp)
      (by rw [card_image_of_injective _ ht', card_univ, Fintype.card_fin])
    exact h1.ne_empty (by simpa [← htT] using hT0)
  obtain ⟨K, hK, hKc⟩ := h E (by simpa using hN) hE A (fun s hs => by
    obtain ⟨-, hs1, hs2⟩ := mem_filter.1 hs
    exact ⟨hs1, fun e he _ => hs2.mono (Set.biInter_subset_biInter_left (coe_subset.1 he))⟩)
    (by simpa using hAc)
  rw [Fintype.card_fin] at hKc
  suffices H : ∃ x, ∃ s : Finset (Fin N), (∀ i ∈ s, x ∈ U i) ∧ #K ≤ #s by
    obtain ⟨x, s, hs, hKs⟩ := H
    exact ⟨x, hKc.trans (Nat.cast_le.2 (hKs.trans
      (Set.ncard_coe_finset s ▸ Set.ncard_le_ncard (fun i hi => hs i hi) (Set.toFinite _))))⟩
  rcases le_total #K (τ + 1) with hle | hle
  · obtain ⟨s, hs⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos hα (Nat.cast_pos.2
      (Nat.choose_pos hN))).trans_le hAc))
    obtain ⟨-, hs1, x, hx⟩ := mem_filter.1 hs
    exact ⟨x, s, by simpa using hx, hle.trans hs1.ge⟩
  · obtain ⟨x, hx⟩ := hch.hasHelly (K.image U) (by simpa [Set.subset_def] using fun j _ => hU j)
      fun G hG hGc => by
        obtain ⟨s, hsK, hs, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (f := U) K G
          fun A hA => by simpa using hG hA
        rw [card_image_of_injOn hs] at hGc
        obtain ⟨s', hss, hsK', hs'⟩ := exists_subsuperset_card_eq (coe_subset.1 hsK) hGc hle
        obtain ⟨x, hx⟩ := hK s' (coe_subset.2 hsK') hs'
        exact ⟨x, by simpa using fun i hi => Set.mem_iInter₂.1 hx i (hss hi)⟩
    exact ⟨x, K, by simpa using hx, le_rfl⟩

end TopComb.ColorfulHelly
