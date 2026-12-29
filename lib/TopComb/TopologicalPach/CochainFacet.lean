module

public import TopComb.TopologicalPach.CochainPattern
public import TopComb.TopologicalPach.FaceCount

/-! # The dense pattern lemma in the cochain model of TopComb.Expansion

The coefficient-two cochains in Expansion are functions on finite sets of vertices.
The colorful join has a distinguished orientation by part number, so the general
facet-pattern argument specializes to this cochain model directly. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Expansion SetChain
open scoped Classical

variable {d n : ℕ}

/-- A facet indexed by its omitted part and its vertices in the other parts. -/
def transversalFacet (i : Fin (d+1)) (b : Fin d → Fin n) : Finset (Vert d n) :=
  univ.image (fun j => (i.succAbove j, b j))

theorem transversalFacet_eq_erase (i : Fin (d+1)) (a : Fin (d+1) → Fin n) :
    transversalFacet i (Fin.removeNth i a) = (transversal a).erase (i, a i) := by
  ext v
  rcases v with ⟨j,x⟩
  simp only [transversalFacet, mem_image, mem_univ, true_and, Fin.removeNth,
    Prod.mk.injEq, mem_erase, mem_transversal, ne_eq]
  constructor
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i k h.1, rfl⟩
  · rintro ⟨hne, rfl⟩
    have hj : j ≠ i := fun h => hne ⟨h, congrArg a h⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
    exact ⟨k, hk, congrArg a hk⟩

/-- Parametrization of the mod-two coboundary by colorful transversals. -/
theorem signedFacetCoboundary_eq_cobdTwo (ψ : Finset (Vert d n) → ZMod 2)
    (a : Fin (d+1) → Fin n) :
    signedFacetCoboundary (fun i b => ψ (transversalFacet i b)) a =
      cobdTwo ψ (transversal a) := by
  unfold signedFacetCoboundary
  rw [cobdTwo_apply, transversal, sum_image (fun i _ j _ h => congrArg Prod.fst h)]
  apply sum_congr rfl
  intro i _
  rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_mul]
  change ψ (transversalFacet i (Fin.removeNth i a)) = ψ ((transversal a).erase (i, a i))
  rw [transversalFacet_eq_erase]

/-- Support size of a top-degree cochain in the transversal indexing. -/
theorem card_support_transversals [NeZero n] (z : Finset (Vert d n) → ZMod 2) :
    #((facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1)).filter (fun s => z s ≠ 0)) =
      #(univ.filter (fun a => z (transversal a) ≠ 0)) := by
  rw [← card_image_of_injective _ transversal_injective]
  congr 1
  ext s
  simp only [mem_filter, mem_facesFin, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hs, hc⟩, hne⟩
    have hs' : s ∈ complex d n := ⟨card_pos.mp (by omega), hs⟩
    obtain ⟨a, ha⟩ := extends_to_transversal hs'
    have he : s = transversal a := eq_of_subset_of_card_le ha (by rw [card_transversal, hc])
    exact ⟨a, by rwa [← he], he.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨(transversal_mem a).2, card_transversal a⟩, ha⟩

private theorem card_top_faces [NeZero n] :
    #(facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1)) = n^(d+1) := by
  have he : facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1) =
      (univ : Finset (Finset (Vert d n))).filter (fun s => s ∈ complex d n ∧ #s = d+1) := by
    ext s
    simp only [mem_facesFin, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨card_pos.mp (by omega), hs⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hs.2, hc⟩
  rw [he, card_facets]

set_option maxHeartbeats 300000 in
/-- A nonzero mod-two coboundary supported on a positive proportion of transversal faces
contains the clique family of a dense facet hypergraph. The density loss is at most 2^(d+1).
This is the topological Pach cochain bridge before the use of the blow-up theorem. -/
theorem exists_dense_clique_of_coboundary [NeZero n] (z : Finset (Vert d n) → ZMod 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hz : IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z)
    (hdense : δ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
      (multipartite (Fin (d+1)) (Fin n)) (d+1) z) :
    ∃ A : Finset (Fin (d+1) → Fin n),
      (∃ E : Fin (d+1) → Finset (Fin d → Fin n),
        ∀ a, a ∈ A ↔ ∀ i, Fin.removeNth i a ∈ E i) ∧
      δ / (2:ℝ)^(d+1) * (n:ℝ)^(d+1) ≤ #A ∧
      (∀ a ∈ A, z (transversal a) ≠ 0) := by
  classical
  obtain ⟨ψ, hψ⟩ := hz
  let β : Fin (d+1) → (Fin d → Fin n) → ZMod 2 :=
    fun i b => ψ (transversalFacet i b)
  have he (a : Fin (d+1) → Fin n) : signedFacetCoboundary β a = z (transversal a) := by
    exact (signedFacetCoboundary_eq_cobdTwo ψ a).trans
      ((hψ _ (transversal_mem a).2 (card_transversal a)).symm)
  have hcard := card_top_faces (d := d) (n := n)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [normalizedNorm_norm, hcard, card_support_transversals, Nat.cast_pow,
    le_div_iff₀ (by positivity)] at hdense
  have hsupport : facetSupport β = univ.filter (fun a => z (transversal a) ≠ 0) := by
    ext a
    simp [he]
  have hh : δ * (n:ℝ)^(d+1) ≤ #(facetSupport β) := by
    rw [hsupport]
    exact hdense
  obtain ⟨v, hv, hv'⟩ := exists_dense_facetPattern (d := d) (n := n) (F := ZMod 2) β δ hδ hh
  refine ⟨facetPatternFamily β v, facetPatternFamily_clique β v, ?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat] using hv
  · intro a ha
    rw [← he, signedFacetCoboundary_eq_of_mem ha]
    exact hv'

end TopComb.TopologicalPach
