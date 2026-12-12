module

public import ReayThrackles.Thrackle.Linear

@[expose] public section

/-!
# Higher-dimensional linear thrackles

Theorem 5.1 of arXiv:1608.04279 bounds the number of facets by the number of ridges of a linear
thrackle. Facets are finite vertex sets and their images are convex hulls of affinely independent
vertex images. The boundary of a simplex attains the bound, and for `d ≥ 3` equality forces every
ridge to lie in exactly two facets, as remarked after Theorem 5.1.
-/

open Finset Module

namespace ReayThrackles

/-- Theorem 5.1 of arXiv:1608.04279: a linear `(d - 1)`-thrackle with `m` facets and `n`
ridges satisfies `d * m ≤ 2 * n`. -/
theorem theorem_5_1 {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (K : LinThrackle V d) :
    d * K.facets.card ≤
      2 * (K.facets.biUnion fun σ => σ.powersetCard (d - 1)).card :=
  K.facets_mul_le_two_mul_ridges hd

/-- The tightness remark after Theorem 5.1 of arXiv:1608.04279: the boundary of a
`d`-simplex in `ℝ^d` is a linear `(d - 1)`-thrackle with `d + 1` facets and `(d + 1).choose 2`
ridges, so equality holds in `theorem_5_1`. -/
theorem theorem_5_1_tight {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : LinThrackle (Fin (d + 1)) d, K.facets.card = d + 1 ∧
      (K.facets.biUnion fun σ => σ.powersetCard (d - 1)).card = (d + 1).choose 2 ∧
      d * K.facets.card =
        2 * (K.facets.biUnion fun σ => σ.powersetCard (d - 1)).card := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (d + 1))
    (k := ℝ) (P := EuclideanSpace ℝ (Fin d)) (by simp)
  have hind : AffineIndependent ℝ b := b.ind
  have hall : AffineIndependent ℝ
      ((↑) : ↥(univ.image b) → EuclideanSpace ℝ (Fin d)) :=
    hind.range.mono (by simp)
  have himage (σ : Finset (Fin (d + 1))) :
      b '' (σ : Set (Fin (d + 1))) = ((σ.image b : Finset _) : Set _) := by simp
  have hinter {σ τ : Finset (Fin (d + 1))} (hσ : σ.card = d) (hτ : τ.card = d)
      (hστ : σ ≠ τ) : (σ ∩ τ).card = d - 2 + 1 := by
    have hu := card_union_add_card_inter σ τ
    have hle : (σ ∪ τ).card ≤ d + 1 := by simpa using card_le_univ (σ ∪ τ)
    have hlt : (σ ∩ τ).card < σ.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h => hστ ?_⟩)
      exact eq_of_subset_of_card_le (h ▸ inter_subset_right) (by rw [hσ, hτ])
    omega
  let K : LinThrackle (Fin (d + 1)) d :=
    { facets := univ.powersetCard d
      card_facet := fun σ hσ => (mem_powersetCard.mp hσ).2
      p := b
      embed := fun σ _ => hind.comp_embedding (Function.Embedding.subtype _)
      meet := by
        intro σ hσ τ hτ hστ
        have hσc := (mem_powersetCard.mp hσ).2
        have hτc := (mem_powersetCard.mp hτ).2
        have heq : convexHull ℝ (b '' (σ : Set (Fin (d + 1)))) ∩
            convexHull ℝ (b '' (τ : Set (Fin (d + 1)))) =
            convexHull ℝ (((σ ∩ τ).image b : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [himage, himage, ← hall.convexHull_inter (image_subset_image (subset_univ σ))
            (image_subset_image (subset_univ τ)), ← coe_inter,
            image_inter _ _ hind.injective]
        rw [heq]
        refine ⟨?_, ?_⟩
        · apply (convexHull_nonempty_iff).mpr
          rw [coe_nonempty, image_nonempty, ← card_pos, hinter hσc hτc hστ]
          omega
        · rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
          exact hind.finrank_vectorSpan_image_finset (hinter hσc hτc hστ) }
  have hridges : (K.facets.biUnion fun σ => σ.powersetCard (d - 1)) =
      univ.powersetCard (d - 1) := by
    ext τ
    simp only [K, mem_biUnion, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨σ, hσ, hτσ, hτ⟩
      exact hτ
    · intro hτ
      obtain ⟨σ, hτσ, -, hσ⟩ := exists_subsuperset_card_eq (subset_univ τ)
        (n := d) (by omega) (by simp)
      exact ⟨σ, hσ, hτσ, hτ⟩
  have hfacets : K.facets.card = d + 1 := by
    simp [K, card_powersetCard, Nat.choose_succ_self_right]
  have hchoose : (d + 1).choose (d - 1) = (d + 1).choose 2 :=
    Nat.choose_symm_of_eq_add (by omega)
  have htwo : (d + 1) * d = (d + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq d 1
  refine ⟨K, hfacets, ?_, ?_⟩
  · rw [hridges, card_powersetCard, card_univ, Fintype.card_fin, hchoose]
  · rw [hfacets, hridges, card_powersetCard, card_univ, Fintype.card_fin, hchoose]
    linarith

/-- The equality case of Theorem 5.1 of arXiv:1608.04279, remarked after its proof: for `d ≥ 3`,
a linear `(d - 1)`-thrackle with `d m = 2 n` is a pseudomanifold, that is, every ridge lies in
exactly two facets. -/
theorem theorem_5_1_eq {V : Type*} [DecidableEq V] {d : ℕ} (hd : 3 ≤ d)
    (K : LinThrackle V d)
    (heq : d * K.facets.card = 2 * (facetRidges d K.facets).card) :
    ∀ τ ∈ facetRidges d K.facets, (K.facets.filter fun σ => τ ⊆ σ).card = 2 := by
  classical
  have hle : ∀ τ ∈ facetRidges d K.facets, (K.facets.filter fun σ => τ ⊆ σ).card ≤ 2 := by
    intro τ hτ
    by_contra hgt
    push Not at hgt
    have hτcard : τ.card = d - 1 := (mem_facetRidges.mp hτ).choose_spec.2.2
    obtain ⟨J, hJ, hτJ, hunique⟩ := K.exists_facet_unique_other_ridges (by omega) hτcard hgt
    have hpriv := private_ridges_card_lower (by omega) hJ (K.card_facet J hJ) hτJ hτcard
      hunique
    have hind : d * (K.facets.erase J).card ≤ 2 * (facetRidges d (K.facets.erase J)).card :=
      (K.restrict _ (erase_subset J K.facets)).facets_mul_le_two_mul_ridges (by omega)
    have hsub := facetRidges_mono (d := d) (erase_subset J K.facets)
    have hrcard := card_sdiff_add_card_eq_card hsub
    have hgcard := card_erase_add_one hJ
    have hm : d * K.facets.card = d * (K.facets.erase J).card + d := by
      rw [← hgcard, Nat.mul_add, Nat.mul_one]
    have hpriv' : d ≤ (facetRidges d K.facets \ facetRidges d (K.facets.erase J)).card + 1 := by
      omega
    linarith
  intro τ0 hτ0
  by_contra hne
  have hsum : ∑ τ ∈ facetRidges d K.facets, (K.facets.filter fun σ => τ ⊆ σ).card =
      d * K.facets.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.facets)
      (t := facetRidges d K.facets) (r := fun σ τ => τ ⊆ σ)
    have habove : ∀ σ ∈ K.facets,
        ((facetRidges d K.facets).bipartiteAbove (fun σ τ => τ ⊆ σ) σ).card = d := by
      intro σ hσ
      have hset : (facetRidges d K.facets).bipartiteAbove (fun σ τ => τ ⊆ σ) σ =
          σ.powersetCard (d - 1) := by
        ext τ
        simp only [mem_bipartiteAbove, mem_facetRidges, mem_powersetCard]
        constructor
        · rintro ⟨⟨_, _, _, hc⟩, hτσ⟩
          exact ⟨hτσ, hc⟩
        · rintro ⟨hτσ, hc⟩
          exact ⟨⟨σ, hσ, hτσ, hc⟩, hτσ⟩
      rw [hset, card_ridges_of_facet (by omega) (K.card_facet σ hσ)]
    rw [sum_congr rfl habove, sum_const, smul_eq_mul] at h
    rw [Nat.mul_comm, h]
    rfl
  have hlt : ∑ τ ∈ facetRidges d K.facets, (K.facets.filter fun σ => τ ⊆ σ).card <
      ∑ τ ∈ facetRidges d K.facets, 2 :=
    sum_lt_sum (fun τ hτ => hle τ hτ) ⟨τ0, hτ0, lt_of_le_of_ne (hle τ0 hτ0) hne⟩
  rw [hsum, sum_const, smul_eq_mul] at hlt
  omega

end ReayThrackles
