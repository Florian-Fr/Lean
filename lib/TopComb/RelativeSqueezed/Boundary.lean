module

public import TopComb.RelativeSqueezed.Witness

/-!
# Uniqueness from the boundary inside a fixed sphere
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {S B C : PreAbstractSimplicialComplex ℕ} {d : ℕ} {F G R : Finset ℕ}

private theorem ridges (hd : 1 ≤ d) (hs : S.IsCombinatorialSphere d) (hb : B ≤ S)
    (hf : F ∈ S) (hc : F.card = d+1) (hg : G ∈ S) (hc' : G.card = d+1)
    (he : F ≠ G) (h₁ : R ⊆ F) (h₂ : R ⊆ G) (hr : R.card = d) :
    R ∈ B.pseudomanifoldBoundary d ↔ (F ∈ B ↔ G ∉ B) := by
  have hn : R.Nonempty := card_pos.mp (by omega)
  have ht := isRidge_iff.mpr ⟨mem_of_subset hf h₁ hn,hr⟩
  obtain ⟨hw,hz⟩ := isClosedWeakPseudomanifold_iff.mp hs.isClosedWeakPseudomanifold
  obtain ⟨-,X,Y,_,hxy⟩ := isInteriorRidge_iff_exists_pair.mp
    ((hw.isBoundaryRidge_or_isInteriorRidge ht).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hz _))
  have htop : ∀ T, T ∈ S.incidentFacets d R ↔ T = X ∨ T = Y := by
    intro T
    rw [hxy]
    rfl
  have hx := (htop F).mp (mem_incidentFacets_iff.mpr ⟨hf,h₁,hc⟩)
  have hy := (htop G).mp (mem_incidentFacets_iff.mpr ⟨hg,h₂,hc'⟩)
  have unique : ∀ T ∈ B.incidentFacets d R, T = F ∨ T = G := by
    intro T hT
    obtain ⟨hm,hh⟩ := mem_incidentFacets_iff.mp hT
    have := (htop T).mp (mem_incidentFacets_iff.mpr ⟨hb hm,hh⟩)
    grind
  have hF : F ∈ B ↔ F ∈ B.incidentFacets d R := by
    rw [mem_incidentFacets_iff]
    simp [h₁,hc]
  have hG : G ∈ B ↔ G ∈ B.incidentFacets d R := by
    rw [mem_incidentFacets_iff]
    simp [h₂,hc']
  rw [mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hr,
    isBoundaryRidge_iff_existsUnique,hF,hG]
  constructor
  · rintro ⟨_,T,hm,hu⟩
    have := unique T hm
    constructor
    · exact fun h h' => he ((hu _ h).trans (hu _ h').symm)
    · intro h
      rcases this with rfl|rfl
      · exact hm
      exact (h hm).elim
  intro h
  by_cases h' : F ∈ B.incidentFacets d R
  · refine ⟨isRidge_iff.mpr ⟨mem_of_subset (hF.mpr h') h₁ hn,hr⟩,F,h',?_⟩
    intro T hm
    exact (unique T hm).resolve_right (fun e => h.mp h' (e ▸ hm))
  have hh : G ∈ B.incidentFacets d R := Classical.byContradiction fun hn => h' (h.mpr hn)
  refine ⟨isRidge_iff.mpr ⟨mem_of_subset (hG.mpr hh) h₂ hn,hr⟩,G,hh,?_⟩
  intro T hm
  exact (unique T hm).resolve_left (fun e => h' (e ▸ hm))

/-- The boundary and one bit on a facet determine the entire subcomplex.
Boundary ridges are exactly the cuts between the chosen and omitted facets. -/
theorem unique (hd : 1 ≤ d) (hs : S.IsCombinatorialSphere d)
    (hb : B ≤ S) (hc : C ≤ S) (hp : B.IsPure d) (hq : C.IsPure d)
    (he : B.pseudomanifoldBoundary d = C.pseudomanifoldBoundary d)
    (ht : T ∈ S) (htc : T.card = d+1) (ha : T ∈ B ↔ T ∈ C) : B = C := by
  apply hp.eq_of_facets_iff hq
  intro U hu
  by_cases hm : U ∈ S
  · let Q := {V : Finset ℕ // V ∈ S ∧ V.card = d+1}
    have hh : ∀ V : Q, V.val ∈ B ↔ V.val ∈ C := by
      intro V
      have hr := (isPseudomanifold_iff.mp hs.isPseudomanifold).2 ⟨T,ht,htc⟩ V
      induction hr with
      | refl => exact ha
      | @tail X Y _ hadj ih =>
        obtain ⟨hne,hcard⟩ := ridgeAdjacent_iff_card_inter.mp hadj
        have h₁ := ridges hd hs hb X.property.1 X.property.2 Y.property.1 Y.property.2
          hne inter_subset_left inter_subset_right hcard
        have h₂ := ridges hd hs hc X.property.1 X.property.2 Y.property.1 Y.property.2
          hne inter_subset_left inter_subset_right hcard
        rw [he] at h₁
        tauto
    exact hh ⟨U,hm,hu⟩
  exact iff_of_false (fun h => hm (hb h)) (fun h => hm (hc h))

end TopComb.RelativeSqueezed
