module

public import TopComb.Probability.RandomGraph.NewmanIsolatedBoundary

/-! # Newman's small-density collapse theorem for flag complexes

A finite flag complex whose essential graph density is less than
(d+1/(4+4d)), for (d\ge2), admits an actual high-collapse sequence
with all surviving high faces in crosspolytope boundary families.
This is the ordinary flag case of Newman, arXiv:2108.04299v2, Lemma 3.5:
it applies directly to the induced flag complexes on explored supports.
The stronger general star-closure setting is not asserted here.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Actual small-essential-density almost-collapse for finite flag
complexes, with no assumed local collapse or obstruction. -/
theorem almostHighCollapsible_of_newmanDegreeDensity {d : ℕ} (hd : 2 ≤ d)
    {K : Set (Finset α)} (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    (hD : NewmanDegreeDensity d K) : AlmostHighCollapsible d K := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have hk : 0 < k := by omega
  generalize hn : (newmanVertices K).card = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases hne : (newmanVertices K).Nonempty
    · by_contra hnot
      have hdel (u : α) (hu : u ∈ newmanVertices K) :
          AlmostHighCollapsible (k+1) (newmanDeleteVertex K u) := by
        have hlt : (newmanVertices (newmanDeleteVertex K u)).card < n := by
          rw [newmanVertices_delete,card_erase_of_mem hu,← hn]
          have hpos := card_pos.mpr hne
          omega
        exact ih _ hlt (hflag.induced _) (inducedFaces_downwardClosed _ _ hK)
          (hD.induced _) rfl
      have hmin (u : α) (hu : u ∈ newmanVertices K) : 2*(k+1) ≤ newmanDegree K u := by
        by_contra! hlo
        have hlinkc : (newmanVertices (newmanVertexLink K u)).card < 2*k+2 := by
          rwa [← newmanDegree_eq_linkCard]
        have hlink := small_flag_highCollapsible_or_crosspolytope
          (hflag.vertexLink hK u) (newmanVertexLink_downward hK u) hlinkc.le
        rcases hlink with hC|hC
        · exact hnot (almostHighCollapsible_of_link_and_delete hC (hdel u hu))
        · have hh := hC.card_vertices
          omega
      have hhigh (u : α) (hu : u ∈ newmanVertices K) (hdu : newmanDegree K u = 2*(k+1)) :
          ∃ w ∈ newmanVertices K, w ∈ newmanNeighbors K u ∧
            2*(k+1) < newmanDegree K w := by
        by_contra! hno
        have hdegL (a : α) (ha : a ∈ newmanNeighbors K u) :
            newmanDegree K a = 2*(k+1) := by
          have haV := mem_of_mem_erase (newmanNeighbors_subset_erase hK u ha)
          exact le_antisymm (hno a haV ha) (hmin a haV)
        have hc : (newmanVertices (newmanVertexLink K u)).card = 2*k+2 := by
          rw [← newmanDegree_eq_linkCard,hdu]
          omega
        have hlink := small_flag_highCollapsible_or_crosspolytope
          (hflag.vertexLink hK u) (newmanVertexLink_downward hK u) hc.le
        rcases hlink with hC|hC
        · exact hnot (almostHighCollapsible_of_link_and_delete hC (hdel u hu))
        · obtain ⟨e,he⟩ := hC
          by_cases hexp : ∃ c, ∀ t ∈ K, crosspolytopeFacet e c ⊂ t →
              t = insert u (crosspolytopeFacet e c)
          · obtain ⟨c,hc'⟩ := hexp
            exact hnot (almostHighCollapsible_of_exposed_link hK e he c hc' (hdel u hu))
          · push Not at hexp
            obtain ⟨w,hw,hout⟩ := newman_common_outside_of_no_exposed hk hflag hK hu e he hdegL hexp
            let R := inducedFaces K (↑(insert u (newmanNeighbors K u)) : Set α)ᶜ
            have hRlt : (newmanVertices R).card < n := by
              rw [newmanVertices_induced,← hn]
              apply card_lt_card
              apply Finset.ssubset_iff_subset_ne.mpr
              refine ⟨fun v hv => ?_,fun h => ?_⟩
              · simp only [Finset.mem_filter] at hv
                exact hv.1
              · have hh := h.symm ▸ hu
                simp only [Finset.mem_filter] at hh
                exact hh.2 (Finset.mem_insert_self _ _)
            have hR := ih _ hRlt (hflag.induced _) (inducedFaces_downwardClosed _ _ hK)
              (hD.induced _) rfl
            exact hnot (almostHighCollapsible_of_closed_cross_star hk hflag hK hu e he hdegL hw hout hR)
      exact not_newmanDegreeDensity_of_min_and_high_neighbor hK hne hmin hhigh hD
    · apply HighCollapsible.almostHigh
      apply highCollapsible_of_card_le
      intro s hs
      have hz := Finset.not_nonempty_iff_eq_empty.mp hne
      exact (card_le_card (face_subset_newmanVertices hK hs)).trans (by simp [hz])

end TopComb.RandomGraph
