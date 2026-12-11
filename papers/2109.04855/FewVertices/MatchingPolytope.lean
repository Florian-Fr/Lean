module

public import FewVertices.Inscribed
public import FewVertices.BlockSphere
public import FewVertices.Matching

@[expose] public section

/-! # Inscribed realizations from a maximum matching -/

noncomputable section
namespace FewVertices

open TopComb

variable {N : ℕ}

/-- **Lemma 8, polytope part.** In positive remaining dimension, each nonempty
face of the forbidden-face complex is realized as an exposed simplex of a
full-dimensional inscribed polytope. -/
theorem lemma8_inscribed {F : Set (Finset (Fin (N+1)))}
    (hr : 0 < N+1-matchingNumber F) :
    Nonempty (InscribedRealization (sigmaF F) (N+1-matchingNumber F)) := by
  classical
  by_cases he : ∅ ∈ F
  · obtain ⟨P⟩ := nonempty_inscribed_simplexBoundary hr
    let impossible (v : {v : Fin (N+1) // {v} ∈ (sigmaF F).faces}) : False :=
      v.property.2 ∅ he (Finset.empty_subset _)
    let e : {v : Fin (N+1) // {v} ∈ (sigmaF F).faces} ↪ Fin (N+1-matchingNumber F) :=
      ⟨fun v => (impossible v).elim, fun {v} _ _ => (impossible v).elim⟩
    exact ⟨P.of_simplexBoundary e⟩
  · obtain ⟨S,hne,hd,hS⟩ := exists_matchingBlocks F he
    obtain ⟨P,_⟩ := exists_inscribed_blocks S hne hd hr
    exact ⟨P.mono (sigmaF_antitone hS)⟩

/-- A nonempty maximum matching with no singleton blocks yields a polytope
whose vertices are precisely the images of all ambient labels. The inherited
realization uses those labels that are vertices of the original complex. -/
theorem lemma8_inscribed_all_labels {F : Set (Finset (Fin (N+1)))}
    (S : Fin (matchingNumber F) → Finset (Fin (N+1)))
    (hm : 0 < matchingNumber F) (hlarge : ∀ i, 1 < (S i).card)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) (hS : Set.range S ⊆ F) :
    ∃ P : InscribedRealization (sigmaF F) (N+1-matchingNumber F),
      (P.vertices : Set (Point (N+1-matchingNumber F))) = Set.range P.position ∧
        Function.Injective P.position := by
  obtain ⟨P,hv,hi⟩ := exists_inscribed_all_labels S hm hlarge hd
  exact ⟨P.mono (sigmaF_antitone hS), hv, hi⟩

/-- In rank zero the forbidden-face complex has empty realization. -/
theorem lemma8_rank_zero {N : ℕ} {F : Set (Finset (Fin (N+1)))}
    (hr : N+1 - matchingNumber F = 0) : (sigmaF F).space = ∅ := by
  by_cases he : ∅ ∈ F
  · exact sigmaF_space_empty he
  obtain ⟨S, hn, hd, hs⟩ := exists_matchingBlocks F he
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hm := (mem_block_space_iff S).mp (space_mono (sigmaF_antitone hs) hx)
  have : Subsingleton (Point (N+1 - matchingNumber F)) := by rw [hr]; infer_instance
  exact blockCoordinates_ne_zero S hn hd hm.1 hm.2 (Subsingleton.elim _ _)

end FewVertices
