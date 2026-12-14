module

public import NerveArcs.Minimal
public import TopComb.Nerve.MappingCylinder

/-!
# Simultaneous deletion of dominated vertices

Domination passes from a simplicial complex to its flag closure (Lemma 9.3 of
arXiv:1410.4336). A finite nonempty vertex set has a minimal restriction whose inclusion is a
homotopy equivalence for both complexes. The forward maps are the inclusions of their polyhedra.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve
open scoped Classical

namespace NerveArcs

variable {ι : Type*}

/-- **Lemma 9.3 of arXiv:1410.4336.** A dominated vertex remains dominated in the clique complex
of the one-skeleton. -/
theorem lemma_9_3 {K : AbstractSimplicialComplex ι} {i j : ι} (h : Dominated K i j) :
    Dominated K.flagClosure i j := by
  classical
  refine ⟨h.1, fun s hs hi => ?_⟩
  rw [AbstractSimplicialComplex.mem_flagClosure_iff] at hs ⊢
  have hjv : ∀ v ∈ s, j ≠ v → K.oneSkeleton.Adj j v := by
    intro v hv hjv
    have hiv : ({i, v} : Finset ι) ∈ K := by
      by_cases he : i = v
      · subst v
        simpa using (show ({i} : Finset ι) ∈ K from K.singleton_mem i)
      · exact (AbstractSimplicialComplex.oneSkeleton_adj.mp (hs.2 hi hv he)).2
    have hbig := h.2 {i, v} hiv (Finset.mem_insert_self i {v})
    refine AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hjv, ?_⟩
    apply (K.isRelLowerSet_faces hbig).2 _ (Finset.insert_nonempty j {v})
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  refine ⟨Finset.insert_nonempty _ _, fun u hu v hv huv => ?_⟩
  rcases Finset.mem_insert.mp hu with huj | hus
  · subst u
    rcases Finset.mem_insert.mp hv with hvj | hvs
    · exact (huv hvj.symm).elim
    · exact hjv v hvs huv
  · rcases Finset.mem_insert.mp hv with hvj | hvs
    · subst v
      exact (hjv u hus (Ne.symm huv)).symm
    · exact hs.2 hus hvs huv

/-- Taking the flag closure commutes with restricting the vertices. -/
theorem flagClosure_restrict (K : AbstractSimplicialComplex ι) (S : Set ι) :
    (K.restrict S).flagClosure = K.flagClosure.restrict S := by
  classical
  have hgraph : (K.restrict S).oneSkeleton = K.oneSkeleton.induce S := by
    ext u v
    rw [AbstractSimplicialComplex.oneSkeleton_adj, SimpleGraph.induce_adj,
      AbstractSimplicialComplex.oneSkeleton_adj, AbstractSimplicialComplex.mem_restrict_iff]
    simp only [Finset.image_insert, Finset.image_singleton, Subtype.coe_ne_coe]
  rw [AbstractSimplicialComplex.flagClosure_def, hgraph,
    AbstractSimplicialComplex.flagClosure_def, SimpleGraph.restrict_cliqueComplex]

/-- Domination in a vertex restriction gives the corresponding insertion property on the full
subcomplex with its original ambient vertex type. -/
theorem dominated_restrict_fullSub {K : AbstractSimplicialComplex ι} {S : Set ι}
    {i j : S} (h : Dominated (K.restrict S) i j) :
    ∀ s ∈ fullSub K.toPreAbstractSimplicialComplex S,
      i.val ∈ s → insert j.val s ∈ fullSub K.toPreAbstractSimplicialComplex S := by
  classical
  let : DecidableEq S := Classical.decEq S
  intro s hs hi
  let t := s.subtype (· ∈ S)
  have hmap : t.image Subtype.val = s := by
    simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
      Finset.subtype_map_of_mem hs.2
  have ht : t ∈ K.restrict S := by
    rw [AbstractSimplicialComplex.mem_restrict_iff, hmap]
    exact hs.1
  have hit : i ∈ t := Finset.mem_subtype.mpr hi
  have hface := AbstractSimplicialComplex.mem_restrict_iff K S (insert j t) |>.mp (h.2 t ht hit)
  refine ⟨?_, ?_⟩
  · change insert j.val s ∈ K
    simpa only [Finset.image_insert, hmap] using hface
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact j.property
    · exact hs.2 hx

/-- Deleting a dominated vertex of a finite restriction is a homotopy equivalence by the
inclusion of the corresponding full subcomplexes. -/
theorem inclusionHomotopyEquiv_erase_of_dominated {K : AbstractSimplicialComplex ι}
    (S : Finset ι) {i j : (S : Set ι)} (h : Dominated (K.restrict S) i j) :
    InclusionHomotopyEquiv (fullSub K.toPreAbstractSimplicialComplex (S.erase i.val))
      (fullSub K.toPreAbstractSimplicialComplex S) := by
  classical
  let P := fullSub K.toPreAbstractSimplicialComplex (S : Set ι)
  have hv : ({i.val} : Finset ι) ∈ P :=
    ⟨K.singleton_mem i.val, fun x hx => (Finset.mem_singleton.mp hx) ▸ i.property⟩
  have hji : j.val ≠ i.val := fun he => h.1 (Subtype.ext he.symm)
  have : ContractibleSpace (Poly (link P {i.val})) :=
    contractibleSpace_poly_top_of_isCone
      (isCone_link_of_dominated hji hv (dominated_restrict_fullSub h))
  obtain ⟨e, he⟩ := exists_homotopyEquiv_deletion_of_contractible_link P hv
  have hdel : deletion P {i.val} = fullSub K.toPreAbstractSimplicialComplex (S.erase i.val) := by
    change deletion (fullSub K.toPreAbstractSimplicialComplex (S : Set ι)) {i.val} = _
    rw [deletion_fullSub, Finset.coe_erase]
  exact (InclusionHomotopyEquiv.of_eq hdel.symm).trans ⟨e, he⟩

/-- Every finite nonempty restriction contains a minimal restriction, with simultaneous inclusion
homotopy equivalences for the complex and its flag closure. -/
theorem exists_minimal_subrestriction (K : AbstractSimplicialComplex ι) (S : Finset ι)
    (hS : S.Nonempty) :
    ∃ T : Finset ι, T ⊆ S ∧ T.Nonempty ∧ IsMinimal (K.restrict T) ∧
      InclusionHomotopyEquiv (fullSub K.toPreAbstractSimplicialComplex T)
        (fullSub K.toPreAbstractSimplicialComplex S) ∧
      InclusionHomotopyEquiv (fullSub K.flagClosure.toPreAbstractSimplicialComplex T)
        (fullSub K.flagClosure.toPreAbstractSimplicialComplex S) := by
  classical
  revert hS
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  by_cases hmin : IsMinimal (K.restrict S)
  · exact ⟨S, Finset.Subset.refl _, hS, hmin,
      InclusionHomotopyEquiv.refl _, InclusionHomotopyEquiv.refl _⟩
  · simp only [IsMinimal, not_forall, not_not] at hmin
    obtain ⟨i, j, hij⟩ := hmin
    have hj : j.val ∈ S.erase i.val :=
      Finset.mem_erase.mpr ⟨fun he => hij.1 (Subtype.ext he.symm), j.property⟩
    obtain ⟨T, hTS, hT, hminimal, hK, hF⟩ :=
      ih (S.erase i.val) (Finset.erase_ssubset i.property) ⟨j.val, hj⟩
    have hflag : Dominated (K.flagClosure.restrict S) i j := by
      rw [← flagClosure_restrict]
      exact lemma_9_3 hij
    exact ⟨T, hTS.trans (Finset.erase_subset _ _), hT, hminimal,
      hK.trans (inclusionHomotopyEquiv_erase_of_dominated S hij),
      hF.trans (inclusionHomotopyEquiv_erase_of_dominated S hflag)⟩

/-- The simultaneous dominated-vertex reduction used in Theorems 9.4 and 9.7 of
arXiv:1410.4336. -/
theorem exists_minimal_restriction [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) :
    ∃ S : Finset ι, S.Nonempty ∧ IsMinimal (K.restrict S) ∧
      InclusionHomotopyEquiv (fullSub K.toPreAbstractSimplicialComplex S)
        K.toPreAbstractSimplicialComplex ∧
      InclusionHomotopyEquiv (fullSub K.flagClosure.toPreAbstractSimplicialComplex S)
        K.flagClosure.toPreAbstractSimplicialComplex := by
  obtain ⟨S, -, hS, hminimal, hK, hF⟩ :=
    exists_minimal_subrestriction K Finset.univ Finset.univ_nonempty
  exact ⟨S, hS, hminimal, by simpa using hK, by simpa using hF⟩

end NerveArcs
