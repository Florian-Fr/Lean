module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TopComb.LocalHomology.Balls
public import TopComb.LocalHomology.GorensteinStar

/-!
# Examples for the topological characterizations

* `TopComb.LocalHomology.isBuchsbaum_of_isPure_one`: every graph without isolated vertices, as a
  complex of dimension `1`, is Buchsbaum.
* `TopComb.LocalHomology.isBuchsbaum_twoEdges`,
  `TopComb.LocalHomology.not_isCohenMacaulay_twoEdges`: two disjoint edges form a Buchsbaum complex
  that is not Cohen–Macaulay. The local homology vanishes below the dimension, but the reduced
  homology in degree `0` does not.
* `TopComb.LocalHomology.not_isCohenMacaulay_of_homeomorph_twoEdges`: so no triangulation of two
  disjoint segments is Cohen–Macaulay.
-/

@[expose] public section

open TauCeti PreAbstractSimplicialComplex

namespace TopComb.LocalHomology

/-- Pure complexes of dimension `1` are Buchsbaum. -/
theorem isBuchsbaum_of_isPure_one {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : IsPure K 1) : IsBuchsbaum R K := by
  by_cases hne : K = ⊥
  · subst hne
    exact isBuchsbaum_bot
  refine ⟨⟨1, hK⟩, fun σ hσ τ hτ => ?_⟩
  have h1 := (K.isRelLowerSet_faces hσ).1.card_pos
  have h2 := card_le_of_mem_link hK hτ
  exact (isAcyclicBelow_one_of_mem hτ).mono (show τ.card ≤ 1 by omega)

/-- Two disjoint edges, with the vertices `0, 1` and `2, 3`. This is the complex
`PreAbstractSimplicialComplex.disjointTwoEdges`. -/
def twoEdges : PreAbstractSimplicialComplex (Fin 4) := ofFacets ![{0, 1}, {2, 3}]

theorem mem_twoEdges {σ : Finset (Fin 4)} :
    σ ∈ twoEdges ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2, 3}) := by
  simp [twoEdges, mem_ofFacets_iff, Fin.exists_fin_two]

theorem isPure_twoEdges : IsPure twoEdges 1 := by
  refine isPure_iff.mpr fun σ hσ => ?_
  obtain ⟨-, h | h⟩ := mem_twoEdges.mp hσ
  · exact ⟨{0, 1}, mem_twoEdges.mpr (by simp), h, rfl⟩
  · exact ⟨{2, 3}, mem_twoEdges.mpr (by simp), h, rfl⟩

/-- Two disjoint edges form a Buchsbaum complex. -/
theorem isBuchsbaum_twoEdges (R : Type*) [CommRing R] : IsBuchsbaum R twoEdges :=
  isBuchsbaum_of_isPure_one isPure_twoEdges

theorem eulerChar_twoEdges : twoEdges.eulerChar = 2 := by
  have h : (Set.toFinite twoEdges.faces).toFinset = Finset.univ.filter fun σ : Finset (Fin 4) =>
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2, 3}) := by
    ext σ
    rw [Set.Finite.mem_toFinset, Finset.mem_filter_univ]
    exact mem_twoEdges
  rw [eulerChar_eq_sum_toFinset (Set.toFinite _), h]
  decide

/-- Two disjoint edges do not form a Cohen–Macaulay complex. -/
theorem not_isCohenMacaulay_twoEdges (k : Type*) [Field k] : ¬ IsCohenMacaulay k twoEdges := by
  intro h
  have h1 : IsAcyclicBelow k twoEdges 2 :=
    h.isAcyclicBelowDim {0, 1} (mem_twoEdges.mpr (by simp))
  have h2 := finrank_cyclesOfCard_eq_eulerChar (Set.toFinite _)
    (fun τ hτ => isPure_twoEdges.card_le hτ) h1
  rw [eulerChar_twoEdges] at h2
  omega

/-- **No triangulation of two disjoint segments is Cohen–Macaulay.** -/
theorem not_isCohenMacaulay_of_homeomorph_twoEdges {k : Type} [Field k] {ι : Type*} [Finite ι]
    [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (e : Nerve.Poly K ≃ₜ Nerve.Poly twoEdges) : ¬ IsCohenMacaulay k K := fun h =>
  not_isCohenMacaulay_twoEdges k ((isCohenMacaulay_congr e).mp h)

end TopComb.LocalHomology
