module

public import NeuralCodes.Reductions
public import TauCeti.AlgebraicTopology.SimplicialComplex.BingsHouse

/-!
# Examples 5.3, 5.4, 5.13 and 5.14

Vertices are numbered from `0`: the paper's vertex `i` is `i - 1` here.

* Example 5.4: `Δ = ⟨123, 34⟩` is collapsible.
* Example 5.3: the elementary `3`-collapse of `Δ` induced by its facet `123` leaves a complex that
  is not contractible (a hollow triangle with an edge attached).
* Example 5.13: the code `{2345, 123, 134, 145, 13, 14, 23, 34, 45, 3, 4, ∅}` is locally great;
  the check is a kernel computation with `NeuralCodes.locallyGreatDecide`.
* Example 5.14: the cone code over Bing's house is locally good but not locally great.

The second implication of Corollary 5.12, that locally great codes contain their mandatory faces,
is `NeuralCodes.Code.LocallyGreat.containsMandatory`.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset TauCeti

namespace NeuralCodes

/-- **Corollary 5.12, second implication.** A locally great code contains every mandatory face of
its complex, so by Proposition 2.18 it is locally good. -/
theorem Code.LocallyGreat.containsMandatory {n : ℕ} {C : Code n} (h : C.LocallyGreat) :
    C.ContainsMandatory := by
  intro σ hσ
  by_contra hσC
  exact hσ.2 (lemma_5_5_contractible (h σ hσ.1 hσC))

/-! ### Examples 5.3 and 5.4 -/

/-- The complex `⟨123, 34⟩` of Examples 5.3 and 5.4. -/
def example54 : _root_.PreAbstractSimplicialComplex (Fin 4) :=
  (({{0, 1, 2}, {2, 3}} : Code 4)).complex

instance : DecidablePred (· ∈ example54) := fun σ => by unfold example54; infer_instance

/-- **Example 5.4.** `⟨123, 34⟩` is collapsible. -/
theorem example_5_4 : PaperCollapsible example54 :=
  (proposition_B_2 _).mpr ((collapsibleDecide_eq_true_iff _).mp (by decide +kernel))

/-- **Example 5.3.** The elementary `3`-collapse of `⟨123, 34⟩` induced by the facet `123`. -/
theorem example_5_3_elemDCollapse :
    ElemDCollapse 3 example54 (deletion example54 {0, 1, 2}) {0, 1, 2} {0, 1, 2} := by
  have hf : IsFacet example54 {0, 1, 2} := by
    refine ⟨by decide +kernel, ?_⟩
    intro ω hω hsub
    revert ω
    decide +kernel
  exact ⟨by decide +kernel, by decide, ⟨hf, subset_rfl, fun ω hω hsub => hf.2 hω.1 hsub⟩, rfl⟩

/-- **Example 5.3.** The result of the elementary `3`-collapse of `⟨123, 34⟩` induced by `123` is
not contractible; it is the boundary of the triangle `123` with the edge `34` attached. -/
theorem example_5_3 : ¬ IsContractible (deletion example54 {0, 1, 2}) := by
  have hK : IsContractible example54 := lemma_5_5_contractible example_5_4
  have hne : deletion example54 {0, 1, 2} ≠ ⊥ := by
    intro h
    have h3 : ({3} : Finset (Fin 4)) ∈ deletion example54 {0, 1, 2} :=
      mem_deletion.mpr ⟨by decide +kernel, by decide⟩
    rw [h] at h3
    exact h3
  rw [lemma_5_6 hK example_5_3_elemDCollapse hne, not_not]
  exact example_5_3_elemDCollapse.2.2.1.1

/-! ### Example 5.13 -/

/-- The code of Example 5.13, `{2345, 123, 134, 145, 13, 14, 23, 34, 45, 3, 4, ∅}`. -/
def example513 : Code 5 :=
  {{1, 2, 3, 4}, {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 2}, {0, 3}, {1, 2}, {2, 3}, {3, 4}, {2},
    {3}, ∅}

set_option maxRecDepth 100000 in
/-- **Example 5.13.** The code is locally great. -/
theorem example_5_13 : example513.LocallyGreat :=
  (locallyGreatDecide_eq_true_iff _).mp (by decide +kernel)

/-- The code of Example 5.13 contains every mandatory face of its complex. -/
theorem example_5_13_containsMandatory : example513.ContainsMandatory :=
  example_5_13.containsMandatory

/-! ### Example 5.14 -/

/-- Bing's house, as a precomplex on `Fin 11`. -/
abbrev bing : _root_.PreAbstractSimplicialComplex (Fin 11) :=
  bingsHouse.toPreAbstractSimplicialComplex

instance : DecidablePred (· ∈ bing) := fun _ => decidable_of_iff _ mem_bingsHouse.symm

theorem bing_ne_bot : bing ≠ ⊥ := by
  intro h
  have h0 : ({0} : Finset (Fin 11)) ∈ bing := mem_bingsHouse.mpr
    ⟨by decide, {0, 1, 3}, by rw [bingsHouseTriangles_def]; simp, by decide⟩
  rw [h] at h0
  exact h0

theorem isContractible_bing : IsContractible bing :=
  (TopComb.Nerve.realizationHomeomorph bingsHouse).contractibleSpace_iff.mp
    contractibleSpace_realization_bingsHouse

/-- Example 5.14 in terms of mandatory faces: the cone code over Bing's house contains every
mandatory face of its complex but is not locally great. -/
theorem example_5_14_containsMandatory :
    (coneCode bing).ContainsMandatory ∧ ¬ (coneCode bing).LocallyGreat := by
  refine ⟨(theorem_4_3_reduction_containsMandatory bing_ne_bot).mpr isContractible_bing,
    fun h => ?_⟩
  exact not_collapsible_bingsHouse
    ((proposition_B_2 _).mp ((theorem_5_18_reduction bing_ne_bot).mp h))

/-- **Example 5.14.** The cone code over Bing's house is locally good but not locally great. -/
theorem example_5_14 : (coneCode bing).LocallyGood ∧ ¬ (coneCode bing).LocallyGreat :=
  ⟨proposition_2_18.mpr example_5_14_containsMandatory.1, example_5_14_containsMandatory.2⟩

end NeuralCodes
