module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
public import TopComb.Nerve.Functorial

/-!
# Lemma 2.3: the nerve lemma and its functorial form

Lemma 2.3 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride). A good open cover
`U = {U_i}_{i ∈ I}` of a space `Z` is an open cover whose nonempty finite intersections are
contractible; its nerve `N(U)` is the vendored `AbstractSimplicialComplex.nerve U hU`, whose
faces are the nonempty finite `σ ⊆ I` with `⋂_{i ∈ σ} U_i` nonempty. Since the members of a good
cover are contractible, they are nonempty (`hU`).

* `lemma_2_3`: `N(U) ≃ Z` for a good open cover of a paracompact Hausdorff space; this is
  Hatcher's homotopy nerve theorem (Corollary 4G.3 of *Algebraic Topology*), vendored from
  PaperLib (`AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2`).
* `lemma_2_3_functorial`: if `U'` is a second good open cover with `U_i ⊆ U'_i`, the inclusion
  `|N(U)| → |N(U')|` is a homotopy equivalence
  (`TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve`).
-/

@[expose] public section

open AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

namespace HausdorffGH

/-- **Lemma 2.3 of arXiv:2309.16648, first part (nerve lemma).** If `U` is a good open cover of a
paracompact Hausdorff space `Z`, then `Z` is homotopy equivalent to the realization of the nerve
`N(U)`. -/
theorem lemma_2_3 {Z : Type u} [TopologicalSpace Z] [ParacompactSpace Z] [T2Space Z]
    {I : Type v} (U : I → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset I, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (Z ≃ₕ (nerve U hU).Realization) :=
  nerveHomotopyEquiv_of_t2 U hopen hU hcover hgood

/-- **Lemma 2.3 of arXiv:2309.16648, second part (functorial nerve lemma).** If `U` and `U'` are
good open covers of a paracompact Hausdorff space `Z`, indexed by the same set `I`, with
`U i ⊆ U' i` for all `i`, then the inclusion `|N(U)| → |N(U')|` is a homotopy equivalence. -/
theorem lemma_2_3_functorial {Z : Type u} [TopologicalSpace Z] [ParacompactSpace Z] [T2Space Z]
    {I : Type u} {U U' : I → Set Z} (hopen : ∀ i, IsOpen (U i)) (hopen' : ∀ i, IsOpen (U' i))
    (hU : ∀ i, (U i).Nonempty) (hU' : ∀ i, (U' i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset I, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i))
    (hgood' : ∀ σ : Finset I, σ.Nonempty → (⋂ i ∈ σ, U' i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U' i))
    (hUU' : ∀ i, U i ⊆ U' i) :
    ∃ e : (nerve U hU).Realization ≃ₕ (nerve U' hU').Realization,
      ⇑e = realizationMap (nerve_mono hU hU' hUU') :=
  TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve hopen hopen' hU hU' hcover hgood
    hgood' hUU'

end HausdorffGH
