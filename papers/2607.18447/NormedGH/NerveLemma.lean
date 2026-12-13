module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve

/-!
# Lemma 5.1: the nerve lemma

Lemma 5.1 of arXiv:2607.18447, cited there from Hatcher (*Algebraic Topology*, Corollary 4G.3).
A good open cover `{U_α}` of a space `Z` is an open cover whose nonempty finite intersections are
contractible; its nerve is the vendored `AbstractSimplicialComplex.nerve U hU`, whose faces are
the nonempty finite sets of indices with nonempty intersection. Since the members of a good cover
are contractible, they are nonempty (`hU`).

`lemma_5_1` is Hatcher's homotopy nerve theorem for paracompact Hausdorff spaces, vendored from
PaperLib (`AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2`).
-/

@[expose] public section

open AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

namespace NormedGH

/-- **Lemma 5.1 of arXiv:2607.18447 (nerve lemma).** If `{U_α}` is a good open cover of a
paracompact Hausdorff space `Z`, then the nerve of the cover is homotopy equivalent to `Z`. -/
theorem lemma_5_1 {Z : Type u} [TopologicalSpace Z] [ParacompactSpace Z] [T2Space Z]
    {A : Type v} (U : A → Set Z) (hopen : ∀ α, IsOpen (U α)) (hU : ∀ α, (U α).Nonempty)
    (hcover : ⋃ α, U α = Set.univ)
    (hgood : ∀ σ : Finset A, σ.Nonempty → (⋂ α ∈ σ, U α).Nonempty →
      ContractibleSpace ↥(⋂ α ∈ σ, U α)) :
    Nonempty (Z ≃ₕ (nerve U hU).Realization) :=
  nerveHomotopyEquiv_of_t2 U hopen hU hcover hgood

end NormedGH
