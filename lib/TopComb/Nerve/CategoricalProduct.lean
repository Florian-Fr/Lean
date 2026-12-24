module

public import TopComb.Nerve.FiberLemma
public import TopComb.Simplicial.CategoricalProduct

/-!
# The realization of the categorical product of two complexes

`TopComb.exists_homotopyEquiv_categoricalProduct`: for simplicial complexes `K` and `L`, one of them
finite, the map `|K ∏ L| → |K| × |L|` given by the two projections is a homotopy equivalence. Here
`K ∏ L` is the product in the category of abstract simplicial complexes
(`TopComb.categoricalProduct`).

The map `(x, y) ↦ ((a, b) ↦ x a * y b)` is a section
(`PreAbstractSimplicialComplex.prodSectionMap`); its composite with the projections moves every
point inside a simplex that contains it, so it is homotopic to the identity.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 15.23, p. 269.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem prodSectionMap_comp_prodProjMap (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (hK : K.faces.Finite) :
    ((prodSectionMap K L hK).comp (prodProjMap K L)).Homotopic
      (ContinuousMap.id (Realization (K.categoricalProd L))) := by
  refine Nerve.homotopic_of_forall_support_subset _ _ fun σ =>
    ⟨σ.1.image Prod.fst ×ˢ σ.1.image Prod.snd, product_mem_categoricalProd σ.2.1 σ.2.2,
      fun x => ⟨?_, ?_⟩⟩
  · have hx : (faceInclusion (K.categoricalProd L) σ x).1.support ⊆ σ.1 := by
      rw [faceInclusion_val]
      exact StandardSimplex.support_subset x
    refine (support_prodSectionMap K L hK _ _).trans_subset (Finset.product_subset_product ?_ ?_)
    · refine (congrArg Finsupp.support (prodProjMap_apply_fst_val K L _)).trans_subset ?_
      exact Finsupp.mapDomain_support.trans (Finset.image_subset_image hx)
    · refine (congrArg Finsupp.support (prodProjMap_apply_snd_val K L _)).trans_subset ?_
      exact Finsupp.mapDomain_support.trans (Finset.image_subset_image hx)
  · rw [ContinuousMap.id_apply, faceInclusion_val]
    exact (StandardSimplex.support_subset x).trans fun p hp => Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- **The product and the categorical product.** If `K` is finite, the projections induce a homotopy
equivalence `|K ∏ L| → |K| × |L|`. -/
theorem exists_homotopyEquiv_categoricalProduct (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (hK : K.faces.Finite) :
    ∃ e : Realization (categoricalProduct K L) ≃ₕ Realization K × Realization L,
      e.toFun = prodProjMap K L := by
  let e : Realization (K.categoricalProd L) ≃ₕ Realization K × Realization L :=
    { toFun := prodProjMap K L
      invFun := prodSectionMap K L hK
      left_inv := prodSectionMap_comp_prodProjMap K L hK
      right_inv := by
        rw [prodProjMap_comp_prodSectionMap] }
  exact ⟨e, rfl⟩

end TopComb
