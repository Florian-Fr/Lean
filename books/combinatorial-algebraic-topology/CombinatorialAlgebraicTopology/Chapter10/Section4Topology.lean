module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.AcyclicCat.Intervals
public import TopComb.Nerve.PosetProduct
public import TopComb.Trisp.OfComplex

/-!
# Chapter 10, Section 4: The topology of the poset of intervals

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.4.3, pp. 167–168.

This file contains Theorem 10.19 for posets. The order complex of a poset `P` is `orderComplex P`,
and a point of its realization is given by its barycentric coordinates, a finitely supported
function on `P`. The category of intervals of `P` is the poset `NonemptyInterval P` of the closed
intervals `[x, y]` with `x ≤ y`, ordered by inclusion (`definition_10_16_posets`).
-/

@[expose] public section

open CategoryTheory TopComb TopComb.AcyclicCat TopComb.Nerve AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex (orderComplex)
open scoped Simplicial

universe u

namespace CombinatorialAlgebraicTopology

/-- **Theorem 10.19** with display (10.12) (pp. 167–168), for posets: the order complex of the poset
of intervals of `P` is a subdivision of the order complex of `P`. There is a homeomorphism of the
realizations with the map `g` of the book: half of the weight of an interval `[x, y]` goes to `x`
and half of it goes to `y`. So the homeomorphism is linear on every closed simplex, and it maps the
closed simplex of a chain of intervals into the closed simplex of the endpoints. The image of a
point lies in the closed simplex of a chain `σ` of `P` if and only if the endpoints of all intervals
in its support are in `σ`; so every closed simplex of `P` is the union of the images of finitely
many closed simplices. -/
theorem theorem_10_19_posets (P : Type*) [PartialOrder P] :
    ∃ e : (orderComplex (NonemptyInterval P)).Realization ≃ₜ (orderComplex P).Realization,
      (∀ z, (e z).1 = (1 / 2 : ℝ) •
        (z.1.mapDomain (fun I => I.fst) + z.1.mapDomain fun I => I.snd)) ∧
      ∀ z (σ : Finset P), (e z).1.support ⊆ σ ↔ ∀ I ∈ z.1.support, I.fst ∈ σ ∧ I.snd ∈ σ :=
  ⟨intervalComplexHomeomorph P, fun _ => rfl, support_intervalComplexMap_subset_iff⟩

/-- **Theorem 10.19** (p. 167) for posets, in terms of the nerves: the realization of the nerve of
the category of intervals of a poset is homeomorphic to the realization of the nerve of the poset.
-/
theorem theorem_10_19_posets_nerve (P : Type u) [PartialOrder P] :
    Nonempty (|nerve (IntervalCat P)| ≃ₜ |nerve P|) :=
  ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (nerveIsoOfEquivalence (intervalCatEquiv P)))).trans
    ((posetNerveRealizationHomeomorph (NonemptyInterval P)).trans
      ((intervalComplexHomeomorph P).trans (posetNerveRealizationHomeomorph P).symm))⟩

end CombinatorialAlgebraicTopology
