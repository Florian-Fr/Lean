module

public import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitContractible

/-!
# Chapter III, Section 6: contractible orbit spaces

tom Dieck, *Transformation Groups*, Theorem III (6.15), p. 222: if a finite group `G` acts on a
contractible finite-dimensional `G`-complex `X`, then `X/G` is contractible.

**Setting.** A `G`-complex is a `TopComb.GCWComplex` on the whole space `X`; it is Hausdorff by
II (1.6). It is finite-dimensional if a skeleton `K.skeletonLT d = X_{d-1}` is `X`.

The proof is the one of the book: the cellular form of (6.12) gives the homology of `X/G`, a loop in
`X/G` is lifted to a path in `X` to show `π₁(X/G) = 0`, and the theorems of Hurewicz and Whitehead
give contractibility. The book first treats solvable groups by induction over the order; here the
induction is carried out for cyclic groups, which are the ones used for arbitrary finite groups.
-/

@[expose] public section

open TopComb MulAction Set

namespace TomDieck

/-- **Theorem (6.15)** (p. 222): let `X` be a finite-dimensional `G`-complex and let `G` be finite.
If `X` is contractible, then `X/G` is contractible. -/
theorem theorem_III_6_15 {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [ContractibleSpace X]
    (K : GCWComplex G (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ) :
    ContractibleSpace (orbitRel.Quotient G X) :=
  have := K.t2Space
  have : T2Space X := (Homeomorph.Set.univ X).symm.isEmbedding.t2Space
  K.contractibleSpace_orbitRel_quotient hd

end TomDieck
