module

public import TopComb.PosetSorting.ChainPolytopes

/-!
# Chapter 12: Chain polytopes

J. Matoušek, *Lectures on Discrete Geometry*, bibliography and remarks to Section 12.3, p. 309.

An ordering of a finite set `X` is a relation `r : X → X → Prop`. `chainPolytope r` is the chain
polytope, `orderPolytope r` is the order polytope, and `SimpleGraph.fromRel r` is the comparability
graph: two different elements are adjacent if they are comparable. `setVec A` is the characteristic
vector of a set `A`. -/

public section

open Finset MeasureTheory TopComb TopComb.PosetSorting
open TopComb.MatroidGeometry (setVec)

open scoped Nat

namespace LecturesOnDiscreteGeometry

variable {X : Type*} [Fintype X]

/-- **The chain polytope** (p. 309) of a partial ordering `r` is the convex hull of the
characteristic vectors of the antichains. It is the polytope of the independent sets of the
comparability graph. It consists of the points with nonnegative coordinates whose sums over chains
are at most `1`. The comparability graph is perfect. -/
theorem page_309_chain_polytope (r : X → X → Prop) [IsPartialOrder X r] :
    chainPolytope r = convexHull ℝ (setVec '' {A | IsAntichain r A}) ∧
    chainPolytope r = independentSetPolytope (SimpleGraph.fromRel r) ∧
    chainPolytope r =
      {x | (∀ a, 0 ≤ x a) ∧ ∀ K : Finset X, IsChain r (K : Set X) → ∑ a ∈ K, x a ≤ 1} ∧
    IsPerfectGraph (SimpleGraph.fromRel r) :=
  ⟨rfl, chainPolytope_eq_independentSetPolytope r, Set.ext fun _ => mem_chainPolytope_iff,
    isPerfectGraph_fromRel r⟩

/-- **The volume of the chain polytope** (p. 309), a theorem of R. P. Stanley. The chain polytope of
a partial ordering `r` of a set of `n` elements has the same volume as the order polytope, that is
`e(r) / n!`. There is a bijection of `ℝ^X` that preserves the volume and maps the order polytope
onto the chain polytope. -/
theorem page_309_volume (r : X → X → Prop) [IsPartialOrder X r] :
    volume (chainPolytope r) = volume (orderPolytope r) ∧
    volume.real (chainPolytope r) = #(linearExtensions r) / (Fintype.card X)! ∧
    ∃ T : (X → ℝ) → X → ℝ, Function.Bijective T ∧ MeasurePreserving T ∧
      T '' orderPolytope r = chainPolytope r :=
  ⟨volume_chainPolytope_eq r, volume_real_chainPolytope r, chainTransfer r,
    bijective_chainTransfer r, measurePreserving_chainTransfer r, image_chainTransfer r⟩

end LecturesOnDiscreteGeometry
