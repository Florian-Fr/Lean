module

public import TopComb.GraphDiagrams.Regular
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Distance functions are of Morse type

The Morse type condition in §3 of arXiv:1903.08298, for the distance
to any point of a finite connected metric graph. Outside the finite
exceptional set the fiber of the product description is finite discrete.
The sections extend even to continuous maps on the whole real line.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs TauCeti AlgebraicTopology

universe u

namespace TopComb.GraphDiagrams.Network

attribute [local instance] finiteV finiteE

variable (G : Network.{u}) (u : G.Space)

theorem finite_level (r : ℝ) : {x : G.Space | dist x u = r}.Finite := by
  let f (e : G.E) := {t ∈ Icc (0 : ℝ) (G.length e) | dist (G.edge e t) u = r}
  have hf (e) : (f e).Finite := finite_parameters G.connected (ℓ := G.length) u r e
  refine ((finite_range G.vertex).union
    (finite_iUnion (fun e => (hf e).image (G.edge e)))).subset ?_
  intro x hx
  have hm := G.cover ▸ mem_univ x
  rcases hm with h | h
  · exact .inl h
  obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
  exact .inr (mem_iUnion.mpr ⟨e,t,⟨ht,hx⟩,rfl⟩)

/-- Finite generation of level homology, in particular for integral
coefficients when the graph is in the universe of small types. -/
theorem level_homology (r : ℝ) (R : Type u) [Ring R] [IsNoetherianRing R] (i : ℕ) :
    Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj
      (ModuleCat.of R R)).obj (TopCat.of {x : G.Space | dist x u = r})) := by
  have := (G.finite_level u r).to_subtype
  exact finite_singularHomology_of_finiteCWType _ (ModuleCat.of R R) _

/-- Product and extension clauses of the Morse type condition. The result
applies to any interval disjoint from the finite set, including unbounded
components of its complement. -/
theorem morse :
    ∃ C : Set ℝ, C.Finite ∧ ∀ I : Set ℝ, IsPreconnected I → Disjoint I C →
      ∃ (Y : Type u) (_ : TopologicalSpace Y), Finite Y ∧ DiscreteTopology Y ∧
        CompactSpace Y ∧ LocallyConnectedSpace Y ∧
        ∃ (e : Y × I ≃ₜ {x : G.Space | dist x u ∈ I}) (F : Y × ℝ → G.Space),
          Continuous F ∧ (∀ y (t : I), F (y,t.val) = (e (y,t)).val) ∧
          (∀ y (t : I), dist (e (y,t)).val u = t.val) ∧
          ∀ y t, t ∈ closure I → dist (F (y,t)) u = t := by
  refine ⟨_,G.exceptional_finite u,fun I hI hc => ?_⟩
  let D := G.regular u hI hc
  have hf : Continuous (fun x => dist x u) := continuous_id.dist continuous_const
  exact ⟨D.Fiber, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D.product hf,D.extend,D.continuous_extend,D.product_extends hf,D.product_height hf,
    fun y _ ht => D.closure_height hf y ht⟩

end TopComb.GraphDiagrams.Network
