module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TopComb.Graph.LoopGraphCat
public import TopComb.Simplicial.CategoricalProduct

/-!
# Chapter 4, Section 2: Products of graphs and of simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.2, Definition 4.23 to Proposition 4.26,
pp. 66–67.

Graphs are symmetric relations (`LoopGraph`), so loops are allowed. An abstract simplicial complex
is given by its nonempty faces; its vertices are the elements of the vertex type.
-/

@[expose] public section

open TopComb CategoryTheory CategoryTheory.Limits PreAbstractSimplicialComplex

namespace CombinatorialAlgebraicTopology

universe u

/-- **Definition 4.23** (p. 66). The direct product `T × G` of two graphs has the vertices
`V(T) × V(G)` and the edges `((x, y), (x', y'))` with `(x, x') ∈ E(T)` and `(y, y') ∈ E(G)`. -/
theorem definition_4_23 {V W : Type*} (T : LoopGraph V) (G : LoopGraph W) (x x' : V) (y y' : W) :
    (T.prod G).Adj (x, y) (x', y') ↔ T.Adj x x' ∧ G.Adj y y' := Iff.rfl

/-- The first example after **Definition 4.23** (p. 66): `K₂ × K₂` is the disjoint union of two
copies of `K₂`. -/
theorem definition_4_23_edge : Nonempty (((LoopGraph.complete 2).prod (.complete 2)).Iso
    (.ofSimple ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  let e : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun p => if p.1 = p.2 then .inl p.1 else .inr p.1
      invFun := Sum.elim (fun i => (i, i)) fun i => (i, i + 1)
      left_inv := by decide
      right_inv := by decide }
  refine ⟨⟨e, fun {p q} => ?_⟩⟩
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> simp [e]

/-- The second example after **Definition 4.23** (p. 66): the strong complement of `K₁` is the loop
graph, and the product of any graph `G` with it is isomorphic to `G`. -/
theorem definition_4_23_loop {V : Type*} (G : LoopGraph V) :
    Nonempty ((G.prod (LoopGraph.complete 1).strongCompl).Iso G) :=
  ⟨⟨Equiv.prodUnique V (Fin 1),
    ⟨fun h => ⟨h, LoopGraph.strongCompl_complete_adj.2 (Subsingleton.elim _ _)⟩, fun h => h.1⟩⟩⟩

/-- **Proposition 4.24** (p. 66). The direct product of two graphs, with its projections, is their
categorical product: homomorphisms `α : H → T` and `β : H → G` factor through exactly one
homomorphism `φ : H → T × G`. -/
theorem proposition_4_24 {U V W : Type*} (T : LoopGraph V) (G : LoopGraph W) (H : LoopGraph U)
    (α : H.Hom T) (β : H.Hom G) : ∃! φ : H.Hom (T.prod G),
      (prodRel.fst T.Adj G.Adj).comp φ = α ∧ (prodRel.snd T.Adj G.Adj).comp φ = β :=
  ⟨prodRel.lift α β, ⟨rfl, rfl⟩, by rintro φ ⟨rfl, rfl⟩; rfl⟩

/-- **Proposition 4.24** (p. 66), in the category **Graphs**. -/
theorem proposition_4_24_category (X Y : LoopGraphCat.{u}) :
    Nonempty (IsLimit (BinaryFan.mk (P := LoopGraphCat.of _ (X.graph.prod Y.graph))
      (LoopGraphCat.ofHom (prodRel.fst X.graph.Adj Y.graph.Adj))
      (LoopGraphCat.ofHom (prodRel.snd X.graph.Adj Y.graph.Adj)))) :=
  ⟨LoopGraphCat.isLimitProd X Y⟩

section

variable {U V W : Type*} [DecidableEq V] [DecidableEq W]

/-- **Definition 4.25** (p. 67). The product `Δ₁ ∏ Δ₂` has the vertices `V(Δ₁) × V(Δ₂)`, and `σ` is
a simplex if and only if `p₁(σ) ∈ Δ₁` and `p₂(σ) ∈ Δ₂`. -/
theorem definition_4_25 (Δ₁ : AbstractSimplicialComplex V) (Δ₂ : AbstractSimplicialComplex W)
    (σ : Finset (V × W)) :
    σ ∈ categoricalProduct Δ₁ Δ₂ ↔ σ.image Prod.fst ∈ Δ₁ ∧ σ.image Prod.snd ∈ Δ₂ := Iff.rfl

/-- **Proposition 4.26** (p. 67). The complex `Δ₁ ∏ Δ₂`, with its projections, is the categorical
product: simplicial maps `q₁ : Δ → Δ₁` and `q₂ : Δ → Δ₂` factor through exactly one simplicial map
`q : Δ → Δ₁ ∏ Δ₂`. -/
theorem proposition_4_26 (Δ₁ : AbstractSimplicialComplex V) (Δ₂ : AbstractSimplicialComplex W)
    (Δ : AbstractSimplicialComplex U)
    (q₁ : SimplicialMap Δ.toPreAbstractSimplicialComplex Δ₁.toPreAbstractSimplicialComplex)
    (q₂ : SimplicialMap Δ.toPreAbstractSimplicialComplex Δ₂.toPreAbstractSimplicialComplex) :
    ∃! q : SimplicialMap Δ.toPreAbstractSimplicialComplex
        (categoricalProduct Δ₁ Δ₂).toPreAbstractSimplicialComplex,
      (∀ v, q₁ v = (q v).1) ∧ ∀ v, q₂ v = (q v).2 := by
  refine ⟨SimplicialMap.prodMk q₁ q₂, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro q ⟨h₁, h₂⟩
  exact DFunLike.ext _ _ fun v => Prod.ext (h₁ v).symm (h₂ v).symm

/-- The example after **Proposition 4.26** (p. 67): the categorical product of two simplices `Δ^A`
and `Δ^B` is the simplex `Δ^{A × B}`. -/
theorem proposition_4_26_simplex :
    categoricalProduct (⊤ : AbstractSimplicialComplex V) (⊤ : AbstractSimplicialComplex W) = ⊤ :=
  categoricalProduct_top

end

/-- **Proposition 4.26** (p. 67), in the category **ASC**. -/
theorem proposition_4_26_category (X Y : SimplicialComplexCat.{u}) :
    Nonempty (IsLimit (SimplicialComplexCat.prodFan X Y)) :=
  ⟨SimplicialComplexCat.isLimitProd X Y⟩

end CombinatorialAlgebraicTopology
