module

public import CombinatorialAlgebraicTopology.Chapter13.Section2
public import TopComb.Hom.Product
public import TopComb.Nerve.OrderComplexProduct

/-!
# Chapter 18, Section 4: products

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 18.4.1 and 18.4.2, pp. 320–322.

Graphs may have loops. The poset of cells `F(Hom(G, H))` is `HomCell G.Adj H.Adj`, and the
barycentric subdivision `Bd Hom(G, H)` is its order complex. The product `H × K` of graphs is
`H.prod K`, the power graph `K^H` is `K.pow H`, and `K₁°` is `LoopGraph.loop`.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopComb TopComb.Nerve TopComb.HomCell
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {U V W : Type*}

/-! ### Section 18.4.1: products in the second argument -/

section Prod

variable [DecidableEq V] [DecidableEq W] (G : LoopGraph U) (H : LoopGraph V) (K : LoopGraph W)

/-- The proof of **Proposition 18.17** (p. 320). For a cell `η` of `Hom(G, H × K)` let `φ η` be the
cell `x ↦ p_H(η x) × p_K(η x)`. Then `φ` is an ascending closure operator, and its image is
isomorphic to `F(Hom(G, H)) × F(Hom(G, K))`: it is the image of the embedding
`(α, β) ↦ (x ↦ α x × β x)`. -/
theorem proposition_18_17_closure : ∃ φ : HomCell G.Adj (H.prod K).Adj →o _,
    IsAscendingClosureOperator φ ∧
    (∀ η x, ((φ η).1 x).1 = (η.1 x).1.image Prod.fst ×ˢ (η.1 x).1.image Prod.snd) ∧
    Set.range φ = Set.range (prodEmbedding G.Adj H.Adj K.Adj) := by
  have h := closureRetraction_prod G.Adj H.Adj K.Adj
  refine ⟨(prodEmbedding G.Adj H.Adj K.Adj).toOrderHom.comp (prodProj G.Adj H.Adj K.Adj),
    ⟨fun η => congrArg (prodEmbedding G.Adj H.Adj K.Adj) (h.left_inv _), fun η x u hu =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩⟩,
    fun η x => rfl, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨η, rfl⟩
    exact ⟨prodProj G.Adj H.Adj K.Adj η, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨prodEmbedding G.Adj H.Adj K.Adj p,
      congrArg (prodEmbedding G.Adj H.Adj K.Adj) (h.left_inv p)⟩

variable [Finite U] [Finite V] [Finite W]

/-- **Proposition 18.17** (p. 320). For finite graphs, `Hom(G, H × K)` and `Hom(G, H) × Hom(G, K)`
have the same simple homotopy type: this holds for the order complexes of the posets of cells
`F(Hom(G, H × K))` and `F(Hom(G, H)) × F(Hom(G, K))`. More precisely, the first one collapses onto
the embedded copy of the second one. -/
theorem proposition_18_17 :
    CollapsesTo (orderComplex (HomCell G.Adj (H.prod K).Adj)).toPreAbstractSimplicialComplex
        (fullSub (orderComplex (HomCell G.Adj (H.prod K).Adj)).toPreAbstractSimplicialComplex
          (Set.range (prodEmbedding G.Adj H.Adj K.Adj))) ∧
      SameSimpleHomotopyType
        (orderComplex (HomCell G.Adj (H.prod K).Adj)).toPreAbstractSimplicialComplex
        (orderComplex
          (HomCell G.Adj H.Adj × HomCell G.Adj K.Adj)).toPreAbstractSimplicialComplex :=
  have h := (closureRetraction_prod G.Adj H.Adj K.Adj).collapseRetraction
  ⟨h.collapsesTo, h.sameSimpleHomotopyType⟩

/-- **Display (18.6)** (p. 320): `Hom(G, H × K) ≃ Hom(G, H) × Hom(G, K)` for finite graphs. The maps
induced by the two projections are the components of a homotopy equivalence from
`|Bd Hom(G, H × K)|` to the product of the spaces `|Bd Hom(G, H)|` and `|Bd Hom(G, K)|`. -/
theorem display_18_6 [DecidableEq (HomCell G.Adj (H.prod K).Adj)]
    [DecidableEq (HomCell G.Adj H.Adj)] [DecidableEq (HomCell G.Adj K.Adj)] :
    ∃ E : (orderComplex (HomCell G.Adj (H.prod K).Adj)).Realization ≃ₕ
        (orderComplex (HomCell G.Adj H.Adj)).Realization ×
          (orderComplex (HomCell G.Adj K.Adj)).Realization,
      E.toFun = (orderComplexMap (HomCell.map (r := G.Adj)
          (prodRel.fst H.Adj K.Adj))).realizationMap.prodMk
        (orderComplexMap (HomCell.map (r := G.Adj) (prodRel.snd H.Adj K.Adj))).realizationMap := by
  classical
  refine ⟨(closureRetraction_prod G.Adj H.Adj K.Adj).homotopyRetraction.homotopyEquiv.trans
    (orderComplexProdHomeomorph _ _).toHomotopyEquiv, ?_⟩
  change ((orderComplexMap (OrderHom.fst : HomCell G.Adj H.Adj × HomCell G.Adj K.Adj →o _)
      ).realizationMap.comp (orderComplexMap (prodProj G.Adj H.Adj K.Adj)).realizationMap).prodMk
    ((orderComplexMap (OrderHom.snd : HomCell G.Adj H.Adj × HomCell G.Adj K.Adj →o _)
      ).realizationMap.comp (orderComplexMap (prodProj G.Adj H.Adj K.Adj)).realizationMap) = _
  rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp,
    ← orderComplexMap_comp]
  rfl

end Prod

/-! ### Section 18.4.2: products in the first argument -/

section Power

/-- **Definition 18.18** (p. 321). The vertices of the power graph `K^H` are the maps
`f : V(H) → V(K)`, and `(f, g)` is an edge if and only if `(f(v), g(w))` is an edge of `K` for every
edge `(v, w)` of `H`. -/
theorem definition_18_18 (H : LoopGraph V) (K : LoopGraph W) (f g : V → W) :
    (K.pow H).Adj f g ↔ ∀ v w, H.Adj v w → K.Adj (f v) (g w) := Iff.rfl

/-- **Display (18.7)** (p. 321): the adjunction between products and power graphs. The homomorphisms
`G × H → K` correspond to the homomorphisms `G → K^H`. -/
theorem display_18_7 (G : LoopGraph U) (H : LoopGraph V) (K : LoopGraph W) :
    ∃ e : (G.prod H).Hom K ≃ G.Hom (K.pow H), ∀ f x v, e f x v = f (x, v) :=
  ⟨powRel.curry G.Adj H.Adj K.Adj, fun _ _ _ => rfl⟩

variable [Fintype V] [DecidableEq V] [DecidableEq W] (G : LoopGraph U) (H : LoopGraph V)
  (K : LoopGraph W)

/-- The proof of **Proposition 18.19** (p. 321). For a cell `η` of `Hom(G, K^H)` let `φ η` be the
cell that has at `x` the set of all maps `g` such that every value `g(v)` is a value `f(v)` for an
element `f` of `η x`. Then `φ` is an ascending closure operator, and its image is isomorphic to
`F(Hom(G × H, K))`: it is the image of the embedding `η ↦ η̃` with
`η̃ x = {f | f(v) ∈ η(x, v) for all v}`. -/
theorem proposition_18_19_closure : ∃ φ : HomCell G.Adj (K.pow H).Adj →o _,
    IsAscendingClosureOperator φ ∧
    (∀ η x g, g ∈ ((φ η).1 x).1 ↔ ∀ v, ∃ f ∈ (η.1 x).1, f v = g v) ∧
    Set.range φ = Set.range (curryEmbedding G.Adj H.Adj K.Adj) ∧
    ∀ η x f, f ∈ ((curryEmbedding G.Adj H.Adj K.Adj η).1 x).1 ↔ ∀ v, f v ∈ (η.1 (x, v)).1 := by
  have h := closureRetraction_curry G.Adj H.Adj K.Adj
  have hφ (η : HomCell G.Adj (K.pow H).Adj) (x : U) (g : V → W) :
      g ∈ ((curryEmbedding G.Adj H.Adj K.Adj (uncurryMap G.Adj H.Adj K.Adj η)).1 x).1 ↔
        ∀ v, ∃ f ∈ (η.1 x).1, f v = g v := by
    rw [mem_curryEmbedding]
    exact forall_congr' fun v => Finset.mem_image
  refine ⟨(curryEmbedding G.Adj H.Adj K.Adj).toOrderHom.comp (uncurryMap G.Adj H.Adj K.Adj),
    ⟨fun η => congrArg (curryEmbedding G.Adj H.Adj K.Adj) (h.left_inv _), fun η x g hg =>
      (hφ η x g).2 fun v => ⟨g, hg, rfl⟩⟩, hφ, Set.Subset.antisymm ?_ ?_,
    fun _ _ _ => mem_curryEmbedding _ _ _⟩
  · rintro _ ⟨η, rfl⟩
    exact ⟨uncurryMap G.Adj H.Adj K.Adj η, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨curryEmbedding G.Adj H.Adj K.Adj p,
      congrArg (curryEmbedding G.Adj H.Adj K.Adj) (h.left_inv p)⟩

/-- **Proposition 18.19** (p. 321). For finite graphs, `Hom(G × H, K)` and `Hom(G, K^H)` have the
same simple homotopy type. More precisely, `Bd Hom(G, K^H)` collapses onto the embedded copy of
`Bd Hom(G × H, K)`. -/
theorem proposition_18_19 [Finite U] [Finite W] :
    CollapsesTo (orderComplex (HomCell G.Adj (K.pow H).Adj)).toPreAbstractSimplicialComplex
        (fullSub (orderComplex (HomCell G.Adj (K.pow H).Adj)).toPreAbstractSimplicialComplex
          (Set.range (curryEmbedding G.Adj H.Adj K.Adj))) ∧
      SameSimpleHomotopyType
        (orderComplex (HomCell (G.prod H).Adj K.Adj)).toPreAbstractSimplicialComplex
        (orderComplex (HomCell G.Adj (K.pow H).Adj)).toPreAbstractSimplicialComplex :=
  have h := (closureRetraction_curry G.Adj H.Adj K.Adj).collapseRetraction
  ⟨h.collapsesTo, h.sameSimpleHomotopyType.symm⟩

/-- **Display (18.8)** (p. 321): `Hom(G × H, K) ≃ Hom(G, K^H)`. The embedding `η ↦ η̃` induces a
homotopy equivalence of the order complexes of the posets of cells. Here `H` is finite, and `G` and
`K` may be infinite. -/
theorem display_18_8 [DecidableEq (HomCell (G.prod H).Adj K.Adj)]
    [DecidableEq (HomCell G.Adj (K.pow H).Adj)] :
    ∃ E : (orderComplex (HomCell (G.prod H).Adj K.Adj)).Realization ≃ₕ
        (orderComplex (HomCell G.Adj (K.pow H).Adj)).Realization,
      E.toFun = (orderComplexMap (P := HomCell (G.prod H).Adj K.Adj)
        (Q := HomCell G.Adj (K.pow H).Adj)
        (curryEmbedding G.Adj H.Adj K.Adj).toOrderHom).realizationMap :=
  have h : HomotopyRetraction (P := HomCell G.Adj (K.pow H).Adj)
      (Q := HomCell (G.prod H).Adj K.Adj) _ _ :=
    (closureRetraction_curry G.Adj H.Adj K.Adj).homotopyRetraction
  ⟨h.homotopyEquiv.symm, rfl⟩

end Power

/-! ### The special case `G = K₁°` -/

section CliqueComplex

/-- The special case `G = K₁°` of (18.8) (p. 322): the complex `Hom(K₁°, G)` is the clique complex
of the subgraph of `G` induced by the vertices with loops. Here `Hom(K₁°, G)` is given by its poset
of cells, and a cell corresponds to the set `η(·)` of vertices of `G`. -/
theorem display_18_8_loop (G : LoopGraph W) :
    ∃ e : HomCell LoopGraph.loop.Adj G.Adj ≃o
        Face (G.induce G.loops).toSimple.cliqueComplex.toPreAbstractSimplicialComplex,
      ∀ η w, w ∈ (e η).1 ↔ w.1 ∈ (η.1 ()).1 := by
  rw [LoopGraph.toSimple_induce_loops]
  exact ⟨loopRelCliqueIso G.Adj, fun _ _ => mem_loopRelCliqueIso⟩

/-- The special case `G = K₁°` of (18.8) (p. 322): a vertex `f` of `K^H` has a loop if and only if
`f` is a graph homomorphism from `H` to `K`. -/
theorem display_18_8_loops_pow (H : LoopGraph V) (K : LoopGraph W) :
    (K.pow H).loops = {f | ∃ φ : H.Hom K, ⇑φ = f} := Set.ext fun _ => LoopGraph.mem_loops_pow _ _

/-- The special case `G = K₁°` of (18.8) (p. 322): for finite graphs `H` and `K`, the complex
`Hom(H, K)` has the simple homotopy type of the clique complex of the subgraph of `K^H` induced by
the set of all graph homomorphisms from `H` to `K`. -/
theorem display_18_8_clique [Finite V] [Finite W] (H : LoopGraph V) (K : LoopGraph W) :
    SameSimpleHomotopyType (orderComplex (HomCell H.Adj K.Adj)).toPreAbstractSimplicialComplex
      ((K.pow H).induce
        {f | ∃ φ : H.Hom K, ⇑φ = f}).toSimple.cliqueComplex.toPreAbstractSimplicialComplex := by
  rw [← display_18_8_loops_pow, LoopGraph.toSimple_induce_loops]
  exact sameSimpleHomotopyType_cliqueComplex H.Adj K.Adj

end CliqueComplex

end CombinatorialAlgebraicTopology
