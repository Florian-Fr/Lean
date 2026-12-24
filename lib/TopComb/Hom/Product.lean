module

public import TopComb.Hom.Cells
public import TopComb.Nerve.RetractionCollapse
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
import TopComb.Nerve.SimpleFiber

/-!
# Hom complexes and products of graphs

For relations `r`, `s`, `t` the Hom complexes of products and powers are compared by closure
operators on the posets of cells:

* `HomCell.closureRetraction_prod`: `Hom(r, s × t)` and `Hom(r, s) × Hom(r, t)`. The cell
  `(η₁, η₂)` goes to `v ↦ η₁ v × η₂ v` (`HomCell.prodEmbedding`), and in the other direction the
  two projections are used (`HomCell.prodProj`). For a product of polyhedral complexes the poset of
  cells is the product of the posets of cells.
* `HomCell.closureRetraction_curry`: `Hom(t, s^r)` and `Hom(t × r, s)`. The cell `η` of the latter
  goes to `x ↦ {f | f v ∈ η (x, v) for all v}` (`HomCell.curryEmbedding`), and in the other
  direction the values are collected (`HomCell.uncurryMap`).

In both cases the order complex of the first poset collapses to that of the second one if all sets
are finite (`ClosureRetraction.collapsesTo`), and there is a homotopy equivalence in general.

**Clique complexes.** `loopedGraph s` is the simple graph on the elements with loops of the relation
`s`; for a graph `G` it is the looped part of `G`, without the loops. The complex `Hom(K₁°, s)` is
the clique complex of `loopedGraph s` (`HomCell.loopRelCliqueIso`). As `K₁° × r ≅ r`, this shows
that `Hom(r, s)` has the simple homotopy type of the clique complex of the graph of homomorphisms
`loopedGraph (powRel s r)`, in which `f ≠ g` are adjacent if `s (f a) (g b)` and `s (g a) (f b)`
whenever `r a b` (`HomCell.sameSimpleHomotopyType_cliqueComplex`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.4.2, pp. 320–322.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex

variable {V W X : Type*}

namespace HomCell

/-! ### Products in the second argument -/

section Prod

variable (r : V → V → Prop) (s : W → W → Prop) (t : X → X → Prop)

/-- The cell `v ↦ η₁ v × η₂ v` of `Hom(r, s × t)` for cells `η₁` of `Hom(r, s)` and `η₂` of
`Hom(r, t)`. -/
def prodEmbedding : HomCell r s × HomCell r t ↪o HomCell r (prodRel s t) :=
  OrderEmbedding.ofMapLEIff (fun p => ⟨fun v => ⟨(p.1.1 v).1 ×ˢ (p.2.1 v).1,
      (p.1.1 v).2.product (p.2.1 v).2⟩, fun a b hab u hu w hw =>
        ⟨p.1.2 a b hab _ (mem_product.1 hu).1 _ (mem_product.1 hw).1,
          p.2.2 a b hab _ (mem_product.1 hu).2 _ (mem_product.1 hw).2⟩⟩) fun p q => by
    refine ⟨fun h => ⟨fun v u hu => ?_, fun v u hu => ?_⟩, fun h v =>
      product_subset_product (h.1 v) (h.2 v)⟩
    · obtain ⟨w, hw⟩ := (p.2.1 v).2
      exact (mem_product.1 (h v (mem_product.2 ⟨hu, hw⟩ : (u, w) ∈ _))).1
    · obtain ⟨w, hw⟩ := (p.1.1 v).2
      exact (mem_product.1 (h v (mem_product.2 ⟨hw, hu⟩ : (w, u) ∈ _))).2

@[simp] theorem prodEmbedding_apply (p : HomCell r s × HomCell r t) (v : V) :
    ((prodEmbedding r s t p).1 v).1 = (p.1.1 v).1 ×ˢ (p.2.1 v).1 := rfl

variable [DecidableEq W] [DecidableEq X]

/-- The pair of the maps `Hom(r, s × t) → Hom(r, s)` and `Hom(r, s × t) → Hom(r, t)` induced by the
projections. -/
def prodProj : HomCell r (prodRel s t) →o HomCell r s × HomCell r t :=
  (map (prodRel.fst s t)).prod (map (prodRel.snd s t))

@[simp] theorem prodProj_apply (η : HomCell r (prodRel s t)) :
    prodProj r s t η = (map (prodRel.fst s t) η, map (prodRel.snd s t) η) := rfl

/-- **Products in the second argument.** The projections `Hom(r, s × t) → Hom(r, s) × Hom(r, t)`
are a left inverse of the embedding `(η₁, η₂) ↦ η₁ × η₂`, and the composition in the other order
is the ascending closure operator that sends `η v` to the product of its two projections. -/
theorem closureRetraction_prod : ClosureRetraction (prodEmbedding r s t) (prodProj r s t) := by
  refine .of_le (fun p => ?_) fun η v u hu => ?_
  · refine Prod.ext (Subtype.ext <| funext fun v => Subtype.ext ?_)
      (Subtype.ext <| funext fun v => Subtype.ext ?_)
    · exact product_image_fst (p.2.1 v).2
    · exact product_image_snd (p.1.1 v).2
  · exact mem_product.2 ⟨mem_image_of_mem _ hu, mem_image_of_mem _ hu⟩

end Prod

/-! ### Products in the first argument -/

section Power

variable (t : X → X → Prop) (r : V → V → Prop) (s : W → W → Prop) [Fintype V] [DecidableEq V]

/-- The cell `x ↦ {f | f v ∈ η (x, v) for all v}` of `Hom(t, s^r)` for a cell `η` of
`Hom(t × r, s)`. -/
def curryEmbedding : HomCell (prodRel t r) s ↪o HomCell t (powRel s r) :=
  OrderEmbedding.ofMapLEIff (fun η => ⟨fun x => ⟨Fintype.piFinset fun v => (η.1 (x, v)).1,
      Fintype.piFinset_nonempty.2 fun v => (η.1 (x, v)).2⟩, fun x y hxy f hf g hg a b hab =>
        η.2 (x, a) (y, b) ⟨hxy, hab⟩ _ (Fintype.mem_piFinset.1 hf a) _
          (Fintype.mem_piFinset.1 hg b)⟩) fun η θ => by
    classical
    refine ⟨?_, fun h x => Fintype.piFinset_subset _ _ fun v => h (x, v)⟩
    rintro h ⟨x, v⟩
    have := image_subset_image (f := fun f => f v) (h x)
    rwa [Fintype.eval_image_piFinset _ _ fun v _ => (η.1 (x, v)).2,
      Fintype.eval_image_piFinset _ _ fun v _ => (θ.1 (x, v)).2] at this

@[simp] theorem mem_curryEmbedding {η : HomCell (prodRel t r) s} {x : X} {f : V → W} :
    f ∈ ((curryEmbedding t r s η).1 x).1 ↔ ∀ v, f v ∈ (η.1 (x, v)).1 := Fintype.mem_piFinset

variable [DecidableEq W]

omit [Fintype V] [DecidableEq V] in
/-- The cell `(x, v) ↦ {f v | f ∈ η x}` of `Hom(t × r, s)` for a cell `η` of `Hom(t, s^r)`. -/
def uncurryMap : HomCell t (powRel s r) →o HomCell (prodRel t r) s where
  toFun η := ⟨fun p => ⟨(η.1 p.1).1.image fun f => f p.2, (η.1 p.1).2.image _⟩,
    fun p q hpq u hu w hw => by
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hu
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hw
      exact η.2 _ _ hpq.1 f hf g hg _ _ hpq.2⟩
  monotone' _ _ h p := image_subset_image (h p.1)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem uncurryMap_apply (η : HomCell t (powRel s r)) (p : X × V) :
    ((uncurryMap t r s η).1 p).1 = (η.1 p.1).1.image fun f => f p.2 := rfl

/-- **Products in the first argument.** The map `Hom(t, s^r) → Hom(t × r, s)` that collects the
values is a left inverse of the embedding `Hom(t × r, s) → Hom(t, s^r)`, and the composition in the
other order is the ascending closure operator that adds to `η x` all maps whose values are values of
elements of `η x`. -/
theorem closureRetraction_curry : ClosureRetraction (curryEmbedding t r s) (uncurryMap t r s) := by
  refine .of_le (fun η => Subtype.ext <| funext fun p => Subtype.ext ?_) fun η x f hf => ?_
  · exact Fintype.eval_image_piFinset _ _ fun v _ => (η.1 (p.1, v)).2
  · exact Fintype.mem_piFinset.2 fun v => mem_image_of_mem _ hf

end Power

end HomCell

/-! ### Clique complexes -/

/-- The simple graph on the elements `w` with `s w w`, in which `u ≠ w` are adjacent if `s u w` and
`s w u`. For a graph with loops it is the subgraph induced by the vertices with loops, without the
loops. -/
def loopedGraph (s : W → W → Prop) : SimpleGraph {w // s w w} where
  Adj u w := u ≠ w ∧ s u w ∧ s w u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem loopedGraph_adj {s : W → W → Prop} {u w : {w // s w w}} :
    (loopedGraph s).Adj u w ↔ u ≠ w ∧ s u w ∧ s w u := Iff.rfl

theorem loopedGraph_adj_of_symm {s : W → W → Prop} [Std.Symm s] {u w : {w // s w w}} :
    (loopedGraph s).Adj u w ↔ u ≠ w ∧ s u w :=
  and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, Std.Symm.symm _ _ h⟩⟩

/-- For a graph with loops, `loopedGraph` is the subgraph induced by the vertices with loops, with
the loops deleted. -/
theorem _root_.TopComb.LoopGraph.toSimple_induce_loops (G : LoopGraph W) :
    (G.induce G.loops).toSimple = loopedGraph G.Adj := by
  ext u w
  exact (loopedGraph_adj_of_symm (s := G.Adj)).symm

private theorem mem_map_impEmbedding {p : W → Prop} {A : Finset W} (h : ∀ w ∈ A, p w)
    {w : {w // p w}} : w ∈ A.attach.map (Subtype.impEmbedding _ _ h) ↔ w.1 ∈ A := by
  rw [mem_map]
  refine ⟨?_, fun hw => ⟨⟨w.1, hw⟩, mem_attach _ _, rfl⟩⟩
  rintro ⟨w', -, rfl⟩
  exact w'.2

namespace HomCell

/-- **The complex `Hom(K₁°, s)` is the clique complex of the looped part of `s`.** The cell `η`
corresponds to its only set `η ()`. -/
def loopRelCliqueIso (s : W → W → Prop) :
    HomCell loopRel s ≃o Face (loopedGraph s).cliqueComplex.toPreAbstractSimplicialComplex where
  toFun η := ⟨(η.1 ()).1.attach.map (Subtype.impEmbedding _ _ fun w hw =>
      η.2 () () trivial w hw w hw), by
    refine SimpleGraph.mem_cliqueComplex_iff.2 ⟨(η.1 ()).2.attach.map, ?_⟩
    intro u hu w hw huw
    have hu := (mem_map_impEmbedding _).1 (mem_coe.1 hu)
    have hw := (mem_map_impEmbedding _).1 (mem_coe.1 hw)
    exact ⟨huw, η.2 () () trivial _ hu _ hw, η.2 () () trivial _ hw _ hu⟩⟩
  invFun A := ⟨fun _ => ⟨A.1.map ⟨Subtype.val, Subtype.val_injective⟩,
      (SimpleGraph.mem_cliqueComplex_iff.1 A.2).1.map⟩, fun _ _ _ u hu w hw => by
    obtain ⟨u', hu', rfl⟩ := mem_map.1 hu
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    by_cases h : u' = w'
    · exact h ▸ u'.2
    · exact ((SimpleGraph.mem_cliqueComplex_iff.1 A.2).2 (mem_coe.2 hu') (mem_coe.2 hw') h).2.1⟩
  left_inv η := Subtype.ext <| funext fun _ => Subtype.ext <| by
    ext w
    refine mem_map.trans ⟨?_, fun hw => ?_⟩
    · rintro ⟨w', hw', rfl⟩
      exact (mem_map_impEmbedding _).1 hw'
    · exact ⟨⟨w, η.2 () () trivial w hw w hw⟩, (mem_map_impEmbedding _).2 hw, rfl⟩
  right_inv A := Subtype.ext <| by
    ext w
    exact (mem_map_impEmbedding _).trans (mem_map' _)
  map_rel_iff' := by
    intro η θ
    refine ⟨fun h _ w hw => ?_, fun h w hw => ?_⟩
    · exact (mem_map_impEmbedding _).1
        (h ((mem_map_impEmbedding _).2 hw : (⟨w, η.2 () () trivial w hw w hw⟩ : {w // s w w}) ∈ _))
    · exact (mem_map_impEmbedding _).2 (h () ((mem_map_impEmbedding _).1 hw))

@[simp] theorem mem_loopRelCliqueIso {s : W → W → Prop} {η : HomCell loopRel s}
    {w : {w // s w w}} : w ∈ (loopRelCliqueIso s η).1 ↔ w.1 ∈ (η.1 ()).1 :=
  mem_map_impEmbedding _

/-- For finite `W`, the order complex of the cells of `Hom(K₁°, s)` has the simple homotopy type of
the clique complex of the looped part of `s`, whose barycentric subdivision it is. -/
theorem sameSimpleHomotopyType_loopRel [Finite W] (s : W → W → Prop) :
    SameSimpleHomotopyType (orderComplex (HomCell loopRel s)).toPreAbstractSimplicialComplex
      (loopedGraph s).cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  exact (sameSimpleHomotopyType_orderComplex_of_orderIso (loopRelCliqueIso s)).trans
    (sameSimpleHomotopyType_barycentricSubdivision (Set.toFinite _)).symm

section CliqueComplex

variable (r : V → V → Prop) (s : W → W → Prop)

/-- The isomorphism `Hom(K₁° × r, s) ≅ Hom(r, s)`. -/
def loopRelProdIso [DecidableEq W] : HomCell (prodRel loopRel r) s ≃o HomCell r s :=
  congr ((prodRel.swap loopRel r).trans (prodLoopRelIso r)) (RelIso.refl s)

/-- **The complex `Hom(r, s)` is, up to simple homotopy, the clique complex of a graph on the
homomorphisms `r → s`.** Homomorphisms `f ≠ g` are adjacent if they are adjacent in the power graph
`s^r`. -/
theorem sameSimpleHomotopyType_cliqueComplex [Finite V] [Finite W] :
    SameSimpleHomotopyType (orderComplex (HomCell r s)).toPreAbstractSimplicialComplex
      (loopedGraph (powRel s r)).cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  have := Fintype.ofFinite V
  exact (sameSimpleHomotopyType_orderComplex_of_orderIso (loopRelProdIso r s)).symm.trans
    ((closureRetraction_curry loopRel r s).collapseRetraction.sameSimpleHomotopyType.symm.trans
      (sameSimpleHomotopyType_loopRel (powRel s r)))

end CliqueComplex

end HomCell

end TopComb
