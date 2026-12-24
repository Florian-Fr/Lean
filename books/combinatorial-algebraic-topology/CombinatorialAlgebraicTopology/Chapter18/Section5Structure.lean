module

public import CombinatorialAlgebraicTopology.Chapter13.Section2
public import TopComb.Hom.Fold
public import TopComb.Hom.FoldCells

/-!
# Chapter 18, Section 5: folds

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 18.5, pp. 323–325.

Graphs may have loops. For a graph `G` and a vertex `v`, the graph `G - v` is the graph
`G.induce {v}ᶜ` on the set of the other vertices. `IsFold G.Adj u v` says that `G - v` is a fold of
`G` with the vertex `u` as in the definition. The inclusion `i : G - v → G` is `G.induceHom {v}ᶜ`,
and the folding homomorphism `f : G → G - v` is `IsFold.retraction`. The poset of cells
`F(Hom(G, H))` is `HomCell G.Adj H.Adj`, and the barycentric subdivision `Bd Hom(G, H)` is its order
complex. As a complex of products of simplices, `Hom(G, H)` is the set `homCells G.Adj H.Adj` of
cells. -/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve TopComb.HomCell
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {V W : Type*}

/-! ### Section 18.5.1: definition and first properties -/

/-- **Definition 18.20** (p. 323). The graph `G - v` is a fold of `G` if there is a vertex `u ≠ v`
with `N(u) ⊇ N(v)`. -/
theorem definition_18_20 (G : LoopGraph V) (u v : V) :
    IsFold G.Adj u v ↔ u ≠ v ∧ {w | G.Adj v w} ⊆ {w | G.Adj u w} := isFold_iff_of_symm

/-- The folding homomorphism after **Definition 18.20** (p. 323): if `N(u) ⊇ N(v)`, there is a
homomorphism `f : G → G - v` with `f(v) = u` and `f(x) = x` for `x ≠ v`. The inclusion
`i : G - v → G` is a homomorphism for every vertex `v`, and `f ∘ i` is the identity. -/
theorem definition_18_20_folding {G : LoopGraph V} {u v : V} (h : IsFold G.Adj u v) :
    ∃ f : G.Hom (G.induce {v}ᶜ), (f v).1 = u ∧ (∀ x, x ≠ v → (f x).1 = x) ∧
      ∀ x, f (G.induceHom {v}ᶜ x) = x :=
  ⟨h.retraction, h.coe_retraction_self, fun _ => h.coe_retraction_of_ne,
    fun x => Subtype.ext (h.coe_retraction_of_ne x.2)⟩

/-- The alternative definition of a fold after **Definition 18.20** (p. 323). If `v ≠ u` has no
loop, then `N(u) ⊇ N(v)` if and only if the map with `v ↦ u` and `x ↦ x` for `x ≠ v` is a
homomorphism. -/
theorem definition_18_20_hom [DecidableEq V] (G : LoopGraph V) {u v : V} (huv : u ≠ v)
    (hv : ¬ G.Adj v v) :
    IsFold G.Adj u v ↔ ∃ f : G.Hom G, ∀ x, f x = if x = v then u else x := by
  rw [isFold_iff_forall_rel huv hv]
  have key (x : V) : Function.update id v u x = if x = v then u else x := by
    simp [Function.update_apply]
  constructor
  · exact fun h => ⟨⟨_, h _ _⟩, key⟩
  · rintro ⟨f, hf⟩ a b hab
    rw [key, key, ← hf, ← hf]
    exact f.map_rel hab

/-- The condition on loops in `definition_18_20_hom`: for the graph with two vertices that have
loops and are not adjacent, the map that sends one vertex to the other is a homomorphism, and
neither vertex folds to the other. -/
theorem definition_18_20_loops : ∃ G : LoopGraph Bool,
    (∃ f : G.Hom G, ∀ x, f x = if x = false then true else x) ∧
      ¬ IsFold G.Adj true false ∧ ¬ IsFold G.Adj false true :=
  ⟨⟨Eq, ⟨fun _ _ => Eq.symm⟩⟩, ⟨⟨fun x => if x = false then true else x,
    fun h => congrArg (fun x => if x = false then true else x) h⟩, fun _ => rfl⟩,
    fun h => Bool.noConfusion (h.left false rfl),
    fun h => Bool.noConfusion (h.left true rfl)⟩

/-- **Definition 18.20** (p. 323): sequences of folds. A graph `G` *folds to* the subgraph induced
by a set `T` of vertices if there is a finite sequence of folds that begins with `G` and ends with
this subgraph; this is `FoldsTo G.Adj Set.univ T`. In each step a vertex `v` is removed from the
current set `S` such that the graph induced by `S \ {v}` is a fold of that induced by `S`. -/
theorem definition_18_20_sequences (G : LoopGraph V) (T : Set V) :
    FoldsTo G.Adj Set.univ T ↔ Relation.ReflTransGen
      (fun S S' : Set V => ∃ u v : S, IsFold (G.induce S).Adj u v ∧ S' = S \ {v.1})
      Set.univ T := by
  have h : FoldStep G.Adj =
      fun S S' : Set V => ∃ u v : S, IsFold (G.induce S).Adj u v ∧ S' = S \ {v.1} := by
    funext S S'
    refine propext ⟨?_, ?_⟩
    · rintro ⟨v, hv, u, hu, huv, h₁, h₂, rfl⟩
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨fun h => huv (congrArg Subtype.val h), fun w => h₁ w w.2,
        fun w => h₂ w w.2⟩, rfl⟩
    · rintro ⟨u, v, h, rfl⟩
      exact ⟨v, v.2, u, u.2, fun h' => h.ne (Subtype.ext h'), fun w hw => h.left ⟨w, hw⟩,
        fun w hw => h.right ⟨w, hw⟩, rfl⟩
  rw [FoldsTo, h]

/-- **Example 18.21** (p. 323), first item. A finite tree folds to any one of its edges. -/
theorem example_18_21_tree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (hab : T.Adj a b) : FoldsTo T.Adj Set.univ {a, b} := foldsTo_edge_of_isTree hT hab

/-- **Example 18.21** (p. 323), second item. A `4`-cycle folds to any one of its edges. -/
theorem example_18_21_cycle {a b : Fin 4} (hab : (SimpleGraph.cycleGraph 4).Adj a b) :
    FoldsTo (SimpleGraph.cycleGraph 4).Adj Set.univ {a, b} := foldsTo_edge_cycleGraph_four hab

/-- **Example 18.21** (p. 323), third item. Let `F` be a finite forest and `n` the maximal
cardinality of an independent set in `F`. The complement of `F` folds to a complete graph `K_n`:
there is an independent set `I` of `F` with `n` elements such that the complement folds to the
subgraph induced by `I`, in which any two different vertices are adjacent. -/
theorem example_18_21_forest [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ∃ I : Finset V, F.IsNIndepSet F.indepNum I ∧ FoldsTo Fᶜ.Adj Set.univ I ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Fᶜ.Adj a b := by
  obtain ⟨I, hI, hfold⟩ := exists_foldsTo_compl_of_isAcyclic hF
  exact ⟨I, hI, hfold, fun a ha b hb hab =>
    ((SimpleGraph.isNClique_compl F).2 hI).isClique ha hb hab⟩

/-! ### The folding theorem -/

section Folding

variable {G : LoopGraph V} {u v : V}

private theorem range_comapEmbedding (h : IsFold G.Adj u v) (H : LoopGraph W) :
    Set.range (comapEmbedding h.retraction h.foldRetraction.surjective H.Adj) =
      {η | η.1 v = η.1 u} := by
  ext η
  constructor
  · rintro ⟨θ, rfl⟩
    refine congrArg θ.1 (Subtype.ext ?_)
    rw [h.coe_retraction_self, h.coe_retraction_of_ne h.ne]
  · intro hη
    refine ⟨comap (inducedRel.val G.Adj {v}ᶜ) η, Subtype.ext (funext fun x => ?_)⟩
    change η.1 (h.retraction x).1 = η.1 x
    by_cases hx : x = v
    · subst hx
      rw [h.coe_retraction_self]
      exact hη.symm
    · rw [h.coe_retraction_of_ne hx]

/-- **Theorem 18.22 (1)** (p. 323). Let `G - v` be a fold of `G`, with `N(u) ⊇ N(v)`, and let `H` be
a graph; both graphs are finite. Then `Bd Hom(G, H)` collapses onto `Bd Hom(G - v, H)`. As in the
proof on p. 324, `F(Hom(G - v, H))` is identified with the subposet of the cells `η` with
`η(v) = η(u)`, by the restriction of `η` to the vertices of `G - v`. -/
theorem theorem_18_22_1 [Finite V] [Finite W] (h : IsFold G.Adj u v) (H : LoopGraph W) :
    CollapsesTo (orderComplex (HomCell G.Adj H.Adj)).toPreAbstractSimplicialComplex
        (fullSub (orderComplex (HomCell G.Adj H.Adj)).toPreAbstractSimplicialComplex
          {η | η.1 v = η.1 u}) ∧
      ∃ e : HomCell (G.induce {v}ᶜ).Adj H.Adj ≃o {η : HomCell G.Adj H.Adj | η.1 v = η.1 u},
        ∀ θ, comap (inducedRel.val G.Adj {v}ᶜ) (e θ).1 = θ := by
  have h₁ := h.foldRetraction.closureRetraction_comap H.Adj
  refine ⟨range_comapEmbedding h H ▸ h₁.collapsesTo, ?_⟩
  rw [← range_comapEmbedding h H]
  exact ⟨OrderEmbedding.orderIso, h₁.left_inv⟩

/-- **Theorem 18.22 (2)** (p. 323). Let `G - v` be a fold of `G` and let `H` be a graph; both graphs
are finite. Then the complex `Hom(H, G)` collapses onto the complex `Hom(H, G - v)`: there is a
sequence of elementary collapses of cells, each of which removes two cells `τ ⋖ σ` such that `σ`
contains all other cells above `τ`. The cells of `Hom(H, G - v)` are those cells `η` of `Hom(H, G)`
with `v ∉ η(x)` for all `x`. -/
theorem theorem_18_22_2 [DecidableEq V] [Finite V] [Finite W] (h : IsFold G.Adj u v)
    (H : LoopGraph W) :
    Relation.ReflTransGen
      (fun C D => ∃ τ σ, τ ⋖ σ ∧ IsFreeCellPair C τ σ ∧ D = C \ {τ, σ})
      (homCells H.Adj G.Adj : Set (W → NonemptyFinset V))
      (Set.range fun η : HomCell H.Adj (G.induce {v}ᶜ).Adj =>
        (HomCell.map (inducedRel.val G.Adj {v}ᶜ) η).1) ∧
    (Set.range fun η : HomCell H.Adj (G.induce {v}ᶜ).Adj =>
        (HomCell.map (inducedRel.val G.Adj {v}ᶜ) η).1) =
      {η | η ∈ homCells H.Adj G.Adj ∧ ∀ x, v ∉ (η x).1} := by
  have hrange := setOf_forall_notMem_homCells H.Adj G.Adj v
  exact ⟨hrange ▸ h.reflTransGen_elementaryCellCollapse_homCells H.Adj, hrange.symm⟩

/-- **Theorem 18.22** (p. 324), last statement, for `i_H`. The map `i_H : Hom(G, H) → Hom(G - v, H)`
induced by the inclusion is a strong deformation retraction. Let `j : Hom(G - v, H) → Hom(G, H)` be
the embedding induced by the folding homomorphism. Then `i_H ∘ j` is the identity, and `j ∘ i_H` is
homotopic to the identity relative to the image of `j`. The spaces are the realizations of the
barycentric subdivisions. -/
theorem theorem_18_22_retraction_1 [Finite V] [Finite W] (h : IsFold G.Adj u v) (H : LoopGraph W)
    [DecidableEq (HomCell G.Adj H.Adj)] [DecidableEq (HomCell (G.induce {v}ᶜ).Adj H.Adj)] :
    let i := (orderComplexMap (P := HomCell G.Adj H.Adj) (Q := HomCell (G.induce {v}ᶜ).Adj H.Adj)
      (comap (inducedRel.val G.Adj {v}ᶜ))).realizationMap
    let j := (orderComplexMap (P := HomCell (G.induce {v}ᶜ).Adj H.Adj) (Q := HomCell G.Adj H.Adj)
      (comap h.retraction)).realizationMap
    i.comp j = ContinuousMap.id _ ∧
      (ContinuousMap.id _).HomotopicRel (j.comp i) (Set.range j) :=
  have h₁ : CollapseRetraction (P := HomCell G.Adj H.Adj)
      (Q := HomCell (G.induce {v}ᶜ).Adj H.Adj) _ _ :=
    (h.foldRetraction.closureRetraction_comap H.Adj).collapseRetraction
  ⟨realizationMap_comp_of_leftInverse h₁.left_inv, h₁.homotopicRel⟩

/-- **Theorem 18.22** (p. 324), last statement, for `f^H`. The map `f^H : Hom(H, G) → Hom(H, G - v)`
induced by the folding homomorphism is a strong deformation retraction onto the subcomplex
`Hom(H, G - v)`: with the inclusion `j : Hom(H, G - v) → Hom(H, G)`, the composition `f^H ∘ j` is
the identity, and `j ∘ f^H` is homotopic to the identity relative to the image of `j`. -/
theorem theorem_18_22_retraction_2 [DecidableEq V] [Finite V] [Finite W] (h : IsFold G.Adj u v)
    (H : LoopGraph W) [DecidableEq (HomCell H.Adj G.Adj)]
    [DecidableEq (HomCell H.Adj (G.induce {v}ᶜ).Adj)] :
    let f := (orderComplexMap (P := HomCell H.Adj G.Adj) (Q := HomCell H.Adj (G.induce {v}ᶜ).Adj)
      (HomCell.map h.retraction)).realizationMap
    let j := (orderComplexMap (P := HomCell H.Adj (G.induce {v}ᶜ).Adj) (Q := HomCell H.Adj G.Adj)
      (HomCell.map (inducedRel.val G.Adj {v}ᶜ))).realizationMap
    f.comp j = ContinuousMap.id _ ∧
      (ContinuousMap.id _).HomotopicRel (j.comp f) (Set.range j) :=
  have h₁ : CollapseRetraction (P := HomCell H.Adj G.Adj)
      (Q := HomCell H.Adj (G.induce {v}ᶜ).Adj) _ _ :=
    (h.foldRetraction.closureRetraction_map H.Adj).collapseRetraction
  ⟨realizationMap_comp_of_leftInverse h₁.left_inv, h₁.homotopicRel⟩

/-- **Theorem 18.22** (p. 323) for infinite graphs `G` and `H`: the maps `i_H` and `f^H` induce
homotopy equivalences of the order complexes of the posets of cells. -/
theorem theorem_18_22_infinite [DecidableEq V] (h : IsFold G.Adj u v) (H : LoopGraph W)
    [DecidableEq (HomCell G.Adj H.Adj)] [DecidableEq (HomCell (G.induce {v}ᶜ).Adj H.Adj)]
    [DecidableEq (HomCell H.Adj G.Adj)] [DecidableEq (HomCell H.Adj (G.induce {v}ᶜ).Adj)] :
    (∃ E : (orderComplex (HomCell G.Adj H.Adj)).Realization ≃ₕ
        (orderComplex (HomCell (G.induce {v}ᶜ).Adj H.Adj)).Realization,
      E.toFun = (orderComplexMap (P := HomCell G.Adj H.Adj)
        (Q := HomCell (G.induce {v}ᶜ).Adj H.Adj)
        (comap (inducedRel.val G.Adj {v}ᶜ))).realizationMap) ∧
    ∃ E : (orderComplex (HomCell H.Adj G.Adj)).Realization ≃ₕ
        (orderComplex (HomCell H.Adj (G.induce {v}ᶜ).Adj)).Realization,
      E.toFun = (orderComplexMap (P := HomCell H.Adj G.Adj)
        (Q := HomCell H.Adj (G.induce {v}ᶜ).Adj) (HomCell.map h.retraction)).realizationMap :=
  have h₁ : HomotopyRetraction (P := HomCell G.Adj H.Adj)
      (Q := HomCell (G.induce {v}ᶜ).Adj H.Adj) _ _ :=
    (h.foldRetraction.closureRetraction_comap H.Adj).homotopyRetraction
  have h₂ : HomotopyRetraction (P := HomCell H.Adj G.Adj)
      (Q := HomCell H.Adj (G.induce {v}ᶜ).Adj) _ _ :=
    (h.foldRetraction.closureRetraction_map H.Adj).homotopyRetraction
  ⟨⟨h₁.homotopyEquiv, rfl⟩, ⟨h₂.homotopyEquiv, rfl⟩⟩

end Folding

/-! ### Complements of forests -/

/-- **Proposition 18.24** (p. 324). Let `F` be a finite forest and `m` the maximal cardinality of an
independent set in `F`. Then `Hom(F̄, G)` and `Hom(K_m, G)` are homotopy equivalent for every graph
`G`, finite or infinite. -/
theorem proposition_18_24 [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic) (G : LoopGraph W) :
    Nonempty ((orderComplex (HomCell Fᶜ.Adj G.Adj)).Realization ≃ₕ
      (orderComplex (HomCell (LoopGraph.complete F.indepNum).Adj G.Adj)).Realization) :=
  nonempty_homotopyEquiv_compl_of_isAcyclic hF G.Adj

/-- **Proposition 18.24** (p. 324) for a finite graph `G`: the complexes `Bd Hom(F̄, G)` and
`Bd Hom(K_m, G)` have the same simple homotopy type. -/
theorem proposition_18_24_simple [Finite V] [Finite W] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (G : LoopGraph W) :
    SameSimpleHomotopyType (orderComplex (HomCell Fᶜ.Adj G.Adj)).toPreAbstractSimplicialComplex
      (orderComplex
        (HomCell (LoopGraph.complete F.indepNum).Adj G.Adj)).toPreAbstractSimplicialComplex :=
  sameSimpleHomotopyType_compl_of_isAcyclic hF G.Adj

/-! ### The second proof of the folding theorem in the second argument -/

section Remark

variable [DecidableEq V] {G : LoopGraph V} {u v : V}

private theorem range_mapEmbedding (H : LoopGraph W)
    (hv : Function.Injective (inducedRel.val G.Adj {v}ᶜ)) :
    Set.range (mapEmbedding H.Adj (inducedRel.val G.Adj {v}ᶜ) hv) =
      {η | ∀ x, v ∉ (η.1 x).1} := by
  have h := setOf_forall_notMem_homCells H.Adj G.Adj v
  ext η
  constructor
  · rintro ⟨θ, rfl⟩
    exact (h.ge (Set.mem_range_self θ)).2
  · intro hη
    obtain ⟨θ, hθ⟩ := h.le (show η.1 ∈ _ from ⟨η.2, hη⟩)
    exact ⟨θ, Subtype.ext hθ⟩

/-- **Remark 18.25** (p. 325). Let `G - v` be a fold of `G`, with `N(u) ⊇ N(v)`, and let `H` be a
graph; both graphs are finite. Then `Bd Hom(H, G)` collapses onto `Bd Hom(H, G - v)`, the order
complex of the subposet of the cells `η` with `v ∉ η(x)` for all `x`. -/
theorem remark_18_25 [Finite V] [Finite W] (h : IsFold G.Adj u v) (H : LoopGraph W) :
    CollapsesTo (orderComplex (HomCell H.Adj G.Adj)).toPreAbstractSimplicialComplex
        (fullSub (orderComplex (HomCell H.Adj G.Adj)).toPreAbstractSimplicialComplex
          {η | ∀ x, v ∉ (η.1 x).1}) ∧
      ∃ e : HomCell H.Adj (G.induce {v}ᶜ).Adj ≃o {η : HomCell H.Adj G.Adj | ∀ x, v ∉ (η.1 x).1},
        ∀ θ, (e θ).1 = HomCell.map (inducedRel.val G.Adj {v}ᶜ) θ := by
  have h₁ := h.foldRetraction.closureRetraction_map H.Adj
  refine ⟨range_mapEmbedding H h.foldRetraction.injective ▸ h₁.collapsesTo, ?_⟩
  rw [← range_mapEmbedding H h.foldRetraction.injective]
  exact ⟨OrderEmbedding.orderIso, fun _ => rfl⟩

/-- **Remark 18.25** (p. 325): the two closure operators. Let `Y` be the set of the cells `η` of
`Hom(H, G)` such that `v ∈ η(x)` implies `u ∈ η(x)`. The map `φ`, which adds `u` to `η(x)` if
`v ∈ η(x)`, is an ascending closure operator with image `Y`. The map `ψ`, which removes `v` from all
sets `η(x)`, is a descending closure operator on `Y`, and its image consists of the cells of
`Hom(H, G - v)`. The composition `ψ ∘ φ` is the map induced by the folding homomorphism. -/
theorem remark_18_25_operators (h : IsFold G.Adj u v) (H : LoopGraph W) :
    let Y : Set (HomCell H.Adj G.Adj) := {η | ∀ x, v ∈ (η.1 x).1 → u ∈ (η.1 x).1}
    ∃ (φ : HomCell H.Adj G.Adj →o HomCell H.Adj G.Adj) (ψ : Y →o Y) (hφ : Set.range φ = Y),
      IsAscendingClosureOperator φ ∧ IsDescendingClosureOperator ψ ∧
      (∀ η x, ((φ η).1 x).1 = if v ∈ (η.1 x).1 then insert u (η.1 x).1 else (η.1 x).1) ∧
      (∀ η x, ((ψ η).1.1 x).1 = (η.1.1 x).1.erase v) ∧
      Subtype.val '' Set.range ψ = {η | ∀ x, v ∉ (η.1 x).1} ∧
      ∀ η, (ψ ⟨φ η, hφ ▸ Set.mem_range_self η⟩).1 =
        HomCell.map (inducedRel.val G.Adj {v}ᶜ) (HomCell.map h.retraction η) := by
  intro Y
  let F (A : Finset V) : Finset V := if v ∈ A then insert u A else A
  have hF (A : Finset V) : A ⊆ F A := by
    by_cases hA : v ∈ A
    · simp only [F, ite_eq_left hA]
      exact Finset.subset_insert _ _
    · simp only [F, ite_eq_right hA]
      exact Finset.Subset.rfl
  have hFmem {A : Finset V} {w : V} (hw : w ∈ F A) : w ∈ A ∨ w = u ∧ v ∈ A := by
    by_cases hA : v ∈ A
    · simp only [F, ite_eq_left hA, Finset.mem_insert] at hw
      exact hw.elim (fun h => Or.inr ⟨h, hA⟩) Or.inl
    · exact Or.inl (by simpa only [F, ite_eq_right hA] using hw)
  have hFu {A : Finset V} (hA : v ∈ F A) : u ∈ F A := by
    have hA' : v ∈ A := (hFmem hA).elim id And.right
    simp only [F, ite_eq_left hA']
    exact Finset.mem_insert_self _ _
  have hFid {A : Finset V} (hA : v ∈ A → u ∈ A) : F A = A := by
    by_cases hv : v ∈ A
    · simp only [F, ite_eq_left hv]
      exact Finset.insert_eq_of_mem (hA hv)
    · simp only [F, ite_eq_right hv]
  have hFmono {A B : Finset V} (hAB : A ⊆ B) : F A ⊆ F B := by
    intro w hw
    rcases hFmem hw with hw | ⟨rfl, hv⟩
    · exact hF B (hAB hw)
    · exact hFu (hF B (hAB hv))
  let φ : HomCell H.Adj G.Adj →o HomCell H.Adj G.Adj :=
    { toFun := fun η => ⟨fun x => ⟨F (η.1 x).1, (η.1 x).2.mono (hF _)⟩, by
        intro a b hab w hw w' hw'
        rcases hFmem hw with h₁ | ⟨rfl, h₁⟩ <;> rcases hFmem hw' with h₂ | ⟨rfl, h₂⟩
        · exact η.2 a b hab w h₁ w' h₂
        · exact h.right _ (η.2 a b hab w h₁ v h₂)
        · exact h.left _ (η.2 a b hab v h₁ w' h₂)
        · exact h.right _ (h.left _ (η.2 a b hab v h₁ v h₂))⟩
      monotone' := fun η θ hηθ x => hFmono (hηθ x) }
  have hφ : Set.range φ = Y := by
    refine Set.Subset.antisymm ?_ fun η hη => ⟨η, Subtype.ext (funext fun x =>
      Subtype.ext (hFid (hη x)))⟩
    rintro _ ⟨η, rfl⟩ x hx
    exact hFu hx
  have herase {η : HomCell H.Adj G.Adj} (hη : η ∈ Y) (x : W) : ((η.1 x).1.erase v).Nonempty := by
    by_cases hv : v ∈ (η.1 x).1
    · exact ⟨u, Finset.mem_erase.2 ⟨h.ne, hη x hv⟩⟩
    · rw [Finset.erase_eq_of_notMem hv]
      exact (η.1 x).2
  let ψ : Y →o Y :=
    { toFun := fun η => ⟨⟨fun x => ⟨(η.1.1 x).1.erase v, herase η.2 x⟩, fun a b hab w hw w' hw' =>
        η.1.2 a b hab w (Finset.mem_of_mem_erase hw) w' (Finset.mem_of_mem_erase hw')⟩,
          fun x hx => (Finset.notMem_erase v _ hx).elim⟩
      monotone' := fun η θ hηθ x => Finset.erase_subset_erase v (hηθ x) }
  refine ⟨φ, ψ, hφ, ⟨fun η => ?_, fun η x => hF _⟩, ⟨fun η => ?_, fun η x =>
    Finset.erase_subset _ _⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, fun η => ?_⟩
  · exact Subtype.ext (funext fun x => Subtype.ext (hFid hFu))
  · exact Subtype.ext (Subtype.ext (funext fun x => Subtype.ext Finset.erase_idem))
  · ext η
    constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩ x hx
      exact Finset.notMem_erase v _ hx
    · intro hη
      exact ⟨⟨η, fun x hx => (hη x hx).elim⟩, ⟨⟨η, fun x hx => (hη x hx).elim⟩, Subtype.ext
        (Subtype.ext (funext fun x => Subtype.ext (Finset.erase_eq_of_notMem (hη x))))⟩, rfl⟩
  · refine Subtype.ext (funext fun x => Subtype.ext ?_)
    change (F (η.1 x).1).erase v = ((η.1 x).1.image h.retraction).image Subtype.val
    ext w
    simp only [Finset.mem_erase, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨hwv, hw⟩
      rcases hFmem hw with hw | ⟨rfl, hv⟩
      · exact ⟨w, hw, h.coe_retraction_of_ne hwv⟩
      · exact ⟨v, hv, h.coe_retraction_self⟩
    · rintro ⟨w', hw', rfl⟩
      refine ⟨(h.retraction w').2, ?_⟩
      by_cases hv : w' = v
      · subst hv
        rw [h.coe_retraction_self]
        exact hFu (hF _ hw')
      · rw [h.coe_retraction_of_ne hv]
        exact hF _ hw'

end Remark

end CombinatorialAlgebraicTopology
