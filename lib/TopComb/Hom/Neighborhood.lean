module

public import Mathlib.Order.Concept
public import TopComb.Hom.Cells
public import TopComb.Nerve.NeighborhoodComplex

/-!
# Complete bipartite subgraphs and neighbourhood complexes, with loops

For a relation `s` between `V` and `W`, in particular for the adjacency relation of a graph with
loops:

* `bipCells s`: the complex `Bip(s)`, whose cells are the pairs `(A, B)` of nonempty finite sets
  with `A × B ⊆ s`, that is, the complete bipartite subgraphs. For a graph the sets `A` and `B` may
  meet; then the common vertices have loops.
* `HomCell.arrowIso`: `Hom(•→•, s)` is `Bip(s)` for every relation `s` on a set, where `•→•`
  (`arrowRel`) is the directed edge. `HomCell.edgeIso`: for symmetric `s`, `Hom(K₂, s)` is `Bip(s)`,
  and the exchange of the vertices of `K₂` corresponds to the exchange of `A` and `B`
  (`HomCell.edgeIso_swap`).
* `relNeighborhoodPre s`: the neighbourhood complex, whose faces are the nonempty finite sets with a
  common neighbour. For a simple graph it is the complex `neighborhoodPre G` of
  `TopComb.Nerve.NeighborhoodComplex` (`relNeighborhoodPre_adj`). For `V` and `W` different it is
  the Dowker complex of the relation, and `TopComb.Nerve.Dowker` compares it with that of the
  opposite relation.
* `bipFst`, `bipSnd`: the projections of `Bip(s)` to the two neighbourhood complexes, which are
  surjective on faces.
* `bipMap`, `neighborhoodMap`: the maps induced by a homomorphism of relations.

The set of all common neighbours of a set `A` is Mathlib's `upperPolar s A`, with the Galois
connection `gc_upperPolar_lowerPolar` (`mem_relNeighborhoodPre_iff_upperPolar`,
`mem_bipCells_iff_subset`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definitions 9.17, 9.18,
  pp. 138–139; Section 17.2, p. 301; Proposition 18.3, p. 310.
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

open ProductComplex

variable {V V' W W' : Type*}

/-! ### The complex of complete bipartite subgraphs -/

/-- The complex `Bip(s)` of a relation `s` between `V` and `W`: the pairs `(A, B)` of nonempty
finite sets such that every element of `A` is related to every element of `B`, with inclusion in
both coordinates as the order. -/
def bipCells (s : V → W → Prop) : LowerSet (NonemptyFinset V × NonemptyFinset W) where
  carrier := {p | ∀ a ∈ p.1.1, ∀ b ∈ p.2.1, s a b}
  lower' _ _ h hp a ha b hb := hp a (h.1 ha) b (h.2 hb)

theorem mem_bipCells {s : V → W → Prop} {p : NonemptyFinset V × NonemptyFinset W} :
    p ∈ bipCells s ↔ ∀ a ∈ p.1.1, ∀ b ∈ p.2.1, s a b := Iff.rfl

/-- `(A, B)` is a cell of `Bip(s)` if and only if `A × B ⊆ s`. -/
theorem mem_bipCells_iff_prod {s : V → W → Prop} {p : NonemptyFinset V × NonemptyFinset W} :
    p ∈ bipCells s ↔ (p.1.1 : Set V) ×ˢ (p.2.1 : Set W) ⊆ {q | s q.1 q.2} :=
  ⟨fun h _ hq => h _ hq.1 _ hq.2, fun h a ha b hb => h (a := (a, b)) ⟨ha, hb⟩⟩

/-- `(A, B)` is a cell of `Bip(s)` if and only if `B` consists of common neighbours of `A`. -/
theorem mem_bipCells_iff_subset {s : V → W → Prop} {p : NonemptyFinset V × NonemptyFinset W} :
    p ∈ bipCells s ↔ (p.2.1 : Set W) ⊆ upperPolar s p.1.1 :=
  ⟨fun h _ hb _ ha => h _ ha _ hb, fun h _ ha _ hb => h hb ha⟩

instance (s : V → W → Prop) [∀ a b, Decidable (s a b)] : DecidablePred (· ∈ bipCells s) :=
  fun p => inferInstanceAs (Decidable (∀ a ∈ p.1.1, ∀ b ∈ p.2.1, s a b))

/-- The vertices that occur in both sets of a complete bipartite subgraph of a graph have loops. -/
theorem rel_self_of_mem_bipCells {s : V → V → Prop} {p : NonemptyFinset V × NonemptyFinset V}
    (hp : p ∈ bipCells s) {v : V} (h₁ : v ∈ p.1.1) (h₂ : v ∈ p.2.1) : s v v := hp v h₁ v h₂

/-- The exchange of the two sets, `Bip(s) ≅ Bip(sᵒᵖ)`. -/
def bipSwap (s : V → W → Prop) : bipCells s ≃o bipCells (flip s) where
  toFun p := ⟨p.1.swap, fun a ha b hb => p.2 b hb a ha⟩
  invFun p := ⟨p.1.swap, fun a ha b hb => p.2 b hb a ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

@[simp] theorem coe_bipSwap {s : V → W → Prop} (p : bipCells s) :
    (bipSwap s p).1 = p.1.swap := rfl

/-- The involution `(A, B) ↦ (B, A)` of `Bip(s)` for a symmetric relation `s`. -/
def bipFlip (s : V → V → Prop) [Std.Symm s] : bipCells s ≃o bipCells s where
  toFun p := ⟨p.1.swap, fun a ha b hb => Std.Symm.symm _ _ (p.2 b hb a ha)⟩
  invFun p := ⟨p.1.swap, fun a ha b hb => Std.Symm.symm _ _ (p.2 b hb a ha)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

@[simp] theorem coe_bipFlip {s : V → V → Prop} [Std.Symm s] (p : bipCells s) :
    (bipFlip s p).1 = p.1.swap := rfl

/-- If `s` has no loops, the involution `(A, B) ↦ (B, A)` fixes no cell, and does not even send a
cell to a comparable one. -/
theorem not_bipFlip_le {s : V → V → Prop} [Std.Symm s] [Std.Irrefl s] (p : bipCells s) :
    ¬ bipFlip s p ≤ p := fun h => by
  obtain ⟨v, hv⟩ := p.1.2.2
  exact Std.Irrefl.irrefl v (p.2 v (h.1 hv) v hv)

/-- The map of complexes of complete bipartite subgraphs induced by a homomorphism. -/
def bipMap [DecidableEq V'] {s : V → V → Prop} {s' : V' → V' → Prop} (f : s →r s') :
    bipCells s →o bipCells s' where
  toFun p := ⟨(p.1.1.image f, p.1.2.image f), fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    exact f.map_rel (p.2 a' ha' b' hb')⟩
  monotone' _ _ h := ⟨image_subset_image h.1, image_subset_image h.2⟩

@[simp] theorem coe_bipMap [DecidableEq V'] {s : V → V → Prop} {s' : V' → V' → Prop} (f : s →r s')
    (p : bipCells s) : (bipMap f p).1 = (p.1.1.image f, p.1.2.image f) := rfl

/-! ### `Hom(K₂, G)` -/

/-- The directed graph with two vertices and one edge from the first to the second. -/
def arrowRel : Fin 2 → Fin 2 → Prop := fun i j => i = 0 ∧ j = 1

instance : DecidableRel arrowRel := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The undirected graph of the directed edge is `K₂`. -/
theorem symmGen_arrowRel :
    Relation.SymmGen arrowRel = (⊤ : SimpleGraph (Fin 2)).Adj := by
  funext i j
  simp only [Relation.SymmGen, arrowRel, SimpleGraph.top_adj, eq_iff_iff]
  omega

/-- For symmetric `s`, the edge `K₂` can be replaced by the directed edge. -/
theorem homCells_edge {s : W → W → Prop} [Std.Symm s] :
    homCells (⊤ : SimpleGraph (Fin 2)).Adj s = homCells arrowRel s := by
  rw [← symmGen_arrowRel, homCells_symmGen]

namespace HomCell

/-- The complex `Bip(s)` is the Hom complex for the directed edge, for every relation `s`. -/
def arrowIso (s : W → W → Prop) : HomCell arrowRel s ≃o bipCells s where
  toFun η := ⟨(η.1 0, η.1 1), η.2 0 1 ⟨rfl, rfl⟩⟩
  invFun p := ⟨![p.1.1, p.1.2], by rintro _ _ ⟨rfl, rfl⟩; exact p.2⟩
  left_inv η := Subtype.ext <| funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro η θ
    refine ⟨fun h i => ?_, fun h => ⟨h 0, h 1⟩⟩
    fin_cases i
    exacts [h.1, h.2]

/-- The complex `Bip(G)` of a graph, possibly with loops, is the Hom complex `Hom(K₂, G)`: the cell
`η` corresponds to the pair `(η 0, η 1)`. -/
def edgeIso (s : W → W → Prop) [Std.Symm s] :
    HomCell (⊤ : SimpleGraph (Fin 2)).Adj s ≃o bipCells s where
  toFun η := ⟨(η.1 0, η.1 1), η.2 0 1 (by simp)⟩
  invFun p := ⟨![p.1.1, p.1.2], homCells_edge (s := s) ▸ ((arrowIso s).symm p).2⟩
  left_inv η := Subtype.ext <| funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' := (arrowIso s).map_rel_iff'
    (a := ⟨_, homCells_edge (s := s) ▸ Subtype.property _⟩)
    (b := ⟨_, homCells_edge (s := s) ▸ Subtype.property _⟩)

@[simp] theorem coe_edgeIso (s : W → W → Prop) [Std.Symm s]
    (η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj s) : (edgeIso s η).1 = (η.1 0, η.1 1) := rfl

/-- The exchange of the vertices of `K₂`. -/
def edgeFlip : (⊤ : SimpleGraph (Fin 2)).Adj →r (⊤ : SimpleGraph (Fin 2)).Adj :=
  ⟨Equiv.swap 0 1, fun h => (Equiv.swap (0 : Fin 2) 1).injective.ne h⟩

/-- The exchange of the vertices of `K₂` corresponds to the exchange of the two sets of a complete
bipartite subgraph. -/
theorem edgeIso_swap (s : W → W → Prop) [Std.Symm s]
    (η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj s) :
    edgeIso s (comap edgeFlip η) = bipFlip s (edgeIso s η) := rfl

/-- The isomorphism `Hom(K₂, G) ≅ Bip(G)` is natural in `G`. -/
theorem edgeIso_map [DecidableEq W'] {s : W → W → Prop} {s' : W' → W' → Prop} [Std.Symm s]
    [Std.Symm s'] (f : s →r s') (η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj s) :
    edgeIso s' (map f η) = bipMap f (edgeIso s η) := rfl

end HomCell

/-! ### The neighbourhood complex -/

/-- The neighbourhood complex of a relation `s` between `V` and `W`: the nonempty finite subsets of
`V` that have a common neighbour in `W`. For a graph with loops, a vertex with a loop is its own
neighbour. -/
def relNeighborhoodPre (s : V → W → Prop) : PreAbstractSimplicialComplex V where
  faces := {A | A.Nonempty ∧ ∃ w, ∀ a ∈ A, s a w}
  isRelLowerSet_faces := fun _ hA =>
    ⟨hA.1, fun _ hB hne => ⟨hne, hA.2.imp fun _ hw a ha => hw a (hB ha)⟩⟩

theorem mem_relNeighborhoodPre {s : V → W → Prop} {A : Finset V} :
    A ∈ relNeighborhoodPre s ↔ A.Nonempty ∧ ∃ w, ∀ a ∈ A, s a w := Iff.rfl

theorem mem_relNeighborhoodPre_iff_upperPolar {s : V → W → Prop} {A : Finset V} :
    A ∈ relNeighborhoodPre s ↔ A.Nonempty ∧ (upperPolar s A).Nonempty := Iff.rfl

/-- For a simple graph, the neighbourhood complex is `neighborhoodPre G`. -/
theorem relNeighborhoodPre_adj (G : SimpleGraph V) :
    relNeighborhoodPre G.Adj = neighborhoodPre G := rfl

/-- The vertices of the neighbourhood complex are the elements that have a neighbour. -/
@[simp] theorem singleton_mem_relNeighborhoodPre {s : V → W → Prop} {a : V} :
    {a} ∈ relNeighborhoodPre s ↔ ∃ w, s a w := by
  simp [mem_relNeighborhoodPre]

/-- A larger relation has a larger neighbourhood complex. -/
theorem relNeighborhoodPre_mono {s s' : V → W → Prop} (h : ∀ a w, s a w → s' a w) :
    relNeighborhoodPre s ≤ relNeighborhoodPre s' :=
  fun _ hA => ⟨hA.1, hA.2.imp fun _ hw a ha => h _ _ (hw a ha)⟩

/-- A homomorphism of relations induces a simplicial map of the neighbourhood complexes. -/
def neighborhoodMap [DecidableEq V'] {s : V → V → Prop} {s' : V' → V' → Prop} (f : s →r s') :
    SimplicialMap (relNeighborhoodPre s) (relNeighborhoodPre s') where
  toFun := f
  map_face' _ hA := ⟨hA.1.image f, by
    obtain ⟨w, hw⟩ := hA.2
    refine ⟨f w, fun a ha => ?_⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    exact f.map_rel (hw a' ha')⟩

@[simp] theorem neighborhoodMap_apply [DecidableEq V'] {s : V → V → Prop} {s' : V' → V' → Prop}
    (f : s →r s') (v : V) : neighborhoodMap f v = f v := rfl

/-- The projection of `Bip(s)` to the neighbourhood complex, `(A, B) ↦ A`. -/
def bipFst (s : V → W → Prop) : bipCells s →o Face (relNeighborhoodPre s) where
  toFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.2.choose, fun a ha => p.2 a ha _ p.1.2.2.choose_spec⟩
  monotone' _ _ h := h.1

@[simp] theorem coe_bipFst {s : V → W → Prop} (p : bipCells s) : (bipFst s p).1 = p.1.1.1 := rfl

/-- The projection of `Bip(s)` to the neighbourhood complex of the opposite relation,
`(A, B) ↦ B`. -/
def bipSnd (s : V → W → Prop) : bipCells s →o Face (relNeighborhoodPre (flip s)) :=
  (bipFst (flip s)).comp (bipSwap s : bipCells s →o bipCells (flip s))

@[simp] theorem coe_bipSnd {s : V → W → Prop} (p : bipCells s) : (bipSnd s p).1 = p.1.2.1 := rfl

/-- A nonempty finite set is a face of the neighbourhood complex if and only if it is the first set
of a complete bipartite subgraph. -/
theorem bipFst_surjective (s : V → W → Prop) : Function.Surjective (bipFst s) := by
  rintro ⟨A, hA, w, hw⟩
  refine ⟨⟨(⟨A, hA⟩, NonemptyFinset.single w), fun a ha b hb => ?_⟩, rfl⟩
  rw [NonemptyFinset.mem_single.1 hb]
  exact hw a ha

theorem bipSnd_surjective (s : V → W → Prop) : Function.Surjective (bipSnd s) :=
  (bipFst_surjective (flip s)).comp (bipSwap s).surjective

end TopComb
