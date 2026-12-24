module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TopComb.Hom.Cells

/-!
# The complexes `Hom₊(T, G)`

The Hom complex `Hom(T, G)` is a complex of products of simplices with factors indexed by the
vertices of `T`. In `Hom₊(T, G)` the products are replaced by joins: a cell is a function `η` from
`V(T)` to the finite subsets of `V(G)`, the empty set included, and `η` stands for the simplex
`∗_x η(x)` of the join `∗_x Δ^{V(G)}`, whose vertices are the pairs `(x, y)`.

* `JoinComplex V W`: complexes of joins of simplices with factors indexed by `V` and vertices in
  `W`, the lower sets of `V → Finset W`; this is the analogue of `ProductComplex V W`.
* `JoinComplex.size η = ∑ |η v|` and `JoinComplex.supp η`, the set of the `v` with `η v ≠ ∅`. The
  dimension of the simplex is `size η - 1`.
* `JoinComplex.toSimplicial L`: the simplicial complex on `V × W` whose faces are the nonempty
  cells of `L`; `JoinComplex.fibresEquiv`: finite sets of pairs `(v, w)` are functions
  `V → Finset W`; `JoinComplex.faceIso`: the nonempty cells are the faces.
* `homPlusCells r s` and `homPlus r s`: the complex `Hom₊(r, s)` of two relations, as a complex of
  joins and as a simplicial complex on `V × W` (`mem_homPlus`).
* `coneRel s`, `LoopGraph.cone G`: the graph `G₊` with an additional vertex, the apex, that is
  joined to all vertices and to itself.
* `ProductComplex.link K φ`: the link of the vertex `φ` in a complex of products of simplices, a
  simplicial complex; `ProductComplex.linkIso`: its faces are the cells with the vertex `φ`, other
  than `φ`.
* `map_homPlus_eq_link`, `homPlusLinkIso`: `Hom₊(r, s)` is the link in `Hom(r, s₊)` of the
  homomorphism that maps all vertices to the apex.
* `homPlusMap`, `homPlusComap`, `homPlusComapCells`: functoriality.
* `suppMap`: the support as a simplicial map from `Hom₊(r, s)` to the full simplex on `V`.

As for the Hom complexes, `r` and `s` are arbitrary relations; loops are allowed.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.1, pp. 349–353.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V V' W W' : Type*}

/-! ### Complexes of joins of simplices -/

/-- A complex of joins of simplices with factors indexed by `V` and vertices in `W`: a set of
functions `V → Finset W` that contains with `η` every `θ ≤ η`. The function `η` stands for the join
of the simplices `η v`, some of which may be empty. -/
abbrev JoinComplex (V W : Type*) : Type _ := LowerSet (V → Finset W)

namespace JoinComplex

section Size

variable [Fintype V] {η θ : V → Finset W}

/-- The number of vertices of the join of the simplices `η v`. The dimension of this simplex is
`size η - 1`. -/
def size (η : V → Finset W) : ℕ := ∑ v, #(η v)

/-- The support of `η`: the set of the `v` such that `η v` is not empty. -/
def supp (η : V → Finset W) : Finset V := {v | (η v).Nonempty}

@[simp] theorem mem_supp {v : V} : v ∈ supp η ↔ (η v).Nonempty := by simp [supp]

theorem supp_mono (h : θ ≤ η) : supp θ ⊆ supp η :=
  fun v hv => mem_supp.2 ((mem_supp.1 hv).mono (h v))

theorem supp_eq_univ_iff : supp η = univ ↔ ∀ v, (η v).Nonempty := by
  simp [Finset.eq_univ_iff_forall]

theorem size_eq_sum_supp (η : V → Finset W) : size η = ∑ v ∈ supp η, #(η v) := by
  refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
  rw [mem_supp, not_nonempty_iff_eq_empty] at hv
  rw [hv, card_empty]

/-- The support has at most as many elements as the join has vertices. -/
theorem card_supp_le_size (η : V → Finset W) : #(supp η) ≤ size η := by
  rw [size_eq_sum_supp, card_eq_sum_ones]
  exact sum_le_sum fun v hv => (mem_supp.1 hv).card_pos

theorem size_eq_zero_iff : size η = 0 ↔ η = fun _ => ∅ := by
  simp [size, sum_eq_zero_iff, funext_iff]

theorem size_pos_iff : 0 < size η ↔ η ≠ fun _ => ∅ := by
  rw [Nat.pos_iff_ne_zero, Ne, size_eq_zero_iff]

theorem supp_eq_empty_iff : supp η = ∅ ↔ η = fun _ => ∅ := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

theorem size_mono (h : θ ≤ η) : size θ ≤ size η := sum_le_sum fun v _ => card_le_card (h v)

end Size

/-! #### The simplicial complex -/

/-- The fibres of a finite set of pairs: `fibres σ v` is the set of the `w` with `(v, w) ∈ σ`. -/
def fibres (σ : Finset (V × W)) : V → Finset W := fun v =>
  σ.preimage (Prod.mk v) (Prod.mk_right_injective v).injOn

@[simp] theorem mem_fibres {σ : Finset (V × W)} {v : V} {w : W} :
    w ∈ fibres σ v ↔ (v, w) ∈ σ := Finset.mem_preimage

theorem fibres_mono {σ τ : Finset (V × W)} (h : σ ⊆ τ) : fibres σ ≤ fibres τ :=
  fun _ _ hw => mem_fibres.2 (h (mem_fibres.1 hw))

/-- The set of the pairs `(v, w)` with `w ∈ η v`: the vertices of the join of the `η v`. -/
def graph [Fintype V] (η : V → Finset W) : Finset (V × W) :=
  (univ.sigma η).map (Equiv.sigmaEquivProd V W).toEmbedding

@[simp] theorem mem_graph [Fintype V] {η : V → Finset W} {p : V × W} :
    p ∈ graph η ↔ p.2 ∈ η p.1 := by
  simp [graph, mem_map_equiv]

@[simp] theorem card_graph [Fintype V] (η : V → Finset W) : #(graph η) = size η := by
  rw [graph, card_map, card_sigma, size]

@[simp] theorem fibres_graph [Fintype V] (η : V → Finset W) : fibres (graph η) = η := by
  ext v w
  simp

@[simp] theorem graph_fibres [Fintype V] (σ : Finset (V × W)) : graph (fibres σ) = σ := by
  ext p
  simp

variable (V W) in
/-- Finite sets of pairs `(v, w)` are functions `V → Finset W`. -/
@[simps]
def fibresEquiv [Fintype V] : Finset (V × W) ≃o (V → Finset W) where
  toFun := fibres
  invFun := graph
  left_inv := graph_fibres
  right_inv := fibres_graph
  map_rel_iff' := ⟨fun h p hp => mem_fibres.1 (h p.1 (mem_fibres.2 hp)), fibres_mono⟩

theorem size_fibres [Fintype V] (σ : Finset (V × W)) : size (fibres σ) = #σ := by
  rw [← card_graph, graph_fibres]

theorem mem_supp_fibres [Fintype V] {σ : Finset (V × W)} {v : V} :
    v ∈ supp (fibres σ) ↔ ∃ w, (v, w) ∈ σ := by
  simp [Finset.Nonempty]

/-- The support of a set of pairs is its first projection. -/
theorem supp_fibres [Fintype V] [DecidableEq V] (σ : Finset (V × W)) :
    supp (fibres σ) = σ.image Prod.fst := by
  ext v
  simp [Finset.Nonempty]

/-- The simplicial complex of a complex of joins of simplices, on the vertices `(v, w)`: its faces
are the nonempty sets whose fibres form a cell. -/
def toSimplicial (L : JoinComplex V W) : PreAbstractSimplicialComplex (V × W) where
  faces := {σ | σ.Nonempty ∧ fibres σ ∈ L}
  isRelLowerSet_faces := fun {_} hσ => ⟨hσ.1, fun _ hτ hne => ⟨hne, L.lower (fibres_mono hτ) hσ.2⟩⟩

@[simp] theorem mem_toSimplicial {L : JoinComplex V W} {σ : Finset (V × W)} :
    σ ∈ L.toSimplicial ↔ σ.Nonempty ∧ fibres σ ∈ L := Iff.rfl

theorem graph_mem_toSimplicial [Fintype V] {L : JoinComplex V W} {η : V → Finset W} :
    graph η ∈ L.toSimplicial ↔ 0 < size η ∧ η ∈ L := by
  rw [mem_toSimplicial, fibres_graph, ← card_pos, card_graph]

/-- The complex of all joins of simplices gives the simplex with the vertices `V × W`. -/
@[simp] theorem toSimplicial_top : (⊤ : JoinComplex V W).toSimplicial = ⊤ :=
  SetLike.ext fun _ => and_iff_left (LowerSet.mem_top)

theorem toSimplicial_mono {L L' : JoinComplex V W} (h : L ≤ L') :
    L.toSimplicial ≤ L'.toSimplicial := fun _ hσ => ⟨hσ.1, h hσ.2⟩

/-- The nonempty cells of a complex of joins, ordered by inclusion, are the faces of its simplicial
complex. -/
@[simps]
def faceIso [Fintype V] (L : JoinComplex V W) :
    {σ : Finset (V × W) // σ ∈ L.toSimplicial} ≃o {η : V → Finset W // 0 < size η ∧ η ∈ L} where
  toFun σ := ⟨fibres σ.1, size_fibres σ.1 ▸ card_pos.2 σ.2.1, σ.2.2⟩
  invFun η := ⟨graph η.1, graph_mem_toSimplicial.2 η.2⟩
  left_inv σ := Subtype.ext (graph_fibres σ.1)
  right_inv η := Subtype.ext (fibres_graph η.1)
  map_rel_iff' := (fibresEquiv V W).map_rel_iff

end JoinComplex

/-! ### The complex `Hom₊(r, s)` -/

section HomPlus

open JoinComplex

variable {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}

/-- The complex `Hom₊(r, s)` as a complex of joins of simplices: the cells are the functions `η`
from `V` to the finite subsets of `W`, possibly empty, such that every element of `η a` is related
to every element of `η b` whenever `r a b`. -/
def homPlusCells (r : V → V → Prop) (s : W → W → Prop) : JoinComplex V W where
  carrier := {η | ∀ a b, r a b → ∀ u ∈ η a, ∀ w ∈ η b, s u w}
  lower' _ _ h hη a b hab u hu w hw := hη a b hab u (h a hu) w (h b hw)

theorem mem_homPlusCells {η : V → Finset W} :
    η ∈ homPlusCells r s ↔ ∀ a b, r a b → ∀ u ∈ η a, ∀ w ∈ η b, s u w := Iff.rfl

/-- The functions with nonempty values in `Hom₊(r, s)` are the cells of `Hom(r, s)`. -/
theorem coe_mem_homPlusCells {η : V → NonemptyFinset W} :
    (fun v => (η v).1) ∈ homPlusCells r s ↔ η ∈ homCells r s := Iff.rfl

theorem empty_mem_homPlusCells : (fun _ => ∅) ∈ homPlusCells r s :=
  fun _ _ _ _ hu => absurd hu (notMem_empty _)

/-- **The simplicial complex `Hom₊(r, s)`** on the vertices `(x, y)`, `x ∈ V`, `y ∈ W`: the
subcomplex of the join `∗_{x ∈ V} Δ^W` whose simplices are the joins `∗ σ_x` such that all elements
of `σ_x` are related to all elements of `σ_y` whenever `r x y`. -/
def homPlus (r : V → V → Prop) (s : W → W → Prop) : PreAbstractSimplicialComplex (V × W) :=
  (homPlusCells r s).toSimplicial

theorem mem_homPlus_iff_fibres {σ : Finset (V × W)} :
    σ ∈ homPlus r s ↔ σ.Nonempty ∧ ∀ x y, r x y → ∀ u ∈ fibres σ x, ∀ w ∈ fibres σ y, s u w :=
  Iff.rfl

/-- A nonempty finite set of pairs is a face of `Hom₊(r, s)` if and only if `r x x'` implies
`s y y'` for all its elements `(x, y)` and `(x', y')`. -/
theorem mem_homPlus {σ : Finset (V × W)} :
    σ ∈ homPlus r s ↔ σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, r p.1 q.1 → s p.2 q.2 := by
  rw [mem_homPlus_iff_fibres]
  simp only [mem_fibres]
  exact and_congr_right fun _ => ⟨fun h p hp q hq hr => h p.1 q.1 hr _ hp _ hq,
    fun h x y hr u hu w hw => h _ hu _ hw hr⟩

/-- The pair `(x, y)` is a vertex of `Hom₊(r, s)` if and only if `y` has a loop whenever `x` has
one. -/
theorem singleton_mem_homPlus {x : V} {y : W} : {(x, y)} ∈ homPlus r s ↔ (r x x → s y y) := by
  simp [mem_homPlus]

theorem homPlus_mono {r₁ r₂ : V → V → Prop} {s₁ s₂ : W → W → Prop} (hr : ∀ a b, r₂ a b → r₁ a b)
    (hs : ∀ u w, s₁ u w → s₂ u w) : homPlus r₁ s₁ ≤ homPlus r₂ s₂ := by
  intro σ hσ
  have h := mem_homPlus.1 hσ
  exact mem_homPlus.2 ⟨h.1, fun p hp q hq h' => hs _ _ (h.2 p hp q hq (hr _ _ h'))⟩

/-- `Hom₊(r, s)` is the simplex with the vertices `V × W` if all elements of `W` are related. -/
theorem homPlus_of_forall (hs : ∀ u w, s u w) : homPlus r s = ⊤ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_homPlus]
  exact and_iff_left fun _ _ _ _ _ => hs _ _

variable (r s) in
/-- If `r` has no loops, all pairs `(x, y)` are vertices, and `Hom₊(r, s)` is an abstract simplicial
complex on the set `V × W`. -/
def homPlusComplex [Std.Irrefl r] : AbstractSimplicialComplex (V × W) where
  toPreAbstractSimplicialComplex := homPlus r s
  singleton_mem _ := singleton_mem_homPlus.2 fun h => (Std.Irrefl.irrefl _ h).elim

/-! #### Functoriality -/

/-- The simplicial map `Hom₊(r, s) → Hom₊(r, s')` given by a homomorphism `f : s → s'`. -/
def homPlusMap [DecidableEq V] [DecidableEq W'] (r : V → V → Prop) (f : s →r s') :
    (homPlus r s).SimplicialMap (homPlus r s') where
  toFun := Prod.map id f
  map_face' σ hσ := by
    rw [mem_homPlus] at hσ ⊢
    refine ⟨hσ.1.image _, fun p hp q hq h => ?_⟩
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    exact f.map_rel (hσ.2 p hp' q hq' h)

@[simp] theorem homPlusMap_apply [DecidableEq V] [DecidableEq W'] (f : s →r s') (p : V × W) :
    homPlusMap r f p = (p.1, f p.2) := rfl

/-- The simplicial map `Hom₊(r', s) → Hom₊(r, s)` given by an isomorphism `e : r ≅ r'`, that is, by
a homomorphism that is bijective on the vertices, up to a change of the relation. -/
def homPlusComap [DecidableEq V] [DecidableEq W] (e : V ≃ V') (he : ∀ a b, r a b → r' (e a) (e b))
    (s : W → W → Prop) : (homPlus r' s).SimplicialMap (homPlus r s) where
  toFun := Prod.map e.symm id
  map_face' σ hσ := by
    rw [mem_homPlus] at hσ ⊢
    refine ⟨hσ.1.image _, fun p hp q hq h => ?_⟩
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    exact hσ.2 p hp' q hq' (by simpa using he _ _ h)

/-- The map of the cells `Hom₊(r', s) → Hom₊(r, s)`, `η ↦ η ∘ f`, given by a homomorphism
`f : r → r'`. If `f` is surjective, it maps nonempty cells to nonempty cells
(`size_homPlusComapCells_pos`). -/
def homPlusComapCells (f : r →r r') (s : W → W → Prop) : homPlusCells r' s →o homPlusCells r s where
  toFun η := ⟨fun v => η.1 (f v), fun _ _ hab => η.2 _ _ (f.map_rel hab)⟩
  monotone' _ _ h v := h (f v)

@[simp] theorem homPlusComapCells_apply (f : r →r r') (η : homPlusCells r' s) (v : V) :
    (homPlusComapCells f s η).1 v = η.1 (f v) := rfl

theorem size_homPlusComapCells_pos [Fintype V] [Fintype V'] (f : r →r r')
    (hf : Function.Surjective f) (η : homPlusCells r' s) (h : 0 < size η.1) :
    0 < size (homPlusComapCells f s η).1 := by
  rw [size_pos_iff] at h ⊢
  refine fun h' => h (funext fun v => ?_)
  obtain ⟨v, rfl⟩ := hf v
  exact congrFun h' v

/-! #### The support -/

/-- **The support map** from `Hom₊(r, s)` to the simplex with the vertices `V`: the simplicial map
that forgets the second coordinate. -/
def suppMap [DecidableEq V] (r : V → V → Prop) (s : W → W → Prop) :
    (homPlus r s).SimplicialMap (⊤ : PreAbstractSimplicialComplex V) where
  toFun := Prod.fst
  map_face' _ hσ := hσ.1.image _

/-- The image of a simplex under the support map is the support of the corresponding function. -/
theorem image_suppMap [Fintype V] [DecidableEq V] (σ : Finset (V × W)) :
    σ.image (suppMap r s) = supp (fibres σ) := (supp_fibres σ).symm

/-- For the loop graph `K₁°` the complex `Hom₊(r, K₁°)` is the simplex on `V`, and the support map
is the map induced by the homomorphism `s → K₁°`. -/
theorem homPlus_loopRel : homPlus r loopRel = ⊤ := homPlus_of_forall fun _ _ => trivial

theorem suppMap_eq_homPlusMap [DecidableEq V] (p : V × W) :
    suppMap r s p = (homPlusMap r (default : s →r loopRel) p).1 := rfl

end HomPlus

/-! ### The cone over a graph -/

/-- The relation of the graph `G₊`: the elements of `W`, related as before, and an additional
element, the apex `none`, which is related to all elements and to itself. -/
def coneRel (s : W → W → Prop) : Option W → Option W → Prop
  | some x, some y => s x y
  | _, _ => True

@[simp] theorem coneRel_some_some {s : W → W → Prop} {x y : W} :
    coneRel s (some x) (some y) ↔ s x y := Iff.rfl

@[simp] theorem coneRel_none_left {s : W → W → Prop} (x : Option W) : coneRel s none x := by
  cases x <;> trivial

@[simp] theorem coneRel_none_right {s : W → W → Prop} (x : Option W) : coneRel s x none := by
  cases x <;> trivial

instance (s : W → W → Prop) [Std.Symm s] : Std.Symm (coneRel s) := ⟨fun
  | some _, some _, h => Std.Symm.symm (r := s) _ _ h
  | none, _, _ => coneRel_none_right _
  | some _, none, _ => coneRel_none_left _⟩

instance (s : W → W → Prop) [DecidableRel s] : DecidableRel (coneRel s)
  | some x, some y => inferInstanceAs (Decidable (s x y))
  | none, _ => isTrue (coneRel_none_left _)
  | some _, none => isTrue (coneRel_none_right _)

/-- The graph `G₊` obtained from `G` by adding a vertex, the apex, that is joined by edges to all
vertices and to itself. -/
@[simps]
def LoopGraph.cone (G : LoopGraph W) : LoopGraph (Option W) := ⟨coneRel G.Adj, inferInstance⟩

/-- `s` is the relation induced on the elements other than the apex. -/
def coneRelEmbedding (s : W → W → Prop) : s ↪r coneRel s := ⟨Function.Embedding.some, Iff.rfl⟩

/-! ### Links of vertices in complexes of products of simplices -/

namespace ProductComplex

open JoinComplex

variable [DecidableEq W] {K : ProductComplex V W} {φ : V → W}

/-- The cell with the factors `{φ v} ∪ σ_v`, where the `σ_v` are the fibres of a finite set of pairs
`(v, w)`. -/
def vertexJoin (φ : V → W) (σ : Finset (V × W)) : V → NonemptyFinset W :=
  fun v => ⟨insert (φ v) (fibres σ v), insert_nonempty _ _⟩

theorem mem_vertexJoin {σ : Finset (V × W)} {v : V} {w : W} :
    w ∈ (vertexJoin φ σ v).1 ↔ w = φ v ∨ (v, w) ∈ σ := by simp [vertexJoin]

/-- **The link of a vertex** `φ` in a complex of products of simplices. It is a simplicial complex:
its vertices are the pairs `(v, w)` with `w ≠ φ v`, and a nonempty set `σ` of such pairs is a face
if the product of the simplices `{φ v} ∪ σ_v` is a cell. -/
def link (K : ProductComplex V W) (φ : V → W) : PreAbstractSimplicialComplex (V × W) where
  faces := {σ | σ.Nonempty ∧ (∀ p ∈ σ, p.2 ≠ φ p.1) ∧ vertexJoin φ σ ∈ K}
  isRelLowerSet_faces := fun {_} hσ => ⟨hσ.1, fun _ hτ hne => ⟨hne, fun p hp => hσ.2.1 p (hτ hp),
    K.lower (fun v => insert_subset_insert _ (fibres_mono hτ v)) hσ.2.2⟩⟩

theorem mem_link {σ : Finset (V × W)} :
    σ ∈ K.link φ ↔ σ.Nonempty ∧ (∀ p ∈ σ, p.2 ≠ φ p.1) ∧ vertexJoin φ σ ∈ K := Iff.rfl

/-- The pairs `(v, w)` with `w ∈ η v` and `w ≠ φ v`. -/
def linkFace [Fintype V] (φ : V → W) (η : V → NonemptyFinset W) : Finset (V × W) :=
  graph fun v => (η v).1.erase (φ v)

@[simp] theorem mem_linkFace [Fintype V] {η : V → NonemptyFinset W} {p : V × W} :
    p ∈ linkFace φ η ↔ p.2 ≠ φ p.1 ∧ p.2 ∈ (η p.1).1 := by simp [linkFace]

theorem vertexJoin_linkFace [Fintype V] {η : V → NonemptyFinset W} (h : vertexCell φ ≤ η) :
    vertexJoin φ (linkFace φ η) = η := by
  refine funext fun v => Subtype.ext (Finset.ext fun w => ?_)
  rw [mem_vertexJoin, mem_linkFace]
  dsimp only
  by_cases hw : w = φ v
  · subst hw
    simpa using vertexCell_le_iff.1 h v
  · simp [hw]

theorem linkFace_vertexJoin [Fintype V] {σ : Finset (V × W)} (h : ∀ p ∈ σ, p.2 ≠ φ p.1) :
    linkFace φ (vertexJoin φ σ) = σ := by
  ext p
  rw [mem_linkFace, mem_vertexJoin]
  exact ⟨fun h' => h'.2.resolve_left h'.1, fun h' => ⟨h p h', Or.inr h'⟩⟩

variable (K φ) in
/-- The faces of the link of `φ` are the cells of `K` that have `φ` as a proper face. -/
def linkIso [Fintype V] :
    {η : V → NonemptyFinset W // η ∈ K ∧ vertexCell φ < η} ≃o
      {σ : Finset (V × W) // σ ∈ K.link φ} where
  toFun η := ⟨linkFace φ η.1, by
    obtain ⟨-, v, hv⟩ := Pi.lt_def.1 η.2.2
    obtain ⟨w, hw, hw'⟩ := exists_of_ssubset (show (vertexCell φ v).1 ⊂ (η.1 v).1 from hv)
    exact ⟨(v, w), mem_linkFace.2 ⟨fun h => hw' (NonemptyFinset.mem_single.2 h), hw⟩⟩,
    fun p hp => (mem_linkFace.1 hp).1, by
      rw [vertexJoin_linkFace η.2.2.le]
      exact η.2.1⟩
  invFun σ := ⟨vertexJoin φ σ.1, σ.2.2.2, by
    obtain ⟨p, hp⟩ := σ.2.1
    refine lt_of_le_of_ne (vertexCell_le_iff.2 fun v => mem_vertexJoin.2 (Or.inl rfl)) fun h => ?_
    have := mem_vertexJoin (φ := φ) (σ := σ.1) (v := p.1) (w := p.2) |>.2 (Or.inr hp)
    rw [← h] at this
    exact σ.2.2.1 p hp (NonemptyFinset.mem_single.1 this)⟩
  left_inv η := Subtype.ext (vertexJoin_linkFace η.2.2.le)
  right_inv σ := Subtype.ext (linkFace_vertexJoin σ.2.2.1)
  map_rel_iff' {η θ} := by
    change linkFace φ η.1 ⊆ linkFace φ θ.1 ↔ η.1 ≤ θ.1
    refine ⟨fun h => ?_, fun h p hp => ?_⟩
    · rw [← vertexJoin_linkFace η.2.2.le, ← vertexJoin_linkFace θ.2.2.le]
      exact fun v => insert_subset_insert _ (fibres_mono h v)
    · rw [mem_linkFace] at hp ⊢
      exact ⟨hp.1, h _ hp.2⟩

end ProductComplex

/-! ### `Hom₊(r, s)` as a link -/

section Link

open JoinComplex ProductComplex

variable {r : V → V → Prop} {s : W → W → Prop}

/-- The homomorphism `r → s₊` that maps all elements to the apex. -/
def constApex (r : V → V → Prop) (s : W → W → Prop) : r →r coneRel s :=
  ⟨fun _ => none, fun _ => coneRel_none_left _⟩

@[simp] theorem constApex_apply (v : V) : constApex r s v = none := rfl

theorem vertexJoin_none_mem_homCells [DecidableEq W] {σ : Finset (V × Option W)} :
    vertexJoin (fun _ => none) σ ∈ homCells r (coneRel s) ↔
      ∀ x u y w, r x y → (x, some u) ∈ σ → (y, some w) ∈ σ → s u w := by
  rw [mem_homCells]
  simp only [mem_vertexJoin]
  constructor
  · exact fun h x u y w hr hu hw => h x y hr _ (Or.inr hu) _ (Or.inr hw)
  · intro h x y hr u hu w hw
    cases u with
    | none => exact coneRel_none_left _
    | some u =>
      cases w with
      | none => exact coneRel_none_right _
      | some w => exact h x u y w hr (hu.resolve_left (by simp)) (hw.resolve_left (by simp))

/-- **`Hom₊(r, s)` is the link in `Hom(r, s₊)` of the homomorphism that maps all vertices to the
apex**, where the vertex `(x, y)` of `Hom₊(r, s)` corresponds to the vertex `(x, y)` of the link. -/
theorem map_homPlus_eq_link [DecidableEq V] [DecidableEq W] :
    (homPlus r s).map (Prod.map id some) = (homCells r (coneRel s)).link (constApex r s) := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_link]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [mem_homPlus] at hτ
    refine ⟨hτ.1.image _, fun p hp => ?_, vertexJoin_none_mem_homCells.2 fun x u y w hr hu hw => ?_⟩
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hp
      exact Option.some_ne_none _
    · obtain ⟨p, hp, hp'⟩ := mem_image.1 hu
      obtain ⟨q, hq, hq'⟩ := mem_image.1 hw
      cases hp'
      cases hq'
      exact hτ.2 p hp q hq hr
  · rintro ⟨hne, hσ, h⟩
    have hinj : Function.Injective (Prod.map id some : V × W → V × Option W) :=
      Function.injective_id.prodMap (Option.some_injective W)
    have himg : (σ.preimage (Prod.map id some) hinj.injOn).image (Prod.map id some) = σ := by
      classical
      rw [image_preimage, filter_eq_self]
      rintro ⟨x, u⟩ hp
      cases u with
      | none => exact (hσ _ hp rfl).elim
      | some u => exact ⟨(x, u), rfl⟩
    refine ⟨_, ?_, himg⟩
    refine mem_homPlus.2 ⟨image_nonempty.1 (himg.symm ▸ hne), fun p hp q hq hr => ?_⟩
    rw [Finset.mem_preimage] at hp hq
    exact vertexJoin_none_mem_homCells.1 h _ _ _ _ hr hp hq

/-- The cells `η` of `Hom(r, s₊)` above the constant homomorphism to the apex correspond to the
faces of `Hom₊(r, s)`, by `η ↦ (v ↦ η v ∖ {a})`. -/
def homPlusLinkIso [Fintype V] [DecidableEq W] (r : V → V → Prop) (s : W → W → Prop) :
    {η : V → NonemptyFinset (Option W) //
        η ∈ homCells r (coneRel s) ∧ vertexCell (constApex r s) < η} ≃o
      {η : V → Finset W // 0 < size η ∧ η ∈ homPlusCells r s} where
  toFun η := ⟨fun v => (η.1 v).1.eraseNone, by
      obtain ⟨-, v, hv⟩ := Pi.lt_def.1 η.2.2
      obtain ⟨w, hw, hw'⟩ := exists_of_ssubset
        (show (vertexCell (constApex r s) v).1 ⊂ (η.1 v).1 from hv)
      rw [size_pos_iff]
      intro h
      cases w with
      | none => exact hw' (NonemptyFinset.mem_single.2 rfl)
      | some w => exact notMem_empty w (congrFun h v ▸ mem_eraseNone.2 hw),
    fun a b hab u hu w hw => η.2.1 a b hab _ (mem_eraseNone.1 hu) _ (mem_eraseNone.1 hw)⟩
  invFun η := ⟨fun v => ⟨(η.1 v).insertNone, ⟨none, by simp⟩⟩, by
      intro a b hab u hu w hw
      cases u with
      | none => exact coneRel_none_left _
      | some u =>
        cases w with
        | none => exact coneRel_none_right _
        | some w => exact η.2.2 a b hab u (by simpa using hu) w (by simpa using hw), by
      refine lt_of_le_of_ne (vertexCell_le_iff.2 fun v => by simp) fun h => ?_
      refine size_pos_iff.1 η.2.1 (funext fun v => eq_empty_of_forall_notMem fun w hw => ?_)
      have h' : some w ∈ (vertexCell (constApex r s) v).1 := by
        rw [h]
        simpa using hw
      exact Option.some_ne_none w (NonemptyFinset.mem_single.1 h')⟩
  left_inv η := by
    refine Subtype.ext (funext fun v => Subtype.ext ?_)
    have h : none ∈ (η.1 v).1 := vertexCell_le_iff.1 η.2.2.le v
    ext w
    cases w <;> simp [h]
  right_inv η := Subtype.ext (funext fun v => by ext w; simp)
  map_rel_iff' {η θ} := by
    constructor
    · intro h v w hw
      cases w with
      | none => exact vertexCell_le_iff.1 θ.2.2.le v
      | some w => exact mem_eraseNone.1 (h v (mem_eraseNone.2 hw))
    · exact fun h v w hw => mem_eraseNone.2 (h v (mem_eraseNone.1 hw))

end Link

end TopComb
