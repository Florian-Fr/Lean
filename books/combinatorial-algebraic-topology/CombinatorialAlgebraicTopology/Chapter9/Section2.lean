module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TopComb.Hom.Configuration
public import TopComb.Hom.ProductFlag
public import TopComb.Hom.Support

/-!
# Chapter 9, Section 2: Prodsimplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 9.2, Definition 9.16 to display (9.4),
pp. 138–144.

Graphs are symmetric relations (`LoopGraph`), so loops are allowed; a directed graph on `V` is a
relation `V → V → Prop`. A complex of products of simplices is given by its cells: a cell of
`∏_{x ∈ A} Δ^B` is a function `η` from `A` to the nonempty finite subsets of `B`
(`NonemptyFinset B`), its closure consists of the cells `θ ≤ η`, and a subcomplex is a lower set
(`ProductComplex A B`).

* `Hom(T, G)` is `homCells T.Adj G.Adj`, with the poset of cells `HomCell T.Adj G.Adj`; its order
  complex is the barycentric subdivision (observation (6) on p. 141). The topological space is
  `HomComplex.HomSp T.Adj G.Adj`.
* `Bip(G)` is `bipCells G.Adj`, `Hom_M(A, B)` is `morphismComplex M`, and `PF(G)` has the poset of
  cells `ProductFlagCell G`.
* `DC_n(Δ)` and `Ω(Δ, T, G)` are `discreteConfiguration (Fin n) Δ` and `omegaComplex Δ T.Adj G.Adj`
  for an abstract simplicial complex `Δ`, and `configurationCells`, `omegaCells` for a trisp.
-/

@[expose] public section

open Finset TopComb TopComb.ProductComplex TopComb.HomComplex
open scoped Simplicial

namespace CombinatorialAlgebraicTopology

/-! ### Section 9.2.1: prodsimplicial flag complexes -/

/-- **Definition 9.16** (p. 138). The cells of the prodsimplicial flag complex `PF(G)` are the
finite sets `S` of vertices for which the subgraph of `G` *induced* by `S` is the `1`-skeleton of a
product of finitely many simplices. This `1`-skeleton is `hammingGraph`: two points of the product
of the vertex sets are adjacent if and only if they differ in exactly one coordinate. -/
theorem definition_9_16 {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    (IsProductCell G S ↔ ∃ (n : ℕ) (m : Fin n → ℕ),
      Nonempty (G.induce (S : Set V) ≃g hammingGraph fun i => Fin (m i + 1))) ∧
    ∀ {n : ℕ} (m : Fin n → ℕ) (f g : ∀ i, Fin (m i + 1)),
      (hammingGraph fun i => Fin (m i + 1)).Adj f g ↔ ∃ i, f i ≠ g i ∧ ∀ j ≠ i, f j = g j :=
  ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- **Definition 9.16** (p. 138): the graph `G` is the `1`-skeleton of `PF(G)`. Every vertex is a
cell, and two vertices span a cell if and only if they are adjacent. -/
theorem definition_9_16_skeleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (∀ v, IsProductCell G {v}) ∧ ∀ v w, v ≠ w → (IsProductCell G {v, w} ↔ G.Adj v w) :=
  ⟨isProductCell_singleton, fun _ _ => isProductCell_pair_iff⟩

/-- **Definition 9.16** (p. 138): the faces of a cell. If the subgraph induced by `S` is the
`1`-skeleton of the product of the simplices with vertex sets `A i`, then the cells of `PF(G)`
contained in `S` correspond to the products of nonempty subsets of the `A i`, with inclusion as the
order; so inclusion of vertex sets is the face relation. -/
theorem definition_9_16_faces {V ι : Type*} [Finite ι] {A : ι → Type*} {G : SimpleGraph V}
    {S : Finset V} (e : G.induce (S : Set V) ≃g hammingGraph A) :
    ∃ F : (∀ i, NonemptyFinset (A i)) ≃o {T : ProductFlagCell G // T.1 ⊆ S},
      ∀ C v, v ∈ (F C).1.1 ↔ ∃ h : v ∈ S, ∀ i, e ⟨v, h⟩ i ∈ (C i).1 :=
  ⟨IsProductCell.facesIso e, fun C _ => IsProductCell.mem_facesIso e C⟩

/-- The remark after **Definition 9.16** (p. 138): for the graph of the hollow square, the square is
a cell of `PF(G)`, although `G` contains no triangle. So the simplicial flag complex of `G`, which
is the hollow square, is not a prodsimplicial flag complex. -/
theorem definition_9_16_square : IsProductCell (SimpleGraph.cycleGraph 4) univ ∧
    (SimpleGraph.cycleGraph 4).CliqueFree 3 := by
  constructor
  · let e : Fin 4 ≃ (Fin 2 → Fin 2) :=
      { toFun := ![![0, 0], ![0, 1], ![1, 1], ![1, 0]]
        invFun := fun f => if f 0 = 0 then (if f 1 = 0 then 0 else 1) else
          (if f 1 = 0 then 3 else 2)
        left_inv := by decide
        right_inv := by decide }
    refine isProductCell_of_iso (ι := Fin 2) (A := fun _ => Fin 2)
      ⟨(Equiv.subtypeUnivEquiv fun _ => mem_coe.2 (mem_univ _)).trans e, fun {a b} => ?_⟩
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    change (∃ i, e a i ≠ e b i ∧ ∀ j, j ≠ i → e a j = e b j) ↔ (SimpleGraph.cycleGraph 4).Adj a b
    revert a b
    decide
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    revert a b c
    decide

/-! ### Section 9.2.2: complete bipartite subgraphs -/

section Bip

variable {W : Type*}

/-- **Definition 9.17** (p. 138). For nonempty sets `A`, `B` of vertices, `(A, B)` is a complete
bipartite subgraph of `G`, that is, a cell of `Bip(G)`, if and only if `A × B ⊆ E(G)`. -/
theorem definition_9_17 (G : LoopGraph W) {A B : Finset W} (hA : A.Nonempty) (hB : B.Nonempty) :
    ((⟨A, hA⟩, ⟨B, hB⟩) : NonemptyFinset W × NonemptyFinset W) ∈ bipCells G.Adj ↔
      (A : Set W) ×ˢ (B : Set W) ⊆ {e | G.Adj e.1 e.2} := mem_bipCells_iff_prod

/-- The remark after **Definition 9.17** (p. 138): all vertices in `A ∩ B` have loops. -/
theorem definition_9_17_loops (G : LoopGraph W) {p : NonemptyFinset W × NonemptyFinset W}
    (hp : p ∈ bipCells G.Adj) {v : W} (h₁ : v ∈ p.1.1) (h₂ : v ∈ p.2.1) : v ∈ G.loops :=
  rel_self_of_mem_bipCells hp h₁ h₂

/-- **Definition 9.18** and the remark after it (p. 139). `σ × τ ∈ Bip(G)` if and only if `(σ, τ)`
is a complete bipartite subgraph, and `Bip(G)` is a subcomplex: it contains with `(A, B)` all pairs
of nonempty subsets. -/
theorem definition_9_18 (G : LoopGraph W) (p : NonemptyFinset W × NonemptyFinset W) :
    (p ∈ bipCells G.Adj ↔ ∀ x ∈ p.1.1, ∀ y ∈ p.2.1, G.Adj x y) ∧
      (p ∈ bipCells G.Adj → ∀ q ≤ p, q ∈ bipCells G.Adj) :=
  ⟨Iff.rfl, fun hp _ hq => (bipCells G.Adj).lower hq hp⟩

/-- **Example 9.19 (1)** (p. 139). `Bip(K₁°)` is a vertex. -/
theorem example_9_19_1 : ∃ p : bipCells LoopGraph.loop.Adj,
    p.1 = (NonemptyFinset.single (), NonemptyFinset.single ()) ∧ ∀ q, q = p := by
  have h (A : NonemptyFinset Unit) : A = NonemptyFinset.single () :=
    Subtype.ext (A.2.eq_univ)
  exact ⟨⟨_, fun _ _ _ _ => trivial⟩, rfl, fun q => Subtype.ext (Prod.ext (h _) (h _))⟩

/-- **Example 9.19 (2)** (p. 139). `Bip(L₃)`, for the string graph `L₃` with three vertices,
consists of two disjoint `1`-simplices: its poset of cells is the disjoint union of two copies of
the face poset of a `1`-simplex. -/
theorem example_9_19_2 : Nonempty ((NonemptyFinset (Fin 2) ⊕ NonemptyFinset (Fin 2)) ≃o
    bipCells (LoopGraph.ofSimple (SimpleGraph.pathGraph 3)).Adj) := by
  -- the two ends `0`, `2` of the string, as images of the vertices of a `1`-simplex
  let v : Fin 2 → Fin 3 := ![0, 2]
  have hv : Function.Injective v := by decide
  let c : NonemptyFinset (Fin 3) := NonemptyFinset.single 1
  have hadj (a b : Fin 3) : (SimpleGraph.pathGraph 3).Adj a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
    SimpleGraph.pathGraph_adj
  have hv₁ (C : NonemptyFinset (Fin 2)) : ∀ a ∈ (C.image v).1,
      (SimpleGraph.pathGraph 3).Adj 1 a := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    rw [hadj]
    clear ha
    revert i
    decide
  let f : NonemptyFinset (Fin 2) ⊕ NonemptyFinset (Fin 2) →
      bipCells (LoopGraph.ofSimple (SimpleGraph.pathGraph 3)).Adj :=
    Sum.elim
      (fun C => ⟨(c, C.image v), fun a ha b hb => by
        rw [NonemptyFinset.mem_single.1 ha]
        exact hv₁ C b hb⟩)
      fun C => ⟨(C.image v, c), fun a ha b hb => by
        rw [NonemptyFinset.mem_single.1 hb]
        exact (hv₁ C a ha).symm⟩
  have himage (C D : NonemptyFinset (Fin 2)) : C.image v ≤ D.image v ↔ C ≤ D :=
    image_subset_image_iff hv
  have hc (C : NonemptyFinset (Fin 2)) : ¬ C.image v ≤ c := fun h => by
    obtain ⟨i, hi⟩ := C.2
    have h' : v i = 1 := NonemptyFinset.mem_single.1 (h (mem_image_of_mem v hi))
    clear hi
    revert i
    decide
  have hle (x y : NonemptyFinset (Fin 2) ⊕ NonemptyFinset (Fin 2)) : f x ≤ f y ↔ x ≤ y := by
    rcases x with C | C <;> rcases y with D | D
    · exact (and_iff_right le_rfl).trans ((himage C D).trans Sum.inl_le_inl_iff.symm)
    · exact iff_of_false (fun h => hc C h.2) Sum.not_inl_le_inr
    · exact iff_of_false (fun h => hc C h.1) Sum.not_inr_le_inl
    · exact (and_iff_left le_rfl).trans ((himage C D).trans Sum.inr_le_inr_iff.symm)
  have hsurj : ∀ A B : Finset (Fin 3), A.Nonempty → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) →
      ∃ C : Finset (Fin 2), C.Nonempty ∧ (A = {1} ∧ C.image v = B ∨ C.image v = A ∧ B = {1}) := by
    decide
  refine ⟨RelIso.ofSurjective ⟨⟨f, fun x y h => le_antisymm ((hle x y).1 h.le)
    ((hle y x).1 h.ge)⟩, hle _ _⟩ ?_⟩
  rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, h⟩
  obtain ⟨C, hC, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    hsurj A B hA hB fun a ha b hb => (hadj a b).1 (h a ha b hb)
  · exact ⟨.inl ⟨C, hC⟩, rfl⟩
  · exact ⟨.inr ⟨C, hC⟩, rfl⟩

/-- **Example 9.19 (3)** (p. 139). `Bip(K₃)` is a hexagon: its poset of cells is the face poset of
the cycle with six vertices, whose faces are the nonempty subsets of the sets `{i, i + 1}`. -/
theorem example_9_19_3 : Nonempty ({σ : Finset (Fin 6) // σ.Nonempty ∧ ∃ i, σ ⊆ {i, i + 1}} ≃o
    bipCells (LoopGraph.complete 3).Adj) := by
  -- the vertices of the hexagon are the pairs `(a i, b i)`
  let a : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  let b : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]
  let g (A B : Finset (Fin 3)) : Finset (Fin 6) := {i | a i ∈ A ∧ b i ∈ B}
  have h₁ : ∀ σ : Finset (Fin 6), σ.Nonempty ∧ (∃ i, σ ⊆ {i, i + 1}) →
      (∀ x ∈ σ.image a, ∀ y ∈ σ.image b, x ≠ y) ∧ g (σ.image a) (σ.image b) = σ := by
    decide +kernel
  have h₂ : ∀ A B : Finset (Fin 3), A.Nonempty → B.Nonempty → (∀ x ∈ A, ∀ y ∈ B, x ≠ y) →
      ((g A B).Nonempty ∧ ∃ i, g A B ⊆ {i, i + 1}) ∧
        (g A B).image a = A ∧ (g A B).image b = B := by
    decide +kernel
  exact ⟨
    { toFun := fun σ => ⟨(⟨σ.1.image a, σ.2.1.image a⟩, ⟨σ.1.image b, σ.2.1.image b⟩),
        (h₁ σ.1 σ.2).1⟩
      invFun := fun p => ⟨g p.1.1.1 p.1.2.1, (h₂ _ _ p.1.1.2 p.1.2.2 p.2).1⟩
      left_inv := fun σ => Subtype.ext (h₁ σ.1 σ.2).2
      right_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (h₂ _ _ p.1.1.2 p.1.2.2 p.2).2.1)
        (Subtype.ext (h₂ _ _ p.1.1.2 p.1.2.2 p.2).2.2))
      map_rel_iff' := by
        intro σ τ
        refine ⟨fun h => ?_, fun h => ⟨image_subset_image h, image_subset_image h⟩⟩
        change σ.1 ⊆ τ.1
        rw [← (h₁ σ.1 σ.2).2, ← (h₁ τ.1 τ.2).2]
        exact fun i hi => mem_filter.2 ⟨mem_univ _, h.1 (mem_filter.1 hi).2.1,
          h.2 (mem_filter.1 hi).2.2⟩ }⟩

/-- The end of Section 9.2.2 (p. 139): `Bip(G)` is isomorphic to `Hom(K₂, G)`. The cell `η` of
`Hom(K₂, G)` corresponds to the complete bipartite subgraph `(η(1), η(2))`. -/
theorem bip_iso_hom (G : LoopGraph W) :
    ∃ e : HomCell (LoopGraph.complete 2).Adj G.Adj ≃o bipCells G.Adj,
      ∀ η, (e η).1 = (η.1 0, η.1 1) := ⟨HomCell.edgeIso G.Adj, fun _ => rfl⟩

end Bip

/-! ### Section 9.2.3: Hom complexes -/

section Hom

variable {V W U : Type*}

/-- **Definition 9.20** (p. 140). A map `φ : V(T) → V(G)` is a graph homomorphism if it sends
adjacent vertices to adjacent vertices, that is, `(φ × φ)(E(T)) ⊆ E(G)`. -/
theorem definition_9_20 (T : LoopGraph V) (G : LoopGraph W) (φ : V → W) :
    ((∃ f : T.Hom G, ⇑f = φ) ↔ ∀ x y, T.Adj x y → G.Adj (φ x) (φ y)) ∧
      ((∃ f : T.Hom G, ⇑f = φ) ↔
        Prod.map φ φ '' {e | T.Adj e.1 e.2} ⊆ {e | G.Adj e.1 e.2}) :=
  ⟨⟨by rintro ⟨f, rfl⟩ x y h; exact f.map_rel h, fun h => ⟨⟨φ, h _ _⟩, rfl⟩⟩, T.exists_hom_iff G⟩

/-- **Example 9.21 (1)** (p. 140). The identity is a graph homomorphism. -/
theorem example_9_21_1 (G : LoopGraph V) : ∃ f : G.Hom G, ⇑f = id := ⟨RelHom.id _, rfl⟩

/-- **Example 9.21 (2)** (p. 140). There is a unique homomorphism from `G` to the loop graph `K₁°`.
-/
theorem example_9_21_2 (G : LoopGraph V) : ∃! _f : G.Hom LoopGraph.loop, True :=
  ⟨default, trivial, fun _ _ => Subsingleton.elim _ _⟩

/-- **Example 9.21 (3)** (p. 140). Homomorphisms of a graph without loops to `K_n` are the
colourings of its vertices with `n` colours, and `χ(G)` is the least `n` for which there is a
homomorphism. A graph with loops has no homomorphism to `K_n`. -/
theorem example_9_21_3 (G : SimpleGraph V) :
    (∀ (n : ℕ) (φ : V → Fin n), (∃ f : (LoopGraph.ofSimple G).Hom (.complete n), ⇑f = φ) ↔
      ∀ v w, G.Adj v w → φ v ≠ φ w) ∧
    (∀ n : ℕ, G.chromaticNumber ≤ n ↔ Nonempty ((LoopGraph.ofSimple G).Hom (.complete n))) ∧
    ∀ (G' : LoopGraph V) (n : ℕ), Nonempty (G'.Hom (.complete n)) → G'.loops = ∅ := by
  refine ⟨fun n φ => ⟨by rintro ⟨f, rfl⟩ v w h; exact f.map_rel h, fun h => ⟨⟨φ, h _ _⟩, rfl⟩⟩,
    fun n => ?_, fun G' n h => ?_⟩
  · rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact ⟨fun ⟨c⟩ => ⟨c⟩, fun ⟨c⟩ => ⟨c⟩⟩
  · exact G'.isLoopless_iff_loops.1 (G'.nonempty_hom_complete_iff.1 h).1

/-- **Proposition 9.22** (p. 140). The composition of two graph homomorphisms is a graph
homomorphism. -/
theorem proposition_9_22 {T : LoopGraph U} {G : LoopGraph V} {H : LoopGraph W} (φ : T.Hom G)
    (ψ : G.Hom H) : ∃ f : T.Hom H, ⇑f = ψ ∘ φ := ⟨ψ.comp φ, rfl⟩

/-- **Definition 9.23** (p. 140) and observation (2) (p. 141). A product of simplices `∏ η(x)` is a
cell of `Hom(T, G)` if and only if `(η(x), η(y))` is a complete bipartite subgraph of `G` for every
edge `(x, y)` of `T`; the closure of a cell `η` consists of the cells `θ` with `θ(x) ⊆ η(x)` for all
`x`. -/
theorem definition_9_23 (T : LoopGraph V) (G : LoopGraph W) :
    (∀ η, η ∈ homCells T.Adj G.Adj ↔ ∀ x y, T.Adj x y → (η x, η y) ∈ bipCells G.Adj) ∧
      ∀ θ η : HomCell T.Adj G.Adj, θ ≤ η ↔ ∀ x, (θ.1 x).1 ⊆ (η.1 x).1 :=
  ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Observation (3) after **Definition 9.23** (p. 141). The points of `Hom(T, G)` are the families
`(λ_x)` of convex combinations of vertices of `G` for which there is a cell `η` such that `λ_x` is a
convex combination of elements of `η(x)` for all `x`. -/
theorem definition_9_23_points {V W : Type} [Fintype W] (T : LoopGraph V) (G : LoopGraph W)
    (x : V → W → ℝ) : (∃ p : HomSp T.Adj G.Adj, p.pt = x) ↔
      (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧
        ∃ η ∈ homCells T.Adj G.Adj, ∀ v w, x v w ≠ 0 → w ∈ (η v).1 := by
  rw [← mem_homRelSet_iff_exists_cell]
  exact ⟨by rintro ⟨p, rfl⟩; exact p.pt_mem, fun h => ⟨HomSp.mk x h, rfl⟩⟩

/-- Observation (4) after **Definition 9.23** (p. 141). The vertices of `Hom(T, G)`, the minimal
cells, are the graph homomorphisms from `T` to `G`. -/
theorem definition_9_23_vertices (T : LoopGraph V) (G : LoopGraph W) :
    (∀ φ : V → W, vertexCell φ ∈ homCells T.Adj G.Adj ↔ ∃ f : T.Hom G, ⇑f = φ) ∧
      ∀ η : HomCell T.Adj G.Adj, IsMin η ↔ ∃ φ, η.1 = vertexCell φ :=
  ⟨fun _ => vertexCell_mem_homCells, fun _ => ProductComplex.isMin_iff⟩

/-- Observation (5) after **Definition 9.23** (p. 141). For a graph `T` without loops, `η` is a cell
of `Hom(T, G)` if and only if every choice of a vertex from each of the lists `η(x)` is a graph
homomorphism. -/
theorem definition_9_23_lists {T : LoopGraph V} (hT : T.IsLoopless) (G : LoopGraph W)
    (η : V → NonemptyFinset W) : η ∈ homCells T.Adj G.Adj ↔
      ∀ φ : V → W, (∀ x, φ x ∈ (η x).1) → ∃ f : T.Hom G, ⇑f = φ := by
  have : Std.Irrefl T.Adj := ⟨hT⟩
  rw [homCells_eq_morphismComplex]
  exact mem_morphismComplex

/-! ### Section 9.2.4: general complexes of morphisms -/

/-- **Definition 9.24** (p. 142). The complex `Hom_M(A, B)` of a set `M` of maps `A → B` consists of
the products of simplices all of whose sections lie in `M`; its vertices are the elements of `M`. -/
theorem definition_9_24 {A B : Type*} (M : Set (A → B)) :
    (∀ σ, σ ∈ morphismComplex M ↔ ∀ φ : A → B, (∀ x, φ x ∈ (σ x).1) → φ ∈ M) ∧
      ∀ φ, vertexCell φ ∈ morphismComplex M ↔ φ ∈ M :=
  ⟨fun _ => mem_morphismComplex, Set.ext_iff.1 (vertices_morphismComplex M)⟩

/-- The example after **Definition 9.24** (p. 142, Figure 9.7): the set `M` of the maps
`φ : {a, b, c, d} → {1, 2}` with `|φ⁻¹(2)| ≤ 2` is not the set of homomorphisms `T → G` for any
graphs `T` and `G` on these vertices. Here `false`, `true` stand for `1`, `2`. -/
theorem definition_9_24_example (T : LoopGraph (Fin 4)) (G : LoopGraph Bool) :
    ({φ | #{x | φ x = true} ≤ 2} : Set (Fin 4 → Bool)) ≠ {φ | ∃ f : T.Hom G, ⇑f = φ} := by
  intro h
  have h₂ : ¬ ∃ f : T.Hom G, ⇑f = fun _ => true := fun hf => by
    have : (fun _ => true : Fin 4 → Bool) ∈ ({φ | #{x | φ x = true} ≤ 2} : Set (Fin 4 → Bool)) :=
      h ▸ hf
    revert this
    decide
  refine h₂ ⟨⟨fun _ => true, fun {x y} hxy => ?_⟩, rfl⟩
  have hM : (fun z => decide (z = x ∨ z = y)) ∈
      ({φ | #{x | φ x = true} ≤ 2} : Set (Fin 4 → Bool)) :=
    (show ∀ x y : Fin 4, #{z | decide (z = x ∨ z = y) = true} ≤ 2 by decide) x y
  rw [h] at hM
  obtain ⟨f, hf⟩ := hM
  have := f.map_rel hxy
  simpa [hf] using this

/-- Item (1) on p. 142: if `T` has no loops and `M` is the set of graph homomorphisms from `T` to
`G`, then `Hom_M` coincides with `Hom(T, G)`. -/
theorem definition_9_24_hom {T : LoopGraph V} (hT : T.IsLoopless) (G : LoopGraph W) :
    morphismComplex {φ | ∃ f : T.Hom G, ⇑f = φ} = homCells T.Adj G.Adj :=
  have : Std.Irrefl T.Adj := ⟨hT⟩
  homCells_eq_morphismComplex.symm

/-- The hypothesis in item (1) on p. 142: for the loop graph `T = K₁°` and the graph `G` with two
vertices that have loops and are not adjacent, `Hom(T, G)` consists of two points, and `Hom_M`
contains also the segment between them. -/
theorem definition_9_24_hom_loop :
    ∃ G : LoopGraph Bool, (∀ η : HomCell LoopGraph.loop.Adj G.Adj, IsMin η) ∧
      (fun _ => ⟨{false, true}, by simp⟩) ∈
        morphismComplex {φ | ∃ f : LoopGraph.loop.Hom G, ⇑f = φ} := by
  refine ⟨⟨Eq, ⟨fun _ _ => Eq.symm⟩⟩, fun η => ?_, fun φ _ => ⟨⟨φ, fun _ => rfl⟩, rfl⟩⟩
  obtain ⟨w, hw⟩ := (η.1 ()).2
  refine ProductComplex.isMin_iff.2 ⟨fun _ => w, funext fun _ => Subtype.ext ?_⟩
  exact eq_singleton_iff_unique_mem.2 ⟨hw, fun u hu => η.2 () () trivial u hu w hw⟩

/-- **Definition 9.25** (p. 143). For directed graphs `T` and `G`, a map `φ` is a homomorphism if
`(φ × φ)(E(T)) ⊆ E(G)`. The analogue of `Hom(T, G)` is `Hom_M` for the set `M` of homomorphisms; if
`T` has no loops, its cells are the `η` with `η(x) × η(y) ⊆ E(G)` for every edge `(x, y)` of `T`. -/
theorem definition_9_25 (T : V → V → Prop) (G : W → W → Prop) :
    (∀ φ : V → W, (∃ f : T →r G, ⇑f = φ) ↔
      Prod.map φ φ '' {e | T e.1 e.2} ⊆ {e | G e.1 e.2}) ∧
    ((∀ x, ¬ T x x) → morphismComplex {φ | ∃ f : T →r G, ⇑f = φ} = homCells T G) := by
  refine ⟨fun φ => ⟨?_, fun h => ⟨⟨φ, fun {a b} hab => h ⟨(a, b), hab, rfl⟩⟩, rfl⟩⟩, fun hT => ?_⟩
  · rintro ⟨f, rfl⟩ _ ⟨e, he, rfl⟩
    exact f.map_rel he
  · have : Std.Irrefl T := ⟨hT⟩
    exact homCells_eq_morphismComplex.symm

/-- The remark after **Definition 9.25** (p. 143). Let `u(G)` be the undirected graph of a directed
graph `G`, given by the symmetric closure of `E(G)`. If `E(H)` is invariant under the change of the
edge orientations, then `Hom(G, H)` is `Hom(u(G), u(H))`, both for the complexes of morphisms and
for the complexes of Definition 9.23. -/
theorem definition_9_25_undirected (G : V → V → Prop) (H : W → W → Prop)
    (hH : ∀ x y, H x y → H y x) :
    morphismComplex {φ | ∃ f : G →r H, ⇑f = φ} =
      morphismComplex {φ | ∃ f : Relation.SymmGen G →r Relation.SymmGen H, ⇑f = φ} ∧
    homCells G H = homCells (Relation.SymmGen G) (Relation.SymmGen H) := by
  have : Std.Symm H := ⟨hH⟩
  have hu : Relation.SymmGen H = H := by
    funext x y
    exact propext ⟨fun h => h.elim id (hH _ _), Or.inl⟩
  rw [hu, homCells_symmGen]
  exact ⟨by rw [← vertices_homCells, ← vertices_homCells, homCells_symmGen], rfl⟩

/-- Items (3) and (5) on p. 143. For abstract simplicial complexes `Δ₁` and `Δ₂`, regarded as
hypergraphs, the two kinds of hypergraph homomorphisms agree: the image of every simplex is a
simplex if and only if it is contained in a simplex. The complex `Hom_M` of the set `M` of
simplicial maps consists of the products of simplices all of whose sections are simplicial maps. -/
theorem definition_9_25_simplicial [DecidableEq W] (Δ₁ : AbstractSimplicialComplex V)
    (Δ₂ : AbstractSimplicialComplex W) :
    ({φ | ∀ σ ∈ Δ₁, σ.image φ ∈ Δ₂} : Set (V → W)) = {φ | ∀ σ ∈ Δ₁, ∃ τ ∈ Δ₂, σ.image φ ⊆ τ} ∧
    ∀ η, η ∈ morphismComplex ({φ | ∀ σ ∈ Δ₁, σ.image φ ∈ Δ₂} : Set (V → W)) ↔
      ∀ φ : V → W, (∀ v, φ v ∈ (η v).1) → ∀ σ ∈ Δ₁, σ.image φ ∈ Δ₂ := by
  refine ⟨Set.ext fun φ => forall₂_congr fun σ hσ => ⟨fun h => ⟨_, h, Subset.rfl⟩, ?_⟩,
    fun _ => mem_morphismComplex⟩
  rintro ⟨τ, hτ, h⟩
  exact Δ₂.isRelLowerSet_faces.mem_of_le hτ h ((Δ₁.isRelLowerSet_faces hσ).1.image φ)

/-- Item (6) on p. 143, for posets `P` and `Q`: the complex `Hom_M` for the set `M` of the
order-preserving maps `P → Q` is the Hom complex of the relations `<` on `P` and `≤` on `Q`. -/
theorem definition_9_25_posets {P Q : Type*} [PartialOrder P] [PartialOrder Q] :
    morphismComplex ({φ | Monotone φ} : Set (P → Q)) =
      homCells (fun x y : P => x < y) (fun x y : Q => x ≤ y) := by
  have : Std.Irrefl fun x y : P => x < y := ⟨fun _ => lt_irrefl _⟩
  rw [homCells_eq_morphismComplex]
  congr 1
  ext φ
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, monotone_iff_forall_lt]
  exact ⟨fun h => ⟨⟨φ, fun {a b} hab => h hab⟩, rfl⟩, by rintro ⟨f, rfl⟩ a b h; exact f.map_rel h⟩

end Hom

/-! ### Section 9.2.5: discrete configuration spaces -/

section Configuration

variable {V W : Type*}

/-- **Definition 9.26** (p. 144), for a trisp `X`. The cells of `X^n` are the families `(σ_i)` of
(nondegenerate) simplices, and `DC_n(X)` consists of those for which the closed simplices `σ_i` and
`σ_j` are disjoint for `i ≠ j`. -/
theorem definition_9_26 (X : SSet) [IsTrisp X] (n : ℕ) (σ : Fin n → X.N) :
    σ ∈ configurationCells (Fin n) (nonDegenerateVertices X) ↔
      ∀ i j, i ≠ j → Disjoint (σ i).subcomplex (σ j).subcomplex :=
  forall₃_congr fun _ _ _ => disjoint_nonDegenerateVertices_iff

/-- **Definition 9.26** (p. 144), for an abstract simplicial complex `Δ`: `σ₁ × ⋯ × σ_n` is a cell
of `DC_n(Δ)` if and only if the `σ_i` are simplices of `Δ` with `σ_i ∩ σ_j = ∅` for `i ≠ j`. -/
theorem definition_9_26_abstract [DecidableEq W] (Δ : AbstractSimplicialComplex W) (n : ℕ)
    (σ : Fin n → NonemptyFinset W) :
    σ ∈ discreteConfiguration (Fin n) Δ.toPreAbstractSimplicialComplex ↔
      (∀ i, (σ i).1 ∈ Δ) ∧ ∀ i j, i ≠ j → (σ i).1 ∩ (σ j).1 = ∅ :=
  and_congr_right fun _ => forall₃_congr fun _ _ _ => disjoint_iff_inter_eq_empty

/-- **Display (9.2)** (p. 144). `DC_n(Δ) = Δ^n ∩ Hom(K_n, K_t)`, where `K_t` is the complete graph
on the vertices of `Δ`. The factors are indexed by the vertices of the first graph. -/
theorem display_9_2 (Δ : AbstractSimplicialComplex W) (n : ℕ) :
    discreteConfiguration (Fin n) Δ.toPreAbstractSimplicialComplex =
      power (Fin n) Δ.toPreAbstractSimplicialComplex ⊓
        homCells (LoopGraph.complete n).Adj (LoopGraph.ofSimple (⊤ : SimpleGraph W)).Adj :=
  discreteConfiguration_eq_inf _

/-- **Definition 9.27**, display (9.3) (p. 144). `Ω(Δ, T, G) = Δ^n ∩ Hom(T, G)`, where the factors
are indexed by the vertices of `T`: a product `∏ σ_i` of simplices of `Δ` is a cell if and only if
`(v, w) ∈ E(G)` whenever `(i, j) ∈ E(T)`, `v ∈ σ_i` and `w ∈ σ_j`. -/
theorem definition_9_27 (Δ : AbstractSimplicialComplex W) (T : LoopGraph V) (G : LoopGraph W) :
    omegaComplex Δ.toPreAbstractSimplicialComplex T.Adj G.Adj =
      power V Δ.toPreAbstractSimplicialComplex ⊓ homCells T.Adj G.Adj ∧
    ∀ σ, σ ∈ omegaComplex Δ.toPreAbstractSimplicialComplex T.Adj G.Adj ↔ (∀ i, (σ i).1 ∈ Δ) ∧
      ∀ i j, T.Adj i j → ∀ v ∈ (σ i).1, ∀ w ∈ (σ j).1, G.Adj v w :=
  ⟨rfl, fun _ => Iff.rfl⟩

/-- **Definition 9.27** (p. 144) for a trisp `X` and a graph `G` on its vertices, with the condition
on the vertices of the simplices. -/
theorem definition_9_27_trisp (X : SSet) [IsTrisp X] (T : LoopGraph V) (G : LoopGraph (X _⦋0⦌))
    (σ : V → X.N) : σ ∈ omegaCells (nonDegenerateVertices X) T.Adj G.Adj ↔
      ∀ i j, T.Adj i j → ∀ k l,
        G.Adj (vertexAt (σ i).simplex k) (vertexAt (σ j).simplex l) := by
  refine forall₃_congr fun i j _ => ⟨fun h k l => ?_, fun h v hv w hw => ?_⟩
  · exact h _ (mem_nonDegenerateVertices.2 ⟨k, rfl⟩) _ (mem_nonDegenerateVertices.2 ⟨l, rfl⟩)
  · obtain ⟨k, rfl⟩ := mem_nonDegenerateVertices.1 hv
    obtain ⟨l, rfl⟩ := mem_nonDegenerateVertices.1 hw
    exact h k l

/-- The special case before display (9.4) (p. 144): `Ω(Δ, K_n, K_t) = DC_n(Δ)`, where `K_t` is the
complete graph on the vertices of `Δ`, for trisps and for abstract simplicial complexes. -/
theorem definition_9_27_configuration (n : ℕ) :
    (∀ (X : SSet) [IsTrisp X], omegaCells (nonDegenerateVertices X) (LoopGraph.complete n).Adj
      (LoopGraph.ofSimple (⊤ : SimpleGraph (X _⦋0⦌))).Adj =
        configurationCells (Fin n) (nonDegenerateVertices X)) ∧
    ∀ Δ : AbstractSimplicialComplex W,
      omegaComplex Δ.toPreAbstractSimplicialComplex (LoopGraph.complete n).Adj
        (LoopGraph.ofSimple (⊤ : SimpleGraph W)).Adj =
          discreteConfiguration (Fin n) Δ.toPreAbstractSimplicialComplex :=
  ⟨fun _ _ => (configurationCells_eq_omegaCells _).symm,
    fun _ => (discreteConfiguration_eq_omegaComplex _).symm⟩

/-- **Display (9.4)** (p. 144). If `Δ` is the full simplex on the vertices of `G`, then
`Ω(Δ, T, G) = Hom(T, G)`. -/
theorem display_9_4 (T : LoopGraph V) (G : LoopGraph W) :
    omegaComplex (⊤ : AbstractSimplicialComplex W).toPreAbstractSimplicialComplex T.Adj G.Adj =
      homCells T.Adj G.Adj :=
  omegaComplex_top _ _

end Configuration

end CombinatorialAlgebraicTopology
