module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TopComb.HomPlus.Independence

/-!
# Chapter 20, Section 1: the complexes `Hom₊(T, G)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 20.1, pp. 349–353.

Graphs may have loops (`LoopGraph`), with vertex sets `V` and `W`. The simplices of the join
`J(T, G)` of copies of the simplex on `W`, indexed by `V`, are the nonempty finite sets of pairs
`(x, y)`, and also the functions `η` from `V` to the finite subsets of `W`, not all of whose values
are empty: `η x` is the set of the `y` such that `(x, y)` belongs to the simplex
(`JoinComplex.fibres`, `JoinComplex.fibresEquiv`). The complex `Hom₊(T, G)` is
`homPlus T.Adj G.Adj` as a simplicial complex on `V × W` and `homPlusCells T.Adj G.Adj` as a set of
functions. The independence complex of a graph is `indepComplex`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex
open TopComb TopComb.JoinComplex TopComb.ProductComplex

namespace CombinatorialAlgebraicTopology

variable {V W V' W' : Type*} {T : LoopGraph V} {G : LoopGraph W}

/-- **Definition 20.1** (p. 349). A simplex `σ = ∗ σ_x` of `J(T, G)`, given by the sets `σ_x`, is in
`Hom₊(T, G)` if and only if for every edge `(x, y)` of `T` such that `σ_x` and `σ_y` are not empty
the pair `(σ_x, σ_y)` is a complete bipartite subgraph of `G`. -/
theorem definition_20_1 {σ : V → Finset W} : σ ∈ homPlusCells T.Adj G.Adj ↔
    ∀ x y, T.Adj x y → (σ x).Nonempty → (σ y).Nonempty → ∀ u ∈ σ x, ∀ w ∈ σ y, G.Adj u w :=
  ⟨fun h x y hxy _ _ => h x y hxy, fun h x y hxy u hu w hw => h x y hxy ⟨u, hu⟩ ⟨w, hw⟩ u hu w hw⟩

/-- **Definition 20.1** (p. 349) for the simplices as sets of pairs: `σ` is a simplex of
`Hom₊(T, G)` if and only if it is not empty and `y` is adjacent to `y'` for all `(x, y)` and
`(x', y')` in `σ` with `x` adjacent to `x'`. In particular `(x, y)` is a vertex if and only if `y`
has a loop or `x` has no loop. -/
theorem definition_20_1_pairs {σ : Finset (V × W)} : σ ∈ homPlus T.Adj G.Adj ↔
    σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, T.Adj p.1 q.1 → G.Adj p.2 q.2 := mem_homPlus

/-- The text after **Definition 20.1** (p. 350): the simplices of `Hom₊(T, G)` are indexed by the
functions `η` from `V` to the subsets of `W`, not all empty, with the property in the definition;
the simplex of `η` has the vertices `(x, y)`, `y ∈ η x`, and thus the dimension `∑ |η x| - 1`, and
inclusions correspond to inclusions of the values. -/
theorem definition_20_1_indexing [Fintype V] :
    ∃ e : {η : V → Finset W // 0 < size η ∧ η ∈ homPlusCells T.Adj G.Adj} ≃o
      {σ : Finset (V × W) // σ ∈ homPlus T.Adj G.Adj}, ∀ η,
        (∀ x y, (x, y) ∈ (e η).1 ↔ y ∈ η.1 x) ∧ #(e η).1 = ∑ x, #(η.1 x) :=
  ⟨(faceIso _).symm, fun η => ⟨fun _ _ => mem_graph, card_graph η.1⟩⟩

/-- The text after **Definition 20.1** (p. 350): the cells of `Hom(T, G)` are the functions without
empty values among the functions `η` for `Hom₊(T, G)`. -/
theorem definition_20_1_hom {η : V → NonemptyFinset W} :
    η ∈ homCells T.Adj G.Adj ↔ (fun x => (η x).1) ∈ homPlusCells T.Adj G.Adj := Iff.rfl

/-- **Definition 20.2** (p. 350). The graph `G₊` has the vertices of `G` and one more vertex, the
apex `none`; the edges are those of `G` and all pairs that contain the apex. The apex has a loop. -/
theorem definition_20_2 : (∀ u w : W, G.cone.Adj (some u) (some w) ↔ G.Adj u w) ∧
    ∀ u : Option W, G.cone.Adj none u ∧ G.cone.Adj u none :=
  ⟨fun _ _ => Iff.rfl, fun u =>
    ⟨coneRel_none_left (s := G.Adj) u, coneRel_none_right (s := G.Adj) u⟩⟩

/-- **Definition 20.3** (p. 350). `Hom₊(T, G)` is the link in `Hom(T, G₊)` of the homomorphism that
maps all vertices to the apex. The vertex `(x, y)` corresponds to the vertex `(x, y)` of the link,
the direction in which the value at `x` moves from the apex to `y`. -/
theorem definition_20_3 [DecidableEq V] [DecidableEq W] :
    (homPlus T.Adj G.Adj).map (Prod.map id some) =
      (homCells T.Adj G.cone.Adj).link (constApex T.Adj G.Adj) := map_homPlus_eq_link

/-- The text after **Definition 20.3** (p. 350): the simplices of the link, that is, the cells `η`
of `Hom(T, G₊)` that contain the constant homomorphism to the apex `a` as a proper face, correspond
to the simplices of `Hom₊(T, G)` by `η ↦ (x ↦ η x ∖ {a})`. -/
theorem definition_20_3_bijection [Fintype V] [DecidableEq W] :
    ∃ e : {η : V → NonemptyFinset (Option W) //
        η ∈ homCells T.Adj G.cone.Adj ∧ vertexCell (constApex T.Adj G.Adj) < η} ≃o
      {η : V → Finset W // 0 < size η ∧ η ∈ homPlusCells T.Adj G.Adj},
      ∀ η x y, y ∈ (e η).1 x ↔ some y ∈ (η.1 x).1 :=
  ⟨homPlusLinkIso T.Adj G.Adj, fun _ _ _ => mem_eraseNone⟩

/-! ### Functoriality and the support map -/

/-- **Functoriality in the second argument** (p. 350). A homomorphism `f : G → G'` induces a
simplicial map `Hom₊(T, G) → Hom₊(T, G')`, which is `(x, y) ↦ (x, f y)` on the vertices. -/
theorem homPlus_covariant [DecidableEq V] [DecidableEq W'] {G' : LoopGraph W'}
    (f : G.Adj →r G'.Adj) :
    ∃ F : (homPlus T.Adj G.Adj).SimplicialMap (homPlus T.Adj G'.Adj), ∀ x y, F (x, y) = (x, f y) :=
  ⟨homPlusMap T.Adj f, fun _ _ => rfl⟩

/-- **Functoriality in the first argument** (pp. 350–351). A homomorphism `f : T → T'` induces the
map `η ↦ η ∘ f` from the functions for `Hom₊(T', G)` to those for `Hom₊(T, G)`; it preserves
inclusions. If `f` is surjective on the vertices, it maps simplices to simplices, since then `η ∘ f`
has a nonempty value if `η` has one. -/
theorem homPlus_contravariant [Fintype V] [Fintype V'] {T' : LoopGraph V'}
    (f : T.Adj →r T'.Adj) :
    ∃ F : homPlusCells T'.Adj G.Adj →o homPlusCells T.Adj G.Adj, (∀ η x, (F η).1 x = η.1 (f x)) ∧
      (Function.Surjective f → ∀ η, 0 < size η.1 → 0 < size (F η).1) :=
  ⟨homPlusComapCells f G.Adj, fun _ _ => rfl, fun hf η h => size_homPlusComapCells_pos f hf η h⟩

/-- **The support map** (pp. 352–353): the map `(x, y) ↦ x` is a simplicial map from `Hom₊(T, G)` to
the simplex on `V`; the image of the simplex of `η` is the support of `η`, the set of the `x` with
`η x ≠ ∅`. -/
theorem support_map [Fintype V] [DecidableEq V] :
    ∃ F : (homPlus T.Adj G.Adj).SimplicialMap (⊤ : PreAbstractSimplicialComplex V),
      (∀ x y, F (x, y) = x) ∧ ∀ σ x, x ∈ σ.image F ↔ (fibres σ x).Nonempty :=
  ⟨suppMap T.Adj G.Adj, fun _ _ => rfl, fun σ _ => by
    rw [image_suppMap (r := T.Adj) (s := G.Adj) σ, mem_supp]⟩

/-- The support map (p. 353) is the map induced by the homomorphism from `G` to the graph `K₁°` with
one vertex and a loop: the complex `Hom₊(T, K₁°)` is the simplex on `V`. -/
theorem support_map_loop [DecidableEq V] : homPlus T.Adj LoopGraph.loop.Adj = ⊤ ∧
    ∀ p : V × W, suppMap T.Adj G.Adj p =
      (homPlusMap T.Adj (default : G.Adj →r LoopGraph.loop.Adj) p).1 :=
  ⟨homPlus_loopRel, fun _ => rfl⟩

/-! ### Independence complexes -/

/-- **Definition 20.4** (p. 351). The strong complement of `G` has the same vertices, and `(u, w)`
is an edge if and only if it is not an edge of `G`; in particular a vertex has a loop in the strong
complement if and only if it has no loop in `G`. -/
theorem definition_20_4 (u w : W) : G.strongCompl.Adj u w ↔ ¬ G.Adj u w := Iff.rfl

/-- **Proposition 20.5** (p. 351). `Hom₊(T, G)` is the independence complex of `T × ∁G`. The two
complexes have the same vertices `(x, y)` and the same simplices. -/
theorem proposition_20_5 (T : LoopGraph V) (G : LoopGraph W) :
    homPlus T.Adj G.Adj = indepComplex (T.prod G.strongCompl).Adj :=
  homPlus_eq_indepComplex_prod T G

/-- The formula before **Corollary 20.6** (p. 352): the independence complex of a disjoint union of
two graphs is the join of the independence complexes. -/
theorem indepComplex_disjoint_union (T : LoopGraph V) (T' : LoopGraph V') :
    indepComplex (Sum.LiftRel T.Adj T'.Adj) = (indepComplex T.Adj).join (indepComplex T'.Adj) :=
  indepComplex_sum T.Adj T'.Adj

/-- **Corollary 20.6** (p. 352). `Hom₊(T, K_n)` is the `n`-fold join of the independence complex of
`T`, where the vertex `(x, i)` corresponds to the vertex `x` in the `i`-th copy. -/
theorem corollary_20_6 [DecidableEq V] (T : LoopGraph V) (n : ℕ) :
    (homPlus T.Adj (⊤ : SimpleGraph (Fin n)).Adj).map (swapSigma V (Fin n)) =
      iJoinPre fun _ : Fin n => indepComplex T.Adj := map_homPlus_ne T.Adj

/-- **Proposition 20.7** (p. 352). Let `G` be a finite nonempty graph without loops. If the
independence complex of `T` has the dimension `d`, then the dimension of `Hom₊(T, G)` is
`|V(G)| (d + 1) - 1`. -/
theorem proposition_20_7 [Fintype W] [Nonempty W] (hG : ∀ w, ¬ G.Adj w w) {d : ℕ}
    (hd : (indepComplex T.Adj).dimension = d) :
    (homPlus T.Adj G.Adj).dimension = ((Fintype.card W * (d + 1) - 1 : ℕ) : WithBot ℕ∞) :=
  have : Std.Irrefl G.Adj := ⟨hG⟩
  dimension_homPlus hd

/-- **Proposition 20.7** (p. 352), the remaining cases: if the independence complex of `T` or the
graph `G` is empty, then `Hom₊(T, G)` is empty. -/
theorem proposition_20_7_empty (hG : ∀ w, ¬ G.Adj w w) (h : indepComplex T.Adj = ⊥ ∨ IsEmpty W) :
    homPlus T.Adj G.Adj = ⊥ := by
  have : Std.Irrefl G.Adj := ⟨hG⟩
  rcases h with h | h
  · exact homPlus_eq_bot h
  · exact homPlus_of_isEmpty

/-- The independence complex of the cycle with `2 r + 3` vertices has the dimension `r`. -/
theorem dimension_indepComplex_cycle (r : ℕ) :
    (indepComplex (SimpleGraph.cycleGraph (2 * r + 3)).Adj).dimension = r := by
  have hadj : ∀ {u v : Fin (2 * r + 3)}, (SimpleGraph.cycleGraph (2 * r + 3)).Adj u v ↔
      u - v = 1 ∨ v - u = 1 := SimpleGraph.cycleGraph_adj
  refine le_antisymm (dimension_le_iff.2 fun σ hσ => ?_) ?_
  · have h₁ : Disjoint σ (σ.map (addRightEmbedding 1)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx'
      exact hσ.2 _ hx y hy (hadj.2 (Or.inl (by simp)))
    have h₂ := card_le_univ (σ.disjUnion _ h₁)
    rw [card_disjUnion, card_map, Fintype.card_fin] at h₂
    exact_mod_cast (show #σ - 1 ≤ r by omega)
  · let f : Fin (r + 1) ↪ Fin (2 * r + 3) := ⟨fun i => ⟨2 * i, by omega⟩, fun i j h => by
      have := congrArg Fin.val h
      dsimp only at this
      omega⟩
    have hσ : univ.map f ∈ indepComplex (SimpleGraph.cycleGraph (2 * r + 3)).Adj := by
      refine ⟨univ_nonempty.map, fun x hx y hy h => ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hy
      have hi := i.2
      have hj := j.2
      have key : ∀ i j : Fin (r + 1), f i - f j ≠ 1 := by
        intro i j h
        have h' : f i = 1 + f j := sub_eq_iff_eq_add.1 h
        have h₂ := congrArg Fin.val h'
        have h₃ : (1 + f j).val = 1 + 2 * j.val := by
          rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt]
          · rfl
          · change 1 + 2 * j.val < _
            omega
        rw [h₃] at h₂
        change 2 * i.val = _ at h₂
        omega
      exact (hadj.1 h).elim (key i j) (key j i)
    have h := le_dimension hσ
    rwa [card_map, card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h

/-- The example after **Proposition 20.7** (p. 352): `dim Hom₊(C_{2r+1}, K_n) = n r - 1` for `r ≥ 1`
and `n ≥ 1`. -/
theorem proposition_20_7_example {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (homPlus (SimpleGraph.cycleGraph (2 * r + 1)).Adj (⊤ : SimpleGraph (Fin n)).Adj).dimension =
      ((n * r - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Std.Irrefl (⊤ : SimpleGraph (Fin n)).Adj := ⟨fun _ h => h.ne rfl⟩
  have h := dimension_homPlus (s := (⊤ : SimpleGraph (Fin n)).Adj) (dimension_indepComplex_cycle r)
  rwa [Fintype.card_fin] at h

end CombinatorialAlgebraicTopology
