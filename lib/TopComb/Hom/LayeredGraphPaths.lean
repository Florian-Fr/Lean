module

public import TopComb.Hom.LayeredGraph

/-!
# Winding directions, and an edge that joins two components

Let `G'` be the graph with four layers of three vertices, and `G` the graph with the additional edge
between `(0, 0)` and `(3, 0)` (`HomComplex.layeredGraph`, `HomComplex.layeredGraphEdge`). This file
contains more details on the complexes of these graphs.

* `HomComplex.not_joined_pentagonTriangle`: the two circles of `Hom(C₅, K₃)` belong to different
  components.
* `HomComplex.not_joined_layeredWalk`, `HomComplex.joined_layeredWalk`: two homomorphisms from the
  pentagon to `G'` that are not joined in `Hom(C₅, G')`, since their compositions with the map
  `G' → K₃`, `(i, c) ↦ c`, belong to different circles, but are joined in `Hom(C₅, G)` by a path
  with two edges through a homomorphism that uses the additional edge.
* `HomComplex.nonempty_homotopyEquiv_edge_layeredGraph`: the complex `Hom(K₂, G')` is homotopy
  equivalent to a circle.
* `HomComplex.mem_bipCells_layeredGraphEdge_iff`: the cells of `Hom(K₂, G)` that contain the vertex
  given by the additional edge are the faces of two simplices with five vertices and two squares.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 3,
  pp. 342–345.
-/

@[expose] public section

open SimpleGraph
open scoped ContinuousMap

namespace TopComb.HomComplex

/-! ### Winding directions -/

/-- The homomorphism `pentagonTriangle ε n` from the pentagon to the triangle. -/
def pentagonTriangleHomAt (ε : Bool) (n : ZMod 15) :
    (cycleGraph 5).Adj →r (⊤ : SimpleGraph (Fin 3)).Adj :=
  ⟨pentagonTriangle ε n, by revert ε n; decide +kernel⟩

private theorem pentagonTrianglePath_intCast (ε : Bool) (n : ℤ) :
    pentagonTrianglePath ε n = HomSp.ofRelHom (pentagonTriangleHomAt ε n) := by
  refine HomSp.eq_ofRelHom fun v w hw => ?_
  rw [pt_pentagonTrianglePath, pentagonTrianglePt, intInterpolate, Int.fract_intCast,
    Int.floor_intCast] at hw
  by_contra hne
  refine hw ?_
  rw [zero_mul, add_zero, sub_zero, one_mul]
  exact ite_eq_right fun h => hne h.symm

/-- **The two circles of `Hom(C₅, K₃)` belong to different components.** -/
theorem not_joined_pentagonTriangle (n m : ZMod 15) :
    ¬ Joined (HomSp.ofRelHom (pentagonTriangleHomAt true n))
      (HomSp.ofRelHom (pentagonTriangleHomAt false m)) := fun h => by
  have hmap (ε : Bool) (x : AddCircle (15 : ℝ)) : pentagonTriangleHomeomorph
      (ε, AddCircle.homeomorphCircle (T := 15) (by norm_num) x) = pentagonTriangleMap (ε, x) := by
    change pentagonTriangleMap (ε, (AddCircle.homeomorphCircle (T := 15) (by norm_num)).symm
      (AddCircle.homeomorphCircle (T := 15) (by norm_num) x)) = _
    rw [Homeomorph.symm_apply_apply]
  have key (ε : Bool) (n : ZMod 15) : ∃ z, HomSp.ofRelHom (pentagonTriangleHomAt ε n) =
      pentagonTriangleHomeomorph (ε, z) := by
    refine ⟨AddCircle.homeomorphCircle (T := 15) (by norm_num) (((n.val : ℤ) : ℝ)), ?_⟩
    rw [hmap]
    change _ = pentagonTrianglePath ε ((n.val : ℤ) : ℝ)
    rw [pentagonTrianglePath_intCast]
    congr
    simp
  obtain ⟨z, hz⟩ := key true n
  obtain ⟨z', hz'⟩ := key false m
  rw [hz, hz'] at h
  have h := h.map (continuous_fst.comp pentagonTriangleHomeomorph.symm.continuous)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h
  obtain ⟨γ⟩ := h
  have := (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  exact Bool.false_ne_true this.symm

/-! ### Two homomorphisms that are joined through the additional edge -/

/-- The map `(i, c) ↦ c` from `G'` to the triangle. -/
def layeredColor : layeredGraph.Adj →r (⊤ : SimpleGraph (Fin 3)).Adj := ⟨Prod.snd, fun h => h.1⟩

/-- The inclusion of `G'` in `G`. -/
def layeredIncl : layeredGraph.Adj →r layeredGraphEdge.Adj := ⟨id, fun h => Or.inl h⟩

/-- The closed walk `(c₁, c₂, d₁, c₃, b₂)` in `G'`, where `a`, `b`, `c`, `d` denote the layers. -/
def layeredWalkFst : (cycleGraph 5).Adj →r layeredGraph.Adj :=
  ⟨![(2, 0), (2, 1), (3, 0), (2, 2), (1, 1)], by decide +kernel⟩

/-- The closed walk `(c₁, c₂, b₃, a₁, b₂)` in `G'`. -/
def layeredWalkSnd : (cycleGraph 5).Adj →r layeredGraph.Adj :=
  ⟨![(2, 0), (2, 1), (1, 2), (0, 0), (1, 1)], by decide +kernel⟩

/-- The closed walk `(c₁, c₂, d₁, a₁, b₂)` in `G`, which uses the edge between `d₁` and `a₁`. -/
def layeredWalkMid : (cycleGraph 5).Adj →r layeredGraphEdge.Adj :=
  ⟨![(2, 0), (2, 1), (3, 0), (0, 0), (1, 1)], by decide +kernel⟩

/-- **Different winding directions.** The two closed walks are not joined in `Hom(C₅, G')`. -/
theorem not_joined_layeredWalk :
    ¬ Joined (HomSp.ofRelHom layeredWalkFst) (HomSp.ofRelHom layeredWalkSnd) := fun h => by
  have h := h.map (HomSp.map layeredColor).continuous
  have key (f : (cycleGraph 5).Adj →r layeredGraph.Adj) :
      HomSp.map layeredColor (HomSp.ofRelHom f) = HomSp.ofRelHom (layeredColor.comp f) := by
    refine HomSp.eq_ofRelHom fun v w hw => ?_
    obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show HomK.push layeredColor _ w ≠ 0 from hw)
    rw [← (Finset.mem_filter.mp hu).2]
    exact congrArg layeredColor (HomSp.pt_ofRelHom_ne_zero.mp hu')
  rw [key, key] at h
  obtain ⟨n, hn⟩ : ∃ n, ∀ v, layeredColor.comp layeredWalkFst v = pentagonTriangle false n v := by
    decide +kernel
  have h₁ : layeredColor.comp layeredWalkFst = pentagonTriangleHomAt false n := RelHom.ext hn
  have h₂ : layeredColor.comp layeredWalkSnd = pentagonTriangleHomAt true 0 :=
    RelHom.ext (by decide +kernel)
  rw [h₁, h₂] at h
  exact not_joined_pentagonTriangle 0 n h.symm

/-- **A path through the additional edge.** The two closed walks are joined in `Hom(C₅, G)` to the
walk `layeredWalkMid`, which differs from each of them in one vertex only. -/
theorem joined_layeredWalk :
    Joined (HomSp.ofRelHom (layeredIncl.comp layeredWalkFst)) (HomSp.ofRelHom layeredWalkMid) ∧
      Joined (HomSp.ofRelHom layeredWalkMid)
        (HomSp.ofRelHom (layeredIncl.comp layeredWalkSnd)) :=
  ⟨HomSp.joined_ofRelHom_of_eq_off 3 (by decide +kernel),
    HomSp.joined_ofRelHom_of_eq_off 2 (by decide +kernel)⟩

/-! ### Cells of the complexes of bipartite subgraphs -/

/-- The complex `Hom(K₂, G')` is homotopy equivalent to a circle. -/
theorem nonempty_homotopyEquiv_edge_layeredGraph :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraph.Adj ≃ₕ Circle) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_layeredGraph (⊤ : SimpleGraph (Fin 2)).Adj
  exact ⟨e.symm.trans (((HomSp.completeHomeomorph (Fin 2) (Fin 3)).trans
    (DeletedProduct.sphereHomeomorph 1)).trans
      TauCeti.EuclideanSpace.sphereHomeomorphCircle).toHomotopyEquiv⟩

/-- The four simplices of the description of the cells at the vertex of the additional edge. -/
private def IsEdgeFace (A B : Finset (Fin 4 × Fin 3)) : Prop :=
  (A ⊆ {(0, 0)} ∧ B ⊆ {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)}) ∨
    (A ⊆ {(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} ∧ B ⊆ {(3, 0)}) ∨
    (A ⊆ {(0, 0), (2, 2)} ∧ B ⊆ {(1, 1), (3, 0)}) ∨
    (A ⊆ {(0, 0), (2, 1)} ∧ B ⊆ {(1, 2), (3, 0)})

private instance (A B : Finset (Fin 4 × Fin 3)) : Decidable (IsEdgeFace A B) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All elements of `A` are adjacent to all elements of `B`. -/
private def IsBipartiteCell (A B : Finset (Fin 4 × Fin 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, layeredGraphEdge.Adj a b

private instance (A B : Finset (Fin 4 × Fin 3)) : Decidable (IsBipartiteCell A B) :=
  inferInstanceAs (Decidable (∀ a ∈ A, ∀ b ∈ B, _))

private theorem mem_bipCells_aux :
    ∀ A ∈ ({(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Finset (Fin 4 × Fin 3)).powerset,
    ∀ B ∈ ({(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)} : Finset (Fin 4 × Fin 3)).powerset,
      (0, 0) ∈ A → (3, 0) ∈ B → (IsBipartiteCell A B ↔ IsEdgeFace A B) := by
  decide +kernel

/-- **The cells at the vertex given by the additional edge.** Let `A` and `B` be sets of vertices of
`G` with `a₁ = (0, 0) ∈ A` and `d₁ = (3, 0) ∈ B`. Then `(A, B)` is a cell of the complex of complete
bipartite subgraphs of `G` if and only if it is a face of one of the four cells
`({a₁}, {a₂, a₃, b₂, b₃, d₁})`, `({a₁, c₂, c₃, d₂, d₃}, {d₁})`, `({a₁, c₃}, {b₂, d₁})` and
`({a₁, c₂}, {b₃, d₁})`. -/
theorem mem_bipCells_layeredGraphEdge_iff
    {p : NonemptyFinset (Fin 4 × Fin 3) ×
      NonemptyFinset (Fin 4 × Fin 3)}
    (h₁ : (0, 0) ∈ p.1.1) (h₂ : (3, 0) ∈ p.2.1) :
    p ∈ bipCells layeredGraphEdge.Adj ↔
      (p.1.1 ⊆ {(0, 0)} ∧ p.2.1 ⊆ {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} ∧ p.2.1 ⊆ {(3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 2)} ∧ p.2.1 ⊆ {(1, 1), (3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 1)} ∧ p.2.1 ⊆ {(1, 2), (3, 0)}) := by
  have hN : ∀ a, layeredGraphEdge.Adj a (3, 0) →
      a ∈ ({(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Finset (Fin 4 × Fin 3)) := by
    decide +kernel
  have hN' : ∀ b, layeredGraphEdge.Adj (0, 0) b →
      b ∈ ({(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)} : Finset (Fin 4 × Fin 3)) := by
    decide +kernel
  constructor
  · intro hp
    exact (mem_bipCells_aux _ (Finset.mem_powerset.mpr fun a ha => hN a (hp a ha _ h₂)) _
      (Finset.mem_powerset.mpr fun b hb => hN' b (hp _ h₁ b hb)) h₁ h₂).mp hp
  · intro h
    have hsub : p.1.1 ⊆ ({(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Finset (Fin 4 × Fin 3)) ∧
        p.2.1 ⊆ ({(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)} : Finset (Fin 4 × Fin 3)) := by
      rcases h with h | h | h | h
      · exact ⟨h.1.trans (by decide), h.2⟩
      · exact ⟨h.1, h.2.trans (by decide)⟩
      · exact ⟨h.1.trans (by decide), h.2.trans (by decide)⟩
      · exact ⟨h.1.trans (by decide), h.2.trans (by decide)⟩
    exact (mem_bipCells_aux _ (Finset.mem_powerset.mpr hsub.1) _
      (Finset.mem_powerset.mpr hsub.2) h₁ h₂).mpr h

end TopComb.HomComplex
