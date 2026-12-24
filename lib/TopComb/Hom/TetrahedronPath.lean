module

public import TopComb.Hom.FoldSpace
public import TopComb.Hom.PentagonConnected
public import TopComb.Nerve.DominatedVertices
public import TopComb.Nerve.FacetWedge

/-!
# The complete graph on four vertices with an attached path

Let `G_l` arise from the complete graph `K₄` by attaching a path of length `l + 1` with its
endpoints to two different vertices of `K₄` (`HomComplex.tetrahedronPath l`). For `l ≥ 4`:

* The chromatic number is `4` (`HomComplex.chromaticNumber_tetrahedronPath`).
* `Hom(K₂, G_l) ≃ S² ∨ S¹ ∨ S¹` (`HomComplex.nonempty_homotopyEquiv_edge_tetrahedronPath`), and the
  homology test with `K₂` gives the bound `3`
  (`HomComplex.homologyTestBound_edge_tetrahedronPath`).
* `Hom(K₃, G_l) ≅ Hom(K₃, K₄)` (`HomComplex.triangleTetrahedronPathHomeomorph`).
* `Hom(C₅, G_l) ≅ Hom(C₅, G')`, where `G'` arises from `K₄` by attaching one edge to each of the
  two vertices (`HomComplex.pentagonTetrahedronPathHomeomorph`), and `Hom(C₅, G') ≃ Hom(C₅, K₄)`,
  since `G'` folds to `K₄`.
* The spaces `Hom(K₃, G_l)` and `Hom(C₅, G_l)` are path-connected, and the homology tests with `K₃`
  and `C₅` give the bound `4` (`HomComplex.homologyTestBound_triangle_tetrahedronPath`,
  `HomComplex.homologyTestBound_pentagon_tetrahedronPath`).

The vertices are the numbers `0, …, l + 3`. The path is `0, 1, …, l + 1`, and the vertices of `K₄`
are `0`, `l + 1`, `l + 2` and `l + 3`. For `Hom(K₂, G_l)` the neighbourhood complex is used: without
the triangle of the neighbours of `l + 3` and the two edges of the neighbours of `1` and `2` it is
contractible, since the vertices `2, …, l - 1` can be removed one after the other, and a cone with
apex `l + 3` remains.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 2,
  pp. 341–342.
-/

@[expose] public section

open SimpleGraph CategoryTheory CategoryTheory.Limits TauCeti
open scoped ContinuousMap

namespace TopComb.HomComplex

/-! ### The graph -/

/-- **The graph `K₄` with an attached path of length `l + 1`.** The vertices of `K₄` are `0`,
`l + 1`, `l + 2`, `l + 3`, and the path is `0, 1, …, l + 1`. -/
def tetrahedronPath (l : ℕ) : SimpleGraph (Fin (l + 4)) where
  Adj i j := ((i.val = 0 ∨ l + 1 ≤ i.val) ∧ (j.val = 0 ∨ l + 1 ≤ j.val) ∧ i.val ≠ j.val) ∨
    (j.val = i.val + 1 ∧ j.val ≤ l + 1) ∨ (i.val = j.val + 1 ∧ i.val ≤ l + 1)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

variable {l : ℕ}

theorem tetrahedronPath_adj {i j : Fin (l + 4)} : (tetrahedronPath l).Adj i j ↔
    ((i.val = 0 ∨ l + 1 ≤ i.val) ∧ (j.val = 0 ∨ l + 1 ≤ j.val) ∧ i.val ≠ j.val) ∨
    (j.val = i.val + 1 ∧ j.val ≤ l + 1) ∨ (i.val = j.val + 1 ∧ i.val ≤ l + 1) := Iff.rfl

/-- The vertices of `K₄`. -/
def tetrahedronVertex (l : ℕ) (i : Fin 4) : Fin (l + 4) :=
  ⟨if i.val = 0 then 0 else l + i.val, by have := i.isLt; split_ifs <;> omega⟩

theorem tetrahedronVertex_injective (l : ℕ) : Function.Injective (tetrahedronVertex l) :=
  fun i j h => by
    have h := Fin.mk.inj h
    refine Fin.ext ?_
    split_ifs at h <;> omega

/-- The inclusion of `K₄` in the graph with the attached path. -/
def tetrahedronHom (l : ℕ) : (⊤ : SimpleGraph (Fin 4)).Adj →r (tetrahedronPath l).Adj :=
  ⟨tetrahedronVertex l, fun {i j} h => by
    have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
    rw [tetrahedronPath_adj]
    simp only [tetrahedronVertex]
    split_ifs <;> omega⟩

/-- **The chromatic number of `K₄` with an attached path is `4`.** -/
theorem chromaticNumber_tetrahedronPath (hl : 1 ≤ l) :
    (tetrahedronPath l).chromaticNumber = 4 := by
  refine le_antisymm (Colorable.chromaticNumber_le (n := 4) ⟨Coloring.mk
    (fun i => if i.val = 0 then 0 else if i.val = l + 1 then 1 else if i.val = l + 2 then 2
      else if i.val = l + 3 then 3 else if i.val % 2 = 0 then 2 else 3) fun {i j} h => ?_⟩) ?_
  · rw [tetrahedronPath_adj] at h
    have := i.isLt
    have := j.isLt
    split_ifs <;> first | decide | (exfalso; omega)
  · have := chromaticNumber_mono_of_hom (G := (⊤ : SimpleGraph (Fin 4)))
      (G' := tetrahedronPath l) (tetrahedronHom l)
    rwa [chromaticNumber_top, Fintype.card_fin] at this

/-! ### Homomorphisms from a triangle -/

/-- For `l ≥ 3` the vertices of a triangle are vertices of `K₄`. -/
theorem mem_range_of_triangle (hl : 3 ≤ l) {x y z : Fin (l + 4)}
    (h₁ : (tetrahedronPath l).Adj x y) (h₂ : (tetrahedronPath l).Adj y z)
    (h₃ : (tetrahedronPath l).Adj z x) : ∃ i, tetrahedronVertex l i = x := by
  rw [tetrahedronPath_adj] at h₁ h₂ h₃
  have hx : x.val = 0 ∨ l + 1 ≤ x.val := by omega
  have := x.isLt
  rcases hx with hx | hx
  · exact ⟨0, Fin.ext hx.symm⟩
  · refine ⟨⟨x.val - l, by omega⟩, Fin.ext ?_⟩
    simp only [tetrahedronVertex]
    split_ifs <;> omega

/-- **`Hom(K₃, G_l) ≅ Hom(K₃, K₄)`** for `l ≥ 3`. -/
noncomputable def triangleTetrahedronPathHomeomorph (hl : 3 ≤ l) :
    HomSp (⊤ : SimpleGraph (Fin 3)).Adj (⊤ : SimpleGraph (Fin 4)).Adj ≃ₜ
      HomSp (⊤ : SimpleGraph (Fin 3)).Adj (tetrahedronPath l).Adj :=
  HomSp.mapHomeomorph (tetrahedronHom l) (tetrahedronVertex_injective l) fun φ => by
    have h (v : Fin 3) : ∃ i, tetrahedronVertex l i = φ v := by
      have key : ∀ v : Fin 3, ∃ u w, v ≠ u ∧ u ≠ w ∧ w ≠ v := by decide
      obtain ⟨u, w, h₁, h₂, h₃⟩ := key v
      exact mem_range_of_triangle hl (φ.map_rel h₁) (φ.map_rel h₂) (φ.map_rel h₃)
    choose ψ hψ using h
    exact ⟨⟨ψ, fun {u v} huv he => (φ.map_rel huv).ne ((hψ u).symm.trans
      ((congrArg _ he).trans (hψ v)))⟩, hψ⟩

/-- The homology test with `K₃` gives the bound `4` for `K₄` with an attached path. -/
theorem homologyTestBound_triangle_tetrahedronPath (hl : 3 ≤ l) :
    homologyTestBound (⊤ : SimpleGraph (Fin 3)) (tetrahedronPath l) = 4 :=
  (homologyTestBound_congr (triangleTetrahedronPathHomeomorph hl).toHomotopyEquiv).symm.trans
    (homologyTestBound_complete (m := 1) (n := 4) (by decide))

/-- The space `Hom(K₃, G_l)` is path-connected. -/
theorem pathConnectedSpace_triangle_tetrahedronPath (hl : 3 ≤ l) :
    PathConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 3)).Adj (tetrahedronPath l).Adj) := by
  have : PathConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 3)).Adj (⊤ : SimpleGraph (Fin 4)).Adj) :=
    (HomSp.connGE_complete (V := Fin 3) (W := Fin 4) (by simp)).pathConnectedSpace (by simp)
  exact (triangleTetrahedronPathHomeomorph hl).surjective.pathConnectedSpace
    (triangleTetrahedronPathHomeomorph hl).continuous

/-! ### Homomorphisms from the pentagon -/

/-- The graph that arises from `K₄` by attaching one edge to the vertex `0` and one edge to the
vertex `1`. The other endpoints of these edges are `4` and `5`. -/
def tetrahedronTwoEdges : SimpleGraph (Fin 6) where
  Adj i j := (i.val < 4 ∧ j.val < 4 ∧ i ≠ j) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel tetrahedronTwoEdges.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val < 4 ∧ j.val < 4 ∧ i ≠ j) ∨ (i = 0 ∧ j = 4) ∨
    (i = 4 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)))

/-- `G'` folds to `K₄`. For every finite graph, or relation, `r` the spaces `Hom(r, K₄)` and
`Hom(r, G')` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_tetrahedronTwoEdges {V : Type} [Finite V] (r : V → V → Prop) :
    Nonempty (HomSp r (⊤ : SimpleGraph (Fin 4)).Adj ≃ₕ HomSp r tetrahedronTwoEdges.Adj) := by
  let i : (⊤ : SimpleGraph (Fin 4)).Adj →r tetrahedronTwoEdges.Adj :=
    ⟨Fin.castLE (by decide), by decide +kernel⟩
  let f : tetrahedronTwoEdges.Adj →r (⊤ : SimpleGraph (Fin 4)).Adj :=
    ⟨![0, 1, 2, 3, 2, 2], by decide +kernel⟩
  exact HomSp.nonempty_homotopyEquiv_of_foldRetraction r (i := i) (f := f)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The vertices `0`, `l + 1`, `l + 2`, `l + 3`, `1`, `l` of the graph with the attached path. -/
def tetrahedronTwoEdgesVertex (l : ℕ) (i : Fin 6) : Fin (l + 4) :=
  ⟨if i.val = 0 then 0 else if i.val = 4 then 1 else if i.val = 5 then l else l + i.val, by
    have := i.isLt; split_ifs <;> omega⟩

private theorem tetrahedronTwoEdgesVertex_val (l : ℕ) (i : Fin 6) :
    (i.val = 0 ∧ (tetrahedronTwoEdgesVertex l i).val = 0) ∨
      (i.val = 4 ∧ (tetrahedronTwoEdgesVertex l i).val = 1) ∨
      (i.val = 5 ∧ (tetrahedronTwoEdgesVertex l i).val = l) ∨
      (1 ≤ i.val ∧ i.val ≤ 3 ∧ (tetrahedronTwoEdgesVertex l i).val = l + i.val) := by
  have := i.isLt
  simp only [tetrahedronTwoEdgesVertex]
  split_ifs <;> omega

theorem tetrahedronTwoEdgesVertex_injective (hl : 2 ≤ l) :
    Function.Injective (tetrahedronTwoEdgesVertex l) := fun i j h => by
  have h := Fin.mk.inj h
  have := i.isLt
  have := j.isLt
  refine Fin.ext ?_
  split_ifs at h <;> omega

/-- For `l ≥ 3` the graph `G'` is an induced subgraph of `G_l`. -/
theorem tetrahedronTwoEdges_adj_iff (hl : 3 ≤ l) {i j : Fin 6} : tetrahedronTwoEdges.Adj i j ↔
    (tetrahedronPath l).Adj (tetrahedronTwoEdgesVertex l i) (tetrahedronTwoEdgesVertex l j) := by
  rw [tetrahedronPath_adj]
  change (_ ∨ _) ↔ _
  have hi := tetrahedronTwoEdgesVertex_val l i
  have hj := tetrahedronTwoEdgesVertex_val l j
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  simp only [Fin.ext_iff, ne_eq, Fin.val_zero, Fin.val_one, h4, h5]
  omega

/-- For `l ≥ 4` a closed walk of length `5` does not reach the vertices `2, …, l - 1`. -/
theorem mem_range_of_pentagon (hl : 4 ≤ l) {a b c d e : Fin (l + 4)}
    (h₀ : (tetrahedronPath l).Adj a b) (h₁ : (tetrahedronPath l).Adj b c)
    (h₂ : (tetrahedronPath l).Adj c d) (h₃ : (tetrahedronPath l).Adj d e)
    (h₄ : (tetrahedronPath l).Adj e a) : ∃ i, tetrahedronTwoEdgesVertex l i = a := by
  rw [tetrahedronPath_adj] at h₀ h₁ h₂ h₃ h₄
  have ha : ¬ (2 ≤ a.val ∧ a.val + 1 ≤ l) := fun ha => by
    have hb : b.val = a.val + 1 ∨ b.val + 1 = a.val := by omega
    have he : e.val = a.val + 1 ∨ e.val + 1 = a.val := by omega
    have hc : c.val = b.val + 1 ∨ c.val + 1 = b.val := by omega
    have hd : d.val = e.val + 1 ∨ d.val + 1 = e.val := by omega
    clear h₀ h₁ h₃ h₄
    omega
  have := a.isLt
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = l ∨ l + 1 ≤ a.val := by omega
  rcases h with h | h | h | h
  · exact ⟨0, Fin.ext h.symm⟩
  · exact ⟨4, Fin.ext h.symm⟩
  · exact ⟨5, Fin.ext h.symm⟩
  · refine ⟨⟨a.val - l, by omega⟩, Fin.ext ?_⟩
    simp only [tetrahedronTwoEdgesVertex]
    split_ifs <;> omega

/-- **`Hom(C₅, G_l) ≅ Hom(C₅, G')`** for `l ≥ 4`. -/
noncomputable def pentagonTetrahedronPathHomeomorph (hl : 4 ≤ l) :
    HomSp (cycleGraph 5).Adj tetrahedronTwoEdges.Adj ≃ₜ
      HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj :=
  HomSp.mapHomeomorph ⟨tetrahedronTwoEdgesVertex l,
      fun h => (tetrahedronTwoEdges_adj_iff (by omega)).mp h⟩
    (tetrahedronTwoEdgesVertex_injective (by omega)) fun φ => by
    have h (v : Fin 5) : ∃ i, tetrahedronTwoEdgesVertex l i = φ v := by
      have key : ∀ v : Fin 5, (cycleGraph 5).Adj v (v + 1) := by decide
      have h5 : v + 1 + 1 + 1 + 1 + 1 = v := by revert v; decide
      exact mem_range_of_pentagon hl (φ.map_rel (key v)) (φ.map_rel (key _)) (φ.map_rel (key _))
        (φ.map_rel (key _)) (φ.map_rel (by simpa only [h5] using key (v + 1 + 1 + 1 + 1)))
    choose ψ hψ using h
    refine ⟨⟨ψ, fun {u v} huv => (tetrahedronTwoEdges_adj_iff (l := l) (by omega)).mpr ?_⟩, hψ⟩
    rw [hψ, hψ]
    exact φ.map_rel huv

/-- **`Hom(C₅, G_l) ≃ Hom(C₅, K₄)`** for `l ≥ 4`. -/
theorem nonempty_homotopyEquiv_pentagon_tetrahedronPath (hl : 4 ≤ l) :
    Nonempty (HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj ≃ₕ
      HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 4)).Adj) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_tetrahedronTwoEdges (cycleGraph 5).Adj
  exact ⟨(pentagonTetrahedronPathHomeomorph hl).symm.toHomotopyEquiv.trans e.symm⟩

/-- The space `Hom(C₅, G_l)` is path-connected for `l ≥ 4`. -/
theorem pathConnectedSpace_pentagon_tetrahedronPath (hl : 4 ≤ l) :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_pentagon_tetrahedronPath hl
  exact homologyVanishesBelow_one_iff.mp ((homologyVanishesBelow_one_iff.mpr
    pathConnectedSpace_pentagon_complete_four).of_homotopyEquiv e.symm)

/-- The homology test with `C₅` gives the bound `4` for `K₄` with an attached path of length at
least `5`. -/
theorem homologyTestBound_pentagon_tetrahedronPath (hl : 4 ≤ l) :
    homologyTestBound (cycleGraph 5) (tetrahedronPath l) = 4 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_pentagon_tetrahedronPath hl
  exact (homologyTestBound_congr e).trans homologyTestBound_pentagon_complete_four

/-! ### Homomorphisms from an edge -/

/-- The three facets of the neighbourhood complex of `G_l` that are removed: the neighbours of the
vertices `l + 3`, `1` and `2`. -/
def tetrahedronPathFacet (l : ℕ) : Fin 3 → Finset (Fin (l + 4)) :=
  ![{0, ⟨l + 1, by omega⟩, ⟨l + 2, by omega⟩}, {0, ⟨2, by omega⟩}, {⟨1, by omega⟩, ⟨3, by omega⟩}]

private theorem mem_facet (l : ℕ) (j : Fin 3) (x : Fin (l + 4)) :
    x ∈ tetrahedronPathFacet l j ↔ (j.val = 0 ∧ (x.val = 0 ∨ x.val = l + 1 ∨ x.val = l + 2)) ∨
      (j.val = 1 ∧ (x.val = 0 ∨ x.val = 2)) ∨ (j.val = 2 ∧ (x.val = 1 ∨ x.val = 3)) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · refine Iff.trans ?_ (or_iff_left (by simp)).symm
    change x ∈ ({0, ⟨l + 1, _⟩, ⟨l + 2, _⟩} : Finset (Fin (l + 4))) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, true_and]
  · refine Iff.trans ?_ ((or_iff_right (by simp)).trans (or_iff_left (by simp))).symm
    change x ∈ ({0, ⟨2, _⟩} : Finset (Fin (l + 4))) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      true_and]
  · refine Iff.trans ?_ ((or_iff_right (by simp)).trans (or_iff_right (by simp))).symm
    change x ∈ ({⟨1, _⟩, ⟨3, _⟩} : Finset (Fin (l + 4))) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_two, true_and]

/-- The faces of the neighbourhood complex of `G_l`, in terms of the neighbourhoods. -/
private theorem mem_neighborhood {σ : Finset (Fin (l + 4))} :
    σ ∈ relNeighborhoodPre (tetrahedronPath l).Adj ↔
      σ.Nonempty ∧ ∃ w, ∀ a ∈ σ, (tetrahedronPath l).Adj a w := Iff.rfl

/-- The facets are neighbourhoods. -/
private theorem exists_facet_eq (hl : 4 ≤ l) (j : Fin 3) : ∃ w : Fin (l + 4),
    ∀ x, x ∈ tetrahedronPathFacet l j ↔ (tetrahedronPath l).Adj x w := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with hj | hj | hj
  · refine ⟨⟨l + 3, by omega⟩, fun x => ?_⟩
    have := x.isLt
    rw [mem_facet, tetrahedronPath_adj]
    simp only
    omega
  · refine ⟨⟨1, by omega⟩, fun x => ?_⟩
    rw [mem_facet, tetrahedronPath_adj]
    simp only
    omega
  · refine ⟨⟨2, by omega⟩, fun x => ?_⟩
    rw [mem_facet, tetrahedronPath_adj]
    simp only
    omega

private theorem facet_maximal (hl : 4 ≤ l) (j : Fin 3) (σ : Finset (Fin (l + 4)))
    (hσ : σ ∈ relNeighborhoodPre (tetrahedronPath l).Adj) (h : tetrahedronPathFacet l j ⊆ σ) :
    σ = tetrahedronPathFacet l j := by
  obtain ⟨-, w, hw⟩ := hσ
  refine Finset.Subset.antisymm (fun x hx => ?_) h
  have h₁ := fun y hy => tetrahedronPath_adj.mp (hw y (h hy))
  have hx := tetrahedronPath_adj.mp (hw x hx)
  have hxl := x.isLt
  rw [mem_facet]
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with hj | hj | hj
  · have h₂ := h₁ 0 ((mem_facet l j _).mpr (by simp [hj]))
    have h₃ := h₁ ⟨l + 1, by omega⟩ ((mem_facet l j _).mpr (by simp [hj]))
    have h₄ := h₁ ⟨l + 2, by omega⟩ ((mem_facet l j _).mpr (by simp [hj]))
    simp only [Fin.val_zero] at h₂ h₃ h₄
    omega
  · have h₂ := h₁ 0 ((mem_facet l j _).mpr (by simp [hj]))
    have h₃ := h₁ ⟨2, by omega⟩ ((mem_facet l j _).mpr (by simp [hj]))
    simp only [Fin.val_zero] at h₂ h₃
    omega
  · have h₂ := h₁ ⟨1, by omega⟩ ((mem_facet l j _).mpr (by simp [hj]))
    have h₃ := h₁ ⟨3, by omega⟩ ((mem_facet l j _).mpr (by simp [hj]))
    simp only at h₂ h₃
    omega

/-- The neighbourhood complex of `G_l` without the three facets. -/
private def openTetrahedronPath (hl : 4 ≤ l) : PreAbstractSimplicialComplex (Fin (l + 4)) :=
  Nerve.removeFacets (relNeighborhoodPre (tetrahedronPath l).Adj) (tetrahedronPathFacet l)
    (facet_maximal hl)

private theorem mem_open {hl : 4 ≤ l} {σ : Finset (Fin (l + 4))} :
    σ ∈ openTetrahedronPath hl ↔ (σ.Nonempty ∧ ∃ w, ∀ a ∈ σ, (tetrahedronPath l).Adj a w) ∧
      ∀ j, σ ≠ tetrahedronPathFacet l j := Iff.rfl

/-- The vertices `2, …, k - 1`. -/
private def innerVertices (l k : ℕ) : Finset (Fin (l + 4)) :=
  Finset.univ.filter fun x => 2 ≤ x.val ∧ x.val < k

private theorem insert_innerVertices {k : ℕ} (hk : 2 ≤ k) (hkl : k < l + 4) :
    insert ⟨k, hkl⟩ (innerVertices l k) = innerVertices l (k + 1) := by
  ext x
  simp only [innerVertices, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff]
  omega

/-- After the removal of the vertices `2, …, l - 1` a cone with apex `l + 3` remains. -/
private theorem contractibleSpace_avoiding_inner_last (hl : 4 ≤ l) : ContractibleSpace
    (Nerve.Poly (Nerve.avoiding (openTetrahedronPath hl) (innerVertices l l))) := by
  have hnot (j : Fin 3) (σ : Finset (Fin (l + 4))) (h : ⟨l + 3, by omega⟩ ∈ σ) :
      σ ≠ tetrahedronPathFacet l j := by
    rintro rfl
    rw [mem_facet] at h
    simp only at h
    omega
  -- a set of common neighbours gives a face
  have hface (σ : Finset (Fin (l + 4))) (u : Fin (l + 4)) (hu : u.val = 0 ∨ u.val = l + 1 ∨
      u.val = l + 2) (h : ∀ a ∈ σ, (tetrahedronPath l).Adj a u) :
      insert ⟨l + 3, by omega⟩ σ ∈ openTetrahedronPath hl := by
    refine mem_open.mpr ⟨⟨Finset.insert_nonempty _ _, u, fun a ha => ?_⟩, fun j =>
      hnot j _ (Finset.mem_insert_self _ _)⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [tetrahedronPath_adj]
      simp only
      omega
    · exact h a ha
  refine Nerve.contractibleSpace_avoiding_of_cone (w := ⟨l + 3, by omega⟩) ?_ ?_ ?_
  · simp only [innerVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · simpa using hface ∅ 0 (Or.inl rfl) fun a ha => absurd ha (Finset.notMem_empty a)
  · intro σ hσ hd
    obtain ⟨⟨⟨a₀, ha₀⟩, u, hu⟩, hf⟩ := mem_open.mp hσ
    have hin (a : Fin (l + 4)) (ha : a ∈ σ) : ¬ (2 ≤ a.val ∧ a.val < l) := fun h =>
      Finset.disjoint_left.mp hd ha (by simpa [innerVertices] using h)
    have hu' := fun a ha => tetrahedronPath_adj.mp (hu a ha)
    have := u.isLt
    by_cases h₀ : u.val = 0 ∨ u.val = l + 1 ∨ u.val = l + 2
    · exact hface σ u h₀ hu
    by_cases h₃ : u.val = l + 3
    · -- one of the three neighbours of `u` is missing
      have hsub : σ ⊆ tetrahedronPathFacet l 0 := fun a ha => by
        have := hu' a ha
        have := a.isLt
        rw [mem_facet]
        simp only [Fin.val_zero, true_and]
        omega
      obtain ⟨m, hm, hmσ⟩ : ∃ m ∈ tetrahedronPathFacet l 0, m ∉ σ := by
        by_contra! h
        exact hf 0 (Finset.Subset.antisymm hsub h)
      rw [mem_facet] at hm
      simp only [Fin.val_zero, true_and] at hm
      refine hface σ m (by omega) fun a ha => ?_
      have hne : a.val ≠ m.val := fun he => hmσ (Fin.ext he ▸ ha)
      have := hu' a ha
      rw [tetrahedronPath_adj]
      omega
    · -- the vertex `u` is an inner vertex of the path
      by_cases h₁ : u.val = 1 ∨ u.val + 1 = l
      · refine hface σ ⟨l + 1, by omega⟩ (by simp) fun a ha => ?_
        have h₁ := hu' a ha
        have h₂ := hin a ha
        rw [tetrahedronPath_adj]
        simp only
        omega
      · refine hface σ 0 (Or.inl rfl) fun a ha => ?_
        have h₁ := hu' a ha
        have h₂ := hin a ha
        rw [tetrahedronPath_adj, Fin.val_zero]
        omega

/-- The neighbourhood complex of `G_l` without the three facets is contractible. -/
private theorem contractibleSpace_openTetrahedronPath (hl : 4 ≤ l) :
    ContractibleSpace (Nerve.Poly (openTetrahedronPath hl)) := by
  have key (m : ℕ) : ∀ k, 2 ≤ k → m + k = l → ContractibleSpace
      (Nerve.Poly (Nerve.avoiding (openTetrahedronPath hl) (innerVertices l k))) := by
    induction m with
    | zero =>
      intro k _ hk
      obtain rfl : k = l := by omega
      exact contractibleSpace_avoiding_inner_last hl
    | succ m ih =>
      intro k hk hkl
      refine Nerve.contractibleSpace_avoiding_of_dominated (v := ⟨k, by omega⟩)
        (w := ⟨k + 2, by omega⟩) (by simp) ?_ ?_ ?_
      · simp only [innerVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro σ hσ hd hkσ
        obtain ⟨⟨-, u, hu⟩, hf⟩ := mem_open.mp hσ
        have hu' := fun a ha => tetrahedronPath_adj.mp (hu a ha)
        have huk := hu' _ hkσ
        simp only at huk
        have hin (a : Fin (l + 4)) (ha : a ∈ σ) : ¬ (2 ≤ a.val ∧ a.val < k) := fun h =>
          Finset.disjoint_left.mp hd ha (by simpa [innerVertices] using h)
        have hall (a : Fin (l + 4)) (ha : a ∈ σ) : a.val = k ∨ a.val = k + 2 := by
          have h₁ := hu' a ha
          have h₂ := hin a ha
          by_contra hc
          have h₃ : a.val + 2 = k ∧ u.val + 1 = k := by omega
          -- in this case the face is one of the facets that were removed
          have hsub (b : Fin (l + 4)) (hb : b ∈ σ) : b.val = k ∨ b.val + 2 = k := by
            have := hu' b hb
            omega
          have hj : k = 2 ∨ k = 3 := by omega
          rcases hj with rfl | rfl
          · refine hf 1 (Finset.ext fun b => ?_)
            rw [mem_facet]
            simp only [Fin.val_one, true_and]
            constructor
            · intro hb
              have := hsub b hb
              omega
            · intro hb
              have hb : b.val = a.val ∨ b.val = 2 := by omega
              rcases hb with hb | hb
              · exact Fin.ext hb ▸ ha
              · exact (Fin.ext hb : b = ⟨2, by omega⟩) ▸ hkσ
          · refine hf 2 (Finset.ext fun b => ?_)
            rw [mem_facet]
            simp only [Fin.val_two, true_and]
            constructor
            · intro hb
              have := hsub b hb
              omega
            · intro hb
              have hb : b.val = a.val ∨ b.val = 3 := by omega
              rcases hb with hb | hb
              · exact Fin.ext hb ▸ ha
              · exact (Fin.ext hb : b = ⟨3, by omega⟩) ▸ hkσ
        refine mem_open.mpr ⟨⟨Finset.insert_nonempty _ _, ⟨k + 1, by omega⟩, fun a ha => ?_⟩,
          fun j hj => ?_⟩
        · have ha : a.val = k ∨ a.val = k + 2 := by
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact Or.inr rfl
            · exact hall a ha
          rw [tetrahedronPath_adj]
          simp only
          omega
        · have h₁ := (mem_facet l j _).mp (hj ▸ Finset.mem_insert_self _ _)
          have h₂ := (mem_facet l j _).mp (hj ▸ Finset.mem_insert_of_mem hkσ)
          simp only at h₁ h₂
          omega
      · rw [insert_innerVertices hk]
        exact ih (k + 1) (by omega) (by omega)
  have h := key (l - 2) 2 le_rfl (by omega)
  rwa [show innerVertices l 2 = ∅ from Finset.filter_eq_empty_iff.mpr fun x _ => by omega,
    Nerve.avoiding_empty] at h

/-- **`Hom(K₂, G_l) ≃ S² ∨ S¹ ∨ S¹`** for `l ≥ 4`: the space `Hom(K₂, G_l)` is homotopy equivalent
to a wedge of one sphere of dimension `2` and two circles. -/
theorem nonempty_homotopyEquiv_edge_tetrahedronPath (hl : 4 ≤ l) :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj ≃ₕ
      TopCat.sphereWedge.{0} (![2, 1, 1] : Fin 3 → ℕ)) := by
  have : ContractibleSpace (Nerve.Poly (Nerve.removeFacets
      (relNeighborhoodPre (tetrahedronPath l).Adj) (tetrahedronPathFacet l)
      (facet_maximal hl))) := contractibleSpace_openTetrahedronPath hl
  obtain ⟨e⟩ := HomSp.nonempty_homotopyEquiv_neighborhood (tetrahedronPath l).Adj
  have hinj : Function.Injective (tetrahedronPathFacet l) := fun i j h => by
    have h₁ (x : Fin (l + 4)) := (mem_facet l i x).symm.trans (h ▸ mem_facet l j x)
    have h₂ := h₁ ⟨2, by omega⟩
    have h₃ := h₁ ⟨3, by omega⟩
    have e₂ : (⟨2, by omega⟩ : Fin (l + 4)).val = 2 := rfl
    have e₃ : (⟨3, by omega⟩ : Fin (l + 4)).val = 3 := rfl
    rw [e₂] at h₂
    rw [e₃] at h₃
    refine Fin.ext ?_
    have := i.isLt
    have := j.isLt
    omega
  have hmem (j : Fin 3) :
      tetrahedronPathFacet l j ∈ relNeighborhoodPre (tetrahedronPath l).Adj := by
    obtain ⟨w, hw⟩ := exists_facet_eq hl j
    refine ⟨?_, w, fun a ha => (hw a).mp ha⟩
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with hj | hj | hj
    · exact ⟨0, (mem_facet l j _).mpr (by simp [hj])⟩
    · exact ⟨0, (mem_facet l j _).mpr (by simp [hj])⟩
    · exact ⟨⟨1, by omega⟩, (mem_facet l j _).mpr (by simp [hj])⟩
  obtain ⟨e'⟩ := Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets
    (tetrahedronPathFacet l) hinj hmem (facet_maximal hl)
  have hdim : (fun j => (tetrahedronPathFacet l j).card - 1) = ![2, 1, 1] := by
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · change ({0, ⟨l + 1, _⟩, ⟨l + 2, _⟩} : Finset (Fin (l + 4))).card - 1 = 2
      rw [Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩] <;> simp [Fin.ext_iff]
    · change ({0, ⟨2, _⟩} : Finset (Fin (l + 4))).card - 1 = 1
      rw [Finset.card_pair] ; simp [Fin.ext_iff]
    · change ({⟨1, _⟩, ⟨3, _⟩} : Finset (Fin (l + 4))).card - 1 = 1
      rw [Finset.card_pair] ; simp [Fin.ext_iff]
  rw [hdim] at e'
  exact ⟨e.trans e'⟩

/-- The group `H̃₀(Hom(K₂, G_l); 𝔽₂)` vanishes. -/
theorem isZero_reducedHomology_edge_tetrahedronPath (hl : 4 ≤ l) :
    IsZero ((reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_tetrahedronPath hl
  exact (TopCat.isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := Height.F)
    (dim := (![2, 1, 1] : Fin 3 → ℕ)) (by decide)).of_iso (e.reducedSingularHomologyIso _ 0)

/-- The groups `H̃₁(Hom(K₂, G_l); 𝔽₂)` and `H̃₂(Hom(K₂, G_l); 𝔽₂)` have dimensions `2` and `1`. -/
theorem finrank_reducedHomology_edge_tetrahedronPath (hl : 4 ≤ l) :
    Module.finrank Height.F ((reducedSingularHomologyFunctor Height.R 1).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj))) = 2 ∧
    Module.finrank Height.F ((reducedSingularHomologyFunctor Height.R 2).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj))) = 1 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_tetrahedronPath hl
  constructor
  · rw [(e.reducedSingularHomologyIso Height.R 1).toLinearEquiv.finrank_eq]
    exact TopCat.finrank_reducedSingularHomology_sphereWedge (K := Height.F)
      (![2, 1, 1] : Fin 3 → ℕ) 1
  · rw [(e.reducedSingularHomologyIso Height.R 2).toLinearEquiv.finrank_eq]
    exact TopCat.finrank_reducedSingularHomology_sphereWedge (K := Height.F)
      (![2, 1, 1] : Fin 3 → ℕ) 2

/-- **The homology test with `K₂` gives the bound `3`** for `K₄` with an attached path of length at
least `5`. -/
theorem homologyTestBound_edge_tetrahedronPath (hl : 4 ≤ l) :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) (tetrahedronPath l) = 3 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_tetrahedronPath hl
  have hne : Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj) :=
    ⟨e.symm (Classical.arbitrary _)⟩
  rw [homologyTestBound_eq (n := 1) (homologyVanishesBelow_succ_iff.mpr
    ⟨homologyVanishesBelow_zero_iff.mpr hne, isZero_reducedHomology_edge_tetrahedronPath hl⟩)
    fun hz => ?_, chromaticNumber_top, Fintype.card_fin]
  · rfl
  · have h := (finrank_reducedHomology_edge_tetrahedronPath hl).1
    have := ModuleCat.subsingleton_of_isZero hz
    rw [Module.finrank_zero_of_subsingleton] at h
    exact absurd h (by decide)

end TopComb.HomComplex
