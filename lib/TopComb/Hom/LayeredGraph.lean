module

public import TopComb.Hom.FoldSpace
public import TopComb.Hom.PentagonConnected
public import TopComb.Morse.Wedge
public import TopComb.Nerve.DominatedVertices
public import TopComb.Nerve.FacetWedge

/-!
# A graph for which edges and pentagons give the same bound

Let `G'` be the graph with the vertices `(i, c)`, `i ∈ {0, 1, 2, 3}`, `c ∈ {0, 1, 2}`, in which
`(i, c)` and `(j, d)` are adjacent if `c ≠ d` and `|i - j| ≤ 1`, and let `G` arise from `G'` by
adding the edge between `(0, 0)` and `(3, 0)` (`HomComplex.layeredGraph`,
`HomComplex.layeredGraphEdge`).

* The chromatic numbers are `χ(G') = 3` and `χ(G) = 4`
  (`HomComplex.chromaticNumber_layeredGraph`, `HomComplex.chromaticNumber_layeredGraphEdge`).
* The graph `G'` folds to a triangle, so that `Hom(C₅, G') ≃ Hom(C₅, K₃)` is homotopy equivalent to
  two circles (`HomComplex.nonempty_homotopyEquiv_pentagon_layeredGraph`).
* The space `Hom(K₂, G)` is homotopy equivalent to the sphere `S²`
  (`HomComplex.nonempty_homotopyEquiv_edge_layeredGraphEdge`). So it is simply connected, and the
  homology test with `K₂` gives the bound `4`
  (`HomComplex.homologyTestBound_edge_layeredGraphEdge`).
* The space `Hom(C₅, G)` is path-connected
  (`HomComplex.pathConnectedSpace_pentagon_layeredGraphEdge`), and the homology test with `C₅` gives
  the bound `4` (`HomComplex.homologyTestBound_pentagon_layeredGraphEdge`).

The graph `G` folds to a graph with seven vertices (`HomComplex.layeredCore`). The neighbourhood
complex of this graph is contractible after the removal of one triangle, and `Hom(C₅, ·)` is
path-connected for this graph by `HomComplex.pathConnectedSpace_pentagon`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 3,
  pp. 342–345.
-/

@[expose] public section

open SimpleGraph CategoryTheory CategoryTheory.Limits TauCeti
open scoped ContinuousMap

namespace TopComb.HomComplex

/-! ### The graphs -/

/-- The graph with four layers of three vertices: the vertices `(i, c)` and `(j, d)` are adjacent
if `c ≠ d` and `|i - j| ≤ 1`. -/
def layeredGraph : SimpleGraph (Fin 4 × Fin 3) where
  Adj p q := p.2 ≠ q.2 ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph `layeredGraph` with an additional edge between `(0, 0)` and `(3, 0)`. -/
def layeredGraphEdge : SimpleGraph (Fin 4 × Fin 3) where
  Adj p q := layeredGraph.Adj p q ∨ (p = (0, 0) ∧ q = (3, 0)) ∨ (p = (3, 0) ∧ q = (0, 0))
  symm := ⟨fun _ _ h => h.imp layeredGraph.adj_symm fun h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun p h => by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.1 rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

instance : DecidableRel layeredGraph.Adj := fun p q =>
  inferInstanceAs (Decidable (p.2 ≠ q.2 ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1))

instance : DecidableRel layeredGraphEdge.Adj := fun p q =>
  inferInstanceAs (Decidable (layeredGraph.Adj p q ∨ (p = (0, 0) ∧ q = (3, 0)) ∨
    (p = (3, 0) ∧ q = (0, 0))))

/-- `layeredGraphEdge` arises from `layeredGraph` by adding one edge. -/
theorem layeredGraphEdge_eq :
    layeredGraphEdge = layeredGraph ⊔ SimpleGraph.edge (0, 0) (3, 0) := by
  ext p q
  rw [sup_adj, edge_adj]
  change (_ ∨ _) ↔ _
  refine or_congr_right ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact h.imp (fun h => ⟨h.1, h.2⟩) fun h => ⟨h.1, h.2⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · exact h.1

/-! ### Folds -/

/-- The part of `layeredGraph` with two layers. -/
def twoLayers : SimpleGraph (Fin 2 × Fin 3) where
  Adj p q := p.2 ≠ q.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel twoLayers.Adj := fun p q => inferInstanceAs (Decidable (p.2 ≠ q.2))

/-- **`G'` folds to a triangle.** For every finite graph, or relation, `r` the spaces `Hom(r, K₃)`
and `Hom(r, G')` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_layeredGraph {V : Type} [Finite V] (r : V → V → Prop) :
    Nonempty (HomSp r (⊤ : SimpleGraph (Fin 3)).Adj ≃ₕ HomSp r layeredGraph.Adj) := by
  let i₁ : (⊤ : SimpleGraph (Fin 3)).Adj →r twoLayers.Adj := ⟨fun c => (0, c), fun h => h⟩
  let f₁ : twoLayers.Adj →r (⊤ : SimpleGraph (Fin 3)).Adj := ⟨Prod.snd, fun h => h⟩
  let i₂ : twoLayers.Adj →r layeredGraph.Adj :=
    ⟨fun p => (Fin.castLE (by decide) p.1.succ, p.2), fun {p q} h => by revert p q; decide⟩
  let f₂ : layeredGraph.Adj →r twoLayers.Adj :=
    ⟨fun p => (if p.1.val ≤ 1 then 0 else 1, p.2), fun h => h.1⟩
  have h₁ : FoldRetraction i₁ f₁ := ⟨fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  have h₂ : FoldRetraction i₂ f₂ := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨e₁⟩ := HomSp.nonempty_homotopyEquiv_of_foldRetraction r h₁
  obtain ⟨e₂⟩ := HomSp.nonempty_homotopyEquiv_of_foldRetraction r h₂
  exact ⟨e₁.trans e₂⟩

/-- The vertices of the graph `layeredCore`, and one more vertex. -/
def layeredCoreVertex : Fin 8 → Fin 4 × Fin 3 :=
  ![(1, 2), (2, 0), (1, 1), (0, 0), (2, 1), (2, 2), (3, 0), (1, 0)]

/-- The subgraph of `layeredGraphEdge` with the vertices `(1, 2)`, `(2, 0)`, `(1, 1)`, `(0, 0)`,
`(2, 1)`, `(2, 2)`, `(3, 0)`, in this order. -/
def layeredCore : SimpleGraph (Fin 7) :=
  layeredGraphEdge.comap fun i => layeredCoreVertex i.castSucc

instance : DecidableRel layeredCore.Adj := fun i j =>
  inferInstanceAs (Decidable (layeredGraphEdge.Adj (layeredCoreVertex i.castSucc)
    (layeredCoreVertex j.castSucc)))

/-- The subgraph of `layeredGraphEdge` with one more vertex than `layeredCore`. -/
private def layeredMid : SimpleGraph (Fin 8) := layeredGraphEdge.comap layeredCoreVertex

private instance : DecidableRel layeredMid.Adj := fun i j =>
  inferInstanceAs (Decidable (layeredGraphEdge.Adj (layeredCoreVertex i) (layeredCoreVertex j)))

/-- **`G` folds to a graph with seven vertices.** For every finite graph, or relation, `r` the
spaces `Hom(r, layeredCore)` and `Hom(r, G)` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_layeredCore {V : Type} [Finite V] (r : V → V → Prop) :
    Nonempty (HomSp r layeredCore.Adj ≃ₕ HomSp r layeredGraphEdge.Adj) := by
  let i₁ : layeredCore.Adj →r layeredMid.Adj := ⟨Fin.castSucc, fun h => h⟩
  let f₁ : layeredMid.Adj →r layeredCore.Adj :=
    ⟨![0, 1, 2, 3, 4, 5, 6, 1], by decide +kernel⟩
  let i₂ : layeredMid.Adj →r layeredGraphEdge.Adj := ⟨layeredCoreVertex, fun h => h⟩
  let f₂ : layeredGraphEdge.Adj →r layeredMid.Adj :=
    ⟨fun p => ![![3, 2, 0], ![7, 2, 0], ![1, 4, 5], ![6, 4, 5]] p.1 p.2, by decide +kernel⟩
  have h₁ : FoldRetraction i₁ f₁ := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h₂ : FoldRetraction i₂ f₂ := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨e₁⟩ := HomSp.nonempty_homotopyEquiv_of_foldRetraction r h₁
  obtain ⟨e₂⟩ := HomSp.nonempty_homotopyEquiv_of_foldRetraction r h₂
  exact ⟨e₁.trans e₂⟩

/-! ### Homomorphisms from the pentagon -/

/-- **`Hom(C₅, G') ≃ Hom(C₅, K₃)`** is homotopy equivalent to the disjoint union of two circles. -/
theorem nonempty_homotopyEquiv_pentagon_layeredGraph :
    Nonempty (HomSp (cycleGraph 5).Adj layeredGraph.Adj ≃ₕ Bool × Circle) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_layeredGraph (cycleGraph 5).Adj
  exact ⟨e.symm.trans pentagonTriangleHomeomorph.symm.toHomotopyEquiv⟩

private theorem pathConnectedSpace_pentagon_layeredCore :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj layeredCore.Adj) := by
  refine pathConnectedSpace_pentagon (by decide) (by decide +kernel) (by decide +kernel) ?_
  have key {f g : (cycleGraph 5).Adj →r layeredCore.Adj} (v : Fin 5)
      (h : ∀ u, u ≠ v → f u = g u) : Joined (HomSp.ofRelHom f) (HomSp.ofRelHom g) :=
    HomSp.joined_ofRelHom_of_eq_off v h
  let f₁ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![5, 1, 2, 0, 1], by decide +kernel⟩
  let f₂ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![5, 1, 4, 0, 1], by decide +kernel⟩
  let f₃ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![5, 6, 4, 0, 1], by decide +kernel⟩
  let f₄ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![5, 6, 3, 0, 1], by decide +kernel⟩
  let f₅ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![5, 2, 3, 0, 1], by decide +kernel⟩
  let f₆ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![0, 2, 3, 0, 1], by decide +kernel⟩
  let f₇ : (cycleGraph 5).Adj →r layeredCore.Adj := ⟨![0, 2, 1, 0, 1], by decide +kernel⟩
  exact (((((((key (g := f₁) 0 (by decide)).trans (key (g := f₂) 2 (by decide))).trans
    (key (g := f₃) 1 (by decide))).trans (key (g := f₄) 2 (by decide))).trans
    (key (g := f₅) 1 (by decide))).trans (key (g := f₆) 0 (by decide))).trans
    (key (g := f₇) 2 (by decide))).trans (key 4 (by decide))

/-- **The space `Hom(C₅, G)` is path-connected.** -/
theorem pathConnectedSpace_pentagon_layeredGraphEdge :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj layeredGraphEdge.Adj) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_layeredCore (cycleGraph 5).Adj
  have h := homologyVanishesBelow_one_iff.mpr pathConnectedSpace_pentagon_layeredCore
  exact homologyVanishesBelow_one_iff.mp (h.of_homotopyEquiv e)

/-! ### Chromatic numbers and the test with the pentagon -/

/-- The chromatic number of `G'` is `3`. -/
theorem chromaticNumber_layeredGraph : layeredGraph.chromaticNumber = 3 := by
  refine le_antisymm (Colorable.chromaticNumber_le (n := 3)
    ⟨Coloring.mk Prod.snd fun h => h.1⟩) ?_
  let f : (⊤ : SimpleGraph (Fin 3)) →g layeredGraph :=
    ⟨fun c => (0, c), fun h => ⟨h, Nat.zero_le _, Nat.zero_le _⟩⟩
  have := chromaticNumber_mono_of_hom f
  rwa [chromaticNumber_top, Fintype.card_fin] at this

/-- **The chromatic number of `G` is `4`.** The lower bound is given by the homology test with
`C₅`. -/
theorem chromaticNumber_layeredGraphEdge : layeredGraphEdge.chromaticNumber = 4 := by
  refine le_antisymm (Colorable.chromaticNumber_le (n := 4) ⟨Coloring.mk
    (fun p => if p = (0, 0) then 3 else p.2.castSucc) fun {p q} h => ?_⟩) ?_
  · revert p q
    decide +kernel
  · have h := (le_homologyTestBound (homologyVanishesBelow_one_iff.mpr
      pathConnectedSpace_pentagon_layeredGraphEdge)).trans
        (isStiefelWhitneyTestGraph_pentagon.homologyTestBound_le layeredGraphEdge)
    rw [chromaticNumber_pentagon] at h
    exact h

/-- **The homology test with `C₅` gives the bound `4 = χ(G)`.** -/
theorem homologyTestBound_pentagon_layeredGraphEdge :
    homologyTestBound (cycleGraph 5) layeredGraphEdge = 4 :=
  (isStiefelWhitneyTestGraph_pentagon.homologyTestBound_eq_chromaticNumber
    (homologyVanishesBelow_one_iff.mpr pathConnectedSpace_pentagon_layeredGraphEdge)
    (by rw [chromaticNumber_pentagon, chromaticNumber_layeredGraphEdge]; rfl)).1.trans
      chromaticNumber_layeredGraphEdge

/-! ### Homomorphisms from an edge -/

/-- The condition for a face of the neighbourhood complex of `layeredCore` that is different from
the triangle of the neighbours of the vertex `3`. -/
private def IsCoreFace (σ : Finset (Fin 7)) : Prop :=
  (σ.Nonempty ∧ ∃ w, ∀ a ∈ σ, layeredCore.Adj a w) ∧ σ ≠ {0, 2, 6}

private instance (σ : Finset (Fin 7)) : Decidable (IsCoreFace σ) :=
  inferInstanceAs (Decidable ((σ.Nonempty ∧ ∃ w, ∀ a ∈ σ, layeredCore.Adj a w) ∧ σ ≠ {0, 2, 6}))

/-- The space `Hom(K₂, layeredCore)` is homotopy equivalent to `S²`. -/
private theorem nonempty_homotopyEquiv_edge_layeredCore :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredCore.Adj ≃ₕ TopCat.sphere.{0} 2) := by
  have hmax : ∀ (_ : Unit), ∀ σ ∈ relNeighborhoodPre layeredCore.Adj,
      ({0, 2, 6} : Finset (Fin 7)) ⊆ σ → σ = {0, 2, 6} := fun _ σ hσ =>
    (by decide +kernel : ∀ σ : Finset (Fin 7), (σ.Nonempty ∧ ∃ w, ∀ a ∈ σ, layeredCore.Adj a w) →
      {0, 2, 6} ⊆ σ → σ = {0, 2, 6}) σ hσ
  let P := Nerve.removeFacets (relNeighborhoodPre layeredCore.Adj)
    (fun _ : Unit => ({0, 2, 6} : Finset (Fin 7))) hmax
  have hP {σ : Finset (Fin 7)} : σ ∈ P ↔ IsCoreFace σ :=
    and_congr Iff.rfl ⟨fun h => h (), fun h _ => h⟩
  have step (D : Finset (Fin 7)) (v w : Fin 7) (hwv : w ≠ v) (hw : w ∉ D)
      (hdom : ∀ σ, IsCoreFace σ → Disjoint σ D → v ∈ σ → IsCoreFace (insert w σ))
      (h : ContractibleSpace (Nerve.Poly (Nerve.avoiding P (insert v D)))) :
      ContractibleSpace (Nerve.Poly (Nerve.avoiding P D)) :=
    Nerve.contractibleSpace_avoiding_of_dominated hwv hw
      (fun σ hσ hd hv => hP.mpr (hdom σ (hP.mp hσ) hd hv)) h
  have hc : ContractibleSpace (Nerve.Poly (Nerve.avoiding P ∅)) := by
    refine step _ 2 4 (by decide) (by decide) (by decide +kernel) ?_
    refine step _ 0 5 (by decide) (by decide) (by decide +kernel) ?_
    refine step _ 6 1 (by decide) (by decide) (by decide +kernel) ?_
    refine step _ 1 3 (by decide) (by decide) (by decide +kernel) ?_
    refine step _ 3 4 (by decide) (by decide) (by decide +kernel) ?_
    refine step _ 4 5 (by decide) (by decide) (by decide +kernel) ?_
    exact Nerve.contractibleSpace_avoiding_of_cone (w := 5) (by decide)
      (hP.mpr (by decide +kernel)) fun σ hσ hd => hP.mpr ((by decide +kernel :
        ∀ σ, IsCoreFace σ → Disjoint σ (insert 4 (insert 3 (insert 1 (insert 6 (insert 0
          (insert 2 ∅)))))) → IsCoreFace (insert 5 σ)) σ (hP.mp hσ) hd)
  rw [Nerve.avoiding_empty] at hc
  obtain ⟨e⟩ := HomSp.nonempty_homotopyEquiv_neighborhood layeredCore.Adj
  obtain ⟨e'⟩ := Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets
    (fun _ : Unit => ({0, 2, 6} : Finset (Fin 7))) (fun _ _ _ => rfl)
    (fun _ => (by decide +kernel : (({0, 2, 6} : Finset (Fin 7)).Nonempty ∧
      ∃ w, ∀ a ∈ ({0, 2, 6} : Finset (Fin 7)), layeredCore.Adj a w))) hmax
  obtain ⟨e''⟩ := nonempty_homeomorph_sphereWedge_of_unique Unit 2
  exact ⟨(e.trans e').trans e''.symm.toHomotopyEquiv⟩

/-- **The space `Hom(K₂, G)` is homotopy equivalent to the sphere `S²`.** -/
theorem nonempty_homotopyEquiv_edge_layeredGraphEdge :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj ≃ₕ
      TopCat.sphere.{0} 2) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_layeredCore (⊤ : SimpleGraph (Fin 2)).Adj
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_edge_layeredCore
  exact ⟨e.symm.trans e'⟩

private theorem nonempty_homotopyEquiv_edge_layeredGraphEdge_wedge :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj ≃ₕ
      TopCat.sphereWedge.{0} fun _ : Unit => 2) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_layeredGraphEdge
  obtain ⟨e'⟩ := nonempty_homeomorph_sphereWedge_of_unique Unit 2
  exact ⟨e.trans e'.toHomotopyEquiv⟩

/-- **The space `Hom(K₂, G)` is simply connected.** -/
theorem simplyConnectedSpace_edge_layeredGraphEdge :
    SimplyConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_layeredGraphEdge_wedge
  have := TopCat.simplyConnectedSpace_sphereWedge (dim := fun _ : Unit => 2) fun _ => le_rfl
  exact e.simplyConnectedSpace

/-- The group `H̃_i(Hom(K₂, G); 𝔽₂)` vanishes for `i ≠ 2`. -/
theorem isZero_reducedHomology_edge_layeredGraphEdge {i : ℕ} (hi : i ≠ 2) :
    IsZero ((reducedSingularHomologyFunctor Height.R i).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_layeredGraphEdge_wedge
  exact (TopCat.isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := Height.F)
    (dim := fun _ : Unit => 2) fun _ => hi.symm).of_iso (e.reducedSingularHomologyIso _ i)

/-- The group `H̃₂(Hom(K₂, G); 𝔽₂)` has dimension `1`. -/
theorem finrank_reducedHomology_edge_layeredGraphEdge : Module.finrank Height.F
    ((reducedSingularHomologyFunctor Height.R 2).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj))) = 1 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_edge_layeredGraphEdge_wedge
  rw [(e.reducedSingularHomologyIso Height.R 2).toLinearEquiv.finrank_eq]
  exact TopCat.finrank_reducedSingularHomology_sphereWedge (K := Height.F) (fun _ : Unit => 2) 2

/-- **The homology test with `K₂` gives the bound `4 = χ(G)`.** -/
theorem homologyTestBound_edge_layeredGraphEdge :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) layeredGraphEdge = 4 := by
  have := simplyConnectedSpace_edge_layeredGraphEdge
  have hv : HomologyVanishesBelow
      (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj) 2 :=
    ⟨inferInstance, fun i hi => isZero_reducedHomology_edge_layeredGraphEdge hi.ne⟩
  refine ((isStiefelWhitneyTestGraph_top 0 (swapInvolution 0)).homologyTestBound_eq_chromaticNumber
    hv ?_).1.trans chromaticNumber_layeredGraphEdge
  rw [chromaticNumber_top, Fintype.card_fin, chromaticNumber_layeredGraphEdge]
  rfl

end TopComb.HomComplex
