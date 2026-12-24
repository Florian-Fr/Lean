module

public import TauCeti.Geometry.Sphere.Circle
public import TopComb.Hom.Complete
public import TopComb.Hom.DisjointUnionTests
public import TopComb.Hom.PentagonTriangle
public import TopComb.Homology.ComponentRank
public import TopComb.Index.HomOddCycle

/-!
# Homology tests: complete graphs, and the disjoint union of an edge and a triangle

* `HomComplex.homologyTestBound_complete`: the homology test with `K_m` gives the bound `n` for
  `K_n` if `2 ≤ m ≤ n`.
* `HomComplex.homologyTestBound_pentagon_triangle`: the homology test with `C₅` gives the bound `3`
  for `K₃`.
* `HomComplex.edgeTriangle`: the disjoint union of an edge and a triangle. Its chromatic number is
  `3`. The complex `Hom(K₂, G)` is the disjoint union of two points and a circle, `Hom(K₃, G)`
  consists of six points, and `Hom(C₅, G)` is the disjoint union of two circles. So the homology
  tests with `K₂`, `K₃` and `C₅` give the bounds `2`, `3` and `3`
  (`HomComplex.homologyTestBound_edge_edgeTriangle`,
  `HomComplex.homologyTestBound_triangle_edgeTriangle`,
  `HomComplex.homologyTestBound_pentagon_edgeTriangle`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 1,
  p. 341.
-/

@[expose] public section

open SimpleGraph CategoryTheory TauCeti

namespace TopComb.HomComplex

/-! ### Complete graphs and the pentagon -/

/-- **The homology test for complete graphs.** The homology test with `K_{m+2}` gives the bound `n`
for `K_n` if `m + 2 ≤ n`. -/
theorem homologyTestBound_complete {m n : ℕ} (h : m + 2 ≤ n) :
    homologyTestBound (⊤ : SimpleGraph (Fin (m + 2))) (⊤ : SimpleGraph (Fin n)) = n := by
  have hc := HomSp.connGE_complete (V := Fin (m + 2)) (W := Fin n) (by simpa using h)
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  have hv : HomologyVanishesBelow
      (HomSp (⊤ : SimpleGraph (Fin (m + 2))).Adj (⊤ : SimpleGraph (Fin n)).Adj) (n - (m + 2)) :=
    homologyVanishesBelow_of_connGE (hc.mono (by omega))
  refine ((isStiefelWhitneyTestGraph_top m (swapInvolution m)).homologyTestBound_eq_chromaticNumber
    hv ?_).1.trans ?_
  · rw [chromaticNumber_top, chromaticNumber_top, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.sub_add_cancel h
  · rw [chromaticNumber_top, Fintype.card_fin]

/-- The chromatic number of the pentagon is `3`. -/
theorem chromaticNumber_pentagon : (cycleGraph 5).chromaticNumber = 3 :=
  (isStiefelWhitneyTestGraph_oddCycle 2).1

/-- The pentagon is a Stiefel–Whitney test graph. -/
theorem isStiefelWhitneyTestGraph_pentagon :
    IsStiefelWhitneyTestGraph (T := cycleGraph 5) (oddCycleInvolution 2) :=
  (isStiefelWhitneyTestGraph_oddCycle 2).2

/-- The homology test with `C₅` gives the bound `3` for `K₃`. -/
theorem homologyTestBound_pentagon_triangle :
    homologyTestBound (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) = 3 :=
  (homologyTestBound_of_not_pathConnectedSpace ⟨pentagonTriangleHomeomorph (true, 1)⟩
    not_pathConnectedSpace_pentagonTriangle).trans chromaticNumber_pentagon

/-! ### An edge and a triangle -/

/-- The disjoint union of an edge and a triangle. -/
abbrev edgeTriangle : SimpleGraph (Fin 2 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 2)) ⊕g ⊤

/-- The triangle is not bipartite. -/
theorem two_lt_chromaticNumber_triangle :
    ((2 : ℕ) : ℕ∞) < (⊤ : SimpleGraph (Fin 3)).chromaticNumber := by
  rw [chromaticNumber_top, Fintype.card_fin]
  decide

/-- The pentagon is not bipartite. -/
theorem two_lt_chromaticNumber_pentagon :
    ((2 : ℕ) : ℕ∞) < (cycleGraph 5).chromaticNumber := by
  rw [chromaticNumber_pentagon]
  decide

/-- The chromatic number of the disjoint union of an edge and a triangle is `3`. -/
theorem chromaticNumber_edgeTriangle : edgeTriangle.chromaticNumber = 3 := by
  rw [chromaticNumber_sum, chromaticNumber_top, chromaticNumber_top, Fintype.card_fin,
    Fintype.card_fin]
  rfl

/-- **`Hom(K₂, G)` for the disjoint union `G` of an edge and a triangle** is the disjoint union of
two points and a circle. -/
theorem nonempty_homeomorph_edge_edgeTriangle :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj edgeTriangle.Adj ≃ₜ Fin 2 ⊕ Circle) := by
  obtain ⟨e⟩ := nonempty_homeomorph_complete_self (V := Fin 2) (W := Fin 2) rfl
  exact ⟨(homeomorphGraphSum connected_top ⟨0, 1, by simp⟩ _ _).symm.trans (e.sumCongr
    (((HomSp.completeHomeomorph (Fin 2) (Fin 3)).trans (DeletedProduct.sphereHomeomorph 1)).trans
      EuclideanSpace.sphereHomeomorphCircle))⟩

/-- **`Hom(K₃, G)` for the disjoint union `G` of an edge and a triangle** consists of six isolated
points. -/
theorem nonempty_homeomorph_triangle_edgeTriangle :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 3)).Adj edgeTriangle.Adj ≃ₜ Fin 6) := by
  obtain ⟨e⟩ := nonempty_homeomorph_complete_self (V := Fin 3) (W := Fin 3) rfl
  exact ⟨(homeomorphGraphSumOfIsEmpty connected_top ⟨0, 1, by simp⟩ (isEmpty_homSp_complete
    two_lt_chromaticNumber_triangle) _).symm.trans e⟩

/-- **`Hom(C₅, G)` for the disjoint union `G` of an edge and a triangle** is the disjoint union of
two circles. -/
noncomputable def pentagonEdgeTriangleHomeomorph :
    HomSp (cycleGraph 5).Adj edgeTriangle.Adj ≃ₜ Bool × Circle :=
  (homeomorphGraphSumOfIsEmpty (connected_cycleGraph_add_one) ⟨0, 1, by decide⟩
    (isEmpty_homSp_complete two_lt_chromaticNumber_pentagon) _).symm.trans
      pentagonTriangleHomeomorph.symm

/-- `H̃₀(Hom(K₂, G); 𝔽₂)` has dimension `2` for the disjoint union `G` of an edge and a triangle. -/
theorem finrank_reducedHomology_edge_edgeTriangle : Module.finrank Height.F
    ((reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj edgeTriangle.Adj))) = 2 := by
  obtain ⟨e⟩ := nonempty_homeomorph_edge_edgeTriangle
  let c : C(Fin 2 ⊕ Circle, Fin 2 ⊕ Unit) := ⟨Sum.map id fun _ => (), by fun_prop⟩
  have : Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj edgeTriangle.Adj) := ⟨e.symm (Sum.inl 0)⟩
  refine finrank_reducedHomology_zero Height.F (c.comp e)
    ((Function.surjective_id.sumMap fun _ => ⟨1, rfl⟩).comp e.surjective) fun x y h => ?_
  have key : ∀ p q : Fin 2 ⊕ Circle, c p = c q → Joined p q := by
    rintro (p | p) (q | q) h
    · obtain rfl : p = q := Sum.inl.inj h
      exact Joined.refl _
    · cases h
    · cases h
    · exact (PathConnectedSpace.joined p q).map continuous_inr
  simpa using (key _ _ h).map e.symm.continuous

/-- `H̃₀(Hom(K₃, G); 𝔽₂)` has dimension `5` for the disjoint union `G` of an edge and a triangle. -/
theorem finrank_reducedHomology_triangle_edgeTriangle : Module.finrank Height.F
    ((reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 3)).Adj edgeTriangle.Adj))) = 5 := by
  obtain ⟨e⟩ := nonempty_homeomorph_triangle_edgeTriangle
  have : Nonempty (HomSp (⊤ : SimpleGraph (Fin 3)).Adj edgeTriangle.Adj) := ⟨e.symm 0⟩
  refine finrank_reducedHomology_zero Height.F ⟨e, e.continuous⟩ e.surjective fun x y h => ?_
  obtain rfl := e.injective h
  exact Joined.refl _

/-- The homology test with `K₂` gives the bound `2` for the disjoint union of an edge and a
triangle. -/
theorem homologyTestBound_edge_edgeTriangle :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) edgeTriangle = 2 :=
  (homologyTestBound_sum connected_top ⟨0, 1, by simp⟩
    (HomSp.nonempty_iff.mpr ⟨RelHom.id _⟩)
    (HomSp.nonempty_iff.mpr ⟨⟨Fin.castSucc, fun h he => h (Fin.castSucc_injective _ he)⟩⟩)).trans
      (by rw [chromaticNumber_top, Fintype.card_fin]; rfl)

/-- The homology test with `K₃` gives the bound `3` for the disjoint union of an edge and a
triangle, which is the chromatic number. -/
theorem homologyTestBound_triangle_edgeTriangle :
    homologyTestBound (⊤ : SimpleGraph (Fin 3)) edgeTriangle = 3 :=
  (homologyTestBound_sum_of_isEmpty connected_top ⟨0, 1, by simp⟩ (isEmpty_homSp_complete
    two_lt_chromaticNumber_triangle)).trans (homologyTestBound_complete le_rfl)

/-- The homology test with `C₅` gives the bound `3` for the disjoint union of an edge and a
triangle, which is the chromatic number. -/
theorem homologyTestBound_pentagon_edgeTriangle :
    homologyTestBound (cycleGraph 5) edgeTriangle = 3 :=
  (homologyTestBound_congr (pentagonEdgeTriangleHomeomorph.trans
    pentagonTriangleHomeomorph).toHomotopyEquiv).trans homologyTestBound_pentagon_triangle

end TopComb.HomComplex
