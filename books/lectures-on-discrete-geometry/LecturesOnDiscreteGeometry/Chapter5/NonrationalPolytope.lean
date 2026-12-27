module

public import TopComb.Polytopes.FewVerticesTypes
public import TopComb.Polytopes.IrrationalDiagrams

/-!
# Chapter 5: A nonrational polytope and polytopes with few vertices

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.6, pp. 113–115.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

private noncomputable def ninePoints (i : Fin 9) : Fin 2 → ℝ :=
  perlesPoint (![0, 1, 2, 3, 4, 5, 6, 7, 11] i)

private def nineIndex : Fin 12 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 7, 5, 6, 7, 8]

private theorem perlesPoint_eq (i : Fin 12) : perlesPoint i = ninePoints (nineIndex i) := by
  fin_cases i <;> rfl

private theorem ninePoints_injective : Function.Injective ninePoints := by
  have h1 := goldenRoot_pos
  have h2 := goldenRoot_lt_one
  have h3 := goldenRoot_sq_add
  intro i j h
  have h4 := congrFun h 0
  have h5 := congrFun h 1
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (simp [ninePoints, perlesPoint] at h4 h5; done)
    | (exfalso; simp [ninePoints, perlesPoint] at h4 h5; nlinarith)

private theorem not_forall_collinear (q : Fin 9 → Fin 2 → ℚ) (hq : Function.Injective q) :
    ¬∀ i j l, Collinear ℚ {q i, q j, q l} ↔
      Collinear ℝ {ninePoints i, ninePoints j, ninePoints l} := by
  intro h
  obtain ⟨s, hs⟩ := exists_sq_add_eq_one_of_collinear (p := fun i => q (nineIndex i))
    (fun i j => by
      rw [perlesPoint_eq, perlesPoint_eq, hq.eq_iff, ninePoints_injective.eq_iff])
    (fun i j l => by
      rw [perlesPoint_eq, perlesPoint_eq, perlesPoint_eq]
      exact h _ _ _)
  exact rat_sq_add_ne_one s hs

/-- **Nine points without rational coordinates** (p. 113). There are nine distinct points in the
plane, not all on a line, such that no nine distinct points with rational coordinates have the same
collinear triples. -/
theorem page_113_nine_points :
    ∃ p : Fin 9 → Fin 2 → ℝ, Function.Injective p ∧ ¬Collinear ℝ (range p) ∧
      ∀ q : Fin 9 → Fin 2 → ℚ, Function.Injective q →
        ¬∀ i j l, Collinear ℚ {q i, q j, q l} ↔ Collinear ℝ {p i, p j, p l} := by
  refine ⟨ninePoints, ninePoints_injective, fun h => ?_, not_forall_collinear⟩
  refine not_forall_collinear (fun i => ![(i : ℕ), 0]) (fun i j hij => ?_) fun i j l =>
    ⟨fun _ => h.subset ?_, fun _ => ?_⟩
  · exact Fin.ext (by simpa using congrFun hij 0)
  · rintro _ (rfl | rfl | rfl) <;> exact mem_range_self _
  · refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨0, ![1, 0], ?_⟩
    rintro _ (rfl | rfl | rfl) <;> exact ⟨_, by ext k; fin_cases k <;> simp; rfl⟩

/-- **A nonrational polytope** (pp. 113–114). There is a polytope of dimension eight with twelve
vertices such that no polytope with an isomorphic face lattice has all its vertices with rational
coordinates. -/
theorem page_113_nonrational_polytope :
    ∃ P : Set (EuclideanSpace ℝ (Fin 8)), IsPolytope P ∧ affineDim P = 8 ∧
      (P.extremePoints ℝ).ncard = 12 ∧
      ∀ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q →
        Nonempty (FaceLattice P ≃o FaceLattice Q) →
          ¬∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q := by
  obtain ⟨x, -, -, hg⟩ := exists_perles
  exact ⟨convexHull ℝ (range x), isPolytope_convexHull_range x, affineDim_perles hg,
    ncard_extremePoints_perles hg, fun _ _ hQ ⟨e⟩ => not_hasRationalVertices_of_orderIso hg hQ e⟩

/-- **Polytopes with `d + 2` vertices** (Exercise 5.6.4, p. 115). There are `⌊d ^ 2 / 4⌋`
combinatorial types of polytopes of dimension `d` with `d + 2` vertices, and `⌊d / 2⌋` of them are
types of simplicial polytopes. -/
theorem exercise_5_6_4 (d : ℕ) :
    Nat.card (CombinatorialTypes d (d + 2)) = d ^ 2 / 4 ∧
      {T : CombinatorialTypes d (d + 2) | ∃ P : PolytopesWithVertices d (d + 2),
        P.type = T ∧ IsSimplicial P.1}.ncard = d / 2 :=
  ⟨natCard_combinatorialTypes d, ncard_simplicial_combinatorialTypes d⟩

end LecturesOnDiscreteGeometry
