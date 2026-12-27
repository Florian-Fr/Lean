module

public import TopComb.Polytope.HalfspaceDescription
public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.SimplexFaces

/-!
# Chapter 5: Polytopes, cubes and simplices

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.2, pp. 82–84.

`Convex.IsPolytope P` says that `P` is the convex hull of a finite set, `TauCeti.IsConvexPolyhedron
P` that `P` is the set of solutions of finitely many linear inequalities, and `Convex.affineDim P`
is the dimension of the affine hull of `P`. -/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 5.2.1** (p. 82). An H-polyhedron is an intersection of finitely many closed
half-spaces, and an H-polytope is a bounded H-polyhedron. A V-polytope is the convex hull of a
finite set. -/
theorem definition_5_2_1 (P : Set E) :
    (TauCeti.IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ), P = ⋂ i, {x | a i x ≤ b i}) ∧
      (IsPolytope P ↔ ∃ V : Set E, V.Finite ∧ P = convexHull ℝ V) := by
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨⟨?_, ?_⟩, ⟨fun ⟨S, hS⟩ => ⟨S, S.finite_toSet, hS.symm⟩, fun ⟨V, hV, h⟩ =>
    ⟨hV.toFinset, by rw [hV.coe_toFinset, h]⟩⟩⟩
  · rintro ⟨m, g, rfl⟩
    refine ⟨m, fun i => (g i).contLinear, fun i => -g i 0, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun i => ?_
    rw [show g i x = (g i).contLinear x + g i 0 from congrFun (g i).decomp x]
    constructor <;> intro h <;> linarith
  · rintro ⟨m, a, b, rfl⟩
    refine ⟨m, fun i => (a i).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i), ?_⟩
    ext x
    simp

/-- **Theorem 5.2.2** (p. 82). Every V-polytope is an H-polytope and every H-polytope is a
V-polytope. -/
theorem theorem_5_2_2 [FiniteDimensional ℝ E] {P : Set E} :
    IsPolytope P ↔ TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P := by
  rw [isPolytope_iff_isBounded_and_exists_halfspaces, (definition_5_2_1 P).1, and_comm]
  simp only [ofPred_forall]

/-- **The dimension** of a polytope (p. 83) is the dimension of its affine hull. -/
theorem page_83_dimension (P : Set E) :
    affineDim P = Module.finrank ℝ (affineSpan ℝ P).direction :=
  affineDim_eq_finrank_direction_affineSpan P

/-- **The cube** (p. 83). The `d`-dimensional cube is the convex hull of the points with coordinates
`1` and `-1`, it is given by the `2 d` inequalities `-1 ≤ x_i ≤ 1`, and it is the unit ball of the
maximum norm. -/
theorem page_83_cube (d : ℕ) :
    cube d = {x | ∀ i, -1 ≤ x i ∧ x i ≤ 1} ∧
      cube d = convexHull ℝ {x | ∀ i, x i = 1 ∨ x i = -1} ∧ cube d = {x | ‖x‖ ≤ 1} ∧
      IsPolytope (cube d) ∧ affineDim (cube d) = d := by
  refine ⟨?_, cube_eq_convexHull d, ?_, isPolytope_cube d, affineDim_cube d⟩ <;> ext x
  · simp only [mem_cube, abs_le, mem_ofPred_eq]
  · simp [cube]

/-- **Definition 5.2.3** (p. 84). A simplex is the convex hull of an affinely independent point set.
The simplex spanned by `d + 1` such points has dimension `d`, and the points are its vertices. -/
theorem definition_5_2_3 [FiniteDimensional ℝ E] {P : Set E} :
    (IsSimplex P ↔ ∃ S : Finset E, AffineIndependent ℝ ((↑) : S → E) ∧
      convexHull ℝ (S : Set E) = P) ∧
      ∀ (S : Finset E) (d : ℕ), AffineIndependent ℝ ((↑) : S → E) → S.card = d + 1 →
        affineDim (convexHull ℝ (S : Set E)) = d ∧
          (convexHull ℝ (S : Set E)).extremePoints ℝ = S := by
  refine ⟨isSimplex_iff_exists, fun S d hS hd => ⟨finrank_vectorSpan_convexHull hS hd, ?_⟩⟩
  refine Subset.antisymm extremePoints_convexHull_subset fun v hv => ?_
  have h := isExposed_convexHull_subset (s := (S : Set E)) hS (singleton_subset_iff.2 hv)
  rw [convexHull_singleton] at h
  exact h.isExtreme.extremePoints_subset_extremePoints (by simp)

/-- **The regular simplex** (p. 84). The convex hull of the standard basis vectors of `ℝ^(d+1)` is a
simplex of dimension `d`, and its vertices have pairwise distance `√2`. -/
theorem page_84_regular_simplex (d : ℕ) :
    AffineIndependent ℝ (fun i : Fin (d + 1) => EuclideanSpace.single i (1 : ℝ)) ∧
      affineDim (convexHull ℝ (range fun i : Fin (d + 1) => EuclideanSpace.single i (1 : ℝ))) = d ∧
      ∀ i j : Fin (d + 1), i ≠ j →
        dist (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = √2 := by
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
  have h := ho.linearIndependent.affineIndependent
  refine ⟨h, ?_, fun i j hij => ?_⟩
  · rw [affineDim, vectorSpan_convexHull]
    exact h.finrank_vectorSpan (by simp)
  · rw [dist_eq_norm, eq_comm, Real.sqrt_eq_iff_mul_self_eq zero_le_two (norm_nonneg _), ← sq,
      norm_sub_sq_real, ho.2 hij, ho.1, ho.1]
    norm_num

end LecturesOnDiscreteGeometry
