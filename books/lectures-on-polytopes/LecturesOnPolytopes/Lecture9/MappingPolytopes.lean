module

public import LecturesOnPolytopes.Lecture0.BirkhoffFacets
public import TopComb.Polytopes.MappingPolytopes
public import TopComb.Polytopes.StochasticMatrices

/-!
# Lecture 9: mapping polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 9.4, pp. 319–320.

The pair `(A, z)` stands for the affine map `x ↦ A x + z`. A matrix `M` with the rows `M i` stands
for the linear map `x ↦ x ᵥ* M` that sends the unit vector `e i` to `M i`. The simplex `Δ` with the
vertices `e i` is `TopComb.simplex`.
-/

public section

open Module Set Convex Matrix TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {P : Set V} {Q : Set W}

/-- **Definition 9.16** (p. 319). For polytopes `P` and `Q` of full dimension the pairs `(A, z)`
such that `x ↦ A x + z` maps `P` to `Q` form a polytope of the dimension `(p + 1) q`. -/
theorem definition_9_16 (hP : IsPolytope P) (hPi : (interior P).Nonempty) (hQ : IsPolytope Q)
    (hQi : (interior Q).Nonempty) :
    mappingPolytope P Q = {f | ∀ x ∈ P, f.1 x + f.2 ∈ Q} ∧ IsPolytope (mappingPolytope P Q) ∧
      affineDim (mappingPolytope P Q) = (finrank ℝ V + 1) * finrank ℝ W :=
  ⟨rfl, isPolytope_mappingPolytope hP hQ (affineSpan_eq_top_of_nonempty_interior
    (hPi.mono (interior_mono (subset_convexHull ℝ P)))),
    affineDim_mappingPolytope hP hQ.convex hQi⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **Examples 9.17 (i), a point** (p. 319): if `P` is a point, the mapping polytope is isomorphic
to `Q`. -/
theorem example_9_17_i_point [Subsingleton V] (hP : P.Nonempty) :
    ∃ e : ((V →L[ℝ] W) × W) ≃ₗ[ℝ] W, e '' mappingPolytope P Q = Q :=
  let ⟨e, _, h⟩ := exists_linearEquiv_mappingPolytope_point hP
  ⟨e, h⟩

/-- **Examples 9.17 (i), a simplex** (p. 319): for a simplex with the vertices `b 0, …, b p` the
images of the vertices give a linear isomorphism of the mapping polytope with `Q ^ (p + 1)`. -/
theorem example_9_17_i {p : ℕ} (b : AffineBasis (Fin (p + 1)) ℝ V) (hQ : IsPolytope Q) :
    ∃ e : ((V →L[ℝ] W) × W) ≃ₗ[ℝ] (Fin (p + 1) → W), (∀ f i, e f i = f.1 (b i) + f.2) ∧
      e '' mappingPolytope (convexHull ℝ (range b)) Q = univ.pi fun _ => Q :=
  exists_linearEquiv_mappingPolytope_simplex b.ind b.tot hQ.convex

/-- **Examples 9.17 (ii), the matrices** (p. 319). Every affine map from the hyperplane `H` of the
points with coordinate sum `1` to itself is given by exactly one matrix with row sums `1`. -/
theorem example_9_17_ii_matrix {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hf : ∀ x, ∑ i, x i = 1 → ∑ i, f x i = 1) :
    ∃! M : Matrix (Fin d) (Fin d) ℝ,
      (∀ i, ∑ j, M i j = 1) ∧ ∀ x, ∑ i, x i = 1 → x ᵥ* M = f x :=
  existsUnique_matrix f hf

/-- **Examples 9.17 (ii)** (p. 319). The matrices that map the simplex `Δ` to itself are the
matrices whose rows belong to `Δ`, that is, the nonnegative matrices with row sums `1`. They form
the product of `d` copies of `Δ`. -/
theorem example_9_17_ii (d : ℕ) :
    {M : Matrix (Fin d) (Fin d) ℝ | MapsTo (fun x => x ᵥ* M) (simplex (Fin d)) (simplex (Fin d))} =
        {M | ∀ i, M i ∈ simplex (Fin d)} ∧
      {M : Matrix (Fin d) (Fin d) ℝ | ∀ i, M i ∈ simplex (Fin d)} =
        {M | (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1} ∧
        {M : Matrix (Fin d) (Fin d) ℝ | ∀ i, M i ∈ simplex (Fin d)} =
          univ.pi fun _ : Fin d => simplex (Fin d) := by
  refine ⟨ext fun M => mapsTo_simplex_iff, ext fun M => ?_, ext fun M => ?_⟩
  · exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  · exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

/-- **Examples 9.17 (iii)** (p. 320). The matrices that map the simplex `Δ` to itself and fix its
barycenter are the nonnegative matrices with row sums and column sums `1`, and they form the
Birkhoff polytope, the convex hull of the permutation matrices. -/
theorem example_9_17_iii (d : ℕ) :
    {M : Matrix (Fin d) (Fin d) ℝ | MapsTo (fun x => x ᵥ* M) (simplex (Fin d)) (simplex (Fin d)) ∧
        (fun _ => (d : ℝ)⁻¹) ᵥ* M = fun _ => (d : ℝ)⁻¹} =
      {M | (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ ∀ j, ∑ i, M i j = 1} ∧
    {M : Matrix (Fin d) (Fin d) ℝ | MapsTo (fun x => x ᵥ* M) (simplex (Fin d)) (simplex (Fin d)) ∧
        (fun _ => (d : ℝ)⁻¹) ᵥ* M = fun _ => (d : ℝ)⁻¹} =
      convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ) := by
  have h := setOf_mapsTo_barycenter_eq_doublyStochastic (n := Fin d)
  rw [Fintype.card_fin] at h
  refine ⟨?_, by rw [h, birkhoff_eq_doublyStochastic]⟩
  rw [h]
  exact ext fun M => mem_doublyStochastic_iff_sum

end LecturesOnPolytopes
