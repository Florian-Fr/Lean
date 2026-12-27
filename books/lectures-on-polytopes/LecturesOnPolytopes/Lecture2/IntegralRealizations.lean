module

public import TopComb.Polytopes.RationalRealizations

/-!
# Lecture 2: integral realizations of simple and simplicial polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 2.5, pp. 65–66.

The combinatorial type of a simplicial polytope does not change if the vertices are moved slightly.
Hence the vertices can be moved to rational points, and a multiple of the polytope has integral
vertices. The polar of a rational polytope is rational, which gives the result for simple polytopes.
-/

public section

open Set Convex Filter Topology TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

/-- **Proposition 2.17** (p. 66). Every simple and every simplicial polytope `P` in `ℝ^d` is
combinatorially equivalent to a polytope in `ℝ^d` all of whose vertices have integral coordinates.
The dimension of `P` can be less than `d`. -/
theorem proposition_2_17 {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (h : IsSimple P ∨ IsSimplicial P) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) :=
  exists_integral_realization_of_le hP h
    ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)

/-- **Section 2.5, p. 66**, simplicial polytopes under small perturbations of the vertices. Let `P`
be a simplicial polytope of full dimension with the different vertices `v i`. If the points `w i`
are sufficiently close to the points `v i`, then they are different, they are the vertices of their
convex hull, and `v i ↦ w i` induces an isomorphism of the face lattices. -/
theorem page_66_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hint : (interior P).Nonempty) {ι : Type*} [Finite ι] {v : ι → E}
    (hv : P.extremePoints ℝ = range v) (hvi : Function.Injective v) :
    ∀ᶠ w in 𝓝 v, Function.Injective w ∧
      (convexHull ℝ (range w)).extremePoints ℝ = range w ∧
      ∃ e : FaceLattice P ≃o FaceLattice (convexHull ℝ (range w)),
        ∀ F i, w i ∈ (e F).1 ↔ v i ∈ F.1 :=
  hs.eventually_exists_orderIso hP hint hv hvi

end LecturesOnPolytopes
