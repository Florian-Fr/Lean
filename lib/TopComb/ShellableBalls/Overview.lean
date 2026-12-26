module

public import TopComb.ShellableBalls.BoundarySpheres
public import TopComb.StellarMoves.Alexander

/-!
# Boundaries of shellable balls: overview

* `isCombinatorialSphere_iff_exists_shellable_ball` and
  `isCombinatorialSphere_iff_exists_shellable_ball_sum`: **the combinatorial spheres are the
  boundaries of the shellable combinatorial balls** (Pachner). The boundary is equal to the given
  complex, with the same vertices; all additional vertices are in the interior of the ball.
* `isPLSphere_iff_exists_shellable_ball`: the same with the standard realizations. The polyhedron of
  a finite complex is a piecewise linear sphere if and only if the complex is the boundary of a
  shellable complex whose polyhedron is a piecewise linear ball.
* `isCombinatorialBall_sup_simplex` and `isShellable_sup_simplex_of_link`: the step of the proof,
  which adds one simplex to a shellable ball and changes the boundary by a bistellar move.
* `mem_manifoldBoundary_iff_encard`: a description of the boundary by the numbers of facets that
  contain a given ridge.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.ShellableBalls

/-- **Pachner's theorem on shellable balls, for realizations.** The standard realization of the
complex `K` on the finite set `ι` is a piecewise linear sphere of dimension `n` if and only if `K`
is the boundary of a shellable complex on a set `ι ⊕ {0, …, m - 1}` whose realization is a piecewise
linear ball of dimension `n + 1`. -/
theorem isPLSphere_iff_exists_shellable_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    IsPLSphere n (realizedCoords K) ↔
      ∃ (m : ℕ) (B : PreAbstractSimplicialComplex (ι ⊕ Fin m)),
        IsPLBallE (n + 1) (realizedCoords B) ∧ B.IsShellable (n + 1) ∧
          B.manifoldBoundary = K.map Sum.inl := by
  simp only [← StellarMoves.isCombinatorialSphere_iff_isPLSphere,
    ← StellarMoves.isCombinatorialBall_iff_isPLBall]
  exact isCombinatorialSphere_iff_exists_shellable_ball_sum

end TopComb.ShellableBalls
