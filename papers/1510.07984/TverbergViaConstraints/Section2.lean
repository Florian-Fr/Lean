module

public import TopComb.Barycenter.Dobbins

@[expose] public section

/-!
# Section 2 of arXiv:1510.07984

Theorem 2.1, Dobbins' theorem on barycenters of points in polytope skeleta: if `P` is a
`d`-polytope and `k, r ≥ 1` with `d ≤ k r`, every point of `P` is the barycenter of `r` points of
the `k`-skeleton `P^{(k)}`.

Polytopes are convex hulls of finite sets (`Convex.IsPolytope`), here in `ℝ^d`; the dimension of
a set is the dimension of its affine span (`Convex.affineDim`); `TopComb.Polytope.skeleton P k` is
the union of the nonempty faces of `P` of dimension at most `k`. The proof is the library's
`TopComb.Polytope.exists_barycenter_mem_skeleton`, stated there for every polytope with
`dim P ≤ k r` in a finite-dimensional real normed space. It follows the paper's constraint method:
the prime-power case from the `(r−2)`-connectivity of the `(r−1)`-skeleton of the polytope
`{x ∈ P^r | ∑ xᵢ = r p}`, and general `r` by induction over its prime factorization.
-/

noncomputable section

open TopComb.Polytope

namespace TverbergViaConstraints

/-- **Theorem 2.1** of arXiv:1510.07984 (Dobbins, arXiv:1312.4411, Theorem 1): let `P ⊂ ℝ^d` be
a `d`-polytope and `k, r ≥ 1` with `d ≤ k r`. Then every point `p ∈ P` is the barycenter
`p = (x₁ + ⋯ + x_r) / r` of `r` points `x₁, …, x_r` of the `k`-skeleton `P^{(k)}`. -/
theorem theorem_2_1 {d k r : ℕ} (_hk : 1 ≤ k) (hr : 1 ≤ r) (hdkr : d ≤ k * r)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P = d) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    ∃ x : Fin r → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ skeleton P k) ∧
      (r : ℝ)⁻¹ • ∑ i, x i = p :=
  exists_barycenter_mem_skeleton hr hP (by rw [hdim, mul_comm]; exact hdkr) hp

end TverbergViaConstraints
