module

public import TopComb.StellarMoves.SphereLinks
public import TopComb.Unknot.FaceGlue

/-!
# Section 12: PL balls and PL spheres

A. Björner, *Topological methods*, item 12.2, statements (1)–(3), p. 1860.

In (1) and (2), PL balls and PL spheres are subsets of a finite-dimensional real normed space `E`:
`IsPLBallE d B` says that `B` is PL homeomorphic to the cube `[0, 1]^d`, and `IsPLSphere d S` says
that `S` is PL homeomorphic to the boundary of the cube `[0, 1]^{d+1}`. The set `plBoundary d B` is
the boundary of the ball `B`. In (3), a PL sphere is an abstract simplicial complex that finitely
many stellar subdivisions and their inverses, up to a renaming of the vertices, change to the
boundary of a simplex.
-/

public section

open Set TopComb PreAbstractSimplicialComplex

namespace TopologicalMethods

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **12.2 (1)** (Newman's theorem, p. 1860): the closure of the complement of a PL `d`-ball `B` in
a PL `d`-sphere `S` is a PL `d`-ball. It has the same boundary as `B` and meets `B` in this
boundary. -/
theorem item_12_2_complement {d : ℕ} {S B : Set E} (hS : IsPLSphere d S) (hB : IsPLBallE d B)
    (hBS : B ⊆ S) : IsPLBallE d (closure (S \ B)) ∧
      plBoundary d (closure (S \ B)) = plBoundary d B ∧ closure (S \ B) ∩ B = plBoundary d B :=
  UKCollar.ballComplementStmt d E S B hS hB hBS

/-- **12.2 (2)** (p. 1860), for `d = m + 2 ≥ 2`: the union of two PL `d`-balls whose intersection is
a PL `(d - 1)`-ball in the boundary of both balls is a PL `d`-ball. -/
theorem item_12_2_union {m : ℕ} {B₁ B₂ : Set E} (h₁ : IsPLBallE (m + 2) B₁)
    (h₂ : IsPLBallE (m + 2) B₂) (h : IsPLBallE (m + 1) (B₁ ∩ B₂))
    (hb₁ : B₁ ∩ B₂ ⊆ plBoundary (m + 2) B₁) (hb₂ : B₁ ∩ B₂ ⊆ plBoundary (m + 2) B₂) :
    IsPLBallE (m + 2) (B₁ ∪ B₂) :=
  (h₁.union_of_face h₂ h rfl hb₁ hb₂).1

/-- **12.2 (3)** (p. 1860): the link of a face of a simplicial PL sphere is a PL sphere of smaller
dimension; the link of a facet has no faces. -/
theorem item_12_2_link {V : Type*} [DecidableEq V] {Δ : PreAbstractSimplicialComplex V} {n : ℕ}
    (h : IsCombinatorialSphere Δ n) {σ : Finset V} (hσ : σ ∈ Δ) :
    link Δ σ = ⊥ ∨ ∃ k < n, IsCombinatorialSphere (link Δ σ) k :=
  StellarMoves.link_eq_bot_or_isCombinatorialSphere h hσ

end TopologicalMethods
