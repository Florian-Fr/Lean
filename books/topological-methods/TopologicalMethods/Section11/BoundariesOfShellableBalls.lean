module

public import TopComb.ShellableBalls.Overview

/-!
# Section 11: PL spheres as boundaries of shellable balls

A. Björner, *Topological methods*, item 11.10 (i), p. 1857.

A simplicial PL sphere of dimension `d` is a `PreAbstractSimplicialComplex` with the property
`IsCombinatorialSphere K d`: stellar subdivisions and their inverses transform it into the boundary
of a simplex, up to the names of the vertices. The property `IsCombinatorialBall B d` is the same
with a simplex. By `theorem_11_4_realization` these are the finite complexes whose polyhedra are PL
spheres and PL balls. The property `B.IsShellable d` is shellability in dimension `d` as in 11.2.

The ball for the complex `K` with vertices in `ι` has its vertices in `ι ⊕ Fin m`, the disjoint
union of `ι` and a finite set of new vertices. Its boundary is the complex `K` itself, included by
`Sum.inl`, so that no vertex is renamed and no new vertex is in the boundary.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb

namespace TopologicalMethods

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **11.10** (i) (p. 1857), Pachner's theorem: every simplicial PL sphere `K` of dimension `d` is
the boundary of a shellable ball `B`. Here `B` is a PL ball of dimension `d + 1`. The last
condition says that `K` is the boundary: the faces of `K` are the nonempty subsets of the `d`-faces
of `B` that are contained in exactly one `(d + 1)`-face of `B`. -/
theorem item_11_10_i_pachner (hK : IsCombinatorialSphere K d) :
    ∃ (m : ℕ) (B : PreAbstractSimplicialComplex (ι ⊕ Fin m)),
      IsCombinatorialBall B (d + 1) ∧ B.IsShellable (d + 1) ∧
        ∀ σ, σ ∈ K.map Sum.inl ↔ σ.Nonempty ∧ ∃ ρ ∈ B, σ ⊆ ρ ∧ ρ.card = d + 1 ∧
          {τ | τ ∈ B ∧ ρ ⊆ τ ∧ τ.card = d + 2}.encard = 1 := by
  obtain ⟨m, B, hB, hs, hb⟩ :=
    ShellableBalls.isCombinatorialSphere_iff_exists_shellable_ball_sum.1 hK
  exact ⟨m, B, hB, hs, fun σ => by
    rw [← hb, ShellableBalls.mem_manifoldBoundary_iff_encard hB.isCombinatorialManifold]⟩

/-- **11.10** (i) (p. 1857), Pachner's theorem with the converse: a complex `K` is a PL sphere of
dimension `d` if and only if it is the boundary of a shellable PL ball. `manifoldBoundary B`
consists of the faces of `B` whose links are balls. -/
theorem item_11_10_i_pachner_iff :
    IsCombinatorialSphere K d ↔ ∃ (m : ℕ) (B : PreAbstractSimplicialComplex (ι ⊕ Fin m)),
      IsCombinatorialBall B (d + 1) ∧ B.IsShellable (d + 1) ∧
        B.manifoldBoundary = K.map Sum.inl :=
  ShellableBalls.isCombinatorialSphere_iff_exists_shellable_ball_sum

/-- **11.10** (i) (p. 1857), Pachner's theorem for polyhedra: the standard realization of a complex
`K` on a finite set is a PL sphere of dimension `d` if and only if `K` is the boundary of a
shellable complex whose standard realization is a PL ball of dimension `d + 1`. -/
theorem item_11_10_i_pachner_realization [Fintype ι] :
    IsPLSphere d (realizedCoords K) ↔
      ∃ (m : ℕ) (B : PreAbstractSimplicialComplex (ι ⊕ Fin m)),
        IsPLBallE (d + 1) (realizedCoords B) ∧ B.IsShellable (d + 1) ∧
          B.manifoldBoundary = K.map Sum.inl :=
  ShellableBalls.isPLSphere_iff_exists_shellable_ball

end TopologicalMethods
