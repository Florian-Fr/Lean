module

public import TomDieck.ChapterI.Section9Inverse
public import TopComb.TransformationGroups.InverseBundleExample.NumerableNotInvertible

/-!
# Chapter I, Section 9: the condition "numerable of finite type" in (9.7)

T. tom Dieck, *Transformation Groups*, I.9, Proposition (9.7) (p. 69): a `G`-vector bundle has an
inverse bundle if and only if it is numerable of finite type. By Definition (9.1) (p. 67) a bundle
is numerable if it is trivial over the sets of a `G`-numerable covering, and it is of finite type if
it is trivial over the sets of a finite open covering by `G`-sets.

In `proposition_I_9_7` the condition is a condition on one covering, which is finite and
`G`-numerable. Over paracompact Hausdorff spaces this is the same as the two conditions of (9.1)
together. We show that over other spaces it is stronger: `proposition_I_9_7_example` gives a real
line bundle over a Hausdorff space which is numerable and of finite type, but not numerable of
finite type, and which has no inverse bundle. The group `G` is an arbitrary compact Lie group with a
trivial action on the base space; for `G = 1` this is an ordinary line bundle.
-/

@[expose] public section

open TopComb TopComb.EquivariantVectorBundle

open scoped Manifold ContDiff

namespace TomDieck

/-- **An example to (9.7)** (p. 69). For every compact Lie group `G` there are a Hausdorff space `X`
with a trivial action of `G` and a real `G`-vector bundle `E` over `X` which is numerable and of
finite type in the sense of (9.1), but which is not trivial over the sets of a finite `G`-numerable
covering of `X` and has no inverse bundle. The space is `X = Y / {±1}` for the following space `Y`
with a free involution. Let `A(I)` be the one-point compactification of the discrete space
`I × {±1}`, and let `S` be the topological sum of the spheres `Sⁿ`; then
`Y = (A(I) × A(ℕ) ∖ {(∞, ∞)}) × S` for an uncountable set `I`, and `E = Y ×_{±1} ℝ`. -/
theorem proposition_I_9_7_example {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : ContinuousSMul G X)
      (E : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G X), T2Space X ∧ (∀ (g : G) (x : X), g • x = x) ∧
        E.IsNumerable ∧ E.IsFiniteType ∧ ¬ E.IsNumerableFiniteType ∧ ¬ ∃ F, E.IsInverse F := by
  obtain ⟨X, i1, i2, i3, E, h1, h2, h3, h4, h5⟩ :=
    DoubleCover.exists_numerable_finiteType_not_invertible G
  exact ⟨X, i1, i2, i3, E, h1, h2, h3, h4, fun h ↦ h5 ((proposition_I_9_7 I).2 h), h5⟩

end TomDieck
