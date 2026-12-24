module

public import TopComb.Mackey.OrbitExamples.ReflectedWave

/-!
# Chapter II, Section 9: the isomorphism (9.9) for general `G`-spaces

T. tom Dieck, *Transformation Groups*, II, Exercise (9.16.4), p. 167. The conventions are those of
`TomDieck.ChapterII.Section9Uniqueness`: `M(S) = Abb(S/G, K)` is `MackeyFunctor.orbitFunctions G K`,
`H_n(X, A; M)` is `(M.bredonHomology n).obj P` for the pair `P = (X, A)`, and `H_n(X/G, A/G; K)` is
`orbitHomology K n P`.

The example is the compact set `X = {(t, y) | 0 ≤ t ≤ 1, |y| = |t sin (π/t)|}` in the plane with the
reflection `(t, y) ↦ (t, -y)`, a sequence of circles of which each touches the next, which converges
to a point. Its orbit space is the interval `[0, 1]`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.GSpacePair

namespace TomDieck

/-- **Exercise (9.16.4)**, second question (p. 167): the isomorphism (9.9) does not extend to all
compact metrizable `G`-spaces `X`, for the group `G` with two elements and `K = ℤ/2`. There is an
example `X` in the plane for which `H_1(X; M)` and `H_1(X/G; K)` are not isomorphic. -/
theorem exercise_II_9_16_4_compact :
    ∃ P : GSpacePair ℤˣ, P.sub = ∅ ∧ CompactSpace P.carrier ∧ T2Space P.carrier ∧
      (∃ j : P.carrier → ℝ × ℝ, Topology.IsClosedEmbedding j) ∧
      IsEmpty (((MackeyFunctor.orbitFunctions ℤˣ (ZMod 2)).bredonHomology 1).obj P ≃+
        orbitHomology (ZMod 2) 1 P) :=
  ⟨wavePair, rfl, inferInstanceAs (CompactSpace ReflectedWave),
    inferInstanceAs (T2Space ReflectedWave),
    ⟨Subtype.val, isCompact_reflectedWave.isClosed.isClosedEmbedding_subtypeVal⟩,
    isEmpty_equiv_reflectedWave⟩

end TomDieck
