module

public import KushkuleyBalanov.Chapter1.Actions
public import KushkuleyBalanov.Chapter1.ExtendablePairs
public import TopComb.TransformationGroups.WeylDimension

/-!
# Chapter 1. Dimension of orbit spaces

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 16 and
29. Morita's theorem `dim (Y × ℝᵈ) = dim Y + d` for metrizable `Y` determines the dimension of the
orbit space of a free action of a compact Lie group.

* `lemma_1_5`: `dim X = dim (X/G) + dim G` for a free action on a metrizable space `X`;
* `corollary_1_6`: the pair `(X, Y)` is extendable if `Y^{G_x}` is
  `(dim X^{G_x} - dim W(G_x))`-connected for each `x` outside the first stage of the filtration;
* `corollary_1_6_weyl`: connectivity in degrees less than `dim X^{G_x} - dim W(G_x)` suffices.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

/-- **Lemma 1.5** (p. 16). For a free action of a compact Lie group `G` on a metrizable space `X`,
`dim X = dim (X/G) + dim G`. The space may be infinite-dimensional. -/
theorem lemma_1_5 {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hf : ∀ x : X, stabilizer G x = ⊥) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G :=
  coveringDim_eq_orbitRel_quotient_add_of_free hG hf

variable {G : Type*} [Group G] {m : ℕ} {H : Fin (m + 1) → Subgroup G} {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [MetrizableSpace X] [MetrizableSpace Y] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- **Corollary 1.6** (p. 29) with a weaker connectivity assumption. Let the compact Lie group `G`
act on the metric spaces `X` and `Y` with finitely many orbit types. Suppose that there is an
equivariant map from the first stage of the filtration of `X` to the first stage of the filtration
of `Y`, and that for each `x` outside the first stage there is a number `n` with
`dim X^{G_x} ≤ n + dim W(G_x)` such that `Y^{G_x}` is locally and globally `k`-connected for each
`k < n`. Then `(X, Y)` is an extendable pair. -/
theorem corollary_1_6_weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsAdmissibleIndexing H X Y)
    (h₁ : ∃ f : C(orbitTypeStage X H 0, orbitTypeStage Y H 0),
      ∀ (g : G) (x : orbitTypeStage X H 0), f (g • x) = g • f x)
    (hd : ∀ x ∉ orbitTypeStage X H 0, ∃ n : ℕ,
      coveringDim (fixedSubMulAction (stabilizer G x) X) ≤
        n + coveringDim (WeylGroup (stabilizer G x)) ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y)) :
    IsExtendablePair H X Y := by
  refine corollary_1_6_strata hG h h₁ fun x hx => ?_
  obtain ⟨n, hn, hl, hc⟩ := hd x hx
  refine ⟨n, ?_, hl, hc⟩
  have hH : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  exact hasCoveringDimLE_quotientPointsOfType_of_fixed_le hG hH hn

/-- **Corollary 1.6** (p. 29). Let the compact Lie group `G` act on the metric spaces `X` and `Y`
with finitely many orbit types. Suppose that there is an equivariant map from the first stage of
the filtration of `X` to the first stage of the filtration of `Y`, and that for each `x` outside
the first stage `Y^{G_x}` is locally and globally `k`-connected for each
`k ≤ dim X^{G_x} - dim W(G_x)`; the number `n` below is an upper bound for this difference. Then
`(X, Y)` is an extendable pair. -/
theorem corollary_1_6 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsAdmissibleIndexing H X Y)
    (h₁ : ∃ f : C(orbitTypeStage X H 0, orbitTypeStage Y H 0),
      ∀ (g : G) (x : orbitTypeStage X H 0), f (g • x) = g • f x)
    (hd : ∀ x ∉ orbitTypeStage X H 0, ∃ n : ℕ,
      coveringDim (fixedSubMulAction (stabilizer G x) X) ≤
        n + coveringDim (WeylGroup (stabilizer G x)) ∧
      IsLocallyConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y)) :
    IsExtendablePair H X Y :=
  corollary_1_6_weyl hG h h₁ fun x hx => by
    obtain ⟨n, hn, hl, hc⟩ := hd x hx
    exact ⟨n, hn, hl.mono (Nat.le_succ n), hc.mono (Nat.le_succ n)⟩

end KushkuleyBalanov
