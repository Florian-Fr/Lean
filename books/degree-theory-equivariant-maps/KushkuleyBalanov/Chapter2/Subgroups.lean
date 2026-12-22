module

public import TopComb.TransformationGroups.LargeFiniteSubgroups
public import TopComb.TransformationGroups.PadicAction
public import TopComb.TransformationGroups.RationalDual

/-!
# Chapter 2. Finite subgroups and algebraic actions

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§§2.2–2.3, pp. 39–40.

The compact Lie hypothesis matters for the unbounded-order conclusion.
`TopComb.rationalDual` is a compact Hausdorff group that is not totally disconnected
and has only the trivial finite subgroup.
-/

@[expose] public section

open Metric

namespace KushkuleyBalanov

/-- **Lemma 2.3**, compact Lie case. An infinite compact Lie group has finite subgroups
of arbitrarily large order. -/
theorem lemma_2_3 {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [Infinite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (n : ℕ) :
    ∃ H : Subgroup G, Finite H ∧ n < Nat.card H :=
  TopComb.exists_large_finite_subgroup hG n

/-- **Lemma 2.4**. The additive group of the p-adic integers embeds algebraically in
the homeomorphism group of a positive-dimensional sphere. -/
theorem lemma_2_4 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ φ : Multiplicative ℤ_[p] →* (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), Function.Injective φ :=
  TopComb.exists_injective_padicInt_homeomorph_sphere p hn

end KushkuleyBalanov
