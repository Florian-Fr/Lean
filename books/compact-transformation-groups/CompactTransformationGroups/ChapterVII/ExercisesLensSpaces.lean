module

public import TopComb.CechBorel.LensSpaceActions.LensActions
public import TopComb.CechBorel.LensSpaceActions.SphereProductInvolutions

/-!
# Chapter VII: exercises on lens spaces and on `S³ × S⁵`

Bredon, *Introduction to Compact Transformation Groups*, Exercises VII.8, VII.9 (p. 429) and VII.13
(p. 430). Spaces with a group action are paracompact Hausdorff spaces in the lowest universe, and
"finitistic" is `TopComb.Cech.Finitistic`.

* `X ∼_p Lᵐ` is `IsCohomologyLensSpace p X m`: there is a class `a ∈ Ȟ¹(X; ℤ_p)` such that, for
  `b = β_p(a)`, the ring `Ȟ^*(X; ℤ_p)` is `ℤ_p[a, b]/(a², bⁿ⁺¹)` for `m = 2n + 1` and
  `ℤ_p[a, b]/(a², bⁿ⁺¹, a bⁿ)` for `m = 2n`. The ring is described by its relations and by the basis
  `bʲ`, `a bʲ`. The Bockstein operation `β_p` is `Cech.modBockstein p`, the connecting map of
  `0 → ℤ → ℤ → ℤ_p → 0` followed by the reduction mod `p`.
* An action of `ℤ_p` is an action of a group `G` of order `p`.
* A component of the fixed set `F` is an element `C` of `ConnectedComponents F`, and
  `componentSet C` is the subspace of its points.
* The unit sphere `Sⁿ` is the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, `ℝP³` is
  `TauCeti.RealProjectiveSpace 3`, and `H³(S³ × S⁵; ℤ)` is the Čech cohomology group.

The results:

* Exercise 8: `exercise_VII_8`.
* Exercise 9: `exercise_VII_9`.
* Exercise 13: `exercise_VII_13`.
-/

@[expose] public section

namespace CompactTransformationGroups

open MulAction TopComb TopComb.Cech TopComb.CechBorel

section LensSpaces

variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}

/-- **Exercise VII.8** (p. 429). Let `p` be an odd prime and let `ℤ_p` act on the finitistic space
`X ∼_p L²ⁿ⁺¹`. Then `F` is empty or the union of at most `p` components `F_i ∼_p L^{2k_i+1}`, which
are open and closed in `F`, with `∑ (k_i + 1) = n + 1`. -/
theorem exercise_VII_8 (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsCohomologyLensSpace p X (2 * n + 1)) :
    fixedPoints G X = ∅ ∨
      Finite (ConnectedComponents (fixedPoints G X)) ∧
        Nat.card (ConnectedComponents (fixedPoints G X)) ≤ p ∧
        (∀ C : ConnectedComponents (fixedPoints G X), IsClopen (componentSet C)) ∧
        ∃ k : ConnectedComponents (fixedPoints G X) → ℕ,
          (∀ C, IsCohomologyLensSpace p (componentSet C) (2 * k C + 1)) ∧
            ∑ᶠ C, (k C + 1) = n + 1 :=
  lens_fixedPoints_odd hG hp hX h

/-- **Exercise VII.9** (p. 429). Let `p` be an odd prime and let `ℤ_p` act on the finitistic space
`X ∼_p L²ⁿ`. Then `F` is not empty and the union of at most `p` components `F_i`, which are open and
closed in `F`. One of them is `F_1 ∼_p L^{2k_1}`, the others are `F_i ∼_p L^{2k_i+1}`, and
`∑ (k_i + 1) = n + 1`. -/
theorem exercise_VII_9 (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsCohomologyLensSpace p X (2 * n)) :
    (fixedPoints G X).Nonempty ∧
      Finite (ConnectedComponents (fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (fixedPoints G X)) ≤ p ∧
      (∀ C : ConnectedComponents (fixedPoints G X), IsClopen (componentSet C)) ∧
      ∃ (C₁ : ConnectedComponents (fixedPoints G X))
        (k : ConnectedComponents (fixedPoints G X) → ℕ),
        IsCohomologyLensSpace p (componentSet C₁) (2 * k C₁) ∧
          (∀ C, C ≠ C₁ → IsCohomologyLensSpace p (componentSet C) (2 * k C + 1)) ∧
            ∑ᶠ C, (k C + 1) = n + 1 :=
  lens_fixedPoints_even hG hp hX h

end LensSpaces

/-- **Exercise VII.13** (p. 430). Let `T` be an involution on `S³ × S⁵` whose fixed point set is
homeomorphic to `ℝP³`. Then `T` acts nontrivially on `H³(S³ × S⁵; ℤ)`. -/
theorem exercise_VII_13
    {T : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1}
    (hT : Continuous T) (hTT : Function.Involutive T)
    (hF : Nonempty ({x | T x = x} ≃ₜ TauCeti.RealProjectiveSpace 3)) :
    ∃ y : CohomologyGroup ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1) 3, groupMap hT 3 y ≠ y :=
  involution_sphereProduct_projective hT hTT hF

end CompactTransformationGroups
