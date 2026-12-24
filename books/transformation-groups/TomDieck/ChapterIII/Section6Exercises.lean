module

public import TopComb.GCW.LefschetzCompact.FreeActions
public import TopComb.GCW.LefschetzCompact.FixedPointSum

/-!
# Chapter III, Section 6: Exercises 1–4 of (6.17)

T. tom Dieck, *Transformation Groups*, III (6.17), pp. 223–225: Euler characteristics and Lefschetz
numbers for finite groups acting on Euclidean neighbourhood retracts.

* `Cech.cohomologyCompactSupport X M i` is the cohomology with compact support `H_cⁱ(X; M)`, the
  Čech cohomology of the pair `(X⁺, ∞)`. It is used in Exercises 1 and 2, where the book takes
  Alexander–Spanier cohomology with compact support.
* `gradedEulerChar k V = ∑ᵢ (-1)ⁱ dim Vᵢ`, and `Cech.eulerChar X ∅ = ∑ᵢ (-1)ⁱ rank Ȟⁱ(X; ℤ)`; for a
  compact space this is also the Euler characteristic with rational coefficients
  (`Cech.eulerChar_eq_gradedEulerChar_rat`).
* `Cech.lefschetzNumber ∅ (Cech.smulMap g) = ∑ᵢ (-1)ⁱ Tr(g, Ȟⁱ(X; ℚ))` is the Lefschetz number
  `L(g, X)`.
* `IsGENR G X` says that `X` is a `G`-ENR.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech Set
open scoped OnePoint

namespace TomDieck

universe u v

/-- **III (6.17), Exercise 1** (p. 223): let the finite `p`-group `G` act freely on the locally
compact Hausdorff space `X`, for instance on a `G`-ENR `X`, and let `H_c*(X; 𝔽_p)` be
finite-dimensional. Then the Euler characteristic `χ(X/G; 𝔽_p)` is defined, and
`χ(X; 𝔽_p) = |G| χ(X/G; 𝔽_p)`. -/
theorem exercise_III_6_17_1 {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x)
    (h : GradedFG (ZMod p) fun j =>
      (cohomologyCompactSupport X (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :
    (GradedFG (ZMod p) fun j => (cohomologyCompactSupport (orbitRel.Quotient G X)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) ∧
      gradedEulerChar (ZMod p) (fun j =>
          (cohomologyCompactSupport X (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        Nat.card G * gradedEulerChar (ZMod p) (fun j => (cohomologyCompactSupport
          (orbitRel.Quotient G X) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :=
  gradedEulerChar_compactSupport_eq_card_mul hG hfree h

/-- **III (6.17), Exercise 2** (p. 224): let the finite group `G` act freely on the locally compact
Hausdorff space `X`, for instance on a `G`-ENR `X`, and let `H_c*(X; ℤ)` be finitely generated. Then
`χ(X/G; ℚ)` is defined, and `χ_G(X; ℚ) = ∑ (-1)ⁱ [H_cⁱ(X; ℚ)] = χ(X/G; ℚ) ℚG` in `R(G; ℚ)`, with the
regular representation `ℚG`. -/
theorem exercise_III_6_17_2 {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction G X] [ContinuousSMul G X] (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x)
    (h : CohomologyFG (OnePoint X) {∞} intCoeff.{u}) :
    (GradedFG ℚ fun i =>
        (cohomologyCompactSupport (orbitRel.Quotient G X) ratCoeff.{u} i : Type u)) ∧
      repEulerClass (fun i => cohomologyRep ratCoeff.{u} i
          (smul_infty_subset (G := G) (X := X))) =
        gradedEulerChar ℚ (fun i =>
            (cohomologyCompactSupport (orbitRel.Quotient G X) ratCoeff.{u} i : Type u)) •
          classOfRep (Representation.leftRegular ℚ G) :=
  repEulerClass_compactSupport_eq hfree h

/-- **III (6.17), Exercise 3** (p. 225): let `X` be a compact `G`-ENR of the finite cyclic group `G`
with generator `g`. Then `L(g, X) = ∑ (-1)ⁱ Tr(g, Hⁱ(X; ℚ)) = χ(X^G)`. The first equality with
`χ(X^g)` holds for every element `g` of a finite group. -/
theorem exercise_III_6_17_3 {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (h : IsGENR G X) (g : G) :
    lefschetzNumber ∅ (smulMap g : C(X, X)) (empty_subset _) = eulerChar (fixedBy X g) ∅ ∧
      ((∀ a : G, a ∈ Subgroup.zpowers g) → fixedBy X g = fixedPoints G X) := by
  refine ⟨h.lefschetzNumber_smul g, fun hg => ?_⟩
  ext x
  refine ⟨fun hx a => ?_, fun hx => hx g⟩
  have hle : Subgroup.zpowers g ≤ stabilizer G x := Subgroup.zpowers_le.2 hx
  exact hle (hg a)

/-- **III (6.17), Exercise 4** (p. 225): let `G` be a finite group and `X` a compact `G`-ENR.
Then `|G| χ(X/G) = ∑_{g ∈ G} χ(X^g)`. -/
theorem exercise_III_6_17_4 {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Fintype G] {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (h : IsGENR G X) :
    (Nat.card G : ℤ) * eulerChar (orbitRel.Quotient G X) ∅ =
      ∑ g : G, eulerChar (fixedBy X g) ∅ :=
  h.sum_eulerChar_fixedPoints.symm

end TomDieck
