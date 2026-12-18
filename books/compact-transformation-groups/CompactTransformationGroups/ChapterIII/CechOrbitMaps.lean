module

public import TopComb.Cech.OrbitMaps

/-!
# Chapter III, Section 7: maps of orbit spaces inducing isomorphisms in low degrees

Bredon, *Introduction to Compact Transformation Groups*, Corollary III.7.14 (pp. 146–147). `G` is
a finite group acting on paracompact Hausdorff spaces `X` and `Y` (`ParacompactSpace`,
`T2Space`) by homeomorphisms (`ContinuousConstSMul`), and `f : X → Y` is an equivariant map
(`f : C(X, Y)` with `∀ g x, f (g • x) = g • f x`). For a subgroup `P` of `G`, `f^P : X^P → Y^P`
is `TopComb.Cech.fixedPointsMap P f hf` on the fixed sets `MulAction.fixedPoints P X`; the map
`f/G : X* → Y*` of the orbit spaces `MulAction.orbitRel.Quotient G X` is
`TopComb.Cech.GCovering.orbitMap G f hf`. `Ȟⁱ(Z; M)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} Z ∅ M i` and `h^*` the map `TopComb.Cech.cohomologyMap` of a
map `h`, with coefficients `ℤ_p` the field `ZMod p` (`TopComb.Smith.fieldCoeff.{0, u} (ZMod p)`)
and `ℤ` the integers (`TopComb.Cech.intCoeff`). "`h^*` is an isomorphism for `i < n` and a
monomorphism for `i = n`" is stated with `IsIso` and `Mono`. The `p`-subgroups of `G` are the
subgroups `P` with `IsPGroup p P`, `P = {e}` included.

* Corollary III.7.14: `corollary_III_7_14`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb CategoryTheory

namespace CompactTransformationGroups

universe u

/-- **Corollary III.7.14** (pp. 146–147). Let `X` and `Y` be paracompact Hausdorff `G`-spaces,
`G` finite, and let `f : X → Y` be an equivariant map. For a given prime `p`, suppose that
`(f^P)^* : Ȟⁱ(Y^P; ℤ_p) → Ȟⁱ(X^P; ℤ_p)` is an isomorphism for `i < n` and a monomorphism for
`i = n`, for all `p`-subgroups `P` of `G`. Then `(f/G)^* : Ȟⁱ(Y*; ℤ_p) → Ȟⁱ(X*; ℤ_p)` is also an
isomorphism for `i < n` and a monomorphism for `i = n`. If this holds for all primes `p` and if
`f^* : Ȟⁱ(Y; ℤ) → Ȟⁱ(X; ℤ)` is also an isomorphism for `i < n` and a monomorphism for `i = n`,
then the same is true of `(f/G)^*` with integral coefficients. -/
theorem corollary_III_7_14 {G : Type*} [Group G] [Finite G] {X Y : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) :
    (∀ p : ℕ, p.Prime →
      (∀ P : Subgroup G, IsPGroup p P →
        (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) i (Cech.fixedPointsMap P f hf).continuous
          (fun _ _ => rfl) (Set.empty_subset (⇑(Cech.fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
        Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
          (Cech.fixedPointsMap P f hf).continuous (fun _ _ => rfl)
          (Set.empty_subset (⇑(Cech.fixedPointsMap P f hf) ⁻¹' ∅)))) →
      (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
        (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Set.empty_subset (Cech.GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Set.empty_subset (Cech.GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
    ((∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
        (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) i (Cech.fixedPointsMap P f hf).continuous
          (fun _ _ => rfl) (Set.empty_subset (⇑(Cech.fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
        Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
          (Cech.fixedPointsMap P f hf).continuous (fun _ _ => rfl)
          (Set.empty_subset (⇑(Cech.fixedPointsMap P f hf) ⁻¹' ∅)))) →
      ((∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
          f.continuous (fun _ _ => rfl) (Set.empty_subset (⇑f ⁻¹' ∅)))) ∧
        Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} n f.continuous
          (fun _ _ => rfl) (Set.empty_subset (⇑f ⁻¹' ∅)))) →
      (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Set.empty_subset (Cech.GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} n
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Set.empty_subset (Cech.GCovering.orbitMap G f hf ⁻¹' ∅)))) :=
  ⟨fun p hp h => haveI : Fact p.Prime := ⟨hp⟩
      Cech.orbitMap_cohomology_of_pSubgroups p _ f hf n h,
    fun h hZ => Cech.orbitMap_cohomology_int_of_pSubgroups f hf n h hZ⟩

end CompactTransformationGroups
