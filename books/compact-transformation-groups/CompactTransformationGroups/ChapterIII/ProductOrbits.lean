module

public import TopComb.Cech.ProductFiberOrbits
public import TopComb.Cech.ProductFiberPairs
public import TopComb.Cech.ProductFiberSmith

/-!
# Chapter III, Section 7: orbit spaces of products with free actions

Bredon, *Introduction to Compact Transformation Groups*, Corollary III.7.15 (p. 147). `G` is a
finite group acting freely (`∀ g x, g • x = x → g = 1`) by homeomorphisms
(`ContinuousConstSMul`) on connected compact Hausdorff spaces `X` and `Y` (`ConnectedSpace`,
`CompactSpace`, `T2Space`). `Ȟⁱ(Z; M)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} Z ∅ M i`, with coefficients `ℤ` the integers
(`TopComb.Cech.intCoeff`) and `ℤ_p` the field `ZMod p`
(`TopComb.Smith.fieldCoeff.{0, u} (ZMod p)`); "`Ȟⁱ = 0`" is `Subsingleton`. `G` acts diagonally on
`X × Y`, `X ×_G Y` is the orbit space `MulAction.orbitRel.Quotient G (X × Y)`, and the projections
induce the maps `X/G ← X ×_G Y → Y/G` (`TopComb.Cech.GCovering.orbitMap G ContinuousMap.fst`,
`TopComb.Cech.GCovering.orbitMap G ContinuousMap.snd`). The canonical isomorphism
`Ȟⁱ(X/G) ≅ Ȟⁱ(Y/G)` is read through these maps: both induce isomorphisms in degrees `i < n`
(`IsIso`), as in the proof of the book.

For Exercise III.7, "`(f^P)^*` is an isomorphism for `i < n` and a monomorphism for `i = n`" is
the hypothesis of Corollary III.7.14 for the maps of pairs `(X^P, A^P) → (Y^P, B^P)` of fixed
sets, `A^P = X^P ∩ A`; the pairs `(X, A)`, `(Y, B)` are closed and invariant, and the orbit pairs
are `(X/G, A/G)` with `A/G = π(A)`.

For Exercise III.8, `X` is compact Hausdorff, a special case of the hypotheses of the book, which
are "paracompact" in the first part and "finitistic" in the second; "cyclic of prime order `p`" is
`Nat.card G = p`; `X* = X/G`, `X^G` in `X*` is its image `π(X^G)`, `X ×_G E` is the orbit space of
the diagonal action on `X × E`, and `X^G × B` is the image of `X^G × E` in `X ×_G E`. The
epimorphism in degree `n` is stated for `n < N - 1`; the book has it for `n < N`, and the case
`n = N - 1` is not formalized.

* Corollary III.7.15: `corollary_III_7_15`.
* Exercise III.7: `exercise_III_7`.
* Exercise III.8: `exercise_III_8`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb CategoryTheory
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Corollary III.7.15** (p. 147). A finite group `G` acts freely on two connected compact
Hausdorff spaces `X` and `Y`, both with `Ȟⁱ(−; ℤ) = 0` for `0 < i < n`. Then the two projections
`X/G ← X ×_G Y → Y/G` induce isomorphisms `Ȟⁱ(X/G; ℤ) → Ȟⁱ(X ×_G Y; ℤ)` and
`Ȟⁱ(Y/G; ℤ) → Ȟⁱ(X ×_G Y; ℤ)` in degrees `i < n`, and so a canonical isomorphism
`Ȟⁱ(X/G; ℤ) ≅ Ȟⁱ(Y/G; ℤ)`. The same is true with coefficients `ℤ_p` in place of `ℤ`, `p` prime. -/
theorem corollary_III_7_15 {G : Type*} [Group G] [Finite G] {X Y : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hX : ∀ (g : G) (x : X), g • x = x → g = 1) (hY : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (n : ℕ) :
    ((∀ i, 0 < i → i < n → Subsingleton (Cech.cohomology PUnit.{1} X ∅ Cech.intCoeff.{u} i)) →
      (∀ i, 0 < i → i < n → Subsingleton (Cech.cohomology PUnit.{1} Y ∅ Cech.intCoeff.{u} i)) →
      ∀ i < n,
        IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Set.empty_subset (Cech.GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
            (fun _ _ => rfl) ⁻¹' ∅))) ∧
        IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Set.empty_subset (Cech.GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
            (fun _ _ => rfl) ⁻¹' ∅)))) ∧
    (∀ p : ℕ, p.Prime →
      (∀ i, 0 < i → i < n → Subsingleton
        (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      (∀ i, 0 < i → i < n → Subsingleton
        (Cech.cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      ∀ i < n,
        IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Set.empty_subset (Cech.GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
            (fun _ _ => rfl) ⁻¹' ∅))) ∧
        IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Set.empty_subset (Cech.GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
            (fun _ _ => rfl) ⁻¹' ∅)))) :=
  ⟨fun hXc hYc i hi => ⟨(Cech.orbitMap_fst_intCohomology_of_free hX hYc).1 i hi,
      (Cech.orbitMap_snd_intCohomology_of_free hY hXc).1 i hi⟩,
    fun p hp hXc hYc i hi => haveI : Fact p.Prime := ⟨hp⟩
      ⟨(Cech.orbitMap_fst_cohomology_of_free p hX hYc).1 i hi,
        (Cech.orbitMap_snd_cohomology_of_free p hY hXc).1 i hi⟩⟩

/-- **Exercise III.7** (p. 167), the form of Corollary III.7.14 for an equivariant map
`f : (X, A) → (Y, B)` of closed pairs of paracompact `G`-spaces. Suppose that for every
`p`-subgroup `P` of `G` the map `(f^P)^* : Ȟⁱ(Y^P, B^P; ℤ_p) → Ȟⁱ(X^P, A^P; ℤ_p)` is bijective in
degrees `i < n` and injective in degree `n`. Then `(f/G)^* : Ȟⁱ(Y/G, B/G; ℤ_p) → Ȟⁱ(X/G, A/G; ℤ_p)`
has the same property. If the hypothesis holds for every prime `p`, and `f^*` has this property with
integral coefficients, then `(f/G)^*` has it with integral coefficients. -/
theorem exercise_III_7 {G : Type*} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAi : ∀ g : G, g • A ⊆ A)
    (hBi : ∀ g : G, g • B ⊆ B) (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    (∀ p : ℕ, p.Prime →
      (∀ P : Subgroup G, IsPGroup p P →
        (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) i (Cech.fixedPointsMap P f hf).continuous
          (fun _ _ => rfl) (Cech.preimage_val_subset_fixedPointsMap P f hf hAB))) ∧
        Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
          (Cech.fixedPointsMap P f hf).continuous (fun _ _ => rfl)
          (Cech.preimage_val_subset_fixedPointsMap P f hf hAB))) →
      (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
        (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Cech.image_mk_subset_preimage_orbitMap f hf hAB))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Cech.image_mk_subset_preimage_orbitMap f hf hAB))) ∧
    ((∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
        (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) i (Cech.fixedPointsMap P f hf).continuous
          (fun _ _ => rfl) (Cech.preimage_val_subset_fixedPointsMap P f hf hAB))) ∧
        Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
          (Cech.fixedPointsMap P f hf).continuous (fun _ _ => rfl)
          (Cech.preimage_val_subset_fixedPointsMap P f hf hAB))) →
      (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i f.continuous
        (fun _ _ => rfl) hAB)) →
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} n f.continuous
        (fun _ _ => rfl) hAB) →
      (∀ i < n, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Cech.image_mk_subset_preimage_orbitMap f hf hAB))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} n
        (Cech.GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
        (Cech.image_mk_subset_preimage_orbitMap f hf hAB))) :=
  ⟨fun p hp h => haveI : Fact p.Prime := ⟨hp⟩
      Cech.orbitMap_cohomology_pair_of_pSubgroups p _ f hf hA hB hAi hBi hAB n h,
    fun h hZ hZn =>
      Cech.orbitMap_cohomology_pair_int_of_pSubgroups f hf hA hB hAi hBi hAB n h ⟨hZ, hZn⟩⟩

/-- **Exercise III.8** (p. 168), for compact Hausdorff `X`. Let `G` have prime order `p`, and let
`E` be a connected compact Hausdorff space with a free action of `G` and `Ȟⁱ(E) = 0` for
`0 < i < N`; put `B = E/G`. With coefficients `ℤ_p` or `ℤ`, the projection `X × E → X` induces a
map `Ȟⁱ(X*, X^G) → Ȟⁱ(X ×_G E, X^G × B)` which is an isomorphism in degrees `i < N` and injective
in degree `N`. When moreover `Ȟⁱ(X; ℤ_p) = 0` for `i > n`, restriction to `X^G × B` is an
isomorphism `Ȟⁱ(X ×_G E; ℤ_p) → Ȟⁱ(X^G × B; ℤ_p)` in degrees `n < i < N - 1`, and for `n < N - 1`
it is surjective in degree `n`. The book has the last statement for `n < N`; the case `n = N - 1`
is not formalized. -/
theorem exercise_III_8 {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    {X E : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] [TopologicalSpace E] [CompactSpace E] [T2Space E]
    [ConnectedSpace E] [MulAction G E] [ContinuousConstSMul G E]
    (hE : ∀ (g : G) (e : E), g • e = e → g = 1) (N : ℕ) :
    ((∀ i, 0 < i → i < N →
        Subsingleton (Cech.cohomology PUnit.{1} E ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      (∀ i < N, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Cech.image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X))
            (fun _ _ => rfl) (Cech.prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) N
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Cech.image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X))
            (fun _ _ => rfl) (Cech.prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
    ((∀ i, 0 < i → i < N → Subsingleton (Cech.cohomology PUnit.{1} E ∅ Cech.intCoeff.{u} i)) →
      (∀ i < N, IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} i
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Cech.image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X))
            (fun _ _ => rfl) (Cech.prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
      Mono (Cech.cohomologyMap (G := PUnit.{1}) .rel Cech.intCoeff.{u} N
          (Cech.GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
            fun (_ : G) _ => rfl) (fun _ _ => rfl)
          (Cech.image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X))
            (fun _ _ => rfl) (Cech.prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
    (∀ n : ℕ, (∀ i, 0 < i → i < N →
        Subsingleton (Cech.cohomology PUnit.{1} E ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      (∀ i, n < i →
        Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      (∀ i, n < i → i < N - 1 → Function.Bijective (Cech.cohomologyRestriction
          (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (Set.univ : Set E)))
          (Smith.fieldCoeff.{0, u} (ZMod p)) i).hom) ∧
      (n < N - 1 → Function.Surjective (Cech.cohomologyRestriction
          (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (Set.univ : Set E)))
          (Smith.fieldCoeff.{0, u} (ZMod p)) n).hom)) :=
  ⟨fun hEc => Cech.orbitMap_fst_fixedPoints_cohomology _ hG hE hEc,
    fun hEc => Cech.orbitMap_fst_fixedPoints_intCohomology Fact.out hG hE hEc,
    fun _ hEc hX => Cech.bijective_cohomologyRestriction_fixedPoints_prod hG hE hEc hX⟩

end CompactTransformationGroups
