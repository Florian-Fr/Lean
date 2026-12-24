module

public import TomDieck.ChapterIII.Section4Algebras
public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairSpecialization

/-!
# Chapter III, Section 4. The isomorphism (4.15) for pairs of spaces, `p ≠ 0`

Let `G = ℤ/p`, `K = 𝔽_p`, let `X` be a `G`-space and `A` an invariant subset, and use singular
cohomology. The tensor product `H_G^*(X, A) ⊗ K_η` over `H^*(BG)` is the quotient of `H_G^*(X, A)`
by the span of the elements `u x - η(u) x`, `u ∈ H^*(BG)`. The hypotheses are the localization
theorem for the fixed point sets of `X` and of `A`;
`TomDieck.display_III_4_15_cyclic_pair_hypotheses` gives sufficient conditions.
-/

@[expose] public section

noncomputable section

open TopComb AlgebraicTopology TauCeti
open TopComb.BorelCyclicDegrees (Base eta)
open TopComb.CyclicCohomologyRing (Coh)
open TopComb.CyclicSpecialization (fixedSpecialization)
open TopComb.CyclicPairs
open TopComb.Volovikov.Periodicity (Cg Fp BG)

namespace TomDieck

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- **The localization theorem for** `X` **and** `A` (p. 200): it suffices that `X` is a Hausdorff
space, that `X^G` and `A^G` are taut in `X` and `A`, and that the complement of `X^G` is of finite
type. -/
theorem display_III_4_15_cyclic_pair_hypotheses [T2Space X]
    (hX : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hA : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) A))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) ∧
      IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)) :=
  isBorelLocalIso_pair p A hX hA hfin

section Localized

variable {A}
  (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
  (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)))

include hX hA

/-- **The localization theorem for a pair** (p. 200), `p ≠ 0`: every element of the kernel of the
restriction `H_G^*(X, A) → H_G^*(X^G, A^G)` is annihilated by a power of `t`, and every element of
the target is carried into the image by a power of `t`. -/
theorem display_III_4_15_cyclic_pair_localization :
    (∀ x, pairRestriction p A x = 0 →
      ∃ r : ℕ, (classAction p A (cohomologyOf 2 t) ^ r) x = 0) ∧
    ∀ y, ∃ (r : ℕ) (x : BorelTotal p A), pairRestriction p A x =
      (classAction p (fixedPart p A) (cohomologyOf 2 t) ^ r) y :=
  endLocalIso_fixedPair hX hA

/-- **Display (4.15)** (p. 200) for a pair `(X, A)` and `p ≠ 0`: there is an isomorphism `H_G^*(X,
A) ⊗ K_η ≅ H^*(X^G, A^G)`, the tensor product being taken over `H^*(BG)`. It maps the class of `x`
to `Θ(x)`, the restriction of `x` to the fixed points with the factor `H^*(BG)` evaluated at `η`. -/
theorem display_III_4_15_cyclic_pair :
    ∃ e : (BorelTotal p A ⧸ pairBalancing p ht hs A) ≃ₗ[ZMod p] FixedTotal p A,
      ∀ x, e (Submodule.Quotient.mk x) = pairSpecialization p ht hs A x :=
  ⟨fixedPairEquiv ht hs hX hA, fixedPairEquiv_mk ht hs hX hA⟩

/-- **Display (4.15)** (p. 200) for a pair and `p ≠ 0`, as a presentation: the homomorphism
`Θ : H_G^*(X, A) → H^*(X^G, A^G)` is surjective, and its kernel is spanned by the elements
`u x - η(u) x`, `u ∈ H^*(BG)`. -/
theorem display_III_4_15_cyclic_pair_kernel :
    Function.Surjective (pairSpecialization p ht hs A) ∧
      ∀ x, pairSpecialization p ht hs A x = 0 ↔ x ∈ pairBalancing p ht hs A :=
  ⟨surjective_pairSpecialization ht hs hX hA, pairSpecialization_eq_zero_iff ht hs hX hA⟩

end Localized

/-- **Display (4.15)** (p. 200) for a pair and `p ≠ 0`, the products: `Θ(a x) = Θ(a) Θ(x)` for
`a ∈ H_G^*(X)` and `x ∈ H_G^*(X, A)`, and `Θ` preserves the cup product of `H_G^*(X, A)`. -/
theorem display_III_4_15_cyclic_pair_products :
    (∀ (a : CohomologyRing (ZMod p) (Base p X)) (x : BorelTotal p A),
      pairSpecialization p ht hs A (borelProduct p A a x) =
        ordinaryProduct p (fixedPart p A) (fixedSpecialization p ht hs X a)
          (pairSpecialization p ht hs A x)) ∧
    ∀ x y : BorelTotal p A, pairSpecialization p ht hs A
        (borelProduct p A (PairCohomology.forget (ZMod p) (borelPair A) x) y) =
      ordinaryProduct p (fixedPart p A) (PairCohomology.forget (ZMod p) (fixedTopPair p A)
        (pairSpecialization p ht hs A x)) (pairSpecialization p ht hs A y) :=
  ⟨pairSpecialization_borelProduct p ht hs A, pairSpecialization_relative_product p ht hs A⟩

/-- **Display (4.15)** (p. 200) for a pair and odd `p`, the grading: `Θ` maps a class of degree `n`
to a sum of classes whose degrees are congruent to `n` modulo two. -/
theorem display_III_4_15_cyclic_pair_parity (hp : p ≠ 2) (n i : ℕ)
    (x : PairCohomology.Group (ZMod p) (borelPair A) n) (hi : i % 2 ≠ n % 2) :
    pairSpecialization p ht hs A (PairCohomology.of n x) i = 0 :=
  pairSpecialization_parity p ht hs A hp x hi

/-- **Display (4.15)** (p. 200) for pairs and `p ≠ 0`, naturality: the homomorphism `Θ` is natural
for equivariant maps `f : (Y, B) → (X, A)`. -/
theorem display_III_4_15_cyclic_pair_natural {Y : Type} [TopologicalSpace Y]
    [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) Y] {B : SubMulAction (Cg p) Y}
    (f : EquivariantMap (Cg p) Y X) (h : ∀ y ∈ B, f y ∈ A) (x : BorelTotal p A) :
    pairSpecialization p ht hs B (pairPull p f h x) =
      PairCohomology.map (RelativeDouble.pairMap
        (B := (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))
        (B' := (fixedPart p A : Set (fixedSetSubMulAction (Cg p) X)))
        (fixedMap p f).toContinuousMap fun y hy ↦ h y.1 hy) (pairSpecialization p ht hs A x) :=
  pairSpecialization_natural p ht hs A f h x

/-- **Display (4.15)** (p. 200) for pairs and `p ≠ 0`, the exact sequences: the homomorphisms `Θ`
for `(X, A)`, `X` and `A` are compatible with the maps `H^*(X, A) → H^*(X)` and with the connecting
maps `H^*(A) → H^*(X, A)`. -/
theorem display_III_4_15_cyclic_pair_sequences :
    (∀ x : BorelTotal p A, PairCohomology.forget (ZMod p) (fixedTopPair p A)
        (pairSpecialization p ht hs A x) =
      fixedSpecialization p ht hs X (PairCohomology.forget (ZMod p) (borelPair A) x)) ∧
    ∀ y : CohomologyRing (ZMod p) (Base p A),
      pairSpecialization p ht hs A (PairCohomology.delta (ZMod p) (borelPair A) y) =
        PairCohomology.delta (ZMod p) (fixedTopPair p A)
          (cohomologyRingMap (TopCat.ofHom (fixedPartMap p A).toContinuousMap)
            (fixedSpecialization p ht hs A y)) :=
  ⟨forget_pairSpecialization p ht hs A, pairSpecialization_delta p ht hs A⟩

end TomDieck
