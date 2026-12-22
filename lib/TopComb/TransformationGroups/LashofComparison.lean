module

public import TopComb.TransformationGroups.LashofImage

/-!
# The Lashof–May–Segal isomorphism

T. tom Dieck, *Transformation Groups*, I (8.21), p. 65. The argument with
based logarithms works for every base with a continuous action when the
bundle classes on both sides are numerable. It also gives the isomorphism
on the corresponding homotopy sets of classifying maps.
-/

@[expose] public section

noncomputable section

namespace TopComb.Lashof

open AbelianBundle TwistedBundle

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- **Lashof–May–Segal.** The homomorphism of I (8.20) is bijective on the
groups of numerable bundles. -/
theorem alphaNumerable_bijective : Function.Bijective (alphaNumerable X hG hA) := by
  constructor
  · intro a b h
    exact Subtype.ext (alpha_injective G X hA (congrArg Subtype.val h))
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc, _⟩ := unique_preimage hA b hb
    have h : c ∈ numerableClasses X hG hA :=
      (numerable_iff_borel hG hA c).mpr (hc.symm ▸ hb)
    exact ⟨⟨c, h⟩, Subtype.ext hc⟩

/-- The change of base as an isomorphism of abelian groups. -/
def bundleEquiv : ↥(numerableClasses X hG hA) ≃*
    ↥(numerableClasses (Borel G X) unitLie hA) :=
  MulEquiv.ofBijective _ (alphaNumerable_bijective X hG hA)

@[simp]
theorem bundleEquiv_apply (a : ↥(numerableClasses X hG hA)) :
    bundleEquiv X hG hA a = alphaNumerable X hG hA a := rfl

attribute [local instance] joinBaseAction
local notation "B" => ClassifyingSpace G A

/-- Equivariant homotopy classes of classifying maps correspond bijectively to
ordinary homotopy classes on the Borel construction. -/
theorem alphaHomotopy_bijective :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    Function.Bijective (alphaHomotopy X hG hA) := by
  let := classGroup X hG hA
  let := ordinaryGroup (Borel G X) hA
  constructor
  · intro a b h
    have he := congrArg (ordinaryEquiv (Borel G X) hA) h
    rw [alphaHomotopy_commutes, alphaHomotopy_commutes] at he
    exact (classEquiv X hG hA).injective ((alphaNumerable_bijective X hG hA).1 he)
  · intro b
    obtain ⟨a, ha⟩ := (alphaNumerable_bijective X hG hA).2 (ordinaryEquiv (Borel G X) hA b)
    refine ⟨(classEquiv X hG hA).symm a, (ordinaryEquiv (Borel G X) hA).injective ?_⟩
    rw [alphaHomotopy_commutes, Equiv.apply_symm_apply, ha]

/-- The isomorphism `[X, B(G,A)]_G ≅ [EG ×_G X, BA]`. -/
def homotopyEquiv :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    EquivariantHomotopyClasses G X B ≃* BorelComparison.Classes (Borel G X) (MilnorJoin.Base A) :=
  letI := classGroup X hG hA
  letI := ordinaryGroup (Borel G X) hA
  MulEquiv.ofBijective _ (alphaHomotopy_bijective X hG hA)

@[simp]
theorem homotopyEquiv_apply (a : EquivariantHomotopyClasses G X B) :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    homotopyEquiv X hG hA a = alphaHomotopy X hG hA a := rfl

end TopComb.Lashof
