module

public import TopComb.TransformationGroups.AbelianBundleComparison

/-!
# Chapter I, Section 8. Abelian structure groups

T. tom Dieck, *Transformation Groups*, I (8.20), p. 65. The group law is
written multiplicatively. The trivial acting group denotes ordinary bundles.
On isomorphism classes the homomorphism sends a bundle to its Borel construction.
In the compact Lie case the classification bijections give the same homomorphism on
equivariant and ordinary homotopy classes.
-/

@[expose] public section

noncomputable section

open TauCeti ContinuousMap TopComb TopComb.AbelianBundle TopComb.MilnorJoin TopComb.TwistedBundle

namespace TomDieck

variable {G A X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace E] [MulAction A E] [MulAction G E] {p : E → X}

local notation "B" => ClassifyingSpace G A
attribute [local instance] joinBaseAction continuousAct

/-- **I.(8.20), geometric construction.** The change of base takes a principal
bundle to the diagonal quotient of its product with the universal free space. -/
theorem display_I_8_20_geometric (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    letI := borelAction h
    alpha G X A (bundleClass h) = bundleClass (borelBundle h) :=
  alpha_bundleClass h

variable [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

variable (X) in
/-- **I.(8.20).** Change of base to the Borel construction, as a homomorphism
of the abelian groups of numerable principal bundles. -/
def alpha_I_8_20 : ↥(numerableClasses X hG hA) →*
    ↥(numerableClasses (Borel G X) unitLie hA) := alphaNumerable X hG hA

/-- **I.(8.20), group law.** Change of base preserves products. -/
theorem display_I_8_20 (c d : ↥(numerableClasses X hG hA)) :
    alpha_I_8_20 X hG hA (c * d) =
      alpha_I_8_20 X hG hA c * alpha_I_8_20 X hG hA d :=
  map_mul _ _ _

/-- **I.(8.20), classifying spaces.** One classifying map for the Borel
construction of the universal bundle works for all classifying maps on `X`. -/
theorem display_I_8_20_classifying :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    ∃ κ : C(Borel G B, Base A),
      alpha G B A (universal G A) = pullOrdinary A κ (ordinaryUniversal A) ∧
      ∀ f : EquivariantMap G X B,
        alphaHomotopy X hG hA (EquivariantHomotopyClasses.mk f) =
          BorelComparison.Classes.mk (κ.comp (BorelComparison.map f)) := by
  obtain ⟨κ, hκ⟩ := exists_borel_classifier hG hA
  exact ⟨κ, hκ, alphaHomotopy_mk hG hA hκ⟩


/-- **I.(8.20), comparison formula.** The classifying-space description
using the homotopy inverse of the comparison map of I (8.15.1). -/
theorem display_I_8_20_comparison :
    letI := trivialAction G (Base A)
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    ∃ (j : Base A ≃ₕ B) (J : Borel G (Base A) ≃ₕ Borel G B),
      (∀ (g : G) b, g • j b = j b) ∧
      (∀ u b, J (BalancedProduct.mk G u b) = BalancedProduct.mk G u (j b)) ∧
      ∀ f : EquivariantMap G X B,
        alphaHomotopy X hG hA (EquivariantHomotopyClasses.mk f) =
          BorelComparison.Classes.mk ((ContinuousMap.snd.comp
            (trivialBorel G (Base A) : C(Borel G (Base A), Base G × Base A))).comp
              (J.invFun.comp (BorelComparison.map f))) :=
  alpha_comparison hG hA

end TomDieck
