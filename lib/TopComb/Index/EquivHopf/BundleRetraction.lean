module

public import TopComb.Index.EquivHopf.RetractCap
public import TauCeti.Topology.VectorBundle.Smul

/-!
# Relative homology of a vector bundle over a supported pair

Fibrewise scalar multiplication gives the deformation from the composite of
the projection and zero section to the identity. This works without any
choice of trivialization or metric on the bundle.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory TauCeti

namespace TopComb.EquivHopf

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The projection of the vector bundle as a continuous map. -/
abbrev bundleProjection : C(TotalSpace F E, B) :=
  ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩

/-- The zero section as a continuous map. -/
abbrev bundleZeroSection : C(B, TotalSpace F E) :=
  ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩

/-- The projection retracts the zero section. -/
theorem bundleProjection_leftInverse :
    Function.LeftInverse (bundleProjection F E) (bundleZeroSection F E) :=
  fun _ => rfl

/-- The fibrewise radial homotopy starts at the zero section and ends at
the identity of the total space. -/
def bundleContraction :
    ((bundleZeroSection F E).comp (bundleProjection F E)).Homotopy
      (ContinuousMap.id (TotalSpace F E)) where
  toFun z := TotalSpace.mk' F z.2.proj ((z.1 : ℝ) • z.2.2)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
  map_zero_left v := congrArg (TotalSpace.mk' F v.proj) (zero_smul ℝ v.2)
  map_one_left v := congrArg (TotalSpace.mk' F v.proj) (one_smul ℝ v.2)

/-- Projection is unchanged at every time. -/
theorem bundleProjection_contraction (t : unitInterval) (v : TotalSpace F E) :
    bundleProjection F E (bundleContraction F E (t, v)) = bundleProjection F E v := rfl

/-- The homotopy fixes each point of the zero section. -/
theorem bundleContraction_zeroSection (t : unitInterval) (b : B) :
    bundleContraction F E (t, bundleZeroSection F E b) = bundleZeroSection F E b :=
  congrArg (TotalSpace.mk' F b) (smul_zero (t : ℝ))

end TopComb.EquivHopf
