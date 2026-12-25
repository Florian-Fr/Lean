module

public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryQuotientRing
public import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryManifold

/-!
# The canonical involution of `SU(3)/SO(3)`: Section VII.8

The example `SU(3)/SO(3)` in G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 414.

Encodings. `TopComb.realSpecialUnitary` is the subgroup of the matrices in `SU(3)` with real
entries, the image of the inclusion `TopComb.specialOrthogonalHom` of `SO(3)`, and
`TopComb.canonicalInvolution` is the map `A SO(3) ↦ Ā SO(3)`. The relation `X ∼₂ S² × S³` is the
property `TopComb.Cech.IsCohomologySphereProduct` of the mod 2 Čech cohomology ring.
-/

@[expose] public section

open TopComb Manifold
open TauCeti (RealProjectiveSpace)
open scoped ContDiff

namespace CompactTransformationGroups

/-- **Section VII.8, the symmetric space `SU(3)/SO(3)`** (p. 414). The space `SU(3)/SO(3)` has the
mod 2 cohomology ring of `S² × S³`, that is, `SU(3)/SO(3) ∼₂ S² × S³`. The complex conjugation
induces an involution `A SO(3) ↦ Ā SO(3)` on it, which is smooth for a structure of a smooth
manifold on `SU(3)/SO(3)` with a smooth action of the Lie group `SU(3)` and a smooth projection
`SU(3) → SU(3)/SO(3)`, and the fixed point set of this involution is homeomorphic to the disjoint
union of a point and `ℝP²`. -/
theorem example_VII_8_special_unitary_quotient :
    (specialOrthogonalHom.range = realSpecialUnitary ∧
      ∀ (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) i j,
        (specialOrthogonalHom A).1 i j = (A.1 i j : ℂ)) ∧
      Cech.IsCohomologySphereProduct (ZMod 2)
        (Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary) 2 3 ∧
      (∀ A : Matrix.specialUnitaryGroup (Fin 3) ℂ, (∀ i j,
        (specialUnitaryConj A).1 i j = star (A.1 i j)) ∧ canonicalInvolution
          (A : Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary) =
            (specialUnitaryConj A : Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary)) ∧
      Function.Involutive canonicalInvolution ∧
      (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (_ : ChartedSpace E (Matrix.specialUnitaryGroup (Fin 3) ℂ))
        (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
        (_ : FiniteDimensional ℝ E')
        (_ : ChartedSpace E' (Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary)),
        LieGroup 𝓘(ℝ, E) ∞ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
          IsManifold 𝓘(ℝ, E') ∞ (Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary) ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (QuotientGroup.mk :
            Matrix.specialUnitaryGroup (Fin 3) ℂ → _ ⧸ realSpecialUnitary) ∧
          ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (Matrix.specialUnitaryGroup (Fin 3) ℂ)
            (Matrix.specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary) ∧
          ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ canonicalInvolution) ∧
      Nonempty ({x | canonicalInvolution x = x} ≃ₜ PUnit.{1} ⊕ RealProjectiveSpace 2) := by
  obtain ⟨E, i₁, i₂, i₃, i₄, hE, -⟩ := exists_lieGroup_specialUnitaryGroup 3
  let _ : ChartedSpace E (Matrix.specialUnitaryGroup (Fin 3) ℂ) := i₄
  have : LieGroup 𝓘(ℝ, E) ∞ (Matrix.specialUnitaryGroup (Fin 3) ℂ) := hE
  have hK := isClosed_realSpecialUnitary
  exact ⟨⟨range_specialOrthogonalHom, fun _ _ _ => rfl⟩,
    isCohomologySphereProduct_specialUnitaryQuotient, fun _ => ⟨fun _ _ => rfl, rfl⟩,
    canonicalInvolution_involutive,
    ⟨E, i₁, i₂, i₃, i₄, Subgroup.QuotientModelSpace 𝓘(ℝ, E) realSpecialUnitary, inferInstance,
      inferInstance, inferInstance, Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, E) hK, hE,
      Subgroup.isManifold_quotientOfIsClosed hK, Subgroup.contMDiff_quotientMk hK,
      Subgroup.contMDiffSMul_quotientOfIsClosed hK, contMDiff_canonicalInvolution⟩,
    ⟨fixedConjHomeomorph⟩⟩

end CompactTransformationGroups
