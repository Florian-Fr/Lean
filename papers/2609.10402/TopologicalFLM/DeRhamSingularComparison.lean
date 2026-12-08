module

public import TopologicalFLM.SmoothSingularComparison
public import TopologicalFLM.SymplecticVolume
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.IntegralComparison
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Integration on smooth simplices defines a map to ordinary real singular
cohomology. We transport it to the integral-chain convention used for cup
products in the vertex estimates. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open CategoryTheory Limits HomologicalComplex TauCeti
open scoped Manifold ContDiff
attribute [local instance 1500] ModuleCat.instLinear

private abbrev reals := ModuleCat.of ℝ ℝ
private abbrev forgetReal := ModuleCat.restrictScalars.{0} (Int.castRingHom ℝ)
private abbrev realCochains (K : SSet) := (K.chainComplex reals).linearYonedaObj ℝ reals

private def forgetRealCochainsAt (K : SSet.{0}) (i : ℕ) :
    ((forgetReal.mapHomologicalComplex _).obj (realCochains K)).X i ≅
      ((K.chainComplex reals).linearYonedaObj ℤ reals).X i := by
  apply LinearEquiv.toModuleIso
  exact (AddEquiv.refl _).toIntLinearEquiv

private def forgetRealCochains (K : SSet.{0}) :
    (forgetReal.mapHomologicalComplex _).obj (realCochains K) ≅
      (K.chainComplex reals).linearYonedaObj ℤ reals :=
  HomologicalComplex.Hom.isoOfComponents (forgetRealCochainsAt K) (by
    intro i j _
    ext z
    rfl)

private def realCohomologyIso (K : SSet.{0}) (n : ℕ) :
    forgetReal.obj ((realCochains K).homology n) ≅
      ((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homology n :=
  (((realCochains K).sc n).mapHomologyIso forgetReal).symm ≪≫
    homologyMapIso (forgetRealCochains K ≪≫ simplicialCochainComplexIntegralIso ℝ reals K) n

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

private abbrev restriction :=
  SSet.cochainComplexMap (R := reals) (k := ℝ) (M := reals) (smoothSingularSubcomplex I M).ι

private def smoothRestrictionIso (n : ℕ) :
    (realCochains (_root_.TopCat.toSSet.obj (_root_.TopCat.of M))).homology n ≅
      (realCochains (smoothSingularSubcomplex I M : SSet)).homology n := by
  have h := smooth_singular_cochain_comparison (M := M) I reals ℝ reals
  have := (quasiIsoAt_iff_isIso_homologyMap (restriction I M) n).1 (h.quasiIsoAt n)
  exact asIso (homologyMap (restriction I M) n)

/-- Restriction identifies the real-valued singular classes used by the
vertex theorem with cohomology of the real smooth singular cochains. -/
def realSmoothRestriction (n : ℕ) : (Class M ℝ n) ≃+
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
      ℝ (ModuleCat.of ℝ ℝ)).homology n :=
  (realCohomologyIso (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)) n).symm.toLinearEquiv.toAddEquiv.trans
    (smoothRestrictionIso I M n).toLinearEquiv.toAddEquiv

/-- Integration over smooth simplices, followed by inverse restriction, gives
an additive map to the singular cohomology used by the vertex bounds. -/
def deRhamToSingular (n : ℕ) : deRhamCohomology I M n →+ Class M ℝ n :=
  (realSmoothRestriction I M n).symm.toAddMonoidHom.comp (deRhamCohomology.integration I M n).toAddMonoidHom

/-- Restriction of the ordinary class recovers integration over smooth simplices. -/
theorem deRhamToSingular_restrict (n : ℕ) (a : deRhamCohomology I M n) :
    realSmoothRestriction I M n (deRhamToSingular I M n a) = deRhamCohomology.integration I M n a :=
  (realSmoothRestriction I M n).apply_symm_apply _

/-- The ordinary class vanishes precisely when its integration cocycle on
smooth singular simplices is a coboundary. -/
theorem deRhamToSingular_eq_zero_iff (n : ℕ) (a : deRhamCohomology I M n) :
    deRhamToSingular I M n a = 0 ↔ deRhamCohomology.integration I M n a = 0 := by
  rw [← deRhamToSingular_restrict,← (realSmoothRestriction I M n).map_zero]
  exact (realSmoothRestriction I M n).injective.eq_iff.symm

section Symplectic

variable {j : ℕ} {X V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Eu (j+1)) X] [IsManifold 𝓘(ℝ,Eu (j+1)) ∞ X] [Fintype V]

/-- For the vertex estimate it suffices to detect top degree by integration on smooth
simplices and identify the single cup power of the symplectic form with its top wedge. -/
theorem symplectic_vertices_of_integrated_power (K : AbstractSimplicialComplex V)
    (σ : SmoothTwoForm 𝓘(ℝ,Eu (j+1)) X) (h : σ.IsSymplectic)
    (e : ContinuousMap.HomotopyEquiv K.Realization X)
    (detects : Function.Injective (deRhamCohomology.integration 𝓘(ℝ,Eu (j+1)) X (2*(j+1)))) :
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Eu (j+1)) X
    let J := 𝓘(ℝ,Eu (j+1))
    let a := deRhamCohomology.mk J 2 ⟨σ,(mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 h.isClosed)⟩
    let b := deRhamCohomology.mk J (2*(j+1)) ⟨SmoothForm.wedgePow σ (j+1),
      mem_closedForms_of_finrank_le _ (symplectic_model_finrank (j+1)).le _⟩
    posPower (deRhamToSingular J X 2 a) j = deRhamToSingular J X _ b →
      Postnikov.Estimates 2 (2*(j+1)) (Fintype.card V) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Eu (j+1)) X
  intro J a b power
  apply cohomologically_symplectic K (j+1) e
  intro l hl
  obtain rfl : j=l := by omega
  refine ⟨deRhamToSingular J X 2 a, fun hz => ?_⟩
  rw [power,deRhamToSingular_eq_zero_iff] at hz
  exact symplectic_top_deRham_ne_zero (Nat.succ_pos _) h.isNondegenerate
    (detects (hz.trans (map_zero _).symm))

end Symplectic
end TopologicalFLM.Geometry
