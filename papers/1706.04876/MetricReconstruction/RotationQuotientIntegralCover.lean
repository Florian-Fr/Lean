module

public import MetricReconstruction.RotationQuotientCoverChains
public import MetricReconstruction.RotationQuotientIntegralTate
import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.Topology.SeparatedMap

public section

/-!
# Projectivity of the top integral boundaries of quotient coverings
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

private theorem free_integralSingularChains_X (E : TopCat.{0}) (i : ℕ) :
    Module.Free ℤ ((singularChains ℤ).obj E |>.X i) :=
  Module.Free.of_equiv (TopCat.toSSet.obj E |>.chainsLinearEquivFinsupp ℤ i).symm

/-- For a finite quotient covering of a manifold, the boundaries in the top degree of
the integral equivariant singular chains are projective over the integral group ring. -/
theorem moduleProjective_topOpcycles_quotientCovering {G : Type} [Group G] [Fintype G]
    {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X} (hq : IsQuotientCoveringMap q G)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [T2Space X] [ChartedSpace M X] (d : ℕ) (hd : Module.finrank ℝ M = d) :
    letI := hq.toContinuousConstSMul
    Module.Projective (MonoidAlgebra ℤ G) ((singularChainsRep ℤ E G).opcycles (d + 1)).ρ.asModule := by
  let := hq.toContinuousConstSMul
  let := hq.isCancelSMul
  let : T2Space E := hq.isCoveringMap.t2Space
  let : ChartedSpace M E := pullbackChartedSpace hq.isLocalHomeomorph
  let C := singularChainsRep ℤ E G
  have hupper := exactAt_singularChainsRep_of_isZero (G := G) E (d + 1)
    (isZero_singularHomology_of_lt (M := E) (E := M) (ModuleCat.of ℤ ℤ) rfl (by omega))
  obtain ⟨z, hS⟩ := shortExact_fromOpcycles_pOpcycles C d hupper
  let : Module.Free ℤ (C.X d).V := free_integralSingularChains_X E d
  let : Module.Projective (MonoidAlgebra ℤ G) (C.X d).ρ.asModule := by
    have hproj : Projective (C.X d) := inferInstanceAs (Projective ((singularChainsRep ℤ E G).X d))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective]
      at hproj
  refine moduleProjective_of_mono_sylow_coinvariants_int hS fun p hp P hp' => ⟨?_, ?_⟩
  · have hzero := isZero_restricted_coinvariantChains_above (k := ℤ) (M := M) hq (P : Subgroup G)
      (d + 1) (by omega)
    exact mono_coinvariant_map_fromOpcycles C (d + 1) d ((ComplexShape.down ℕ).next_eq' rfl) _
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hzero)
  · let F := Rep.resFunctor (k := ℤ) (P : Subgroup G).subtype ⋙ Rep.coinvariantsFunctor ℤ P
    let Y := TopCat.of (MulAction.orbitRel.Quotient (P : Subgroup G) E)
    let CY := (singularChains ℤ).obj Y
    obtain ⟨ht₂, ⟨hchart⟩⟩ := orbitQuotient_chartedSpace hq (P : Subgroup G) (M := M)
    let : T2Space Y := ht₂
    let : ChartedSpace M Y := hchart
    let e : F.obj (C.opcycles d) ≅ CY.opcycles d :=
      ((C.sc d).map F).isoOpcyclesOfIsColimit
      (CokernelCofork.mapIsColimit _ (C.sc d).opcyclesIsCokernel F) ≪≫
        HomologicalComplex.opcyclesMapIso (restrictedCoinvariantChainsIso hq (P : Subgroup G)) d
    have hPne : Fintype.card P ≠ 0 := Fintype.card_ne_zero
    have hH : Function.Injective fun x : CY.homology d => Fintype.card P • x :=
      injective_nsmul_singularHomology_of_isZero_modPrime Y d
        (fun r _ => isZero_singularHomology_of_lt (M := Y) (E := M) (ModuleCat.of (ZMod r) (ZMod r))
          rfl (by omega)) _ hPne
    have hX : Function.Injective (fun x : CY.X ((ComplexShape.down ℕ).next d) => Fintype.card P • x) := by
      let eX : CY.X ((ComplexShape.down ℕ).next d) ≃ₗ[ℤ] _ :=
        (TopCat.toSSet.obj Y).chainsLinearEquivFinsupp ℤ ((ComplexShape.down ℕ).next d)
      intro x y hxy
      apply eX.injective
      have hxy' : Fintype.card P • eX x = Fintype.card P • eX y := by
        simpa only [map_nsmul] using congrArg eX hxy
      ext u
      exact nsmul_right_injective hPne (congrArg (fun v => v u) hxy')
    have hinj := injective_nsmul_opcycles_of_injective_nsmul_homology CY d (Fintype.card P) hH hX
    intro x y hxy
    apply e.toLinearEquiv.injective
    apply hinj
    simpa only [map_nsmul] using congrArg e.toLinearEquiv hxy

end MetricReconstruction
