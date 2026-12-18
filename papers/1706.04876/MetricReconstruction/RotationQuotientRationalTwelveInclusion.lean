module

public import MetricReconstruction.RotationQuotientRationalEight

import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

@[expose] public section

/-! # The Spin inclusion and the orbit exact sequence -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Set TauCeti TopComb
  TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)

attribute [local instance high] SubMulAction.smul' SubMulAction.mulAction

/-- The coordinate inclusion between successive Spin groups as a continuous map. -/
def spinOrbitFibreInclusion (n : ℕ) :
    TopCat.of (realCliffordSpinGroupZero n) ⟶ TopCat.of (realCliffordSpinGroupZero (n + 1)) :=
  TopCat.ofHom ⟨realCliffordSpinInclusion n, continuous_realCliffordSpinInclusion n⟩

/-- The map from the fibre in the long exact sequence of the Spin orbit pair is
the coordinate inclusion. It is surjective on homology when the corresponding
shifted homology of the fibre vanishes. -/
theorem epi_homologyMap_spinOrbitFibreInclusion (R : Type) [Ring R] (n q : ℕ) (hn : 1 ≤ n)
    (hz : IsZero (((singularChains R).obj (TopCat.of (realCliffordSpinGroupZero n))).homology q)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (spinOrbitFibreInclusion n))
      (ModuleCat.of R R) (q + n)) := by
  let G := realCliffordSpinGroupZero (n + 1)
  let B := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let b := realCliffordSpinLastUnit n
  let p₀ : C(G, realCliffordUnitLevel (n + 1)) := realCliffordSpinOrbitMap (n + 1) b
  let g : realCliffordUnitLevel (n + 1) ≃ₜ B := realCliffordUnitLevelHomeomorphSphere (n + 1)
  let hdim := Fintype.card_fin (n + 1)
  let z := spherePolePoint hdim
  obtain ⟨a, ha⟩ := realCliffordSpinOrbitMap_surjective (n + 1) (by omega) b (g.symm z)
  change p₀ a = g.symm z at ha
  let t : G ≃ₜ G := Homeomorph.mulLeft a
  let p : TopCat.of G ⟶ TopCat.of B := TopCat.ofHom (((g : C(_, _)).comp p₀).comp t)
  let P := TopPair.ofSubset (p ⁻¹' {z})
  let : NeZero n := ⟨by omega⟩
  have hp₀ : TauCeti.TopCat.serreFibrations (TopCat.ofHom p₀) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (isFiberBundle_realCliffordSpinOrbitMap n)
  have hp : TauCeti.TopCat.serreFibrations p := by
    let et : TopCat.of G ≅ TopCat.of G := TopCat.isoOfHomeo t
    let eg : TopCat.of (realCliffordUnitLevel (n + 1)) ≅ TopCat.of B := TopCat.isoOfHomeo g
    change TauCeti.TopCat.serreFibrations (et.hom ≫ TopCat.ofHom p₀ ≫ eg.hom)
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ hp₀ (MorphismProperty.of_isIso _ _))
  have hSet (x : B) : (p ⁻¹' {x} : Set G) = t ⁻¹' (p₀ ⁻¹' {g.symm x}) := by
    ext y
    change g (p₀ (t y)) = x ↔ p₀ (t y) = g.symm x
    exact ⟨fun h => g.injective (h.trans (g.apply_symm_apply x).symm),
      fun h => (congrArg g h).trans (g.apply_symm_apply x)⟩
  have hPole : (p ⁻¹' {z} : Set G) = realCliffordSpinLastStabilizer n := by
    rw [hSet]
    ext y
    change p₀ (a * y) = g.symm z ↔ y ∈ realCliffordSpinLastStabilizer n
    rw [← ha, mem_realCliffordSpinLastStabilizer_iff]
    rw [show p₀ (a * y) = (a * y) • b from realCliffordSpinOrbitMap_apply _ _ _,
      show p₀ a = a • b from realCliffordSpinOrbitMap_apply _ _ _,
      mul_smul, smul_left_cancel_iff]
    constructor
    · intro h
      simpa only [b, coe_realCliffordSpinLastUnit, SubMulAction.val_smul, spinGroup_smul_apply]
        using congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      simpa only [b, coe_realCliffordSpinLastUnit, SubMulAction.val_smul, spinGroup_smul_apply] using h
  let lower : Spin n ≃ₜ P.snd :=
    (realCliffordSpinContinuousMulEquivLastStabilizer n).toHomeomorph.trans (Homeomorph.setCongr hPole.symm)
  let e : Spin n ≅ P.snd := TopCat.isoOfHomeo lower
  have hIncl : e.hom ≫ P.map = spinOrbitFibreInclusion n := by
    ext x
    change (↑(realCliffordSpinContinuousMulEquivLastStabilizer n x) : G) = realCliffordSpinInclusion n x
    rw [realCliffordSpinContinuousMulEquivLastStabilizer_apply, coe_realCliffordSpinStabilizerInclusion_apply]
  let c := sphereTopCellCenter hdim
  obtain ⟨triv, htriv⟩ := isFiberBundle_realCliffordSpinOrbitMap n (g.symm c)
  let upper : (p ⁻¹' {c} : Set G) ≃ₜ Spin n :=
    (Homeomorph.setCongr (hSet c)).trans
      ((t.subtype (fun _ => Iff.rfl)).trans (triv.preimageSingletonHomeomorph htriv))
  let coeff := ModuleCat.of R R
  let relIso : P.singularHomology coeff (q + n) ≅ ((singularChains R).obj (Spin n)).homology q :=
    TauCeti.TopCat.sphereFibrationSingularHomologyIso hdim hp R hn q ≪≫
      upper.toHomotopyEquiv.singularHomologyIso coeff q
  let : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) coeff (q + n)) :=
    P.epi_homologyMap_map_of_isZero coeff (hz.of_iso relIso)
  have hepi : Epi (SSet.homologyMap (TopCat.toSSet.map (e.hom ≫ P.map)) coeff (q + n)) := by
    rw [Functor.map_comp, SSet.homologyMap_comp]
    infer_instance
  exact hIncl ▸ hepi

end MetricReconstruction
