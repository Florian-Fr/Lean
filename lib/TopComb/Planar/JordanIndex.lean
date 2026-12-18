module

public import TopComb.Planar.Winding
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
public import TopComb.Planar.SimpleLoop

@[expose] public section

/-!
# The index of a continuous Jordan loop

Schoenflies identifies a Jordan loop with the unit circle by an ambient homeomorphism.
At an interior point, the loop represents a generator of the fundamental group of the punctured
plane. At an exterior point, it contracts in the image of the closed disk.
-/

namespace TopComb.Planar

open Set Metric TauCeti
open scoped unitInterval

noncomputable section

private theorem isUnit_degree_map_expLoop (H : ContinuousMap.HomotopyEquiv Circle Circle) :
    IsUnit (Circle.degree (Circle.expLoop.map H.toFun.continuous)) := by
  let f := FundamentalGroup.map H.toFun (1 : Circle)
  let l := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have hgen : Subgroup.zpowers l = ⊤ :=
    (Circle.zpowers_fromPath_eq_top_iff _).mpr (by simp)
  apply (Circle.zpowers_fromPath_eq_top_iff _).mp
  rw [← TauCeti.FundamentalGroup.map_fromPath H.toFun 1 Circle.expLoop]
  change Subgroup.zpowers (f l) = ⊤
  rw [← MonoidHom.map_zpowers, hgen]
  exact Subgroup.map_top_of_surjective _ (H.fundamentalGroup_map_bijective 1).surjective

/-- A continuous Jordan loop winds once, in either orientation, about each interior point. -/
theorem IsSimpleLoop.isUnit_winding_of_mem_filledHull {x p : ℂ} {γ : Path x x}
    (hγ : IsSimpleLoop γ) (hp : ∀ t, γ t ≠ p) (hin : p ∈ filledHull (range γ)) :
    IsUnit (winding γ p hp) := by
  have hp' : p ∉ range γ := fun ⟨t, ht⟩ => hp t ht
  obtain ⟨E, hE0, hEs, -, -⟩ :=
    hγ.isJordanCurve.exists_homeomorph_image_sphere_of_mem ⟨hin, hp'⟩
  let eCircle : sphere (0 : ℂ) 1 ≃ₜ (range γ : Set ℂ) := E.subtype (fun z => by
    rw [← hEs]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, he⟩ => E.injective he ▸ hw⟩)
  let ePuncture : ({0}ᶜ : Set ℂ) ≃ₜ ({p}ᶜ : Set ℂ) := E.subtype (fun z => by
    simp only [mem_compl_iff, mem_singleton_iff]
    rw [← hE0, E.injective.eq_iff])
  let H : ContinuousMap.HomotopyEquiv Circle Circle :=
    ((((hγ.toCircleHomeomorph.trans eCircle.symm).toHomotopyEquiv.trans
      (complSingletonHomotopyEquivSphere (0 : ℂ)).symm).trans ePuncture.toHomotopyEquiv).trans
      (complSingletonHomotopyEquivSphere p)).trans (sphereCircleHomeomorph 0 one_pos).toHomotopyEquiv
  have hH (z : Circle) : (H z : ℂ) = (γ.toCircle z - p) / ‖γ.toCircle z - p‖ := by
    have he (u : sphere (0 : ℂ) 1) : (eCircle u : ℂ) = E u := rfl
    have he' (z : (range γ : Set ℂ)) : E (eCircle.symm z) = z :=
      (he _).symm.trans (congrArg Subtype.val (eCircle.apply_symm_apply z))
    change ((sphereCircleHomeomorph 0 one_pos)
      (complSingletonHomotopyEquivSphere p
        (ePuncture ((complSingletonHomotopyEquivSphere (0 : ℂ)).symm
          (eCircle.symm (hγ.toCircleHomeomorph z))))) : ℂ) = _
    rw [coe_sphereCircleHomeomorph_apply, coe_complSingletonHomotopyEquivSphere_apply]
    have hv (v : ({0}ᶜ : Set ℂ)) : (ePuncture v : ℂ) = E v := rfl
    rw [hv, coe_complSingletonHomotopyEquivSphere_symm_apply, add_zero, he',
      hγ.coe_toCircleHomeomorph]
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  have hd : Circle.degree (Circle.expLoop.map H.toFun.continuous) = winding γ p hp := by
    apply Circle.degree_congr
    intro t
    apply Circle.ext
    change (H (Circle.expLoop t) : ℂ) = ((directionPath γ p hp t : Circle) : ℂ)
    rw [hH, coe_directionPath_apply]
    rw [show Circle.expLoop t = unitToCircle t by rw [Circle.expLoop_apply, unitToCircle_apply],
      Path.toCircle_unitToCircle]
  exact hd ▸ isUnit_degree_map_expLoop H

/-- A continuous Jordan loop has winding number zero outside its filled hull. -/
theorem IsSimpleLoop.winding_eq_zero_of_notMem_filledHull {x p : ℂ} {γ : Path x x}
    (hγ : IsSimpleLoop γ) (hp : ∀ t, γ t ≠ p) (hout : p ∉ filledHull (range γ)) :
    winding γ p hp = 0 := by
  obtain ⟨E, hEs, -, hEd⟩ := hγ.isJordanCurve.exists_homeomorph_image_sphere
  have hnorm (t : I) : ‖E.symm (γ t)‖ = 1 := by
    obtain ⟨z, hz, hzt⟩ := hEs ▸ mem_range_self (f := γ) t
    rw [← hzt, E.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hz
  let contraction : C(I × I, ℂ) :=
    ⟨fun st => E ((1 - (st.1 : ℝ)) • E.symm (γ st.2)), by fun_prop⟩
  have havoid (st : I × I) : contraction st ≠ p := by
    intro heq
    apply hout
    rw [← hEd, ← heq]
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, hnorm, mul_one, Real.norm_of_nonneg]
    · linarith [st.1.2.1]
    · linarith [st.1.2.2]
  have hbase : E 0 ≠ p := by
    intro heq
    exact hout (hEd ▸ ⟨0, by simp, heq⟩)
  have hz := winding_eq_of_homotopy γ (Path.refl (E 0)) hp (fun _ => hbase)
    contraction havoid (by intro t; simp [contraction]) (by intro t; simp [contraction])
    (by intro s; simp [contraction])
  have heq : directionPath (Path.refl (E 0)) p (fun _ => hbase) =
      Path.refl (direction (E 0 - p) (sub_ne_zero.mpr hbase)) := Path.ext rfl
  exact hz.trans (by simp [winding, heq])

/-- Winding is odd exactly in the bounded complementary region of a Jordan loop. -/
theorem IsSimpleLoop.winding_odd_iff {x p : ℂ} {γ : Path x x}
    (hγ : IsSimpleLoop γ) (hp : ∀ t, γ t ≠ p) :
    Odd (winding γ p hp) ↔ p ∈ filledHull (range γ) := by
  by_cases hin : p ∈ filledHull (range γ)
  · rcases Int.isUnit_iff.mp (hγ.isUnit_winding_of_mem_filledHull hp hin) with h | h <;> simp [h, hin]
  · simp [hγ.winding_eq_zero_of_notMem_filledHull hp hin, hin]

end

end TopComb.Planar
