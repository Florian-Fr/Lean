module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

public section

/-!
# Integral homology of the tetrahedral space form

The cover by unit quaternions makes the binary tetrahedral space form a closed
three-manifold. Its local orientation transport is trivial because the
abelianization of its fundamental group has order three and the group
permuting the two local orientations has order two.

The covering transfer kills second integral homology by multiplication by
`24`. In top degree, reduction modulo a prime is surjective by local
homology and exactness. The coefficient sequence then makes multiplication
by that prime injective in degree two. Applying this to `2` and `3` gives
vanishing of the second homology. The fundamental class gives the third
homology, and the manifold dimension gives vanishing above it.

For `n = 2` this space form is the rotation quotient in Theorem 5.4 of M. Adamaszek, H. Adams, F.
Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section
open AlgebraicTopology CategoryTheory Limits Metric Module Quaternion TauCeti TauCeti.SU2
open TopComb TopComb.Discontinuity
open scoped Classical
open Set

namespace TopComb.CriticalSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) BinaryTetrahedralSpace := by
  letI : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  let e : sphere (0 : ℍ[ℝ]) 1 ≃ₜ SU2 :=
    unitaryHomeomorphSphere.symm.trans unitaryContinuousMulEquivSpecialUnitaryGroup.toHomeomorph
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SU2 := e.chartedSpace
  letI : Finite binaryTetrahedralSubgroup := inferInstance
  let h := binaryTetrahedralSubgroup.isQuotientCoveringMap (Set.toFinite _).isDiscrete
  exact h.isCoveringMap.isLocalHomeomorph.chartedSpace h.surjective

local instance : T2Space BinaryTetrahedralSpace :=
  ((RegularFrame.simplexModuliHomeomorph 2).symm.trans tetrahedralSpaceHomeomorph.symm).t2Space

local instance : PathConnectedSpace BinaryTetrahedralSpace := by
  let := simplyConnectedSpace_specialUnitaryGroup_two
  exact inferInstanceAs
    (PathConnectedSpace (Quotient (QuotientGroup.leftRel binaryTetrahedralSubgroup)))

private def tetrahedralOrientation : HomologicalOrientation BinaryTetrahedralSpace E 3 := by
  let X := BinaryTetrahedralSpace
  let x : X := QuotientGroup.mk (1 : SU2)
  let L := LocalOrientation X x 3
  let z : L := localOrientationOfChart (chartAt E x) (mem_chart_source E x) (n := 2) (by simp [E])
  let e := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
    (chartAt E x) (mem_chart_source E x)
  have hL : Nat.card L = 2 := nat_card_localOrientation (by simpa [E] using e)
  letI : Finite L := Nat.finite_of_card_ne_zero (by rw [hL]; decide)
  have hperm : Nat.card (Equiv.Perm L) = 2 := by rw [Nat.card_perm, hL]; rfl
  letI : IsCyclic (Equiv.Perm L) := isCyclic_of_prime_card hperm
  letI : CommGroup (Equiv.Perm L) := IsCyclic.commGroup
  let ρ : FundamentalGroup X x →* Equiv.Perm L :=
    { toFun := fun p => localOrientationTransport X E 3 p.toArrow
      map_one' := localOrientationTransport_id X E 3 _
      map_mul' := fun p q => localOrientationTransport_comp X E 3 q.toArrow p.toArrow }
  let ψ := (binaryTetrahedralFundamentalGroupMulEquiv x).abelianizationCongr
  have hπ : Nat.card (Group.Abelianization (FundamentalGroup X x)) = 3 :=
    (Nat.card_congr ψ.toEquiv).trans natCard_abelianization_binaryTetrahedralSubgroup
  have hρ (p : FundamentalGroup X x) : ρ p = 1 := by
    have hpow := pow_card_eq_one' (x := Group.Abelianization.of p)
    rw [hπ] at hpow
    have h₃ := congrArg (Group.Abelianization.lift ρ) hpow
    simp only [map_pow, map_one, Group.Abelianization.lift_apply_of] at h₃
    have h₂ := pow_card_eq_one' (x := ρ p)
    rw [hperm] at h₂
    simpa only [pow_succ (ρ p) 2, h₂, one_mul] using h₃
  let γ (y : X) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  refine ⟨fun y => localOrientationTransport X E 3 (γ y) z, ?_⟩
  intro a b f
  change localOrientationTransport X E 3 f (localOrientationTransport X E 3 (γ a.as) z) =
    localOrientationTransport X E 3 (γ b.as) z
  let p : FundamentalGroup X x := End.of (γ a.as ≫ f ≫ inv (γ b.as))
  have hp : p.toArrow ≫ γ b.as = γ a.as ≫ f := by
    change (γ a.as ≫ f ≫ inv (γ b.as)) ≫ γ b.as = γ a.as ≫ f
    simp
  rw [← Equiv.trans_apply, ← localOrientationTransport_comp, ← hp,
    localOrientationTransport_comp, Equiv.trans_apply]
  change localOrientationTransport X E 3 (γ b.as) (ρ p z) = _
  rw [hρ]
  rfl

set_option maxHeartbeats 500000 in
/-- The third integral homology of the binary tetrahedral space form is `ℤ`. -/
def binaryTetrahedralThirdHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of BinaryTetrahedralSpace)).homology 3 ≃ₗ[ℤ] ℤ := by
  letI : CompactSpace BinaryTetrahedralSpace :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel binaryTetrahedralSubgroup)))
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 3) ⋙
    (evaluation _ _).obj (TopCat.of BinaryTetrahedralSpace)
  let e := (H.mapIso (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).toLinearEquiv
  exact e.trans (tetrahedralOrientation.fundamentalClassEquiv (by simp [E])).symm

/-- The integral homology of the binary tetrahedral space form vanishes above degree three. -/
theorem isZero_binaryTetrahedralHomology_of_three_lt (k : ℕ) (hk : 3 < k) :
    IsZero (((singularChains ℤ).obj (TopCat.of BinaryTetrahedralSpace)).homology k) :=
  isZero_singularHomology_of_lt (E := E) (ModuleCat.of ℤ ℤ) (by simp [E]) hk

private abbrev X := TopCat.of BinaryTetrahedralSpace

private abbrev modCoefficients (p : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ModuleCat.shortComplexOfCompEqZero
    (p • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (Int.castAddHom (ZMod p)).toIntLinearMap (by
      apply LinearMap.ext
      intro x
      change ((p • x : ℤ) : ZMod p) = 0
      simp)

private theorem modCoefficients_shortExact (p : ℕ) (hp : p ≠ 0) :
    (modCoefficients p).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ZMod.intCast_surjective
  · intro x
    change (↑(x : ℤ) : ZMod p) = 0 ↔ ∃ y : ℤ, p • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((p : ℤ) ∣ x) ↔ ∃ y : ℤ, (p : ℤ) * y = x
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
  · intro x y h
    change (p : ℤ) * (x : ℤ) = p * (y : ℤ) at h
    exact mul_left_cancel₀ (by exact_mod_cast hp) h

private theorem twoHomology_mul_prime_injective (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective fun z : ((singularChains ℤ).obj X).homology 2 => p • z := by
  let Z := ModuleCat.of ℤ ℤ
  let A := ModuleCat.of ℤ (ZMod p)
  let : CompactSpace BinaryTetrahedralSpace :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel binaryTetrahedralSubgroup)))
  let hS := modCoefficients_shortExact p hp.out.ne_zero
  let H₃ (R : ModuleCat.{0} ℤ) := ((singularHomologyFunctor _ 3).obj R).obj X
  let f : H₃ Z ⟶ H₃ A := ((singularHomologyFunctor _ 3).map (modCoefficients p).g).app X
  let δ := X.singularHomologyBockstein hS 3 2
  let topEquiv := binaryTetrahedralThirdHomologyLinearEquiv
  let μ : H₃ Z := topEquiv.symm 1
  have hmul (k : ℕ) : ((singularHomologyFunctor _ k).map (modCoefficients p).f).app X =
      p • 𝟙 (((singularHomologyFunctor _ k).obj Z).obj X) := by
    let H := singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
      (evaluation _ _).obj X ⋙ HomologicalComplex.homologyFunctor _ _ k
    change H.map (p • 𝟙 Z) = p • 𝟙 (H.obj Z)
    rw [Functor.map_nsmul, H.map_id]
  have hμ : f μ ≠ 0 := by
    intro h
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (X.singularHomology_exact_coefficient₂ hS 3) μ h
    change ((singularHomologyFunctor _ 3).map (modCoefficients p).f).app X w = μ at hw
    rw [hmul] at hw
    have he := congrArg topEquiv hw
    change topEquiv (p • w) = topEquiv (topEquiv.symm 1) at he
    rw [map_nsmul, LinearEquiv.apply_symm_apply, nsmul_eq_mul] at he
    exact hp.out.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ⟨_, he.symm⟩))
  let x : BinaryTetrahedralSpace := QuotientGroup.mk (1 : SU2)
  let e := singularHomologyComplSingletonIsoOfFinrankEq (n := 2) A (chartAt E x)
    (mem_chart_source E x) (by simp [E])
  let g : H₃ A →ₗ[ℤ] ZMod p :=
    e.toLinearEquiv.toLinearMap.comp (singularHomologyToLocalHomology A x 3)
  have hg : Function.Injective g := e.toLinearEquiv.injective.comp
    (singularHomologyToLocalHomology_injective A (E := E) (by simp [E] : finrank ℝ E = 3) x)
  have hz : g (f μ) ≠ 0 := by
    rw [← g.map_zero]
    exact hg.ne hμ
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (g a / g (f μ))
    refine ⟨t • μ, hg ?_⟩
    let u := g.comp f.hom
    change u (t • μ) = g a
    rw [map_zsmul]
    change t • (g (f μ) : ZMod p) = g a
    rw [← Int.cast_smul_eq_zsmul (R := ZMod p), smul_eq_mul, ht, div_mul_cancel₀ _ hz]
  have hδ : δ = 0 := by
    let : Epi f := (ModuleCat.epi_iff_surjective f).mpr hf
    apply (cancel_epi f).mp
    rw [comp_zero]
    exact X.comp_singularHomologyBockstein hS 3 2
  have h : Function.Injective
      (((singularHomologyFunctor _ 2).map (modCoefficients p).f).app X) := by
    apply (ModuleCat.mono_iff_injective _).mp
    apply (X.singularHomology_exact_coefficient₁ hS 3 2).mono_g
    exact hδ
  rw [hmul] at h
  exact h

/-- The second integral homology of the binary tetrahedral space form vanishes. -/
theorem isZero_binaryTetrahedralSecondHomology :
    IsZero (((singularChains ℤ).obj (TopCat.of BinaryTetrahedralSpace)).homology 2) := by
  let Z := ModuleCat.of ℤ ℤ
  let e : SU2 ≃ₜ sphere (0 : ℍ[ℝ]) 1 :=
    unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.trans unitaryHomeomorphSphere
  have hS := isZero_reducedSingularHomologyFunctor_sphere_of_ne Z (E := ℍ[ℝ])
    Quaternion.finrank_eq_four (by decide : 2 ≠ 3)
  have hSU : IsZero (((singularChains ℤ).obj (TopCat.of SU2)).homology 2) :=
    hS.of_iso (e.toHomotopyEquiv.singularHomologyIso Z 2 ≪≫
      ((reducedSingularHomologySuccIso Z 1).app _).symm)
  let : Finite binaryTetrahedralSubgroup := inferInstance
  let : Finite binaryTetrahedralSubgroup.op :=
    Finite.of_equiv _ binaryTetrahedralSubgroup.equivOp
  let c := binaryTetrahedralSubgroup.isQuotientCoveringMap (Set.toFinite _).isDiscrete
  have hc (b : X) : Nat.card ((QuotientGroup.mk : SU2 → X) ⁻¹' {b}) = 24 := by
    obtain ⟨q, hq⟩ := c.surjective b
    rw [Nat.card_congr ((c.fiberEquivGroup ⟨q, hq⟩).trans
      binaryTetrahedralSubgroup.equivOp.symm), natCard_binaryTetrahedralSubgroup]
  let q : TopCat.of SU2 ⟶ X := TopCat.ofHom ⟨QuotientGroup.mk, c.isCoveringMap.continuous⟩
  have htransfer := IsCoveringMap.homologyMap_singularTransfer_comp_homologyMap
    (p := q) c.isCoveringMap c.finite_fiber Z hc 2
  have hzero : (24 : ℕ) • 𝟙 (((singularChains ℤ).obj X).homology 2) = 0 := by
    let tr := HomologicalComplex.homologyMap
      (IsCoveringMap.singularTransfer (p := q) c.isCoveringMap c.finite_fiber Z) 2
    have hSU' : IsZero ((TopCat.toSSet.obj (TopCat.of SU2)).homology Z 2) := hSU
    have hcomp : tr ≫ SSet.homologyMap (TopCat.toSSet.map q) Z 2 = 0 := by
      rw [hSU'.eq_of_tgt tr 0, zero_comp]
    exact htransfer.symm.trans hcomp
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hinj₂ := twoHomology_mul_prime_injective 2
  have hinj₃ := twoHomology_mul_prime_injective 3
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  have ha : (24 : ℕ) • a = (24 : ℕ) • b := by
    have h (y : ((singularChains ℤ).obj X).homology 2) : (24 : ℕ) • y = 0 := by
      simpa using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hzero) y
    rw [h a, h b]
  exact hinj₃ (hinj₂ (hinj₂ (hinj₂ (by simpa only [smul_smul, Nat.reduceMul] using ha))))

private def tetrahedralRotationQuotientHomologyIso (k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (RegularFrame.SimplexRotationQuotient 2))).homology k ≅
      ((singularChains ℤ).obj X).homology k :=
  tetrahedralSpaceHomeomorph.symm.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) k

private def geodesicTwoSphereHomologyIso (k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2))
        (Real.arccos (-1 / 3)))))).homology ((k + 3) + 1) ≅
      ((singularChains ℤ).obj X).homology (k + 1) := by
  have hr : Real.arccos (-1 / ((2 : ℝ) + 1)) = Real.arccos (-1 / 3) := by norm_num
  rw [← hr]
  exact criticalGeodesicSphereHomologySuccIso 2 k ≪≫
    tetrahedralRotationQuotientHomologyIso (k + 1)

private def chordalTwoSphereHomologyIso (k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere 2)
        (Real.sqrt (8 / 3)))))).homology ((k + 3) + 1) ≅
      ((singularChains ℤ).obj X).homology (k + 1) := by
  have hr : Real.sqrt (2 + 2 / ((2 : ℝ) + 1)) = Real.sqrt (8 / 3) := by norm_num
  rw [← hr]
  exact criticalChordalSphereHomologySuccIso 2 k ≪≫
    tetrahedralRotationQuotientHomologyIso (k + 1)

/-- The sixth integral homology of the geodesic critical two-sphere thickening is `ℤ`. -/
def criticalGeodesicTwoSphereSixthHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2))
        (Real.arccos (-1 / 3)))))).homology 6 ≃ₗ[ℤ] ℤ :=
  (geodesicTwoSphereHomologyIso 2).toLinearEquiv.trans binaryTetrahedralThirdHomologyLinearEquiv

/-- The sixth integral homology of the chordal critical two-sphere thickening is `ℤ`. -/
def criticalChordalTwoSphereSixthHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere 2)
        (Real.sqrt (8 / 3)))))).homology 6 ≃ₗ[ℤ] ℤ :=
  (chordalTwoSphereHomologyIso 2).toLinearEquiv.trans binaryTetrahedralThirdHomologyLinearEquiv

/-- The fifth integral homology of the geodesic critical two-sphere thickening vanishes. -/
theorem isZero_criticalGeodesicTwoSphereFifthHomology :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2))
        (Real.arccos (-1 / 3)))))).homology 5) :=
  isZero_binaryTetrahedralSecondHomology.of_iso (geodesicTwoSphereHomologyIso 1)

/-- The fifth integral homology of the chordal critical two-sphere thickening vanishes. -/
theorem isZero_criticalChordalTwoSphereFifthHomology :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere 2)
        (Real.sqrt (8 / 3)))))).homology 5) :=
  isZero_binaryTetrahedralSecondHomology.of_iso (chordalTwoSphereHomologyIso 1)

/-- Above degree six the integral homology of the geodesic critical two-sphere thickening
vanishes. -/
theorem isZero_criticalGeodesicTwoSphereHomology_of_six_lt (j : ℕ) (hj : 6 < j) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2))
        (Real.arccos (-1 / 3)))))).homology j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k + 3) + 1 := ⟨j - 4, by omega⟩
  exact (isZero_binaryTetrahedralHomology_of_three_lt (k + 1) (by omega)).of_iso
    (geodesicTwoSphereHomologyIso k)

/-- Above degree six the integral homology of the chordal critical two-sphere thickening
vanishes. -/
theorem isZero_criticalChordalTwoSphereHomology_of_six_lt (j : ℕ) (hj : 6 < j) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere 2)
        (Real.sqrt (8 / 3)))))).homology j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k + 3) + 1 := ⟨j - 4, by omega⟩
  exact (isZero_binaryTetrahedralHomology_of_three_lt (k + 1) (by omega)).of_iso
    (chordalTwoSphereHomologyIso k)

end TopComb.CriticalSphere
