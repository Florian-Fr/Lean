module

public import MetricReconstruction.RotationQuotientCodimensionTwo
public import TauCeti.Topology.Covering.AssociatedBundle
public import TauCeti.Topology.VectorBundle.Orientation.Atlas
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.RankDegreeHomology
import TauCeti.Topology.FiberBundle.Separation
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Topology.Algebra.ProperAction.Basic
import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Four

public section

/-!
# The three-dimensional simplex rotation quotient and unit quaternions

The binary simplex group for the reference four-simplex acts on the two unit quaternion factors
of compact `Spin(4)`. Its projections give actions on a single quaternion three-sphere.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Matrix Metric Set TauCeti TopComb TopComb.Discontinuity
  Topology
open scoped ContinuousMap Quaternion

namespace MetricReconstruction

open RegularFrame

private abbrev QUnit := unitary ℍ[ℝ]

/-- Projection of the binary four-simplex rotation group to the first unit quaternion. -/
def spinSimplexQuaternionProjection : SpinSimplexGroup 3 →* unitary ℍ[ℝ] :=
  (MonoidHom.fst QUnit QUnit).comp
    (realSpinFourEquivQuaternionUnitaryProd.toMonoidHom.comp (SpinSimplexGroup 3).subtype)

private theorem spinFour_eq_one_of_first_eq_one_of_fixed (s : realCliffordSpinGroupZero 4)
    (hs : (realSpinFourEquivQuaternionUnitaryProd s).1 = 1)
    (x : Fin 4 → ℝ) (hx : x ≠ 0) (hfix : s • x = x) : s = 1 := by
  let y := realCliffordFourZeroQuaternionEquiv x
  have hy : y ≠ 0 := fun h => hx (realCliffordFourZeroQuaternionEquiv.injective
    (h.trans (map_zero _).symm))
  have h := realSpinFourEquivQuaternionUnitaryProd_action s x
  rw [hfix, hs] at h
  change y = (1 : ℍ[ℝ]) * y * star ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]) at h
  simp only [one_mul] at h
  have h₂ : star ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]) = 1 :=
    mul_left_cancel₀ hy (h.symm.trans (mul_one y).symm)
  apply realSpinFourEquivQuaternionUnitaryProd.injective
  rw [map_one]
  exact Prod.ext hs (Subtype.ext (star_injective (by simpa using h₂)))

private theorem spinProjection_three_smul (s : realCliffordSpinGroupZero 4) (v : Fin 4 → ℝ) :
    s • v = Matrix.toLin' (spinProjection 3 s : Matrix (Fin 4) (Fin 4) ℝ) v := by
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 4
  have h : e (spinProjection 3 s) = spinToSpecialOrthogonal (realCliffordForm 4 0) s := by
    exact spinProjection_toSpecialOrthogonal 3 s
  have he := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply 4
    (spinProjection 3 s) v
  change (e (spinProjection 3 s)).val v = _ at he
  simpa only [h, coe_spinToSpecialOrthogonal_apply, spinGroup_smul_apply] using he

private theorem exists_alternatingRotation_three_fixed :
    ∃ (g : simplexRotationGroup 3) (v : Fin 4 → ℝ),
      g ≠ 1 ∧ v ≠ 0 ∧ Matrix.toLin' (g.val : Matrix (Fin 4) (Fin 4) ℝ) v = v := by
  let σ : alternatingGroup (Vertices 3) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by
      simp [show (0 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 3 by decide])⟩
  have hσ : σ ≠ 1 := by
    intro h
    have hh := congrArg (fun t : alternatingGroup (Vertices 3) => t.val 0) h
    change ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 0 = 0 at hh
    revert hh
    decide
  have hfix : σ.val 4 = 4 := by
    change ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 4 = 4
    decide
  let u := (reference 3).ambient 4
  let v := WithLp.ofLp u
  refine ⟨(alternatingRotation 3).rangeRestrict σ, v, ?_, ?_, ?_⟩
  · intro h
    exact hσ (alternatingRotation_injective 3
      ((congrArg Subtype.val h).trans (map_one (alternatingRotation 3)).symm))
  · intro h
    have h₀ : u = 0 := WithLp.ofLp_injective 2 h
    have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp ((reference 3).vertex 4).property
    rw [h₀, norm_zero] at hu
    exact zero_ne_one hu
  · have h := frameMap_vertex (reference 3) (reference 3) σ.val 4
    rw [hfix, ← toEuclideanLin_frameMatrix] at h
    exact congrArg WithLp.ofLp h

/-- The projection to the first quaternion factor is faithful on the binary four-simplex group. -/
theorem spinSimplexQuaternionProjection_injective :
    Function.Injective spinSimplexQuaternionProjection := by
  let p := spinSimplexProjection 3
  let f := spinSimplexQuaternionProjection
  let N := f.ker.map p
  let : N.Normal := (inferInstance : f.ker.Normal).map p (spinSimplexProjection_surjective 3)
  let a := alternatingRotation 3
  let e := MulEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => alternatingRotation_injective 3 (congrArg Subtype.val h),
      a.rangeRestrict_surjective⟩
  let : IsSimpleGroup (alternatingGroup (Vertices 3)) :=
    alternatingGroup.isSimpleGroup (by simp [Vertices])
  let : IsSimpleGroup (simplexRotationGroup 3) := e.isSimpleGroup_congr.mp inferInstance
  have hN : N = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun h => ?_
    obtain ⟨s, v, hs, hv, hsv⟩ := exists_alternatingRotation_three_fixed
    have hmem : s ∈ N := h ▸ Subgroup.mem_top s
    obtain ⟨g, hg, hg'⟩ := hmem
    have hfix : g.val • v = v := by
      rw [spinProjection_three_smul]
      exact (congrArg (fun t : Rotation 3 =>
        Matrix.toLin' (t : Matrix (Fin 4) (Fin 4) ℝ) v)
        ((coe_spinSimplexProjection_apply 3 g).symm.trans (congrArg Subtype.val hg'))).trans hsv
    have h₀ := spinFour_eq_one_of_first_eq_one_of_fixed g.val hg v hv hfix
    rw [show g = 1 from Subtype.ext h₀, map_one] at hg'
    exact hs hg'.symm
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have hp : p g ∈ N := ⟨g, hg, rfl⟩
  rw [hN, Subgroup.mem_bot] at hp
  have hfix : g.val • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = Pi.single 0 1 := by
    rw [spinProjection_three_smul, show spinProjection 3 g.val = 1 from
      (coe_spinSimplexProjection_apply 3 g).symm.trans (congrArg Subtype.val hp)]
    simp
  have hv : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp at hh
  exact Subtype.ext (spinFour_eq_one_of_first_eq_one_of_fixed g.val hg _ hv hfix)

/-- The spherical quotient by the first quaternion image of the binary simplex group. -/
abbrev QuaternionSimplexQuotient :=
  unitary ℍ[ℝ] ⧸ spinSimplexQuaternionProjection.range

private abbrev Binary := (SpinSimplexGroup 3).op
private abbrev FirstImage := spinSimplexQuaternionProjection.range
private structure SecondQUnit where
  val : QUnit

@[instance_reducible]
private def secondQUnitTopology : TopologicalSpace SecondQUnit :=
  TopologicalSpace.induced SecondQUnit.val inferInstance

attribute [local instance] secondQUnitTopology

private def secondQUnitHomeomorph : SecondQUnit ≃ₜ QUnit where
  toFun := SecondQUnit.val
  invFun := SecondQUnit.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

private def unopBinary (g : Binary) : SpinSimplexGroup 3 :=
  ⟨g.val.unop, g.property⟩

private def firstBinary (g : Binary) : QUnit :=
  spinSimplexQuaternionProjection (unopBinary g)

private def secondBinary (g : Binary) : QUnit :=
  (realSpinFourEquivQuaternionUnitaryProd (unopBinary g).val).2

private def binaryFirstOpposite : Binary →* FirstImage.op where
  toFun g := ⟨MulOpposite.op (firstBinary g), ⟨unopBinary g, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change MulOpposite.op (spinSimplexQuaternionProjection 1) = 1
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Subtype.ext
    change MulOpposite.op (spinSimplexQuaternionProjection (unopBinary h * unopBinary g)) =
      MulOpposite.op (spinSimplexQuaternionProjection (unopBinary h) *
        spinSimplexQuaternionProjection (unopBinary g))
    rw [map_mul]

private theorem binaryFirstOpposite_bijective : Function.Bijective binaryFirstOpposite := by
  constructor
  · intro g h hgh
    apply Subtype.ext
    apply MulOpposite.unop_injective
    have he := congrArg (fun x : FirstImage.op => x.val.unop) hgh
    exact congrArg Subtype.val (spinSimplexQuaternionProjection_injective he)
  · intro g
    obtain ⟨x, hx⟩ := g.property
    exact ⟨⟨MulOpposite.op x.val, x.property⟩, Subtype.ext (MulOpposite.unop_injective hx)⟩

@[instance_reducible]
private def quaternionFirstAction : MulAction Binary QUnit :=
  MulAction.compHom QUnit binaryFirstOpposite

attribute [local instance] quaternionFirstAction

@[instance_reducible]
private def quaternionSecondAction : MulAction Binary SecondQUnit where
  smul g x := ⟨x.val * secondBinary g⟩
  one_smul x := by
    apply secondQUnitHomeomorph.injective
    change x.val * (realSpinFourEquivQuaternionUnitaryProd 1).2 = x.val
    simp
  mul_smul g h x := by
    apply secondQUnitHomeomorph.injective
    change x.val * (realSpinFourEquivQuaternionUnitaryProd
        ((unopBinary h).val * (unopBinary g).val)).2 =
      (x.val * secondBinary h) * secondBinary g
    rw [map_mul]
    exact (mul_assoc _ _ _).symm

attribute [local instance] quaternionSecondAction

private theorem continuous_quaternionSecondAction : ContinuousConstSMul Binary SecondQUnit where
  continuous_const_smul g := by
    change Continuous (fun x : SecondQUnit => SecondQUnit.mk (x.val * secondBinary g))
    exact secondQUnitHomeomorph.symm.continuous.comp
      (secondQUnitHomeomorph.continuous.mul continuous_const)

attribute [local instance] continuous_quaternionSecondAction

private theorem finite_firstImage : (FirstImage : Set QUnit).Finite := by
  let : Finite (SpinSimplexGroup 3) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup 3)
  exact Set.finite_range spinSimplexQuaternionProjection

private theorem quaternionSimplexCovering :
    IsQuotientCoveringMap (QuotientGroup.mk : QUnit → QuaternionSimplexQuotient) Binary := by
  let c := FirstImage.isQuotientCoveringMap finite_firstImage.isDiscrete
  refine { toIsQuotientMap := c.toIsQuotientMap
           continuous_const_smul := fun g => c.continuous_const_smul (binaryFirstOpposite g)
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro x y
    rw [c.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨h, rfl⟩ := binaryFirstOpposite_bijective.2 g
      exact ⟨h, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨binaryFirstOpposite g, rfl⟩
  · intro x
    obtain ⟨U, hU, hu⟩ := c.disjoint x
    exact ⟨U, hU, fun g hg =>
      binaryFirstOpposite_bijective.1 ((hu (binaryFirstOpposite g) hg).trans (map_one _).symm)⟩

private abbrev QuaternionBalanced := BalancedProduct Binary QUnit SecondQUnit

private def spinFourPairHomeomorph : realCliffordSpinGroupZero 4 ≃ₜ QUnit × SecondQUnit :=
  spinFourQuaternionUnitaryEquiv.toHomeomorph.trans
    ((Homeomorph.refl QUnit).prodCongr secondQUnitHomeomorph.symm)

private theorem spinFourPairHomeomorph_smul (g : Binary) (s : realCliffordSpinGroupZero 4) :
    spinFourPairHomeomorph (g • s) = g • spinFourPairHomeomorph s := by
  have h := realSpinFourEquivQuaternionUnitaryProd.map_mul s (unopBinary g).val
  apply Prod.ext
  · change (realSpinFourEquivQuaternionUnitaryProd (s * (unopBinary g).val)).1 =
      (realSpinFourEquivQuaternionUnitaryProd s).1 * firstBinary g
    exact congrArg Prod.fst h
  · apply secondQUnitHomeomorph.injective
    change (realSpinFourEquivQuaternionUnitaryProd (s * (unopBinary g).val)).2 =
      (realSpinFourEquivQuaternionUnitaryProd s).2 * secondBinary g
    exact congrArg Prod.snd h

private def quaternionBalancedHomeomorph : QuaternionBalanced ≃ₜ SimplexRotationQuotient 3 := by
  let c := spinSimplexQuotientCovering 3
  let q : C(realCliffordSpinGroupZero 4, SimplexRotationQuotient 3) :=
    ⟨(QuotientGroup.mk : Rotation 3 → SimplexRotationQuotient 3) ∘ spinProjection 3, c.continuous⟩
  let e := spinFourPairHomeomorph
  let p : C(realCliffordSpinGroupZero 4, QuaternionBalanced) :=
    ⟨fun s => BalancedProduct.mk Binary (e s).1 (e s).2,
      isQuotientMap_quotient_mk'.continuous.comp e.continuous⟩
  have hp : IsQuotientMap p := isQuotientMap_quotient_mk'.comp e.isQuotientMap
  have he (s t : realCliffordSpinGroupZero 4) : p s = p t ↔ q s = q t := by
    change BalancedProduct.mk Binary (e s).1 (e s).2 =
      BalancedProduct.mk Binary (e t).1 (e t).2 ↔ _
    have hc : q s = q t ↔ s ∈ MulAction.orbit Binary t := c.apply_eq_iff_mem_orbit
    rw [BalancedProduct.mk_eq_mk_iff, hc]
    constructor
    · rintro ⟨g, g₁, g₂⟩
      exact ⟨g, e.injective ((spinFourPairHomeomorph_smul g t).trans (Prod.ext g₁ g₂))⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, congrArg Prod.fst (spinFourPairHomeomorph_smul g t).symm,
        congrArg Prod.snd (spinFourPairHomeomorph_smul g t).symm⟩
  exact (hp.homeomorph (f := p)).symm.trans
    ((Homeomorph.Quotient.congrRight (r := Setoid.ker p) (r' := Setoid.ker q) he).trans
      (c.toIsQuotientMap.homeomorph (f := q)))

private def quaternionBalancedProjection :
    TopCat.of QuaternionBalanced ⟶ TopCat.of QuaternionSimplexQuotient :=
  TopCat.ofHom ⟨BalancedProduct.proj SecondQUnit (fun g _ => quaternionSimplexCovering.map_smul g),
    BalancedProduct.continuous_proj _ _ quaternionSimplexCovering.continuous⟩

private theorem quaternionBalancedProjection_isNConnected :
    quaternionBalancedProjection.hom.IsNConnected 3 := by
  let p := quaternionBalancedProjection
  let h := quaternionSimplexCovering
  have hp : TauCeti.TopCat.serreFibrations p := h.mem_serreFibrations_balancedProductProj SecondQUnit
  apply (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations hp 3).2
  intro b
  obtain ⟨x, rfl⟩ := h.surjective b
  let e := (h.balancedProductFiberHomeomorph SecondQUnit x).symm.trans
    (secondQUnitHomeomorph.trans Quaternion.unitaryHomeomorphSphere)
  refine ⟨⟨e.symm ⟨1, by simp⟩⟩, fun y k hk => ?_⟩
  have := subsingleton_homotopyGroup_sphere_of_lt (n := 3)
    (show Module.finrank ℝ ℍ[ℝ] = 3 + 1 from Quaternion.finrank_eq_four)
    (N := Fin k) (by simpa using hk) (e y)
  exact (HomotopyGroup.homeomorphEquiv e y).subsingleton

/-- Below degree three the four-simplex rotation quotient has the integral homology
of the quotient of the unit quaternion sphere by the first quaternion image. -/
def rotationQuotientThreeHomologyIsoQuaternionQuotient (j : ℕ) (hj : j < 3) :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology j ≅
      ((singularChains ℤ).obj (TopCat.of QuaternionSimplexQuotient)).homology j := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)
  have hi : IsIso (H.map quaternionBalancedProjection) :=
    quaternionBalancedProjection_isNConnected.isIso_singularHomologyMap ℤ hj
  exact quaternionBalancedHomeomorph.symm.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) j ≪≫
    @asIso _ _ _ _ (H.map quaternionBalancedProjection) hi

private abbrev QuaternionModel := EuclideanSpace ℝ (Fin 3)

private theorem simplyConnected_quaternionUnit : SimplyConnectedSpace QUnit := by
  let : SimplyConnectedSpace (realCliffordSpinGroupZero 3) :=
    simplyConnectedSpace_realCliffordSpinGroupZero_three
  exact realSpinThreeContinuousMulEquivQuaternionUnitary.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

local instance : CompactSpace (unitary ℍ[ℝ]) :=
  Quaternion.unitaryHomeomorphSphere.symm.compactSpace

private theorem quaternionQuotientT2 : T2Space QuaternionSimplexQuotient := by
  let : IsClosed (FirstImage : Set QUnit) := finite_firstImage.isClosed
  infer_instance

@[instance_reducible]
private def quaternionSimplexChartedSpace : ChartedSpace QuaternionModel QuaternionSimplexQuotient := by
  let : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  let : ChartedSpace QuaternionModel QUnit := Quaternion.unitaryHomeomorphSphere.symm.chartedSpace
  exact quaternionSimplexCovering.isLocalHomeomorph.chartedSpace quaternionSimplexCovering.surjective

private theorem abelianization_quaternionSimplex_subsingleton :
    Subsingleton (Group.Abelianization (FundamentalGroup QuaternionSimplexQuotient
      (QuotientGroup.mk (1 : QUnit)))) := by
  let : SimplyConnectedSpace QUnit := simplyConnected_quaternionUnit
  let e := (quaternionSimplexCovering.fundamentalGroupEquiv ⟨1, rfl⟩).trans
    (SpinSimplexGroup 3).mulEquivOpMop.symm
  have : Subsingleton (Group.Abelianization (SpinSimplexGroup 3)) := by
    unfold Group.Abelianization
    rw [commutator_spinSimplexGroup 3 le_rfl]
    exact QuotientGroup.subsingleton_quotient_top
  exact e.abelianizationCongr.injective.subsingleton

private def quaternionSimplexOrientation :
    letI := quaternionQuotientT2
    letI := quaternionSimplexChartedSpace
    HomologicalOrientation QuaternionSimplexQuotient QuaternionModel 3 := by
  let X := QuaternionSimplexQuotient
  let E := QuaternionModel
  letI := quaternionSimplexChartedSpace
  let : T2Space X := quaternionQuotientT2
  let : SimplyConnectedSpace QUnit := simplyConnected_quaternionUnit
  let : PathConnectedSpace X := quaternionSimplexCovering.surjective.pathConnectedSpace
    quaternionSimplexCovering.continuous
  let x : X := QuotientGroup.mk (1 : QUnit)
  let L := LocalOrientation X x 3
  let e := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
    (chartAt E x) (mem_chart_source E x)
  have hL : Nat.card L = 2 := nat_card_localOrientation (by simpa [E, QuaternionModel] using e)
  have hLpos : 0 < Nat.card L := by rw [hL]; decide
  let z : L := (Nat.card_pos_iff.mp hLpos).1.some
  let : Finite L := (Nat.card_pos_iff.mp hLpos).2
  have hperm : Nat.card (Equiv.Perm L) = 2 := by rw [Nat.card_perm, hL]; rfl
  let : IsCyclic (Equiv.Perm L) := isCyclic_of_prime_card hperm
  let : CommGroup (Equiv.Perm L) := IsCyclic.commGroup
  let ρ : FundamentalGroup X x →* Equiv.Perm L :=
    { toFun := fun p => localOrientationTransport X E 3 p.toArrow
      map_one' := localOrientationTransport_id X E 3 _
      map_mul' := fun p q => localOrientationTransport_comp X E 3 q.toArrow p.toArrow }
  let : Subsingleton (Group.Abelianization (FundamentalGroup X x)) := abelianization_quaternionSimplex_subsingleton
  have hρ (p : FundamentalGroup X x) : ρ p = 1 := by
    have h : Group.Abelianization.of p = 1 := Subsingleton.elim _ _
    simpa only [Group.Abelianization.lift_apply_of, map_one] using
      congrArg (Group.Abelianization.lift ρ) h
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

private theorem isZero_quaternionUnitHomology_two :
    IsZero (((singularChains ℤ).obj (TopCat.of QUnit)).homology 2) := by
  let S := sphere (0 : ℍ[ℝ]) 1
  have hS : IsZero (((singularChains ℤ).obj (TopCat.of S)).homology 2) :=
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
      (show Module.finrank ℝ ℍ[ℝ] = 3 + 1 from Quaternion.finrank_eq_four) (by decide : 2 ≠ 3)).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app _).symm
  exact hS.of_iso (Quaternion.unitaryHomeomorphSphere.toHomotopyEquiv.singularHomologyIso
    (ModuleCat.of ℤ ℤ) 2)

/-- The top integral homology of the spherical quaternion quotient is infinite cyclic. -/
def quaternionSimplexThirdHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of QuaternionSimplexQuotient)).homology 3 ≃ₗ[ℤ] ℤ := by
  let X := QuaternionSimplexQuotient
  let := quaternionSimplexChartedSpace
  let : T2Space X := quaternionQuotientT2
  let : SimplyConnectedSpace QUnit := simplyConnected_quaternionUnit
  let : PathConnectedSpace X := quaternionSimplexCovering.surjective.pathConnectedSpace
    quaternionSimplexCovering.continuous
  let : CompactSpace X := inferInstanceAs (CompactSpace (QUnit ⧸ FirstImage))
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 3) ⋙ (evaluation _ _).obj (TopCat.of X)
  let e := (H.mapIso (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).toLinearEquiv
  exact e.trans (quaternionSimplexOrientation.fundamentalClassEquiv (by simp [QuaternionModel])).symm

private theorem isZero_quaternionSimplexHomology_two :
    IsZero (((singularChains ℤ).obj (TopCat.of QuaternionSimplexQuotient)).homology 2) := by
  let X := QuaternionSimplexQuotient
  let := quaternionSimplexChartedSpace
  let : T2Space X := quaternionQuotientT2
  let : SimplyConnectedSpace QUnit := simplyConnected_quaternionUnit
  let : PathConnectedSpace X := quaternionSimplexCovering.surjective.pathConnectedSpace
    quaternionSimplexCovering.continuous
  let : CompactSpace X := inferInstanceAs (CompactSpace (QUnit ⧸ FirstImage))
  let Z := ModuleCat.of ℤ ℤ
  let K := (TopCat.toSSet.obj (TopCat.of X)).homology Z 2
  change IsZero K
  let x : X := QuotientGroup.mk (1 : QUnit)
  let topEquiv := quaternionSimplexThirdHomologyLinearEquiv
  let p : TopCat.of QUnit ⟶ TopCat.of X :=
    TopCat.ofHom ⟨QuotientGroup.mk, quaternionSimplexCovering.continuous⟩
  have hq : IsQuotientCoveringMap p Binary := quaternionSimplexCovering
  let : Finite (SpinSimplexGroup 3) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup 3)
  let : Finite Binary := Finite.of_equiv _ (SpinSimplexGroup 3).equivOp
  let d := Nat.card Binary
  have hd : d ≠ 0 := Nat.card_pos.ne'
  have hcard (b : X) : Nat.card (p ⁻¹' {b}) = d := by
    obtain ⟨a, ha⟩ := hq.surjective b
    exact Nat.card_congr (hq.fiberEquivGroup ⟨a, ha⟩)
  have htf := hq.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hq.finite_fiber Z hcard 2
  have hzQ : IsZero ((TopCat.toSSet.obj (TopCat.of QUnit)).homology Z 2) :=
    isZero_quaternionUnitHomology_two
  have ht := hzQ.eq_of_tgt
    (HomologicalComplex.homologyMap (hq.isCoveringMap.singularTransfer hq.finite_fiber Z) 2) 0
  rw [ht, zero_comp] at htf
  have hinj (m : ℕ) (hm : m ≠ 0) :
      Function.Injective fun y : K => m • y := by
    induction m using Nat.recOnMul with
    | zero => exact (hm rfl).elim
    | one =>
      intro y z h
      simpa only [one_nsmul] using h
    | prime p hp =>
      let : Fact p.Prime := ⟨hp⟩
      exact codimensionOne_mul_prime_injective x topEquiv p
    | mul a b ha hb =>
      have ha' : a ≠ 0 := fun h => hm (h ▸ zero_mul b)
      have hb' : b ≠ 0 := fun h => hm (h ▸ mul_zero a)
      intro y z h
      exact ha ha' (hb hb' (by simpa only [mul_nsmul] using h))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine (subsingleton_iff_forall_eq 0).mpr fun y => hinj d hd ?_
  have hy := congrArg (fun f : K ⟶ K => f.hom y) htf.symm
  have hz : (0 : K →ₗ[ℤ] K) y = 0 := rfl
  rw [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero, hz,
    ← Nat.cast_smul_eq_nsmul ℤ] at hy
  change (d : ℤ) • y = 0 at hy
  calc
    d • y = (d : ℤ) • y := by rw [natCast_zsmul]
    _ = 0 := hy
    _ = d • (0 : K) := (nsmul_zero _).symm

/-- The three-sphere simplex rotation quotient has vanishing second integral homology. -/
theorem isZero_rotationQuotientThreeHomology_two :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology 2) :=
  isZero_quaternionSimplexHomology_two.of_iso
    (rotationQuotientThreeHomologyIsoQuaternionQuotient 2 (by decide))

/-- The spherical quaternion quotient has zero integral homology outside degrees zero and three. -/
theorem isZero_quaternionSimplexHomology_of_ne (j : ℕ) (h₀ : j ≠ 0) (h₃ : j ≠ 3) :
    IsZero (((singularChains ℤ).obj (TopCat.of QuaternionSimplexQuotient)).homology j) := by
  by_cases h₁ : j = 1
  · subst j
    exact (isZero_rotationQuotientFirstHomology 3 le_rfl).of_iso
      (rotationQuotientThreeHomologyIsoQuaternionQuotient 1 (by decide)).symm
  by_cases h₂ : j = 2
  · subst j
    exact isZero_quaternionSimplexHomology_two
  let := quaternionSimplexChartedSpace
  let : T2Space QuaternionSimplexQuotient := quaternionQuotientT2
  exact isZero_singularHomology_of_lt (E := QuaternionModel) (ModuleCat.of ℤ ℤ)
    (by simp [QuaternionModel]) (by omega : 3 < j)

/-- The critical geodesic thickening of the three-sphere has vanishing sixth integral homology. -/
theorem isZero_criticalGeodesicThreeSphereHomology_six :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 3))
        (Real.arccos (-1 / ((3 : ℝ) + 1))))))).homology 6) :=
  isZero_rotationQuotientThreeHomology_two.of_iso (criticalGeodesicSphereHomologySuccIso 3 1)

/-- The critical chordal thickening of the three-sphere has vanishing sixth integral homology. -/
theorem isZero_criticalChordalThreeSphereHomology_six :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 3)
        (Real.sqrt (2 + 2 / ((3 : ℝ) + 1))))))).homology 6) :=
  isZero_rotationQuotientThreeHomology_two.of_iso (criticalChordalSphereHomologySuccIso 3 1)

private abbrev QuaternionSpace := ℍ[ℝ]

private def quaternionRightMul (a : QUnit) : (QuaternionSpace →L[ℝ] QuaternionSpace)ˣ where
  val := (ContinuousLinearMap.mul ℝ QuaternionSpace).flip a
  inv := (ContinuousLinearMap.mul ℝ QuaternionSpace).flip (a⁻¹ : QUnit)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    change x * (↑(a⁻¹) : QuaternionSpace) * a = x
    have h : (↑(a⁻¹) : QuaternionSpace) * a = 1 := congrArg Subtype.val (inv_mul_cancel a)
    rw [mul_assoc, h, mul_one]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    change x * (a : QuaternionSpace) * (↑(a⁻¹) : QuaternionSpace) = x
    have h : (a : QuaternionSpace) * (↑(a⁻¹) : QuaternionSpace) = 1 :=
      congrArg Subtype.val (mul_inv_cancel a)
    rw [mul_assoc, h, mul_one]

private def quaternionRepresentation : Binary →* (QuaternionSpace →L[ℝ] QuaternionSpace)ˣ where
  toFun g := quaternionRightMul (secondBinary g)
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro x
    change x * ↑(realSpinFourEquivQuaternionUnitaryProd 1).2 = x
    simp
  map_mul' g h := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro x
    change x * ↑(realSpinFourEquivQuaternionUnitaryProd
        ((unopBinary h).val * (unopBinary g).val)).2 =
      x * (secondBinary h : QuaternionSpace) * secondBinary g
    rw [map_mul, mul_assoc]
    rfl

private theorem quaternionRepresentation_apply (g : Binary) (x : QuaternionSpace) :
    (quaternionRepresentation g : QuaternionSpace →L[ℝ] QuaternionSpace) x =
      x * secondBinary g :=
  rfl

private theorem quaternionRepresentation_norm (g : Binary) (x : QuaternionSpace) :
    ‖(quaternionRepresentation g : QuaternionSpace →L[ℝ] QuaternionSpace) x‖ = ‖x‖ := by
  have h : ‖(secondBinary g : QuaternionSpace)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((Quaternion.mem_unitary_iff_mem_sphere_zero_one _).mp (secondBinary g).property)
  rw [quaternionRepresentation_apply, norm_mul, h, mul_one]

/-- The real rank-four vector bundle associated to the binary simplex action on the second
quaternion factor. -/
def quaternionVectorBundleCore :
    VectorBundleCore ℝ QuaternionSimplexQuotient (ℍ[ℝ]) (unitary ℍ[ℝ]) :=
  quaternionSimplexCovering.associatedCore quaternionRepresentation

/-- The fibers of the rank-four associated quaternion vector bundle over the spherical quotient. -/
abbrev QuaternionSphereVectorBundle : QuaternionSimplexQuotient → Type :=
  quaternionVectorBundleCore.Fiber

private theorem quaternionVectorBundleCore_coordChange_norm (i j : QUnit)
    (b : QuaternionSimplexQuotient) (v : QuaternionSpace) :
    ‖quaternionVectorBundleCore.coordChange i j b v‖ = ‖v‖ := by
  unfold quaternionVectorBundleCore
  rw [IsQuotientCoveringMap.associatedCore_coordChange]
  apply quaternionRepresentation_norm

private abbrev QuaternionTotalSpace := Bundle.TotalSpace (ℍ[ℝ]) QuaternionSphereVectorBundle

private def quaternionFiberNorm (p : QuaternionTotalSpace) : ℝ :=
  @norm QuaternionSpace _ p.2

private theorem quaternionFiberNorm_continuous : Continuous quaternionFiberNorm := by
  rw [continuous_iff_continuousAt]
  intro p
  let C := quaternionVectorBundleCore
  let i := C.indexAt p.proj
  let t := C.localTriv i
  have hmem : p ∈ t.source := t.mem_source.mpr (C.mem_baseSet_at p.proj)
  have hc := continuous_norm.continuousAt.comp ((t.continuousAt hmem).snd)
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (quaternionVectorBundleCore_coordChange_norm (C.indexAt q.proj) i q.proj q.2).symm

private theorem quaternionRepresentation_det (g : Binary) :
    ((quaternionRepresentation g : QuaternionSpace →L[ℝ] QuaternionSpace).toLinearMap).det = 1 := by
  let d : (QuaternionSpace →L[ℝ] QuaternionSpace) →* ℝ :=
    LinearMap.det.comp (ContinuousLinearMap.toLinearMapRingHom).toMonoidHom
  let ρ : Binary →* ℝˣ := (Units.map d).comp quaternionRepresentation
  let σ : SpinSimplexGroup 3 →* ℝˣ :=
    { toFun := fun x => ρ ⟨MulOpposite.op x.val, x.property⟩
      map_one' := ρ.map_one
      map_mul' := fun x y => (ρ.map_mul
        (⟨MulOpposite.op y.val, y.property⟩ : Binary)
        (⟨MulOpposite.op x.val, x.property⟩ : Binary)).trans (mul_comm _ _) }
  let : Subsingleton (Group.Abelianization (SpinSimplexGroup 3)) := by
    unfold Group.Abelianization
    rw [commutator_spinSimplexGroup 3 le_rfl]
    exact QuotientGroup.subsingleton_quotient_top
  have hg : Group.Abelianization.of (unopBinary g) = 1 := Subsingleton.elim _ _
  have hσ := congrArg (Group.Abelianization.lift σ) hg
  rw [Group.Abelianization.lift_apply_of, map_one] at hσ
  exact congrArg Units.val hσ

private def quaternionModelOrientation : Orientation ℝ QuaternionSpace (Fin 4) :=
  (Module.finBasisOfFinrankEq ℝ QuaternionSpace Quaternion.finrank_eq_four).orientation

/-- The rank-four quaternion bundle is oriented by positive transition determinants. -/
def quaternionSphereVectorBundleOrientation :
    VectorBundleOrientation (ℍ[ℝ]) QuaternionSphereVectorBundle (Fin 4) := by
  let C := quaternionVectorBundleCore
  refine C.orientationOfPositiveAtlas quaternionModelOrientation (by simp [Quaternion.finrank_eq_four])
    (S := univ) (fun b => ⟨C.indexAt b, mem_univ _, C.mem_baseSet_at b⟩) ?_
  intro i _ j _ b _
  change 0 < (quaternionVectorBundleCore.coordChange i j b).det
  unfold quaternionVectorBundleCore
  rw [IsQuotientCoveringMap.associatedCore_coordChange, ContinuousLinearMap.det,
    quaternionRepresentation_det]
  exact zero_lt_one

private theorem quaternionSphereGauge_isFiberGauge :
    IsFiberGauge quaternionFiberNorm :=
  { continuous := quaternionFiberNorm_continuous
    smul_of_nonneg := by
      intro t ht v
      let x : QuaternionSpace := v.2
      change ‖t • x‖ = t * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    pos := fun hv => norm_pos_iff.2 hv }

/-- The total space in the quaternion Thom pair is homotopy equivalent to its base. -/
def quaternionThomFstHomotopyEquiv :
    (thomPair (ℍ[ℝ]) QuaternionSphereVectorBundle).fst ≃ₕ QuaternionSimplexQuotient :=
  (gaugeDiscBundleHomotopyEquiv quaternionSphereGauge_isFiberGauge).symm.trans
    (gaugeDiscBundleProjHomotopyEquiv quaternionSphereGauge_isFiberGauge)

private abbrev QuaternionSphereBundle := gaugeSphereBundle quaternionFiberNorm

private abbrev quaternionClass (a : QUnit) : QuaternionSimplexQuotient := QuotientGroup.mk a

private def quaternionSpherePoint (a : QUnit) (x : SecondQUnit) : QuaternionTotalSpace :=
  let C := quaternionVectorBundleCore
  let b := quaternionClass a
  Bundle.TotalSpace.mk' QuaternionSpace b (C.coordChange a (C.indexAt b) b (x.val : QuaternionSpace))

private theorem quaternionSpherePoint_mem (a : QUnit) (x : SecondQUnit) :
    quaternionSpherePoint a x ∈ QuaternionSphereBundle := by
  apply mem_gaugeSphereBundle.mpr
  let C := quaternionVectorBundleCore
  let b := quaternionClass a
  change ‖C.coordChange a (C.indexAt b) b (x.val : QuaternionSpace)‖ = 1
  rw [quaternionVectorBundleCore_coordChange_norm]
  exact mem_sphere_zero_iff_norm.mp ((Quaternion.mem_unitary_iff_mem_sphere_zero_one _).mp x.val.property)

private theorem quaternionSpherePoint_localTriv {a i : QUnit}
    (hi : quaternionClass a ∈ quaternionVectorBundleCore.baseSet i) (x : SecondQUnit) :
    quaternionVectorBundleCore.localTriv i (quaternionSpherePoint a x) =
      (quaternionClass a, quaternionVectorBundleCore.coordChange a i (quaternionClass a)
        (x.val : QuaternionSpace)) := by
  let C := quaternionVectorBundleCore
  let b := quaternionClass a
  rw [VectorBundleCore.localTriv_apply]
  change (b, C.coordChange (C.indexAt b) i b (C.coordChange a (C.indexAt b) b x.val)) = _
  rw [C.coordChange_comp _ _ _ _ ⟨⟨quaternionSimplexCovering.mem_associatedCore_baseSet_self
    quaternionRepresentation a, C.mem_baseSet_at b⟩, hi⟩]

private theorem quaternionSpherePoint_localTriv_self (a : QUnit) (x : SecondQUnit) :
    quaternionVectorBundleCore.localTriv a (quaternionSpherePoint a x) =
      (quaternionClass a, (x.val : QuaternionSpace)) := by
  have h := quaternionSimplexCovering.mem_associatedCore_baseSet_self quaternionRepresentation a
  rw [quaternionSpherePoint_localTriv h, quaternionVectorBundleCore.coordChange_self _ _ h]

private theorem quaternionSpherePoint_smul (g : Binary) (a : QUnit) (x : SecondQUnit) :
    quaternionSpherePoint (g • a) (g • x) = quaternionSpherePoint a x := by
  let C := quaternionVectorBundleCore
  let t := C.localTriv (g • a)
  have h₀ : quaternionClass (g • a) = quaternionClass a := quaternionSimplexCovering.map_smul g
  have hi : quaternionClass (g • a) ∈ C.baseSet (g • a) :=
    quaternionSimplexCovering.mem_associatedCore_baseSet_self quaternionRepresentation (g • a)
  have hi' : quaternionClass a ∈ C.baseSet (g • a) := h₀ ▸ hi
  have hleft : quaternionSpherePoint (g • a) (g • x) ∈ t.source := t.mem_source.mpr hi
  have hright : quaternionSpherePoint a x ∈ t.source := t.mem_source.mpr hi'
  apply t.injOn hleft hright
  change C.localTriv (g • a) (quaternionSpherePoint (g • a) (g • x)) =
    C.localTriv (g • a) (quaternionSpherePoint a x)
  rw [quaternionSpherePoint_localTriv_self, quaternionSpherePoint_localTriv hi', h₀]
  refine Prod.ext rfl ?_
  change ((x.val * secondBinary g : QUnit) : QuaternionSpace) =
    (quaternionSimplexCovering.associatedCore quaternionRepresentation).coordChange a (g • a)
      (quaternionClass a) x.val
  rw [IsQuotientCoveringMap.associatedCore_coordChange, IsQuotientCoveringMap.deckChange_self_smul,
    quaternionRepresentation_apply]
  rfl

private theorem continuous_quaternionSpherePoint :
    Continuous (fun p : QUnit × SecondQUnit => quaternionSpherePoint p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let C := quaternionVectorBundleCore
  let c := quaternionSimplexCovering
  let s := c.isLocalHomeomorph.localInverseAt p.1
  let t := C.localTriv p.1
  let f (w : QUnit × SecondQUnit) : QuaternionSimplexQuotient × QuaternionSpace :=
    (quaternionClass w.1, w.2.val)
  have hf : Continuous f := c.continuous.comp continuous_fst |>.prodMk
    ((continuous_subtype_val.comp secondQUnitHomeomorph.continuous).comp continuous_snd)
  have hp : f p ∈ t.target := t.mem_target.mpr
    (c.mem_associatedCore_baseSet_self quaternionRepresentation p.1)
  refine ((t.toOpenPartialHomeomorph.continuousAt_symm hp).comp hf.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt (s.open_target.mem_nhds
    (c.isLocalHomeomorph.self_mem_localInverseAt_target (x := p.1)))] with w hw
  have hws : quaternionClass w.1 ∈ s.source := by
    have h := s.map_target hw
    rwa [IsLocalHomeomorph.localInverseAt_symm] at h
  have hw' : quaternionClass w.1 ∈ C.baseSet p.1 := by
    change quaternionClass w.1 ∈ (c.associatedCore quaternionRepresentation).baseSet p.1
    rwa [IsQuotientCoveringMap.associatedCore_baseSet]
  have hself : s (quaternionClass w.1) = w.1 := by
    have h := s.right_inv hw
    rwa [IsLocalHomeomorph.localInverseAt_symm] at h
  have hdeck : c.deckChange w.1 p.1 (quaternionClass w.1) = 1 := by
    apply (c.deckChange_eq_iff ⟨c.isLocalHomeomorph.apply_self_mem_localInverseAt_source, hws⟩).mpr
    rw [one_smul, c.isLocalHomeomorph.localInverseAt_apply_self]
    exact hself.symm
  have htriv : t (quaternionSpherePoint w.1 w.2) = f w := by
    change C.localTriv p.1 (quaternionSpherePoint w.1 w.2) = _
    rw [quaternionSpherePoint_localTriv hw']
    change (quaternionClass w.1, (c.associatedCore quaternionRepresentation).coordChange
      w.1 p.1 (quaternionClass w.1) (w.2.val : QuaternionSpace)) = _
    rw [IsQuotientCoveringMap.associatedCore_coordChange, hdeck, map_one]
    rfl
  change quaternionSpherePoint w.1 w.2 = t.toOpenPartialHomeomorph.symm (f w)
  have hw'' : quaternionSpherePoint w.1 w.2 ∈ t.source := t.mem_source.mpr hw'
  rw [← htriv, t.symm_apply_apply hw'']

private def quaternionSphereBundleMap : C(QuaternionBalanced, QuaternionSphereBundle) :=
  ⟨Quotient.lift (fun p : QUnit × SecondQUnit => ⟨quaternionSpherePoint p.1 p.2,
    quaternionSpherePoint_mem p.1 p.2⟩) (by
      intro p q hpq
      obtain ⟨g, rfl⟩ := show p ∈ MulAction.orbit Binary q from hpq
      exact Subtype.ext (quaternionSpherePoint_smul g q.1 q.2)),
    (continuous_quaternionSpherePoint.subtype_mk fun p => quaternionSpherePoint_mem p.1 p.2).quotient_lift _⟩

private theorem quaternionSphereBundleMap_bijective :
    Function.Bijective quaternionSphereBundleMap := by
  let C := quaternionVectorBundleCore
  let c := quaternionSimplexCovering
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro h
        have h := congrArg Subtype.val h
        change quaternionSpherePoint a.1 a.2 = quaternionSpherePoint b.1 b.2 at h
        have hb : quaternionClass a.1 = quaternionClass b.1 :=
          congrArg Bundle.TotalSpace.proj h
        obtain ⟨g, hg⟩ := c.apply_eq_iff_mem_orbit.mp hb
        change BalancedProduct.mk Binary a.1 a.2 = BalancedProduct.mk Binary b.1 b.2
        apply BalancedProduct.mk_eq_mk_iff.mpr
        refine ⟨g, hg, ?_⟩
        have h' : quaternionSpherePoint a.1 (g • b.2) = quaternionSpherePoint a.1 a.2 :=
          calc
            _ = quaternionSpherePoint (g • b.1) (g • b.2) :=
              congrArg (fun u => quaternionSpherePoint u (g • b.2)) hg.symm
            _ = quaternionSpherePoint b.1 b.2 := quaternionSpherePoint_smul g b.1 b.2
            _ = _ := h.symm
        have h'' := congrArg Prod.snd (congrArg (C.localTriv a.1) h')
        rw [quaternionSpherePoint_localTriv_self, quaternionSpherePoint_localTriv_self] at h''
        exact secondQUnitHomeomorph.injective (Subtype.ext h'')
  · intro p
    obtain ⟨a, ha⟩ := c.surjective p.val.proj
    have ha : quaternionClass a = p.val.proj := ha
    let i := C.indexAt p.val.proj
    let x := C.coordChange i a p.val.proj (p.val.2 : QuaternionSpace)
    have hx : ‖x‖ = 1 :=
      (quaternionVectorBundleCore_coordChange_norm _ _ _ _).trans (mem_gaugeSphereBundle.mp p.property)
    let v : sphere (0 : QuaternionSpace) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    let q := secondQUnitHomeomorph.symm (Quaternion.unitaryHomeomorphSphere.symm v)
    refine ⟨BalancedProduct.mk Binary a q, Subtype.ext ?_⟩
    change quaternionSpherePoint a q = p.val
    let t := C.localTriv a
    have ha' : quaternionClass a ∈ C.baseSet a :=
      c.mem_associatedCore_baseSet_self quaternionRepresentation a
    have hsrc : quaternionSpherePoint a q ∈ t.source := t.mem_source.mpr ha'
    have hsrc' : p.val ∈ t.source := t.mem_source.mpr (ha ▸ ha')
    apply t.injOn hsrc hsrc'
    change C.localTriv a (quaternionSpherePoint a q) = C.localTriv a p.val
    rw [quaternionSpherePoint_localTriv_self, VectorBundleCore.localTriv_apply]
    change (quaternionClass a, (q.val : QuaternionSpace)) = (p.val.proj, x)
    refine Prod.ext ha ?_
    change (Quaternion.unitaryHomeomorphSphere.symm v : QuaternionSpace) = (v : QuaternionSpace)
    exact Quaternion.coe_unitaryHomeomorphSphere_symm_apply v

private def quaternionSphereBundleHomeomorph : QuaternionBalanced ≃ₜ QuaternionSphereBundle := by
  let : CompactSpace SecondQUnit := secondQUnitHomeomorph.symm.compactSpace
  let : CompactSpace QuaternionBalanced := inferInstanceAs
    (CompactSpace (Quotient (MulAction.orbitRel Binary (QUnit × SecondQUnit))))
  let : T2Space QuaternionSimplexQuotient := quaternionQuotientT2
  let e := Equiv.ofBijective quaternionSphereBundleMap quaternionSphereBundleMap_bijective
  exact e.toHomeomorphOfContinuousClosed quaternionSphereBundleMap.continuous
    quaternionSphereBundleMap.continuous.isClosedMap

/-- The complement of the zero section in the quaternion Thom pair retracts up to homotopy
onto the four-simplex rotation quotient. -/
def quaternionThomSndHomotopyEquiv :
    (thomPair (ℍ[ℝ]) QuaternionSphereVectorBundle).snd ≃ₕ SimplexRotationQuotient 3 :=
  (gaugeSphereBundleHomotopyEquiv quaternionSphereGauge_isFiberGauge).symm.trans
    (quaternionSphereBundleHomeomorph.symm.trans quaternionBalancedHomeomorph).toHomotopyEquiv

/-- The degree-four relative integral homology of the quaternion Thom pair is the degree-zero
homology of its connected base, hence infinite cyclic. -/
def quaternionThomRankHomologyIso :
    (thomPair (ℍ[ℝ]) QuaternionSphereVectorBundle).singularHomology (ModuleCat.of ℤ ℤ) 4 ≅
      ModuleCat.of ℤ ℤ := by
  let X := QuaternionSimplexQuotient
  let : SimplyConnectedSpace QUnit := simplyConnected_quaternionUnit
  let : PathConnectedSpace X := quaternionSimplexCovering.surjective.pathConnectedSpace
    quaternionSimplexCovering.continuous
  let R := ModuleCat.of ℤ ℤ
  let M := (TopPair.ofSubset (X := TopCat.of QuaternionSpace) ({0}ᶜ : Set QuaternionSpace))
  let e : M.singularHomology R (Module.finrank ℝ QuaternionSpace) ≅ R :=
    singularHomologyComplSingletonFinrankIso R (OpenPartialHomeomorph.refl QuaternionSpace)
      (show (0 : QuaternionSpace) ∈ (OpenPartialHomeomorph.refl QuaternionSpace).source by simp)
  let γ := e.toLinearEquiv.symm 1
  have hγ : Submodule.span ℤ {γ} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_span_singleton.mpr ⟨e.toLinearEquiv x, e.toLinearEquiv.injective ?_⟩
    simp [γ, smul_eq_mul]
  let f := quaternionSphereVectorBundleOrientation.thomPairSingularHomologyFinrankIso
    (K := ℤ) (by simp [Quaternion.finrank_eq_four]) quaternionModelOrientation hγ
  simpa only [Quaternion.finrank_eq_four] using f ≪≫ asIso (TopCat.singularHomology₀ε (TopCat.of X) R)

/-- Relative integral homology of the quaternion Thom pair vanishes in degree three,
which is below the bundle rank. -/
theorem isZero_quaternionThomHomology_three :
    IsZero ((thomPair (ℍ[ℝ]) QuaternionSphereVectorBundle).singularHomology (ModuleCat.of ℤ ℤ) 3) :=
  isZero_singularHomology_thomPair (ModuleCat.of ℤ ℤ) (by simp [Quaternion.finrank_eq_four])

end MetricReconstruction
