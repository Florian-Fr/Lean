module

public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.Homotopy.Freudenthal.Meridian
public import TopComb.ProjectiveCohomologyBorel.CoefficientReduction
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import Mathlib.RingTheory.ZMod

/-!
# Cup squares in low degrees of the double loop space of `S⁵`

The double unit `S³ → Ω²S⁵` is 5-connected (`doubleUnit_connected`), so the low-degree cohomology
of the double loop space is that of `S³`; integral homology below degree six is torsion-free in
the relevant degrees and all mod-two cup squares in low degrees vanish
(`low_cup_squares_zero`).
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits TauCeti AlgebraicTopology MonoidalCategory
open TopComb TopComb.Hedetniemi.Height TopComb.Freudenthal
open TopComb.Volovikov.Periodicity (Fp)
open scoped Topology Topology.Homotopy
namespace TopComb.Hedetniemi.MinimalCup

/-- The loop space of the standard sphere `S⁵` at its north pole. -/
abbrev StdLoop := Path (TauCeti.sphereNorthPole 5) (TauCeti.sphereNorthPole 5)
/-- The double loop space of the standard sphere `S⁵` at its north pole. -/
abbrev StdDouble := Path (Path.refl (TauCeti.sphereNorthPole 5))
    (Path.refl (TauCeti.sphereNorthPole 5))

/-- The double suspension unit `S³ → Ω²S⁵`, composed of two meridian maps. -/
def stdDoubleUnit : C(Sph 3,StdDouble) :=
  ((sphereMeridian 4).loopMap (sphereMeridian_northPole 4)).comp (sphereMeridian 3)

theorem stdDoubleUnit_connected : stdDoubleUnit.IsNConnected 5 := by
  have h3 : (sphereMeridian 3).IsNConnected 5 := sphereMeridian_isNConnected 1
  have h4 : (sphereMeridian 4).IsNConnected 7 := sphereMeridian_isNConnected 2
  have hL : ((sphereMeridian 4).loopMap (sphereMeridian_northPole 4)).IsNConnected 6 :=
    h4.loopMap (sphereMeridian_northPole 4)
  exact (hL.mono (by omega)).comp h3

/-- A homeomorphism from the model sphere of sign dimension 4 to the standard sphere `S⁵`. -/
def modelToStd0 : ModelSphere 4 ≃ₜ Sph 5 :=
  sphereHomeomorphOfFinrankEq (by rw [modelSphere_finrank,finrank_euclideanSpace_fin])

/-- A homeomorphism from the model sphere of sign dimension 4 to `S⁵` sending the base point to the
north pole. -/
def modelToStd : ModelSphere 4 ≃ₜ Sph 5 :=
  modelToStd0.trans (TauCeti.Sphere.exists_homeomorph_apply_eq
    (modelToStd0 (inclusion circlePt)) (TauCeti.sphereNorthPole 5)).choose

lemma modelToStd_base : modelToStd (inclusion circlePt)=TauCeti.sphereNorthPole 5 :=
  (TauCeti.Sphere.exists_homeomorph_apply_eq (modelToStd0 (inclusion circlePt))
      (TauCeti.sphereNorthPole 5)).choose_spec

/-- The homeomorphism of loop spaces induced by `modelToStd`. -/
def innerToStd : InnerLoop 4 ≃ₜ StdLoop :=
  basedLoopCongr modelToStd modelToStd_base

lemma innerToStd_base : innerToStd (Path.refl (inclusion circlePt))=Path.refl
    (TauCeti.sphereNorthPole 5) := by
  apply Path.ext
  funext t
  exact modelToStd_base

/-- The homeomorphism of double loop spaces induced by `modelToStd`. -/
def doubleToStd : DoubleLoop 4 ≃ₜ StdDouble :=
  basedLoopCongr innerToStd innerToStd_base

/-- The actual mixed-sphere double-loop space has a 5-connected double unit S³→Ω²S⁵. -/
def doubleUnit : C(TopCat.sphere.{0} 3,DoubleLoop 4) :=
  ((doubleToStd.symm : C(StdDouble,DoubleLoop 4)).comp stdDoubleUnit).comp
    ⟨(Homeomorph.ulift : TopCat.sphere.{0} 3 ≃ₜ Sph 3),
      (Homeomorph.ulift : TopCat.sphere.{0} 3 ≃ₜ Sph 3).continuous⟩

set_option maxHeartbeats 2000000 in
theorem doubleUnit_connected : doubleUnit.IsNConnected 5 :=
  ((doubleToStd.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 5).comp
    stdDoubleUnit_connected).comp
      ((Homeomorph.ulift : TopCat.sphere.{0} 3 ≃ₜ Sph
          3).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 5)

/-- The double loop space of the model sphere of sign dimension 4 as a topological space object. -/
abbrev DL4 := TopCat.of (DoubleLoop 4)
/-- The integers as a module over themselves. -/
abbrev IntModule := ModuleCat.of.{0} ℤ ℤ
/-- Integral singular homology in degree `n` as a functor. -/
abbrev IH (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
    (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj IntModule

/-- The 5-connected double unit implies that the cohomology of the actual
double-loop space vanishes in positive degrees ≤5 other than degree 3,
with arbitrary commutative-ring coefficients. -/
theorem low_cohomology_zero (R : Type) [CommRing R] (p : ℕ) (hp : 0<p) (h5 : p≤5)
    (h3 : p≠3) :
    IsZero (DL4.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) := by
  obtain ⟨q,rfl⟩ : ∃ q,p=q+1 := ⟨p-1,by omega⟩
  let f := TopCat.singularCohomologyMap (R:=ModuleCat.of R R) (k:=R) (M:=ModuleCat.of R R)
    (TopCat.ofHom doubleUnit) (q+1)
  have : Mono f := doubleUnit_connected.mono_singularCohomologyMap R R (ModuleCat.of R R) h5
  exact IsZero.of_mono f (isZero_singularCohomology_topCatSphere_of_ne R (ModuleCat.of R R) 3 q h3)

/-- Integral homology below degree six is projective. This includes the
endpoint degree five, because the double unit is surjective there and
the source homology vanishes. -/
theorem low_integral_homology_projective (p : ℕ) (hp : p<6) :
    Projective ((IH p).obj DL4) := by
  by_cases h : p<5
  · let f := (IH p).map (TopCat.ofHom doubleUnit)
    have : IsIso f := doubleUnit_connected.isIso_singularHomologyMap ℤ h
    have : Module.Free ℤ ((IH p).obj (TopCat.sphere 3)) :=
      ModuleCat.free_singularHomology_sphere IntModule 3 p
    exact Projective.of_iso (asIso f)
      (ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ((IH p).obj (TopCat.sphere 3))))
  · have hp5 : p=5 := by omega
    subst p
    let f := (IH 5).map (TopCat.ofHom doubleUnit)
    have : Epi f := doubleUnit_connected.epi_singularHomologyMap ℤ le_rfl
    exact (IsZero.of_epi f (isZero_singularHomologyFunctor_topCatSphere_of_ne
      (n:=3) (q:=4) IntModule (by omega))).projective

/-- An injective linear map into homomorphisms to `ℤ` detects that an element of order at most
two vanishes. -/
theorem eq_zero_of_two_smul_of_injective {A : Type} [AddCommGroup A] [Module ℤ A]
    {N : ModuleCat.{0} ℤ} (e : A →ₗ[ℤ] (N ⟶ IntModule)) (he : Function.Injective e) (a : A)
    (ha : (2 : ℤ) • a=0) : a=0 := by
  apply he
  have hz : (2 : ℤ) • e a=0 :=
    (map_zsmul e 2 a).symm.trans ((congrArg e ha).trans (map_zero e))
  have he : e a=0 := by
    apply ModuleCat.Hom.ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun f : N ⟶ IntModule => f x) hz
    change (2 : ℤ) * ((e a) x)=0 at hx
    exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  exact he.trans (map_zero e).symm

/-- The integral UCT embeds H^6 in Hom(H_6,Z), so it has no 2-torsion. -/
theorem integral_six_two_torsion_free (a : CohomologyGroup ℤ DL4 6)
    (ha : (2 : ℤ) • a=0) : a=0 :=
  eq_zero_of_two_smul_of_injective _ (DL4.singularKronecker_bijective_of_projective_homology_lt
    (R:=IntModule) IntModule 6 low_integral_homology_projective).1 a ha

theorem integral_degree_three_square_zero (a : CohomologyGroup ℤ DL4 3) :
    cohomologyCup (n:=6) rfl a a=0 := by
  apply integral_six_two_torsion_free
  let v := cohomologyCup (n:=6) rfl a a
  have hv : v=-v := by
    have h := cohomologyCup_comm (p:=3) (q:=3) (n:=6) rfl rfl a a
    change v=(-1 : ℤ)^9 • v at h
    simpa using h
  change (2 : ℤ) • v=0
  exact (two_zsmul v).trans (eq_neg_iff_add_eq_zero.mp hv)

/-- Degree-three mod-two classes lift integrally (H⁴ vanishes) and their
cup squares vanish by graded commutativity and torsion-freeness of H⁶. -/
theorem modTwo_degree_three_square_zero (a : CohomologyGroup (ZMod 2) DL4 3) :
    cohomologyCup (n:=6) rfl a a=0 := by
  let f := Int.castRingHom (ZMod 2)
  obtain ⟨v,hv⟩ := IsReductionAlong.exists_lift (f:=f) (N:=(2:ℤ))
    ZMod.intCast_surjective (ZMod.ker_intCastRingHom 2)
    (fun r hr=>(mul_eq_zero.mp hr).resolve_left (by norm_num))
    (fun b _ => (ModuleCat.subsingleton_of_isZero
      (low_cohomology_zero ℤ 4 (by omega) (by omega) (by omega))).elim b 0) a
  have h := hv.cohomologyCup (n:=6) rfl hv
  rw [integral_degree_three_square_zero] at h
  exact h.eq_zero

/-- The only possible diagonal contribution to a mod-two square map
in degrees at most eleven is degree three; that cup square is zero. -/
theorem low_cup_squares_zero (p : ℕ) (hp : 0<p) (h5 : p≤5)
    (a : Height.H (DoubleLoop 4) p) : Height.cup rfl a a=0 := by
  by_cases h : p=3
  · subst p
    exact modTwo_degree_three_square_zero a
  · have ha : a=0 := (ModuleCat.subsingleton_of_isZero
      (low_cohomology_zero (ZMod 2) p hp h5 h)).elim a 0
    rw [ha,map_zero]

end TopComb.Hedetniemi.MinimalCup
