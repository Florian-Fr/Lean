module

public import TopComb.Hedetniemi.Height.OctonionConeTransfer
public import TopComb.Hedetniemi.Gysin.SignEightGysin
public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.Hedetniemi.Gysin.FourthNaturality

/-!
# Height 399 for the iterated fourth-power family

In sign dimension 128, ordinary cone cohomology vanishes below degree 508, which suffices for all
34 iteration steps of the fourth-power map; the base class survives in degree 399
(`Oct.fourth_height399`, `Oct.fourth_height399_exists`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open CategoryTheory TauCeti AlgebraicTopology
namespace TopComb.Hedetniemi.Height.Oct
open TopComb.Volovikov.Periodicity (Fp)
open TopComb.CyclicCohomologyRing (Coh sPow sPow_ne_zero)
open TopComb.BorelEuler (baseClass)
open TopComb.BorelCyclicDegrees

theorem actualBaseClass_injective_step_at
    {X Y : Type} [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]
    [TopologicalSpace Y] [MulAction C2 Y] [ContinuousConstSMul C2 Y]
    (f : EquivariantMap C2 X Y) (b i : ℕ) (w : Coh 2 b)
    (hdrop : ∀ z : ActualRel Y (b+i), ∃ y : ActualRel X i,
      actualPull f (b+i) z=actualCup b i w y)
    (hinj : Function.Injective (baseClass 2 X i)) :
    Function.Injective (baseClass 2 Y (b+i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨z,hz⟩ := actualRelativeBase_lift Y (b+i) u hu
  obtain ⟨y,hy⟩ := hdrop z
  have h0 : actualRelativeBase X i y=0 := hinj (by rw [baseClass_actualRelativeBase,map_zero])
  rw [← hz,← actualRelativeBase_natural f (b+i) z,hy,actualRelativeBase_cup,h0,map_zero]

/-- Finite-range endpoint: w^399 survives on degree 4^34 based
nullhomotopies, using only ordinary relative cone vanishing through
degree 399 (the later H-space bound supplies all degrees ≤508). -/
theorem fourth_height399_from_ordinaryLow (s : Coh 2 1) (hs : s≠0)
    (hzero : ∀ j < 34, ∀ n≤399, ∀ (a : (TopPair.ofSubset
      (X := TopCat.of (OrdinaryCone circlePt (iterateCircle circleFourth (j+1))))
      (OrdinaryBase circlePt (iterateCircle circleFourth (j+1)))).singularCohomology (Fp 2) (ZMod 2)
          (Fp 2) n),
      TopPair.singularCohomologyMap (ordinaryPairMap circleFourth circleFourth_fixed j) n a=0) :
    baseClass 2 (Pj circlePt circleFourth 128 34) 399 (sPow 2 s 399) ≠ 0 := by
  have hinj : ∀ j≤34, Function.Injective
      (baseClass 2 (Pj circlePt circleFourth 128 j) (127+j*8)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Nat.zero_mul,Nat.add_zero]
      dsimp only [Pj,iterateCircle,baseClass,projB]
      exact p0_baseClass_injective 127 circlePt
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      have hn : 8+(127+j*8)≤399 := by omega
      let f := nextEquiv circlePt circleFourth circleFourth_fixed 128 j
      have hdrop (z : ActualRel (Pj circlePt circleFourth 128 (j+1)) (8+(127+j*8))) :
          ∃ y : ActualRel (Pj circlePt circleFourth 128 j) (127+j*8),
            actualPull f (8+(127+j*8)) z=actualCup 8 (127+j*8) (sPow 2 s 8) y := by
        have hz : restrictionPull (TopComb.Examples.Sphere 7) (Pj circlePt circleFourth 128 j)
            (8+(127+j*8)) (actualPull f (8+(127+j*8)) z)=0 := by
          rw [restrictionPull_natural]
          apply restrictedPull_zero_of_ordinaryConePull_zero_at circleFourth circleFourth_fixed j _
          intro n hle a
          exact hzero j (by omega) n (hle.trans hn) a
        obtain ⟨y,hy⟩ := TopComb.Hedetniemi.SignEightGysin.sign8_cone_gysin
          (Pj circlePt circleFourth 128 j) s hs (127+j*8)
          (actualPull f (8+(127+j*8)) z) hz
        exact ⟨y,hy.symm⟩
      have hi := actualBaseClass_injective_step_at f 8 (127+j*8) (sPow 2 s 8) hdrop h0
      have he : 8+(127+j*8)=127+(j+1)*8 := by omega
      rw [← he]
      exact hi
  intro hz
  exact sPow_ne_zero hs 399 (hinj 34 (by omega) (by rw [hz,map_zero]))

/-- The class `w^399` survives on the iterated fourth-power family. The bounded H-space
calculation gives every ordinary cone input. -/
theorem fourth_height399 (s : Coh 2 1) (hs : s≠0) :
    baseClass 2 (Pj circlePt circleFourth 128 34) 399 (sPow 2 s 399) ≠ 0 := by
  apply fourth_height399_from_ordinaryLow s hs
  intro j _ n hn a
  let z : TopComb.Examples.Sphere 127 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact TopComb.Hedetniemi.FourthCone.fourthCone_zero 127 (by omega) z j n (by omega) a

theorem fourth_height399_exists :
    ∃ s : Coh 2 1, s≠0 ∧ baseClass 2 (Pj circlePt circleFourth 128 34) 399 (sPow 2 s 399) ≠ 0 := by
  have hdim : Module.finrank (ZMod 2) (Coh 2 1)=1 :=
    TopComb.CyclicCohomologyRing.finrank_coh 2 1
  have hnt : Nontrivial (Coh 2 1) := (Module.finrank_pos_iff (R := ZMod 2)).mp (by rw [hdim]; omega)
  obtain ⟨s,hs⟩ := exists_ne (0: Coh 2 1)
  exact ⟨s,hs,fourth_height399 s hs⟩

end TopComb.Hedetniemi.Height.Oct

namespace TopComb.Hedetniemi.Height

open scoped unitInterval
open Metric Topology

theorem iterateCircle_fourth (r : ℕ) (x : FixedCircle) :
    TauCeti.EuclideanSpace.sphereHomeomorphCircle (iterateCircle circleFourth r x) =
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle x)^(4^r) := by
  induction r generalizing x with
  | zero => simp [iterateCircle]
  | succ r ih =>
    change TauCeti.EuclideanSpace.sphereHomeomorphCircle
      (iterateCircle circleFourth r (circleFourth x)) = _
    rw [ih]
    have h : TauCeti.EuclideanSpace.sphereHomeomorphCircle (circleFourth x) =
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle x)^4 := by
      change TauCeti.EuclideanSpace.sphereHomeomorphCircle (circleSquare (circleSquare x)) = _
      simp only [circleSquare,ContinuousMap.coe_mk,Homeomorph.apply_symm_apply,← pow_mul]
    rw [h,← pow_mul,pow_succ']
theorem Pj_fourth_free (k r : ℕ) (g : C2) (hg : g ≠ 1)
    (H : Pj circlePt circleFourth k r) : g • H ≠ H := by
  intro he
  rw [nullSpace_smul,ite_eq_right hg] at he
  obtain ⟨F,h0,h1⟩ := fixed_nullhomotopy_circle H he
  let hc := TauCeti.EuclideanSpace.sphereHomeomorphCircle
  let G : C(I × Circle,Circle) :=
      ⟨fun v => hc (F (hc.symm v.2,v.1)),
       hc.continuous.comp (F.continuous.comp
         ((hc.symm.continuous.comp continuous_snd).prodMk continuous_fst))⟩
  let P : C(Circle,Circle) := ⟨fun z => z ^ ((4^r : ℕ) : ℤ),continuous_zpow _⟩
  let Q : C(Circle,Circle) := ContinuousMap.const Circle 1
  have e0 : G.curry 0 = P := by
    apply ContinuousMap.ext
    intro z
    change hc (F (hc.symm z,0)) = z ^ ((4^r : ℕ) : ℤ)
    rw [h0,iterateCircle_fourth,hc.apply_symm_apply,zpow_natCast]
  have e1 : G.curry 1 = Q := by
    apply ContinuousMap.ext
    intro z
    change hc (F (hc.symm z,1)) = 1
    rw [h1]
    simp [hc,circlePt]
  have hjoin : Joined P Q := ⟨⟨G.curry,e0,e1⟩⟩
  have hd := hjoin.circleDegree_eq
  change P.circleDegree = Q.circleDegree at hd
  rw [show P.circleDegree = ((4^r : ℕ):ℤ) from ContinuousMap.circleDegree_zpow _,
    show Q.circleDegree = 0 from ContinuousMap.circleDegree_const _] at hd
  exact (by positivity : (0:ℤ)<((4^r:ℕ):ℤ)).ne' hd

end TopComb.Hedetniemi.Height
