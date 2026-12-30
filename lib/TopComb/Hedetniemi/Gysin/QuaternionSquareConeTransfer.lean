module

public import TopComb.Hedetniemi.Height.BoundedKunneth
public import TopComb.Hedetniemi.Gysin.SignFourGysin
public import TopComb.Hedetniemi.Gysin.SquareCone
public import TopComb.Hedetniemi.Gysin.MinimalCupSquares

/-!
# Height 12 for the iterated squaring family

Over the quaternionic parameter sphere, three transitions of the cone-drop argument give a surviving
class in degree 12 for the iterated squaring family
(`Minimal.square_height12`, `Minimal.square_height12_exists`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open CategoryTheory TauCeti AlgebraicTopology
namespace TopComb.Hedetniemi.Height.Minimal
open TopComb.Volovikov.Periodicity (Fp)
open TopComb.CyclicCohomologyRing (Coh sPow sPow_ne_zero)
open TopComb.BorelEuler (baseClass)
open TopComb.BorelCyclicDegrees

variable {p : FixedCircle}

/-- Finite-range Künneth transfer across the actual quaternionic pair
isomorphism, requiring ordinary relative vanishing only through n. -/
theorem restrictedPull_zero_of_ordinaryConePull_zero_at (u : C(FixedCircle,FixedCircle))
    (hu : u p=p) (j n : ℕ)
    (hz : ∀ i ≤ n, ∀ (a :
        (TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u (j+1))))
      (OrdinaryBase p (iterateCircle u (j+1)))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i),
      TopPair.singularCohomologyMap (ordinaryPairMap u hu j) i a=0) :
    ∀ (z : RestrictedRel (TopComb.Examples.Sphere 3) (Pj p u 4 (j+1)) n),
      restrictedPull (TopComb.Examples.Sphere 3) (nextEquiv p u hu 4 j) n z=0 := by
  intro z
  let iso := restrictedConePairIso (p := p) (b := iterateCircle u (j+1))
  have hsurj : Function.Surjective
      (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      iso.hom n) := by
    intro w
    refine ⟨TopPair.singularCohomologyMap iso.inv n w,?_⟩
    have e : TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2) iso.inv n ≫
        TopPair.singularCohomologyMap iso.hom n = 𝟙 _ := by
      rw [← TopPair.singularCohomologyMap_comp,iso.hom_inv_id,TopPair.singularCohomologyMap_id]
    exact ConcreteCategory.congr_hom e w
  obtain ⟨z',rfl⟩ := hsurj z
  have he := congrArg (fun h => TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2)
      (M := Fp 2) h n)
    (restrictedConePairIso_natural u hu j)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at he
  have hp : TopPair.singularCohomologyMap (productConeMap u hu j) n z'=0 :=
    product_relative_cohomology_zero_at (Z := ParameterBorel) (ordinaryConeMap u hu j).hom
      (fun _ h => h) n hz z'
  refine (ConcreteCategory.congr_hom he z').trans ?_
  change TopPair.singularCohomologyMap (restrictedConePairIso (p := p)
      (b := iterateCircle u j)).hom n
          (TopPair.singularCohomologyMap (productConeMap u hu j) n z') = 0
  rw [hp]
  exact map_zero (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom n).hom

/-- A single degree of the cone-drop argument needs no assertion about
larger relative cohomology groups. -/
theorem actualBaseClass_injective_step_at
    {X Y : Type} [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]
    [TopologicalSpace Y] [MulAction C2 Y] [ContinuousConstSMul C2 Y]
    (f : EquivariantMap C2 X Y) (b i : ℕ) (w : Coh 2 b)
    (hdrop : ∀ z : ActualRel Y (b+i), ∃ y : ActualRel X i,
      actualPull f (b+i) z=actualCup b i w y)
    (hinj : Function.Injective (TopComb.BorelEuler.baseClass 2 X i)) :
    Function.Injective (TopComb.BorelEuler.baseClass 2 Y (b+i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨z,hz⟩ := actualRelativeBase_lift Y (b+i) u hu
  obtain ⟨y,hy⟩ := hdrop z
  have h0 : actualRelativeBase X i y=0 := hinj (by rw [baseClass_actualRelativeBase,map_zero])
  rw [← hz,← actualRelativeBase_natural f (b+i) z,hy,actualRelativeBase_cup,h0,map_zero]

/-- Three actual transitions give height 12, beginning in degree zero.
Only the ordinary cone groups in degrees at most 12 are used. -/
theorem square_height12_from_ordinaryLow (s : Coh 2 1) (hs : s≠0)
    (hzero : ∀ j < 3, ∀ n≤12, ∀ (a : (TopPair.ofSubset
      (X := TopCat.of (OrdinaryCone circlePt (iterateCircle circleSquare (j+1))))
      (OrdinaryBase circlePt (iterateCircle circleSquare (j+1)))).singularCohomology (Fp 2) (ZMod 2)
          (Fp 2) n),
      TopPair.singularCohomologyMap (ordinaryPairMap circleSquare circleSquare_fixed j) n a=0) :
    TopComb.BorelEuler.baseClass 2 (Pj circlePt circleSquare 4 3) 12 (sPow 2 s 12) ≠ 0 := by
  have hinj : ∀ j≤3, Function.Injective
      (TopComb.BorelEuler.baseClass 2 (Pj circlePt circleSquare 4 j) (j*4)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Nat.zero_mul]
      dsimp only [Pj,iterateCircle,TopComb.BorelEuler.baseClass,projB]
      exact TopComb.Volovikov.le_volovikovIndex_iff.mp (p0_index_lower 3 circlePt) 0 (by omega)
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      have hn : 4+j*4≤12 := by omega
      let f := nextEquiv circlePt circleSquare circleSquare_fixed 4 j
      have hdrop (z : ActualRel (Pj circlePt circleSquare 4 (j+1)) (4+j*4)) :
          ∃ y : ActualRel (Pj circlePt circleSquare 4 j) (j*4),
            actualPull f (4+j*4) z=actualCup 4 (j*4) (sPow 2 s 4) y := by
        have hz : restrictionPull (TopComb.Examples.Sphere 3) (Pj circlePt circleSquare 4 j)
            (4+j*4) (actualPull f (4+j*4) z)=0 := by
          rw [restrictionPull_natural]
          apply restrictedPull_zero_of_ordinaryConePull_zero_at circleSquare circleSquare_fixed j _
          intro n hle a
          exact hzero j (by omega) n (hle.trans hn) a
        obtain ⟨y,hy⟩ := TopComb.Hedetniemi.RelativeGysin.sign4_cone_gysin
          (Pj circlePt circleSquare 4 j) s hs (j*4)
          (actualPull f (4+j*4) z) hz
        exact ⟨y,hy.symm⟩
      have hi := actualBaseClass_injective_step_at f 4 (j*4) (sPow 2 s 4) hdrop h0
      have he : 4+j*4=(j+1)*4 := by omega
      rw [← he]
      exact hi
  intro hz
  exact sPow_ne_zero hs 12 (hinj 3 (by omega) (by rw [hz,map_zero]))

/-- Every ordinary relative cone map required by the minimal-height
proof is zero. This uses the actual degree-three integral lift and
Freudenthal connectivity, not a hypothesized loop-space structure. -/
theorem squareCone_zero (z : TopComb.Examples.Sphere 3) (j n : ℕ) (hn : n≤12)
    (a : (TopPair.ofSubset
      (X := TopCat.of (OrdinaryCone circlePt (iterateCircle circleSquare (j+1))))
      (OrdinaryBase circlePt (iterateCircle circleSquare (j+1)))).singularCohomology (Fp 2) (ZMod 2)
          (Fp 2) n) :
    TopPair.singularCohomologyMap (ordinaryPairMap circleSquare circleSquare_fixed j) n a=0 :=
  TopComb.Hedetniemi.SquareCone.squareCone_zero_twelve_of_cup_squares z j n hn
    (fun p hp h5 a => TopComb.Hedetniemi.MinimalCup.low_cup_squares_zero p hp h5 a) a

/-- The class `w^12` survives on the iterated squaring nullhomotopy family. -/
theorem square_height12 (s : Coh 2 1) (hs : s≠0) :
    TopComb.BorelEuler.baseClass 2 (Pj circlePt circleSquare 4 3) 12 (sPow 2 s 12) ≠ 0 := by
  apply square_height12_from_ordinaryLow s hs
  intro j hj n hn a
  let z : TopComb.Examples.Sphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact squareCone_zero z j n hn a

theorem square_height12_exists :
    ∃ s : Coh 2 1, s≠0 ∧ TopComb.BorelEuler.baseClass 2 (Pj circlePt circleSquare 4 3) 12
        (sPow 2 s 12) ≠ 0 := by
  have hdim : Module.finrank (ZMod 2) (Coh 2 1)=1 :=
    TopComb.CyclicCohomologyRing.finrank_coh 2 1
  have hnt : Nontrivial (Coh 2 1) := (Module.finrank_pos_iff (R := ZMod 2)).mp (by rw [hdim]; omega)
  obtain ⟨s,hs⟩ := exists_ne (0: Coh 2 1)
  exact ⟨s,hs,square_height12 s hs⟩

end TopComb.Hedetniemi.Height.Minimal
