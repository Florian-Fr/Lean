module

public import TopComb.Hedetniemi.Gysin.TruncatedPower
public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.Hedetniemi.Height.ConeTrivialization

/-!
# Vanishing of the fourth power on the cone pairs

The fourth power on the double loop space annihilates positive mod-two cohomology in a range
(`doubleLoopFourth_cohomology_zero`). Through the nullhomotopy-space comparison this gives
vanishing of the ordinary relative cone maps (`fourthCone_zero_from_naturality`).
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology TauCeti Topology
open TopComb TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.TruncatedPower
open TopComb.BorelDimension
    (Cone conePairTop coneBase coneBaseIso coneMap coneBaseMap coneConnecting)
open TopComb.Volovikov.Periodicity (Fp)

namespace TopComb.Hedetniemi.FourthCone

/-- The double loop space as an object of the category of topological spaces. -/
abbrev DL (k : ℕ) := TopCat.of (DoubleLoop k)

/-- The loop multiplication of the double loop space as a morphism of topological spaces. -/
def μ (k : ℕ) : DL k ⊗ DL k ⟶ DL k := TopCat.ofHom (doubleLoopMul k)

/-- The constant double loop, the unit of the loop multiplication. -/
def base (k : ℕ) : DL k := Path.refl (Path.refl (inclusion circlePt))

lemma μ_left (k n : ℕ) : (H n).map (axisLeft (base k) ≫ μ k)=𝟙 _ := by
  have h : (axisLeft (base k) ≫ μ k).hom.Homotopic (ContinuousMap.id (DoubleLoop k)) :=
    doubleLoopMul_right_unit k
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=axisLeft (base k) ≫ μ k) (g:=𝟙 (DL k)) h.some K n).trans ((H n).map_id _)

lemma μ_right (k n : ℕ) : (H n).map (axisRight (base k) ≫ μ k)=𝟙 _ := by
  have h : (axisRight (base k) ≫ μ k).hom.Homotopic (ContinuousMap.id (DoubleLoop k)) :=
    doubleLoopMul_left_unit k
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=axisRight (base k) ≫ μ k) (g:=𝟙 (DL k)) h.some K n).trans ((H n).map_id _)

lemma square_eq_double (k : ℕ) :
    TopCat.ofHom (doubleLoopSquare k) = double (μ k) (𝟙 (DL k)) := by
  apply TopCat.ext
  intro a
  exact doubleLoopSquare_eq_mul_diag k a

lemma fourth_eq_recursive (k : ℕ) :
    TopCat.ofHom (doubleLoopFourth k) = recursivePower (μ k) 2 := by
  rw [recursivePower_two,←square_eq_double]
  rfl

/-- The genuine fourth-precomposition map annihilates positive cohomology
through every degree below four times the first possible loop degree. -/
theorem doubleLoopFourth_cohomology_zero (k n : ℕ) (hk : 2≤k)
    (hn : 0<n) (hbound : n<4*(k-1)) (a : (DL k).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (doubleLoopFourth k)) n a=0 := by
  have : PathConnectedSpace (DoubleLoop k) := doubleLoop_pathConnected k hk
  rw [fourth_eq_recursive]
  exact recursivePower_cohomology_low (μ k) (base k) (μ_left k) (μ_right k) (k-1)
    (fun p hp hc=>doubleLoop_homology_vanishing k p (by omega) hc) 2 n hn hbound a

/-- The actual nonequivariant pair map on the Milnor cones. -/
def ordinaryConePairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction C2 X] [MulAction C2 Y]
    (f : EquivariantMap C2 X Y) : conePairTop C2 X ⟶ conePairTop C2 Y :=
  TopPair.ofSubsetMap (TopCat.ofHom (coneMap f).toContinuousMap) (fun _ h=>h)

lemma ordinaryConePairMap_connecting {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction C2 X] [MulAction C2 Y]
    (f : EquivariantMap C2 X Y) (n : ℕ)
    (a : (TopCat.of Y).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap (ordinaryConePairMap f) (n+1) (coneConnecting C2 Y n a) =
      coneConnecting C2 X n
          (TopCat.singularCohomologyMap (TopCat.ofHom f.toContinuousMap) n a) := by
  have h := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyδ_naturality (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2)
      (ordinaryConePairMap f) n (n+1) rfl)
    (TopCat.singularCohomologyMap (coneBaseIso C2 Y).hom n a)
  have he : TopPair.Hom.snd (ordinaryConePairMap f) ≫ (coneBaseIso C2 Y).hom =
      (coneBaseIso C2 X).hom ≫ TopCat.ofHom f.toContinuousMap := TopCat.ext fun z => by
    have hz : (TopPair.Hom.snd (ordinaryConePairMap f) z).1 = coneMap f z.1 :=
      TopPair.ofSubsetMap_snd_apply _ _ z
    have hz' : TopPair.Hom.snd (ordinaryConePairMap f) z =
        ⟨coneMap f z.1, hz ▸ (TopPair.Hom.snd (ordinaryConePairMap f) z).2⟩ := Subtype.ext hz
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, hz']
    rfl
  have hP := congrArg (fun g => TopCat.singularCohomologyMap (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2)
      g n a) he
  rw [TopCat.singularCohomologyMap_comp,TopCat.singularCohomologyMap_comp] at hP
  exact h.trans (congrArg
      (fun v => (conePairTop C2 X).singularCohomologyδ (Fp 2) (ZMod 2) (Fp 2) n (n+1) rfl v) hP)

/-- For a path-connected nonempty space the connecting map out of H^0
vanishes: every degree-zero class comes from the cone. -/
lemma coneConnecting_zero_of_pathConnected {X : Type} [TopologicalSpace X]
    [MulAction C2 X] [PathConnectedSpace X]
    (a : (TopCat.of X).singularCohomology (Fp 2) (ZMod 2) (Fp 2) 0) :
    coneConnecting C2 X 0 a=0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let c := singularCohomologyZeroEval x a
  have ha : c • (TopCat.of X).singularCohomologyZeroOne (k:=ZMod 2) = a := by
    apply singularCohomologyZero_ext
    intro y
    rw [map_smul,singularCohomologyZeroEval_singularCohomologyZeroOne,smul_eq_mul,mul_one]
    exact singularCohomologyZeroEval_eq_of_joined (PathConnectedSpace.joined x y) a
  apply (TopComb.BorelDimension.coneConnecting_eq_zero_iff C2 X).2
  refine ⟨c • (TopCat.of (BorelDimension.Cone X)).singularCohomologyZeroOne (k:=ZMod 2),?_⟩
  exact (TopComb.BorelDimension.singularCohomologyMap_smul_one _ c).trans ha

/-- A truncated ordinary cohomology vanishing theorem induces a truncated
relative cone vanishing, one degree higher. Degree zero and one use only
nonemptiness and connectedness of the domain. -/
theorem ordinaryConePull_zero_low {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction C2 X] [MulAction C2 Y]
    [PathConnectedSpace X] (f : EquivariantMap C2 X Y) (b n : ℕ) (hn : n≤b)
    (hz : ∀ (i : ℕ), 0 < i → i < b
        → ∀ a : (TopCat.of Y).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i,
      TopCat.singularCohomologyMap (TopCat.ofHom f.toContinuousMap) i a=0)
    (a : (conePairTop C2 Y).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap (ordinaryConePairMap f) n a=0 := by
  cases n with
  | zero =>
    have := TopComb.BorelDimension.subsingleton_conePair_zero (k:=ZMod 2) C2 X
    exact Subsingleton.elim _ _
  | succ i =>
    obtain ⟨x,rfl⟩ := TopComb.BorelDimension.coneConnecting_surjective (k:=ZMod 2) C2 Y i a
    rw [ordinaryConePairMap_connecting]
    cases i with
    | zero => exact coneConnecting_zero_of_pathConnected _
    | succ i =>
      exact (congrArg (coneConnecting (k:=ZMod 2) C2 X (i+1))
        (hz (i+1) (by omega) (by omega) x)).trans (map_zero _)

/-- Transport through an actual homotopy-equivalence square. -/
theorem transport_zero {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (eA : ContinuousMap.HomotopyEquiv A D) (eB : ContinuousMap.HomotopyEquiv B D)
    (f : C(A,B)) (g : C(D,D)) (h : ∀ x, eB (f x)=g (eA x)) (n : ℕ)
    (hg : ∀ a : (TopCat.of D).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n,
      TopCat.singularCohomologyMap (TopCat.ofHom g) n a=0)
    (a : (TopCat.of B).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n a=0 := by
  let v := (eB.singularCohomologyIso (Fp 2) (ZMod 2) (Fp 2) n).inv a
  have hv : TopCat.singularCohomologyMap (TopCat.ofHom eB.toFun) n v=a := by
    rw [← ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom (e := eB) (R := Fp 2)
      (k := ZMod 2) (M := Fp 2)]
    exact ConcreteCategory.congr_hom
      (eB.singularCohomologyIso (Fp 2) (ZMod 2) (Fp 2) n).inv_hom_id a
  have he : TopCat.ofHom f ≫ TopCat.ofHom eB.toFun = TopCat.ofHom eA.toFun ≫ TopCat.ofHom g :=
    TopCat.ext h
  have hc := congrArg (fun u => TopCat.singularCohomologyMap (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2)
      u n v) he
  rw [TopCat.singularCohomologyMap_comp,TopCat.singularCohomologyMap_comp] at hc
  change TopCat.singularCohomologyMap (TopCat.ofHom f) n
    (TopCat.singularCohomologyMap (TopCat.ofHom eB.toFun) n v) =
    TopCat.singularCohomologyMap (TopCat.ofHom eA.toFun) n
      (TopCat.singularCohomologyMap (TopCat.ofHom g) n v) at hc
  rw [hv,hg v,map_zero] at hc
  exact hc

theorem fourthCone_zero_from_naturality (d : ℕ) (hd : 1≤d)
    (z : TopComb.Examples.Sphere d) (j n : ℕ) (hn : n≤4*d)
    (hnat : ∀ H : Pj circlePt circleFourth (d+1) j,
      nullDoubleLoopFor circleFourth circleFourth_fixed d z (j+1)
        (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j H) =
      doubleLoopFourth (d+1) (nullDoubleLoopFor circleFourth circleFourth_fixed d z j H))
    (a : (conePairTop C2 (Pj circlePt circleFourth (d+1) (j+1))).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap
      (ordinaryConePairMap (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j)) n a=0 := by
  have : PathConnectedSpace (DoubleLoop (d+1)) := doubleLoop_pathConnected _ (by omega)
  have : PathConnectedSpace (Pj circlePt circleFourth (d+1) j) :=
    (nullDoubleLoopFor circleFourth circleFourth_fixed d z j).symm.pathConnectedSpace
  apply ordinaryConePull_zero_low _ (4*d) n hn _ a
  intro i hi hb x
  exact transport_zero (nullDoubleLoopFor circleFourth circleFourth_fixed d z j)
    (nullDoubleLoopFor circleFourth circleFourth_fixed d z (j+1))
    (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j).toContinuousMap
    (doubleLoopFourth (d+1)) hnat i
    (fun v=>doubleLoopFourth_cohomology_zero _ _ (by omega) hi (by omega) v) x

end TopComb.Hedetniemi.FourthCone
