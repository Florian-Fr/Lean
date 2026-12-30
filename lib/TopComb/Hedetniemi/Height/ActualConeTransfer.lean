module

public import TopComb.Hedetniemi.Height.Transfer
public import TopComb.Cohomology.BorelDimension.SphereGysin
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitPairs

/-!
# Height transfer through the Borel construction of the cone pair

The relative Borel cohomology of the cone pair of a free `C₂`-space, its cup products and
naturality, and the restriction to a parameter sphere. A drop of the base class along one
precomposition step follows from vanishing of the restriction map (`actualDrop_of_restriction`).
-/

@[expose] public section

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 250000

noncomputable section
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
namespace TopComb.Hedetniemi.Height

open TopComb.BorelDimension (conePairBorel Cone conePairMap coneMap)
open TopComb.CyclicCohomologyRing (Coh cup sPow sPow_ne_zero)
open TopComb.BorelCyclicDegrees
open TopComb.BorelEuler (baseClass)
open TopComb.Volovikov.Periodicity (Fp Cg BG)

variable (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]

/-- Mod-two relative Borel cohomology of the cone pair of `X` in degree `i`. -/
abbrev ActualRel (i : ℕ) : Type :=
  (conePairBorel C2 X).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i

/-- Pullback of mod-two cohomology of the classifying space to the Borel construction of the cone of
`X`. -/
def actualBase (i : ℕ) : Coh 2 i →ₗ[ZMod 2]
    (conePairBorel C2 X).fst.singularCohomology (Fp 2) (ZMod 2) (Fp 2) i :=
  (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (TopComb.borelProjHom C2 (TopComb.BorelDimension.Cone X)) i).hom

/-- The map from relative Borel cohomology of the cone pair to the cohomology of the classifying
space. -/
def actualRelativeBase (i : ℕ) (z : ActualRel X i) : Coh 2 i :=
  TopComb.BorelDimension.euler (G := C2) (X := X) (k := ZMod 2) z

theorem actualBase_leftinv (i : ℕ) (u : Coh 2 i) :
    TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (TopComb.BorelDimension.apexSection C2 X) i (actualBase X i u) = u :=
  TopComb.BorelDimension.map_apexSection_proj (Fp 2) i u

theorem actualBase_injective (i : ℕ) : Function.Injective (actualBase X i) := by
  intro u v huv
  exact ((actualBase_leftinv X i u).symm.trans
    (congrArg (TopCat.singularCohomologyMap (TopComb.BorelDimension.apexSection C2 X) i) huv)).trans
      (actualBase_leftinv X i v)

theorem actualBase_relativeBase (i : ℕ) (z : ActualRel X i) :
    actualBase X i (actualRelativeBase X i z) =
      (conePairBorel C2 X).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) i z :=
  TopComb.BorelDimension.map_proj_apexSection (Fp 2) i
    ((conePairBorel C2 X).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) i z)

theorem actualBase_restrict (i : ℕ) (u : Coh 2 i) :
    TopCat.singularCohomologyMap (conePairBorel C2 X).map i (actualBase X i u) =
      borelCohomologyMap (TopComb.joinLeftFst C2 X PUnit.{1}) i
        (baseClass 2 X i u) :=
  TopComb.BorelDimension.restrict_proj i u

theorem baseClass_actualRelativeBase (i : ℕ) (z : ActualRel X i) :
    baseClass 2 X i (actualRelativeBase X i z) = 0 := by
  apply (TopComb.BorelDimension.bijective_joinLeftFst (G := C2) (X := X)
    (k := ZMod 2) i).1
  rw [← actualBase_restrict,actualBase_relativeBase]
  have h0 := ConcreteCategory.congr_hom
      ((conePairBorel C2 X).singularCohomologyπ_comp_singularCohomologyMap
      (Fp 2) (ZMod 2) (Fp 2) i) z
  have h1 := map_zero (borelCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (TopComb.joinLeftFst C2 X PUnit.{1}) i).hom
  exact h0.trans h1.symm

theorem actualRelativeBase_lift (i : ℕ) (u : Coh 2 i) (hu : baseClass 2 X i u=0) :
    ∃ z : ActualRel X i, actualRelativeBase X i z = u := by
  have he := (conePairBorel C2 X).singularCohomology_exact_space (Fp 2) (ZMod 2) (Fp 2) i
  rw [ShortComplex.moduleCat_exact_iff] at he
  obtain ⟨z,hz⟩ := he (actualBase X i u) (by
    rw [actualBase_restrict,hu]
    exact map_zero (borelCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (TopComb.joinLeftFst C2 X PUnit.{1}) i).hom)
  exact ⟨z,actualBase_injective X i ((actualBase_relativeBase X i z).trans hz)⟩

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction C2 Y] [ContinuousConstSMul C2 Y]

/-- Pullback of relative Borel cohomology of cone pairs along an equivariant map. -/
def actualPull (f : EquivariantMap C2 X Y) (i : ℕ) : ActualRel Y i →ₗ[ZMod 2] ActualRel X i :=
  (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2) (conePairMap f) i).hom

theorem actualBase_pull (f : EquivariantMap C2 X Y) (i : ℕ) (u : Coh 2 i) :
    TopCat.singularCohomologyMap (TopPair.Hom.fst (conePairMap f)) i (actualBase Y i u) =
      actualBase X i u := by
  have hg : TopPair.Hom.fst (conePairMap f)
      ≫ TopComb.borelProjHom C2 (TopComb.BorelDimension.Cone Y) =
      TopComb.borelProjHom C2 (TopComb.BorelDimension.Cone X) := TopCat.ext fun z ↦ by
    obtain ⟨⟨e,w⟩,rfl⟩ := borelMk_surjective z
    exact ((congrArg (borelBaseProj C2 (TopComb.BorelDimension.Cone Y))
        (borelMap_mk (coneMap f) e w)).trans
      (borelBaseProj_mk _ _)).trans (borelBaseProj_mk _ _).symm
  exact (TopComb.BorelDimension.map_comp_apply _ _ _ _).symm.trans
    (congrArg (fun f => TopCat.singularCohomologyMap f i u) hg)

theorem actualRelativeBase_natural (f : EquivariantMap C2 X Y) (i : ℕ) (z : ActualRel Y i) :
    actualRelativeBase X i (actualPull f i z)=actualRelativeBase Y i z := by
  apply actualBase_injective X i
  rw [actualBase_relativeBase,← actualBase_pull f,actualBase_relativeBase]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := Fp 2) (k := ZMod 2) (M := Fp 2) (conePairMap f) i) z).symm

/-- Cup product of a class of the classifying space with a relative Borel class of the cone pair. -/
def actualCup (a b : ℕ) (u : Coh 2 a) (z : ActualRel X b) : ActualRel X (a+b) :=
  (conePairBorel C2 X).pullbackCup (Fp 2) (TopComb.borelProjHom C2 (TopComb.BorelDimension.Cone X))
    b a (a+b) rfl z u

theorem actualRelativeBase_cup (a b : ℕ) (u : Coh 2 a) (z : ActualRel X b) :
    actualRelativeBase X (a+b) (actualCup a b u z) =
      cup 2 a b (a+b) rfl u (actualRelativeBase X b z) := by
  apply actualBase_injective X (a+b)
  rw [actualBase_relativeBase]
  exact TopComb.BorelDimension.relToAbs_pullbackCup z a (a+b) rfl u

/-- Exact relative pullback divisibility on the actual cone pair. -/
def ActualDrop (f : EquivariantMap C2 X Y) (b : ℕ) (w : Coh 2 b) : Prop :=
  ∀ i (z : ActualRel Y (b+i)), ∃ y : ActualRel X i,
    actualPull f (b+i) z = actualCup b i w y

theorem actualBaseClass_injective_step (f : EquivariantMap C2 X Y) (b i : ℕ) (w : Coh 2 b)
    (hdrop : ActualDrop f b w) (hinj : Function.Injective (baseClass 2 X i)) :
    Function.Injective (baseClass 2 Y (b+i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨z,hz⟩ := actualRelativeBase_lift Y (b+i) u hu
  obtain ⟨y,hy⟩ := hdrop i z
  have h0 : actualRelativeBase X i y = 0 := hinj (by rw [baseClass_actualRelativeBase,map_zero])
  rw [← hz,← actualRelativeBase_natural f (b+i) z,hy,actualRelativeBase_cup,h0,map_zero]

/-- Full height induction on actual cone Borel classes. -/
theorem actual_height_under_drop (p : FixedCircle) (u : C(FixedCircle,FixedCircle)) (hu : u p=p)
    (d b r : ℕ) (w : Coh 2 b)
    (hdrop : ∀ j < r, ActualDrop (nextEquiv p u hu (d+1) j) b w) :
    Function.Injective (baseClass 2 (Pj p u (d+1) r) (d+r*b)) := by
  induction r with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    dsimp only [Pj,iterateCircle,baseClass,projB]
    exact p0_baseClass_injective d p
  | succ r ih =>
    have h0 := ih (fun j hj => hdrop j (by omega))
    have h1 := actualBaseClass_injective_step (nextEquiv p u hu (d+1) r) b (d+r*b) w
      (hdrop r (by omega)) h0
    have e : b+(d+r*b)=d+(r+1)*b := by rw [Nat.add_mul,Nat.one_mul]; omega
    rw [← e]
    exact h1

theorem actual_w15_nonzero_under_drop (s : Coh 2 1) (hs : s≠0)
    (hdrop : ∀ j < 3, ActualDrop (nextEquiv circlePt circleSquare circleSquare_fixed 4 j) 4
        (sPow 2 s 4)) :
    baseClass 2 (Pj circlePt circleSquare 4 3) 15 (sPow 2 s 15) ≠ 0 := by
  have hinj : Function.Injective (baseClass 2 (Pj circlePt circleSquare 4 3) 15) :=
    actual_height_under_drop circlePt circleSquare circleSquare_fixed 3 4 3 (sPow 2 s 4) hdrop
  intro h
  exact sPow_ne_zero hs 15 (hinj (by rw [h,map_zero]))

/-! The genuine restriction is over the sphere bundle: it is Borel of
`(S × CX,S × X)`, not the cone on `S × X`. -/
section Restriction

variable (S : Type) [TopologicalSpace S] [MulAction C2 S] [ContinuousConstSMul C2 S]

/-- The invariant subspace `S × (base of the cone of X)` of `S × (cone of X)`. -/
def restrictSub (X : Type) [MulAction C2 X] :
    SubMulAction C2 (S × TopComb.BorelDimension.Cone X) :=
  TopComb.OrbitPairs.prodRight S (TopComb.BorelDimension.coneBase C2 X)

/-- The Borel pair of `S × (cone of X)` and its subspace over the cone base. -/
abbrev restrictPair (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X] :=
  TopComb.borelPair (restrictSub S X)

/-- Mod-two cohomology of the restricted Borel pair in degree `i`. -/
abbrev RestrictedRel (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]
    (i : ℕ) : Type :=
  (restrictPair S X).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i

/-- The projection `S × (cone of X) → cone of X`. -/
def projectionMap (X : Type) [TopologicalSpace X] [MulAction C2 X] :
    EquivariantMap C2 (S × TopComb.BorelDimension.Cone X) (TopComb.BorelDimension.Cone X) :=
  ⟨ContinuousMap.snd,fun _ _ => rfl⟩

/-- The projection from the subspace over the cone base to the cone base. -/
def projectionSub (X : Type) [TopologicalSpace X] [MulAction C2 X] :
    EquivariantMap C2 (restrictSub S X) (TopComb.BorelDimension.coneBase C2 X) where
  toFun z := ⟨z.1.2,z.2⟩
  continuous_toFun := (continuous_subtype_val.snd).subtype_mk _
  map_smul' _ _ := rfl

/-- The map of Borel pairs induced by the projection to the cone of `X`. -/
def restrictionMap (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X] :
    restrictPair S X ⟶ conePairBorel C2 X :=
  TopPair.ofHom (TopCat.ofHom (borelMap (projectionMap S X)))
    (TopCat.ofHom (borelMap (projectionSub S X))) (TopCat.ext fun z => by
      obtain ⟨⟨e,w⟩,rfl⟩ := borelMk_surjective z
      change borelMap (TopComb.Volovikov.subMulActionIncl _)
          (borelMap (projectionSub S X) (borelMk C2 e w)) =
        borelMap (projectionMap S X)
            (borelMap (TopComb.Volovikov.subMulActionIncl _) (borelMk C2 e w))
      rw [borelMap_mk,borelMap_mk,borelMap_mk,borelMap_mk]
      rfl)

/-- Pullback of relative Borel cohomology of the cone pair to the restricted Borel pair. -/
def restrictionPull (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]
    (i : ℕ) :
    ActualRel X i →ₗ[ZMod 2] RestrictedRel S X i :=
  (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2) (restrictionMap S X) i).hom

/-- The equivariant map `S × (cone of X) → S × (cone of Y)` induced by an equivariant map `X → Y`.
-/
def restrictedEquiv (f : EquivariantMap C2 X Y) :
    EquivariantMap C2 (S × TopComb.BorelDimension.Cone X) (S × TopComb.BorelDimension.Cone Y) where
  toFun z := (z.1,coneMap f z.2)
  continuous_toFun := continuous_fst.prodMk ((coneMap f).continuous.comp continuous_snd)
  map_smul' g z := Prod.ext rfl ((coneMap f).map_smul g z.2)

/-- The restriction of `restrictedEquiv` to the subspaces over the cone bases. -/
def restrictedSubEquiv (f : EquivariantMap C2 X Y) :
    EquivariantMap C2 (restrictSub S X) (restrictSub S Y) where
  toFun z := ⟨restrictedEquiv S f z.1,(TopComb.BorelDimension.coneBaseMap f ⟨z.1.2,z.2⟩).2⟩
  continuous_toFun := ((restrictedEquiv S f).continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g z := Subtype.ext ((restrictedEquiv S f).map_smul g z.1)

/-- The map of restricted Borel pairs induced by an equivariant map `X → Y`. -/
def restrictedPairMap (f : EquivariantMap C2 X Y) : restrictPair S X ⟶ restrictPair S Y :=
  TopPair.ofHom (TopCat.ofHom (borelMap (restrictedEquiv S f)))
    (TopCat.ofHom (borelMap (restrictedSubEquiv S f))) (TopCat.ext fun z => by
      obtain ⟨⟨e,w⟩,rfl⟩ := borelMk_surjective z
      change borelMap (TopComb.Volovikov.subMulActionIncl _)
          (borelMap (restrictedSubEquiv S f) (borelMk C2 e w)) =
        borelMap (restrictedEquiv S f)
            (borelMap (TopComb.Volovikov.subMulActionIncl _) (borelMk C2 e w))
      rw [borelMap_mk,borelMap_mk,borelMap_mk,borelMap_mk]
      rfl)

/-- Pullback of cohomology of restricted Borel pairs along an equivariant map. -/
def restrictedPull (f : EquivariantMap C2 X Y) (i : ℕ) : RestrictedRel S Y i
    →ₗ[ZMod 2] RestrictedRel S X i :=
  (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (restrictedPairMap S f) i).hom

theorem restrictionMap_natural (f : EquivariantMap C2 X Y) :
    restrictedPairMap S f ≫ restrictionMap S Y = restrictionMap S X ≫ conePairMap f := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,w⟩,rfl⟩ := borelMk_surjective z
  change borelMap (projectionMap S Y) (borelMap (restrictedEquiv S f) (borelMk C2 e w)) =
      borelMap (coneMap f) (borelMap (projectionMap S X) (borelMk C2 e w))
  rw [borelMap_mk,borelMap_mk,borelMap_mk,borelMap_mk]
  rfl

theorem restrictionPull_natural (f : EquivariantMap C2 X Y) (i : ℕ) (z : ActualRel Y i) :
    restrictionPull S X i (actualPull f i z) = restrictedPull S f i (restrictionPull S Y i z) := by
  have he := congrArg (fun h => TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2)
      (M := Fp 2) h i)
    (restrictionMap_natural S f)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at he
  exact (ConcreteCategory.congr_hom he z).symm

/-- Exactness with the spherical restriction and zero on restricted
cohomology are the separate precise hypotheses. They imply the
drop used in the height induction. -/
theorem actualDrop_of_restriction (f : EquivariantMap C2 X Y) (b : ℕ) (w : Coh 2 b)
    (hgysin : ∀ i (z : ActualRel X (b+i)), restrictionPull S X (b+i) z=0 →
      ∃ y : ActualRel X i, actualCup b i w y=z)
    (hzero : ∀ i (z : RestrictedRel S Y i), restrictedPull S f i z=0) :
    ActualDrop f b w := by
  intro i z
  have hz : restrictionPull S X (b+i) (actualPull f (b+i) z)=0 := by
    rw [restrictionPull_natural,hzero]
  obtain ⟨y,hy⟩ := hgysin i (actualPull f (b+i) z) hz
  exact ⟨y,hy.symm⟩

end Restriction

end TopComb.Hedetniemi.Height
