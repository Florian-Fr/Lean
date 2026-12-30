module

public import TopComb.Hedetniemi.Height.QuaternionTrivialization
public import TopComb.Hedetniemi.Height.ActualConeTransfer
public import TopComb.RelativeLerayHirsch.Borel
public import TopComb.EquivariantHomotopy.LefschetzIndex.RelativeCross
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# Untwisting the cone pair over the quaternionic parameter sphere

The quaternionic trivialization identifies the restricted Borel cone pair with the product of the
ordinary cone pair and the Borel construction of the parameter sphere (`restrictedConePairIso`),
naturally in the precomposition maps. Vanishing of ordinary relative cone cohomology then gives
the height bound (`concrete_height_from_ordinary_vanishing`).
-/

@[expose] public section

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 500000

noncomputable section
open Set Topology Metric
namespace TopComb.Hedetniemi.Height
open TopComb.BorelDimension (Cone coneBase coneMap)

variable {p : FixedCircle} {b : C(FixedCircle,FixedCircle)}

/-- The map of cones induced by `twistNull` over a point of the parameter sphere. -/
def twistCone (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    TopComb.BorelDimension.Cone (NullSpace p b 4) :=
  MilnorJoinPair.map (twistNull z) id c

/-- The map of cones induced by `untwistNull` over a point of the parameter sphere. -/
def untwistCone (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    TopComb.BorelDimension.Cone (NullSpace p b 4) :=
  MilnorJoinPair.map (untwistNull z) id c

/-- Joint continuity of a parameterized map of a Milnor join, for
arbitrary parameter and join spaces. -/
theorem param_join_continuous {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] (F : Z × X → X) (hF : Continuous F) :
    Continuous (fun q : Z × MilnorJoinPair X Y =>
      MilnorJoinPair.map (fun x => F (q.1,x)) id q.2) := by
  unfold MilnorJoinPair.map
  refine MilnorJoinPair.continuous_pair
      ((IndexedMilnorJoin.continuous_weight true).comp continuous_snd) ?_ ?_
  · let f : {q : Z × MilnorJoinPair X Y // 0 < 1 - q.2.weight true} →
      {c : MilnorJoinPair X Y // 0 < 1 - c.weight true} :=
        fun q => ⟨q.1.2,q.2⟩
    have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (MilnorJoinPair.continuous_fst.comp hf))
  · let f : {q : Z × MilnorJoinPair X Y // 0 < q.2.weight true} →
      {c : MilnorJoinPair X Y // 0 < c.weight true} :=
        fun q => ⟨q.1.2,q.2⟩
    have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact MilnorJoinPair.continuous_snd.comp hf

theorem twistCone_continuous :
    Continuous (fun q : ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 4) =>
      twistCone q.1 q.2) :=
  param_join_continuous _ twistNull_continuous

theorem untwistCone_continuous :
    Continuous (fun q : ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 4) =>
      untwistCone q.1 q.2) :=
  param_join_continuous _ untwistNull_continuous

@[simp] theorem untwistCone_twistCone (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    untwistCone z (twistCone z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwistNull_twistNull z (c.fst h)

@[simp] theorem twistCone_untwistCone (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    twistCone z (untwistCone z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact twistNull_untwistNull z (c.fst h)

theorem untwistCone_base_iff (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    untwistCone z c ∈ coneBase C2 (NullSpace p b 4) ↔ c ∈ coneBase C2 (NullSpace p b 4) :=
  Iff.rfl

/-- Equivariance over the sphere. The cone factor in the target is
regarded as trivial. No quotient-topology assumption about the
noncompact mapping spaces is used. -/
theorem untwistCone_smul (g : C2) (z : TopComb.Examples.Sphere 3)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    untwistCone (g • z) (g • c) = untwistCone z c := by
  by_cases hg : g=1
  · simp [hg]
  have hunit : ∀ g : C2, g≠1 → TopComb.FadellHusseini.toUnits g = -1 := by decide
  rw [TopComb.FadellHusseini.smul_sphere,hunit g hg,TauCeti.Sphere.neg_one_smul]
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  change untwistNull (-z) (g • c.fst h) = untwistNull z (c.fst h)
  rw [nullSpace_smul,ite_eq_right hg,untwistNull_neg_flip]

/-- The homeomorphism `(z, c) ↦ (z, untwistCone z c)` of the product of the parameter sphere with
the cone. -/
def coneFamilyTrivialization :
    ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 4) ≃ₜ
      ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 4) where
  toFun q := (q.1,untwistCone q.1 q.2)
  invFun q := (q.1,twistCone q.1 q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk untwistCone_continuous
  continuous_invFun := continuous_fst.prodMk twistCone_continuous

theorem coneFamilyTrivialization_conjugates (g : C2) (z : TopComb.Examples.Sphere 3)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 4)) :
    coneFamilyTrivialization (g • z,g • c) =
      (g • z,(coneFamilyTrivialization (z,c)).2) :=
  Prod.ext rfl (untwistCone_smul g z c)

theorem untwistCone_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ)
    (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (Pj p u 4 j)) :
    untwistCone z (coneMap (nextEquiv p u hu 4 j) c) =
      coneMap (nextEquiv p u hu 4 j) (untwistCone z c) := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwist_precompose u hu z (c.fst h)

section Quotient

open CategoryTheory AlgebraicTopology TauCeti

variable {G S X : Type} [Group G] [TopologicalSpace S] [TopologicalSpace X]
    [MulAction G S] [MulAction G X] [ContinuousConstSMul G S] [ContinuousConstSMul G X]

/-- A parametrized equivariant trivialization has an inverse on each
fiber. We descend explicitly through the Borel quotient. -/
structure FiberUntwisting where
  /-- The untwisting map over each parameter. -/
  untwist : S × X → X
  /-- The twisting map over each parameter, inverse to `untwist`. -/
  twist : S × X → X
  continuous_untwist : Continuous untwist
  continuous_twist : Continuous twist
  left_inv : ∀ s x, untwist (s,twist (s,x))=x
  right_inv : ∀ s x, twist (s,untwist (s,x))=x
  invariant : ∀ (g : G) s x, untwist (g • s,g • x)=untwist (s,x)

variable (T : FiberUntwisting (G := G) (S := S) (X := X))

omit [ContinuousConstSMul G S] [ContinuousConstSMul G X] in
theorem FiberUntwisting.twist_equivariant (g : G) (s : S) (x : X) :
    T.twist (g • s,x) = g • T.twist (s,x) := by
  rw [← T.right_inv (g•s) (g•T.twist (s,x)),T.invariant,T.left_inv]

/-- The map from `EG × (S × X)` to `(S × X)` with untwisted fiber, before passing to the Borel
quotient. -/
def FiberUntwisting.forwardLift : C(universalGSpace G × (S × X),borelSpace G S × X) :=
  ⟨fun q => (borelMk G q.1 q.2.1,T.untwist q.2),
    ((isOpenQuotientMap_borelMk (G := G) (Y := S)).continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk (T.continuous_untwist.comp continuous_snd)⟩

omit [ContinuousConstSMul G X] in
theorem FiberUntwisting.forwardLift_eq (a b : universalGSpace G × (S × X))
    (h : borelMk G a.1 a.2 = borelMk G b.1 b.2) :
    T.forwardLift a = T.forwardLift b := by
  obtain ⟨g,he,hq⟩ := borelMk_eq_borelMk_iff.mp h
  have hs : g • b.2.1 = a.2.1 := congrArg Prod.fst hq
  have hx : g • b.2.2 = a.2.2 := congrArg Prod.snd hq
  change (borelMk G a.1 a.2.1,T.untwist a.2)=(borelMk G b.1 b.2.1,T.untwist b.2)
  refine Prod.ext (borelMk_eq_borelMk_iff.mpr ⟨g,he,hs⟩) ?_
  rw [← hq]
  exact T.invariant g b.2.1 b.2.2

/-- The quotient map from `EG × (S × X)` to the Borel construction of `S × X`. -/
def familyQuot : C(universalGSpace G × (S×X),borelSpace G (S×X)) :=
  ⟨fun q => borelMk G q.1 q.2,isOpenQuotientMap_borelMk.continuous⟩

/-- The product of the Borel quotient map of `S` with the identity of `X`. -/
def baseQuotProd : C((universalGSpace G × S) × X,borelSpace G S × X) :=
  ⟨fun q => (borelMk G q.1.1 q.1.2,q.2),
    ((isOpenQuotientMap_borelMk (G := G) (Y := S)).prodMap IsOpenQuotientMap.id).continuous⟩

/-- The map from the Borel construction of `S × X` to the product of the Borel construction of `S`
with `X`. -/
def FiberUntwisting.forward : C(borelSpace G (S×X),borelSpace G S × X) :=
  IsQuotientMap.lift (f := familyQuot (G := G) (S := S) (X := X))
    isOpenQuotientMap_borelMk.isQuotientMap T.forwardLift T.forwardLift_eq

theorem FiberUntwisting.forward_mk (e : universalGSpace G) (s : S) (x : X) :
    T.forward (borelMk G e (s,x)) = (borelMk G e s,T.untwist (s,x)) :=
  ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := familyQuot (G := G) (S := S) (X := X))
      isOpenQuotientMap_borelMk.isQuotientMap T.forwardLift T.forwardLift_eq) (e,s,x)

/-- The map from `(EG × S) × X` to the Borel construction of `S × X` using the twisting map. -/
def FiberUntwisting.backwardLift : C((universalGSpace G × S) × X,borelSpace G (S × X)) :=
  ⟨fun q => borelMk G q.1.1 (q.1.2,T.twist (q.1.2,q.2)),
    (isOpenQuotientMap_borelMk (G := G) (Y := S×X)).continuous.comp
      ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk
        (T.continuous_twist.comp (continuous_fst.snd.prodMk continuous_snd))))⟩

theorem FiberUntwisting.backwardLift_eq (a b : (universalGSpace G × S) × X)
    (h : (borelMk G a.1.1 a.1.2,a.2) = (borelMk G b.1.1 b.1.2,b.2)) :
    T.backwardLift a = T.backwardLift b := by
  obtain ⟨g,he,hs⟩ := borelMk_eq_borelMk_iff.mp (congrArg Prod.fst h)
  have hx := congrArg Prod.snd h
  change borelMk G a.1.1 (a.1.2,T.twist (a.1.2,a.2)) =
    borelMk G b.1.1 (b.1.2,T.twist (b.1.2,b.2))
  apply borelMk_eq_borelMk_iff.mpr
  refine ⟨g,he,Prod.ext hs ?_⟩
  change g • T.twist (b.1.2,b.2) = T.twist (a.1.2,a.2)
  change a.2=b.2 at hx
  rw [← T.twist_equivariant,hs,hx]

/-- The inverse of `FiberUntwisting.forward`. -/
def FiberUntwisting.backward : C(borelSpace G S × X,borelSpace G (S × X)) :=
  IsQuotientMap.lift (f := baseQuotProd (G := G) (S := S) (X := X))
    ((isOpenQuotientMap_borelMk (G := G) (Y := S)).prodMap IsOpenQuotientMap.id).isQuotientMap
      T.backwardLift T.backwardLift_eq

theorem FiberUntwisting.backward_mk (e : universalGSpace G) (s : S) (x : X) :
    T.backward (borelMk G e s,x) = borelMk G e (s,T.twist (s,x)) :=
  ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := baseQuotProd (G := G) (S := S) (X := X))
    ((isOpenQuotientMap_borelMk (G := G) (Y := S)).prodMap IsOpenQuotientMap.id).isQuotientMap
      T.backwardLift T.backwardLift_eq) ((e,s),x)

/-- Actual Borel product homeomorphism. -/
def FiberUntwisting.borelHomeomorph : borelSpace G (S×X) ≃ₜ borelSpace G S × X where
  toFun := T.forward
  invFun := T.backward
  left_inv q := by
    obtain ⟨⟨e,z⟩,rfl⟩ := borelMk_surjective q
    rw [T.forward_mk,T.backward_mk,T.right_inv]
  right_inv q := by
    obtain ⟨s,x⟩ := q
    obtain ⟨⟨e,z⟩,rfl⟩ := borelMk_surjective s
    rw [T.backward_mk,T.forward_mk,T.left_inv]
  continuous_toFun := T.forward.continuous
  continuous_invFun := T.backward.continuous

end Quotient

open AlgebraicTopology TauCeti

/-- The fiberwise untwisting of the cone of the nullhomotopy family over the quaternionic parameter
sphere. -/
def coneFiberUntwisting : FiberUntwisting (G := C2) (S := TopComb.Examples.Sphere 3)
    (X := TopComb.BorelDimension.Cone (NullSpace p b 4)) where
  untwist q := untwistCone q.1 q.2
  twist q := twistCone q.1 q.2
  continuous_untwist := untwistCone_continuous
  continuous_twist := twistCone_continuous
  left_inv := untwistCone_twistCone
  right_inv := twistCone_untwistCone
  invariant := untwistCone_smul

/-- Over the restricted sphere, the Borel cone is homeomorphic to the
product of its base Borel sphere and the ordinary cone. -/
def coneBorelTrivialization :
    borelSpace C2 (TopComb.Examples.Sphere 3 × TopComb.BorelDimension.Cone (NullSpace p b 4)) ≃ₜ
      borelSpace C2 (TopComb.Examples.Sphere 3) × TopComb.BorelDimension.Cone (NullSpace p b 4) :=
  coneFiberUntwisting.borelHomeomorph

open CategoryTheory TopCat

/-- The Borel construction of the parameter sphere `S³`. -/
abbrev ParameterBorel := borelSpace C2 (TopComb.Examples.Sphere 3)
/-- The cone of the nullhomotopy family in sign dimension 4. -/
abbrev OrdinaryCone (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) :=
  TopComb.BorelDimension.Cone (NullSpace p b 4)
/-- The base of the cone of the nullhomotopy family. -/
abbrev OrdinaryBase (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) : Set (OrdinaryCone p b) :=
  coneBase C2 (NullSpace p b 4)

/-- The pair given by the product of the cone with the Borel construction of `S³`, and the product
of the cone base with it. -/
abbrev productConePair (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OrdinaryCone p b × ParameterBorel))
    (Prod.fst ⁻¹' OrdinaryBase p b)

/-- The homeomorphism of the Borel construction of `S³ × cone` with the product of the cone and the
Borel construction of `S³`. -/
def swappedConeBorelTrivialization :
    borelSpace C2 (TopComb.Examples.Sphere 3 × OrdinaryCone p b) ≃ₜ OrdinaryCone p b ×
        ParameterBorel :=
  coneBorelTrivialization.trans (Homeomorph.prodComm _ _)

theorem swappedConeBorelTrivialization_mk (e : universalGSpace C2)
    (s : TopComb.Examples.Sphere 3) (c : OrdinaryCone p b) :
    swappedConeBorelTrivialization (borelMk C2 e (s,c)) =
      (untwistCone s c,borelMk C2 e s) := by
  change Prod.swap (coneFiberUntwisting.forward (borelMk C2 e (s,c))) = _
  rw [FiberUntwisting.forward_mk]
  rfl

theorem swappedConeBorelTrivialization_mem
    (z : borelSpace C2 (TopComb.Examples.Sphere 3 × OrdinaryCone p b)) :
    z ∈ Set.range (restrictPair (TopComb.Examples.Sphere 3) (NullSpace p b 4)).map ↔
        swappedConeBorelTrivialization z ∈
            (Prod.fst ⁻¹' OrdinaryBase p b : Set (OrdinaryCone p b × ParameterBorel)) := by
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  rw [swappedConeBorelTrivialization_mk]
  change borelMk C2 e (s,c) ∈ Set.range (borelMap
    (Volovikov.subMulActionIncl (restrictSub (TopComb.Examples.Sphere 3) (NullSpace p b 4)))) ↔
      untwistCone s c ∈ OrdinaryBase p b
  rw [borelMk_mem_range_subMulActionIncl_iff]
  exact (untwistCone_base_iff s c).symm

/-- The first component of the map of subset pairs induced by a map is that map. -/
theorem fst_ofSubsetMap_apply {X Y : TopCat.{0}} {B : Set X} {B' : Set Y} (g : X ⟶ Y)
    (hB : Set.MapsTo g B B') (x : X) : TopPair.Hom.fst (TopPair.ofSubsetMap g hB) x = g x :=
  TopPair.ofSubsetMap_fst_apply g hB x

/-- The first component of the isomorphism of a pair with the subset pair of its range, followed
by the subset pair isomorphism of a homeomorphism, is that homeomorphism. -/
theorem fst_isoOfSubsetRange_trans_ofSubsetIso_apply (P : TopPair.{0}) {Y : TopCat.{0}}
    {B' : Set Y} (e : P.fst ≃ₜ Y) (h : ∀ x, x ∈ Set.range P.map ↔ e x ∈ B') (x : P.fst) :
    TopPair.Hom.fst ((TopPair.isoOfSubsetRange P).trans (TopPair.ofSubsetIso e h)).hom x = e x := by
  rw [Iso.trans_hom, TopPair.Hom.fst_comp, CategoryTheory.comp_apply, TopPair.ofSubsetIso_hom]
  exact (fst_ofSubsetMap_apply _ _ _).trans
    (congrArg e (TopPair.isoOfSubsetRange_hom_fst_apply P x))

/-- Actual isomorphism of the restricted Borel pair with a product pair,
carrying the cone-base subspace and not just the ambient spaces. -/
def restrictedConePairIso :
    restrictPair (TopComb.Examples.Sphere 3) (NullSpace p b 4) ≅ productConePair p b :=
  (TopPair.isoOfSubsetRange _).trans (TopPair.ofSubsetIso
    swappedConeBorelTrivialization swappedConeBorelTrivialization_mem)

theorem restrictedConePairIso_mk (e : universalGSpace C2) (s : TopComb.Examples.Sphere 3)
    (c : OrdinaryCone p b) :
    TopPair.Hom.fst (restrictedConePairIso (p := p) (b := b)).hom (borelMk C2 e (s,c)) =
      (untwistCone s c,borelMk C2 e s) := by
  exact (fst_isoOfSubsetRange_trans_ofSubsetIso_apply _ _ _ _).trans
    (swappedConeBorelTrivialization_mk e s c)

/-- The map of cones induced by the precomposition step `nextEquiv`. -/
def ordinaryConeMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    (TopCat.of (OrdinaryCone p (iterateCircle u j))) ⟶
      (TopCat.of (OrdinaryCone p (iterateCircle u (j+1)))) :=
  TopCat.ofHom (coneMap (nextEquiv p u hu 4 j)).toContinuousMap

/-- The map of product cone pairs induced by the precomposition step. -/
def productConeMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    productConePair p (iterateCircle u j) ⟶ productConePair p (iterateCircle u (j+1)) :=
  TopPair.ofSubsetMap (TopCat.ofHom
      ((ordinaryConeMap u hu j).hom.prodMap (ContinuousMap.id ParameterBorel)))
    fun _ h => h

/-- The actual product isomorphism conjugates restricted precomposition
to ordinary cone precomposition times the identity on the base. -/
theorem restrictedConePairIso_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    restrictedPairMap (TopComb.Examples.Sphere 3) (nextEquiv p u hu 4 j) ≫
        (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom =
      (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom ≫ productConeMap u hu j := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  change TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom
      (borelMap (restrictedEquiv (TopComb.Examples.Sphere 3) (nextEquiv p u hu 4 j))
          (borelMk C2 e (s,c))) =
    TopPair.Hom.fst (productConeMap u hu j)
      (TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom
          (borelMk C2 e (s,c)))
  rw [borelMap_mk]
  change TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom
      (borelMk C2 e (s,coneMap (nextEquiv p u hu 4 j) c)) = _
  rw [restrictedConePairIso_mk,restrictedConePairIso_mk,untwistCone_natural]
  refine Eq.symm ?_
  exact fst_ofSubsetMap_apply _ _ _

section KunnethTransfer

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open TopComb.Volovikov.Periodicity (Fp)
open Module

/-- Over a field, a map of pairs annihilating cohomology annihilates
homology in the same degree, without any finite type assumption. -/
theorem relative_homology_zero_of_cohomology_zero {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (hz : ∀ x : Q.singularCohomology (Fp 2) (ZMod 2) (Fp 2) n,
      TopPair.singularCohomologyMap f n x=0) :
    ∀ y : P.singularHomology (C := ModuleCat.{0} (ZMod 2)) (Fp 2) n,
        TopPair.singularHomologyMap f (Fp 2) n y=0 := by
  intro y
  by_contra hy
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hy
  let α := (Q.singularCohomologyDualEquiv (k := ZMod 2) n).symm φ
  have h := P.singularCohomologyDualEquiv_singularCohomologyMap f n α
  have hzα := hz α
  erw [hzα,map_zero,show Q.singularCohomologyDualEquiv (k := ZMod 2) n α=φ from
    LinearEquiv.apply_symm_apply _ _] at h
  exact hφ ((LinearMap.congr_fun h y).symm)

theorem relative_cohomology_zero_of_homology_zero {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (hz : ∀ y : P.singularHomology (C := ModuleCat.{0} (ZMod 2)) (Fp 2) n,
        TopPair.singularHomologyMap f (Fp 2) n y=0) :
    ∀ x : Q.singularCohomology (Fp 2) (ZMod 2) (Fp 2) n,
      TopPair.singularCohomologyMap f n x=0 := by
  intro x
  apply (P.singularCohomologyDualEquiv (k := ZMod 2) n).injective
  rw [TopPair.singularCohomologyDualEquiv_singularCohomologyMap,map_zero]
  ext y
  change (Q.singularCohomologyDualEquiv (k := ZMod 2) n x)
    (TopPair.singularHomologyMap f (Fp 2) n y) = 0
  rw [hz,map_zero]

/-- Relative Künneth over F₂: multiplying a map that kills relative
cohomology by an arbitrary space still kills relative cohomology.
No finite-type or compactness assumption on either factor. -/
theorem product_relative_cohomology_zero
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : ∀ x ∈ A, f x ∈ B)
    (hz : ∀ n (x : (TopPair.ofSubset (X := TopCat.of Y) B).singularCohomology (Fp 2) (ZMod 2)
        (Fp 2) n),
      TopPair.singularCohomologyMap (PairHomology.pairMap f hf) n x=0) :
    ∀ n (x : (TopPair.ofSubset (X := TopCat.of (Y×Z)) (Prod.fst ⁻¹' B)).singularCohomology
        (Fp 2) (ZMod 2) (Fp 2) n),
      TopPair.singularCohomologyMap (PairHomology.pairMap (f.prodMap (ContinuousMap.id Z))
        (PairHomology.prodMap_mem f hf (ContinuousMap.id Z))) n x=0 := by
  intro n
  apply relative_cohomology_zero_of_homology_zero
  let m := PairHomology.map (ZMod 2) (f.prodMap (ContinuousMap.id Z))
    (PairHomology.prodMap_mem f hf (ContinuousMap.id Z)) n
  have hker : Submodule.span (ZMod 2)
      {z : PairHomology.Rel (ZMod 2) (X×Z) (Prod.fst ⁻¹' A) n |
        ∃ (i j : ℕ) (h : i+j=n) (a : PairHomology.Rel (ZMod 2) X A i)
          (b : PairHomology.Abs (ZMod 2) Z j), z=PairHomology.cross (ZMod 2) A Z h a b}
      ≤ LinearMap.ker m := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,j,h,a,b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change PairHomology.map (ZMod 2) (f.prodMap (ContinuousMap.id Z))
      (PairHomology.prodMap_mem f hf (ContinuousMap.id Z)) n
        (PairHomology.cross (ZMod 2) A Z h a b)=0
    rw [PairHomology.map_cross (ZMod 2) h f hf (ContinuousMap.id Z)]
    have h0 : PairHomology.map (ZMod 2) f hf i a=0 :=
      relative_homology_zero_of_cohomology_zero (PairHomology.pairMap f hf) i (hz i) a
    rw [h0,map_zero,LinearMap.zero_apply]
  rw [PairHomology.span_cross] at hker
  intro y
  change m y=0
  exact LinearMap.mem_ker.mp (hker (Submodule.mem_top : y∈⊤))

/-- The map of ordinary cone pairs induced by the precomposition step. -/
def ordinaryPairMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u j)))
        (OrdinaryBase p (iterateCircle u j)) ⟶
      TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u (j+1))))
        (OrdinaryBase p (iterateCircle u (j+1))) :=
  TopPair.ofSubsetMap (ordinaryConeMap u hu j) (fun _ h => h)

/-- Künneth transfer to the actual restricted Borel cohomology via the
natural quaternionic product isomorphism. The only input is the
ordinary double-loop-induced relative cohomology vanishing. -/
theorem restrictedPull_zero_of_ordinaryConePull_zero (u : C(FixedCircle,FixedCircle))
    (hu : u p=p) (j : ℕ)
    (hz : ∀ n (a : (TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u (j+1))))
      (OrdinaryBase p (iterateCircle u (j+1)))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) n),
      TopPair.singularCohomologyMap (ordinaryPairMap u hu j) n a=0) :
    ∀ n (z : RestrictedRel (TopComb.Examples.Sphere 3) (Pj p u 4 (j+1)) n),
      restrictedPull (TopComb.Examples.Sphere 3) (nextEquiv p u hu 4 j) n z=0 := by
  intro n z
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
    product_relative_cohomology_zero (Z := ParameterBorel) (ordinaryConeMap u hu j).hom
      (fun _ h => h) hz n z'
  refine (ConcreteCategory.congr_hom he z').trans ?_
  change TopPair.singularCohomologyMap (restrictedConePairIso (p := p)
      (b := iterateCircle u j)).hom n
          (TopPair.singularCohomologyMap (productConeMap u hu j) n z') = 0
  rw [hp]
  exact map_zero (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom n).hom

end KunnethTransfer

open TopComb.Volovikov.Periodicity (Fp)
open TopComb.CyclicCohomologyRing (Coh sPow)
open TopComb.BorelEuler (baseClass)

/-- The precise remaining inputs for the concrete high-index factor.
The quaternionic Borel product reduction and relative Künneth
transfer are proved here. The Gysin kernel and the ordinary
double-loop vanishing are stated as separate hypotheses. -/
theorem concrete_height_from_ordinary_vanishing (s : Coh 2 1) (hs : s≠0)
    (hgysin : ∀ j < 3, ∀ i (z : ActualRel (Pj circlePt circleSquare 4 j) (4+i)),
      restrictionPull (TopComb.Examples.Sphere 3) (Pj circlePt circleSquare 4 j) (4+i) z=0 →
      ∃ y : ActualRel (Pj circlePt circleSquare 4 j) i, actualCup 4 i (sPow 2 s 4) y=z)
    (hzero : ∀ j < 3, ∀ n (a : (TopPair.ofSubset
      (X := TopCat.of (OrdinaryCone circlePt (iterateCircle circleSquare (j+1))))
      (OrdinaryBase circlePt (iterateCircle circleSquare (j+1)))).singularCohomology (Fp 2) (ZMod 2)
          (Fp 2) n),
      TopPair.singularCohomologyMap (ordinaryPairMap circleSquare circleSquare_fixed j) n a=0) :
    baseClass 2 (Pj circlePt circleSquare 4 3) 15 (sPow 2 s 15) ≠ 0 := by
  apply actual_w15_nonzero_under_drop s hs
  intro j hj
  exact actualDrop_of_restriction (TopComb.Examples.Sphere 3)
    (nextEquiv circlePt circleSquare circleSquare_fixed 4 j) 4 (sPow 2 s 4)
      (hgysin j hj) (restrictedPull_zero_of_ordinaryConePull_zero circleSquare circleSquare_fixed j
          (hzero j hj))

end TopComb.Hedetniemi.Height
