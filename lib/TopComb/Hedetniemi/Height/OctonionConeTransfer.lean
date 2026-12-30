module

public import TopComb.Hedetniemi.Height.OctonionTrivialization
public import TopComb.Hedetniemi.Height.ConeTrivialization
public import TopComb.Hedetniemi.Height.BoundedKunneth

/-!
# Untwisting the cone pair over the octonionic parameter sphere

The octonionic analogue of the cone-pair trivialization: the restricted Borel cone pair over
`S⁷` is isomorphic to a product pair, naturally in the precomposition maps, so vanishing of
ordinary cone cohomology in a range transfers to the restriction maps
(`Oct.restrictedPull_zero_of_ordinaryConePull_zero_at`).
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Topology Metric
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped unitInterval
namespace TopComb.Hedetniemi.Height.Oct
open TopComb.BorelDimension (Cone coneBase coneMap)
open TopComb.Volovikov.Periodicity (Fp)
variable {p : FixedCircle} {b : C(FixedCircle,FixedCircle)}

/-- The map of cones induced by `twistNull` over a point of the octonionic parameter sphere. -/
def twistCone (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    TopComb.BorelDimension.Cone (NullSpace p b 128) :=
  MilnorJoinPair.map (twistNull z) id c

/-- The map of cones induced by `untwistNull` over a point of the octonionic parameter sphere. -/
def untwistCone (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    TopComb.BorelDimension.Cone (NullSpace p b 128) :=
  MilnorJoinPair.map (untwistNull z) id c

theorem twistCone_continuous :
    Continuous (fun q : ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 128) =>
      twistCone q.1 q.2) :=
  param_join_continuous _ twistNull_continuous

theorem untwistCone_continuous :
    Continuous (fun q : ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 128) =>
      untwistCone q.1 q.2) :=
  param_join_continuous _ untwistNull_continuous

@[simp] theorem untwistCone_twistCone (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    untwistCone z (twistCone z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwistNull_twistNull z (c.fst h)

@[simp] theorem twistCone_untwistCone (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    twistCone z (untwistCone z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact twistNull_untwistNull z (c.fst h)

theorem untwistCone_base_iff (z : ParameterSphere)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    untwistCone z c ∈ coneBase C2 (NullSpace p b 128) ↔ c ∈ coneBase C2 (NullSpace p b 128) :=
  Iff.rfl

/-- Equivariance over the sphere. The cone factor in the target is
regarded as trivial. No quotient-topology assumption about the
noncompact mapping spaces is used. -/
theorem untwistCone_smul (g : C2) (z : TopComb.Examples.Sphere 7)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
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
    ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 128) ≃ₜ
      ParameterSphere × TopComb.BorelDimension.Cone (NullSpace p b 128) where
  toFun q := (q.1,untwistCone q.1 q.2)
  invFun q := (q.1,twistCone q.1 q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk untwistCone_continuous
  continuous_invFun := continuous_fst.prodMk twistCone_continuous

theorem coneFamilyTrivialization_conjugates (g : C2) (z : TopComb.Examples.Sphere 7)
    (c : TopComb.BorelDimension.Cone (NullSpace p b 128)) :
    coneFamilyTrivialization (g • z,g • c) =
      (g • z,(coneFamilyTrivialization (z,c)).2) :=
  Prod.ext rfl (untwistCone_smul g z c)

theorem untwistCone_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ)
    (z : ParameterSphere) (c : TopComb.BorelDimension.Cone (Pj p u 128 j)) :
    untwistCone z (coneMap (nextEquiv p u hu 128 j) c) =
      coneMap (nextEquiv p u hu 128 j) (untwistCone z c) := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwist_precompose u hu z (c.fst h)

/-- The fiberwise untwisting of the cone of the nullhomotopy family over the octonionic parameter
sphere. -/
def coneFiberUntwisting : FiberUntwisting (G := C2) (S := TopComb.Examples.Sphere 7)
    (X := TopComb.BorelDimension.Cone (NullSpace p b 128)) where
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
    borelSpace C2 (TopComb.Examples.Sphere 7 × TopComb.BorelDimension.Cone (NullSpace p b 128)) ≃ₜ
      borelSpace C2 (TopComb.Examples.Sphere 7) × TopComb.BorelDimension.Cone (NullSpace p b 128) :=
  coneFiberUntwisting.borelHomeomorph

open CategoryTheory TopCat

/-- The Borel construction of the parameter sphere `S⁷`. -/
abbrev ParameterBorel := borelSpace C2 (TopComb.Examples.Sphere 7)
/-- The cone of the nullhomotopy family in sign dimension 128. -/
abbrev OrdinaryCone (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) :=
  TopComb.BorelDimension.Cone (NullSpace p b 128)
/-- The base of the cone of the nullhomotopy family. -/
abbrev OrdinaryBase (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) : Set (OrdinaryCone p b) :=
  coneBase C2 (NullSpace p b 128)

/-- The pair given by the product of the cone with the Borel construction of `S⁷`, and the product
of the cone base with it. -/
abbrev productConePair (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OrdinaryCone p b × ParameterBorel))
    (Prod.fst ⁻¹' OrdinaryBase p b)

/-- The homeomorphism of the Borel construction of `S⁷ × cone` with the product of the cone and the
Borel construction of `S⁷`. -/
def swappedConeBorelTrivialization :
    borelSpace C2 (TopComb.Examples.Sphere 7 × OrdinaryCone p b) ≃ₜ OrdinaryCone p b ×
        ParameterBorel :=
  coneBorelTrivialization.trans (Homeomorph.prodComm _ _)

theorem swappedConeBorelTrivialization_mk (e : universalGSpace C2)
    (s : TopComb.Examples.Sphere 7) (c : OrdinaryCone p b) :
    swappedConeBorelTrivialization (borelMk C2 e (s,c)) =
      (untwistCone s c,borelMk C2 e s) := by
  change Prod.swap (coneFiberUntwisting.forward (borelMk C2 e (s,c))) = _
  rw [FiberUntwisting.forward_mk]
  rfl

theorem swappedConeBorelTrivialization_mem
    (z : borelSpace C2 (TopComb.Examples.Sphere 7 × OrdinaryCone p b)) :
    z ∈ Set.range (restrictPair (TopComb.Examples.Sphere 7) (NullSpace p b 128)).map ↔
        swappedConeBorelTrivialization z ∈
            (Prod.fst ⁻¹' OrdinaryBase p b : Set (OrdinaryCone p b × ParameterBorel)) := by
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  rw [swappedConeBorelTrivialization_mk]
  change borelMk C2 e (s,c) ∈ Set.range (borelMap
    (Volovikov.subMulActionIncl (restrictSub (TopComb.Examples.Sphere 7) (NullSpace p b 128)))) ↔
      untwistCone s c ∈ OrdinaryBase p b
  rw [borelMk_mem_range_subMulActionIncl_iff]
  exact (untwistCone_base_iff s c).symm

/-- Actual isomorphism of the restricted Borel pair with a product pair,
carrying the cone-base subspace and not just the ambient spaces. -/
def restrictedConePairIso :
    restrictPair (TopComb.Examples.Sphere 7) (NullSpace p b 128) ≅ productConePair p b :=
  (TopPair.isoOfSubsetRange _).trans (TopPair.ofSubsetIso
    swappedConeBorelTrivialization swappedConeBorelTrivialization_mem)

theorem restrictedConePairIso_mk (e : universalGSpace C2) (s : TopComb.Examples.Sphere 7)
    (c : OrdinaryCone p b) :
    TopPair.Hom.fst (restrictedConePairIso (p := p) (b := b)).hom (borelMk C2 e (s,c)) =
      (untwistCone s c,borelMk C2 e s) := by
  exact (fst_isoOfSubsetRange_trans_ofSubsetIso_apply _ _ _ _).trans
    (swappedConeBorelTrivialization_mk e s c)

/-- The map of cones induced by the precomposition step `nextEquiv`. -/
def ordinaryConeMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    (TopCat.of (OrdinaryCone p (iterateCircle u j))) ⟶
      (TopCat.of (OrdinaryCone p (iterateCircle u (j+1)))) :=
  TopCat.ofHom (coneMap (nextEquiv p u hu 128 j)).toContinuousMap

/-- The map of product cone pairs induced by the precomposition step. -/
def productConeMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    productConePair p (iterateCircle u j) ⟶ productConePair p (iterateCircle u (j+1)) :=
  TopPair.ofSubsetMap (TopCat.ofHom
      ((ordinaryConeMap u hu j).hom.prodMap (ContinuousMap.id ParameterBorel)))
    fun _ h => h

/-- The actual product isomorphism conjugates restricted precomposition
to ordinary cone precomposition times the identity on the base. -/
theorem restrictedConePairIso_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    restrictedPairMap (TopComb.Examples.Sphere 7) (nextEquiv p u hu 128 j) ≫
        (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom =
      (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom ≫ productConeMap u hu j := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  change TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom
      (borelMap (restrictedEquiv (TopComb.Examples.Sphere 7) (nextEquiv p u hu 128 j))
          (borelMk C2 e (s,c))) =
    TopPair.Hom.fst (productConeMap u hu j)
      (TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u j)).hom
          (borelMk C2 e (s,c)))
  rw [borelMap_mk]
  change TopPair.Hom.fst (restrictedConePairIso (p := p) (b := iterateCircle u (j+1))).hom
      (borelMk C2 e (s,coneMap (nextEquiv p u hu 128 j) c)) = _
  rw [restrictedConePairIso_mk,restrictedConePairIso_mk,untwistCone_natural]
  refine Eq.symm ?_
  exact fst_ofSubsetMap_apply _ _ _

/-- The map of ordinary cone pairs induced by the precomposition step. -/
def ordinaryPairMap (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u j)))
        (OrdinaryBase p (iterateCircle u j)) ⟶
      TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u (j+1))))
        (OrdinaryBase p (iterateCircle u (j+1))) :=
  TopPair.ofSubsetMap (ordinaryConeMap u hu j) (fun _ h => h)

/-- Künneth transfer to the actual restricted Borel cohomology via the
natural octonionic product isomorphism. The only input is the
ordinary double-loop-induced relative cohomology vanishing. -/
theorem restrictedPull_zero_of_ordinaryConePull_zero_at (u : C(FixedCircle,FixedCircle))
    (hu : u p=p) (j n : ℕ)
    (hz : ∀ i ≤ n, ∀ (a :
        (TopPair.ofSubset (X := TopCat.of (OrdinaryCone p (iterateCircle u (j+1))))
      (OrdinaryBase p (iterateCircle u (j+1)))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i),
      TopPair.singularCohomologyMap (ordinaryPairMap u hu j) i a=0) :
    ∀ (z : RestrictedRel (TopComb.Examples.Sphere 7) (Pj p u 128 (j+1)) n),
      restrictedPull (TopComb.Examples.Sphere 7) (nextEquiv p u hu 128 j) n z=0 := by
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

end TopComb.Hedetniemi.Height.Oct
