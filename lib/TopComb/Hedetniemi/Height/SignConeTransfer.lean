module

public import TopComb.Hedetniemi.Height.SignTrivialization
public import TopComb.Hedetniemi.Height.ConeTrivialization
public import TopComb.Hedetniemi.Height.BoundedKunneth

/-!
# Untwisting the cone pair over a sphere of sign lines

An odd family of orthogonal `k × k` matrices over `S^d` identifies the restricted Borel cone pair of
the nullhomotopy family over `S^d` with the product of the ordinary cone pair and `ℝP^d`, naturally
in the precomposition maps (`restrictedConePairIso`). Vanishing of the ordinary relative cone
cohomology in a range therefore gives vanishing of the restriction maps
(`restrictedPull_zero_of_ordinaryConePull_zero_at`).
-/

@[expose] public section

noncomputable section
open Set Topology Metric
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped unitInterval
namespace TopComb.Hedetniemi.Height.SignLines
open TopComb.BorelDimension (Cone coneBase coneMap)
open TopComb.Volovikov.Periodicity (Fp)
variable {k d : ℕ} (F : OrthogonalFamily k d) {p : FixedCircle}
  {b : C(FixedCircle,FixedCircle)}

/-- The map of cones induced by `twistNull` over a point of the parameter sphere. -/
def twistCone (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    TopComb.BorelDimension.Cone (NullSpace p b k) :=
  MilnorJoinPair.map (twistNull F z) id c

/-- The map of cones induced by `untwistNull` over a point of the parameter sphere. -/
def untwistCone (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    TopComb.BorelDimension.Cone (NullSpace p b k) :=
  MilnorJoinPair.map (untwistNull F z) id c

theorem twistCone_continuous :
    Continuous (fun q : TopComb.Examples.Sphere d × TopComb.BorelDimension.Cone (NullSpace p b k) =>
      twistCone F q.1 q.2) :=
  param_join_continuous _ (twistNull_continuous F)

theorem untwistCone_continuous :
    Continuous (fun q : TopComb.Examples.Sphere d × TopComb.BorelDimension.Cone (NullSpace p b k) =>
      untwistCone F q.1 q.2) :=
  param_join_continuous _ (untwistNull_continuous F)

@[simp] theorem untwistCone_twistCone (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    untwistCone F z (twistCone F z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwistNull_twistNull F z (c.fst h)

@[simp] theorem twistCone_untwistCone (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    twistCone F z (untwistCone F z c)=c := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact twistNull_untwistNull F z (c.fst h)

theorem untwistCone_base_iff (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    untwistCone F z c ∈ coneBase C2 (NullSpace p b k) ↔ c ∈ coneBase C2 (NullSpace p b k) :=
  Iff.rfl

/-- Equivariance over the sphere. The cone factor in the target carries the
trivial action. -/
theorem untwistCone_smul (g : C2) (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    untwistCone F (g • z) (g • c) = untwistCone F z c := by
  by_cases hg : g=1
  · simp [hg]
  have hunit : ∀ g : C2, g≠1 → TopComb.FadellHusseini.toUnits g = -1 := by decide
  rw [TopComb.FadellHusseini.smul_sphere,hunit g hg,TauCeti.Sphere.neg_one_smul]
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  change untwistNull F (-z) (g • c.fst h) = untwistNull F z (c.fst h)
  rw [nullSpace_smul,ite_eq_right hg,untwistNull_neg_flip F]

/-- The homeomorphism `(z, c) ↦ (z, untwistCone F z c)` of the product of the parameter sphere with
the cone. -/
def coneFamilyTrivialization :
    TopComb.Examples.Sphere d × TopComb.BorelDimension.Cone (NullSpace p b k) ≃ₜ
      TopComb.Examples.Sphere d × TopComb.BorelDimension.Cone (NullSpace p b k) where
  toFun q := (q.1,untwistCone F q.1 q.2)
  invFun q := (q.1,twistCone F q.1 q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk (untwistCone_continuous F)
  continuous_invFun := continuous_fst.prodMk (twistCone_continuous F)

theorem coneFamilyTrivialization_conjugates (g : C2) (z : TopComb.Examples.Sphere d)
    (c : TopComb.BorelDimension.Cone (NullSpace p b k)) :
    coneFamilyTrivialization F (g • z,g • c) =
      (g • z,(coneFamilyTrivialization F (z,c)).2) :=
  Prod.ext rfl (untwistCone_smul F g z c)

theorem untwistCone_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ)
    (z : TopComb.Examples.Sphere d) (c : TopComb.BorelDimension.Cone (Pj p u k j)) :
    untwistCone F z (coneMap (nextEquiv p u hu k j) c) =
      coneMap (nextEquiv p u hu k j) (untwistCone F z c) := by
  refine MilnorJoinPair.ext' rfl (fun h _ => ?_) (fun _ _ => rfl)
  exact untwist_precompose F u hu z (c.fst h)

/-- The fiberwise untwisting of the cone of the nullhomotopy family over the parameter
sphere. -/
def coneFiberUntwisting : FiberUntwisting (G := C2) (S := TopComb.Examples.Sphere d)
    (X := TopComb.BorelDimension.Cone (NullSpace p b k)) where
  untwist q := untwistCone F q.1 q.2
  twist q := twistCone F q.1 q.2
  continuous_untwist := untwistCone_continuous F
  continuous_twist := twistCone_continuous F
  left_inv := untwistCone_twistCone F
  right_inv := twistCone_untwistCone F
  invariant := untwistCone_smul F

/-- Over the restricted sphere, the Borel cone is homeomorphic to the
product of its base Borel sphere and the ordinary cone. -/
def coneBorelTrivialization :
    borelSpace C2 (TopComb.Examples.Sphere d × TopComb.BorelDimension.Cone (NullSpace p b k)) ≃ₜ
      borelSpace C2 (TopComb.Examples.Sphere d) × TopComb.BorelDimension.Cone (NullSpace p b k) :=
  (coneFiberUntwisting F).borelHomeomorph

open CategoryTheory TopCat

/-- The Borel construction of the sphere `S^d`. -/
abbrev ParameterBorel (d : ℕ) := borelSpace C2 (TopComb.Examples.Sphere d)
/-- The cone of the nullhomotopy family in sign dimension `k`. -/
abbrev OrdinaryCone (k : ℕ) (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) :=
  TopComb.BorelDimension.Cone (NullSpace p b k)
/-- The base of the cone of the nullhomotopy family. -/
abbrev OrdinaryBase (k : ℕ) (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) :
    Set (OrdinaryCone k p b) :=
  coneBase C2 (NullSpace p b k)

/-- The pair given by the product of the cone with the Borel construction of `S^d`, and the product
of the cone base with it. -/
abbrev productConePair (k d : ℕ) (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OrdinaryCone k p b × ParameterBorel d))
    (Prod.fst ⁻¹' OrdinaryBase k p b)

/-- The homeomorphism of the Borel construction of `S^d × cone` with the product of the cone and the
Borel construction of `S^d`. -/
def swappedConeBorelTrivialization :
    borelSpace C2 (TopComb.Examples.Sphere d × OrdinaryCone k p b) ≃ₜ OrdinaryCone k p b ×
        ParameterBorel d :=
  (coneBorelTrivialization F).trans (Homeomorph.prodComm _ _)

theorem swappedConeBorelTrivialization_mk (e : universalGSpace C2)
    (s : TopComb.Examples.Sphere d) (c : OrdinaryCone k p b) :
    swappedConeBorelTrivialization F (borelMk C2 e (s,c)) =
      (untwistCone F s c,borelMk C2 e s) := by
  change Prod.swap ((coneFiberUntwisting F).forward (borelMk C2 e (s,c))) = _
  rw [FiberUntwisting.forward_mk]
  rfl

theorem swappedConeBorelTrivialization_mem
    (z : borelSpace C2 (TopComb.Examples.Sphere d × OrdinaryCone k p b)) :
    z ∈ Set.range (restrictPair (TopComb.Examples.Sphere d) (NullSpace p b k)).map ↔
        swappedConeBorelTrivialization F z ∈
            (Prod.fst ⁻¹' OrdinaryBase k p b : Set (OrdinaryCone k p b × ParameterBorel d)) := by
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  rw [swappedConeBorelTrivialization_mk F]
  change borelMk C2 e (s,c) ∈ Set.range (borelMap
    (Volovikov.subMulActionIncl (restrictSub (TopComb.Examples.Sphere d) (NullSpace p b k)))) ↔
      untwistCone F s c ∈ OrdinaryBase k p b
  rw [borelMk_mem_range_subMulActionIncl_iff]
  exact (untwistCone_base_iff F s c).symm

/-- Isomorphism of the restricted Borel pair with a product pair,
carrying the cone-base subspace and not just the ambient spaces. -/
def restrictedConePairIso :
    restrictPair (TopComb.Examples.Sphere d) (NullSpace p b k) ≅ productConePair k d p b :=
  (TopPair.isoOfSubsetRange _).trans (TopPair.ofSubsetIso
    (swappedConeBorelTrivialization F) (swappedConeBorelTrivialization_mem F))

theorem restrictedConePairIso_mk (e : universalGSpace C2) (s : TopComb.Examples.Sphere d)
    (c : OrdinaryCone k p b) :
    TopPair.Hom.fst (restrictedConePairIso F (p := p) (b := b)).hom (borelMk C2 e (s,c)) =
      (untwistCone F s c,borelMk C2 e s) := by
  exact (fst_isoOfSubsetRange_trans_ofSubsetIso_apply _ _ _ _).trans
    (swappedConeBorelTrivialization_mk F e s c)

/-- The map of cones induced by the precomposition step `nextEquiv`. -/
def ordinaryConeMap (k : ℕ) (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    (TopCat.of (OrdinaryCone k p (iterateCircle u j))) ⟶
      (TopCat.of (OrdinaryCone k p (iterateCircle u (j+1)))) :=
  TopCat.ofHom (coneMap (nextEquiv p u hu k j)).toContinuousMap

/-- The map of product cone pairs induced by the precomposition step. -/
def productConeMap (k d : ℕ) (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    productConePair k d p (iterateCircle u j) ⟶ productConePair k d p (iterateCircle u (j+1)) :=
  TopPair.ofSubsetMap (TopCat.ofHom
      ((ordinaryConeMap k u hu j).hom.prodMap (ContinuousMap.id (ParameterBorel d))))
    fun _ h => h

/-- The product isomorphism conjugates restricted precomposition
to ordinary cone precomposition times the identity on the base. -/
theorem restrictedConePairIso_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    restrictedPairMap (TopComb.Examples.Sphere d) (nextEquiv p u hu k j) ≫
        (restrictedConePairIso F (p := p) (b := iterateCircle u (j+1))).hom =
      (restrictedConePairIso F (p := p) (b := iterateCircle u j)).hom ≫
        productConeMap k d u hu j := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,⟨s,c⟩⟩,rfl⟩ := borelMk_surjective z
  change TopPair.Hom.fst (restrictedConePairIso F (p := p) (b := iterateCircle u (j+1))).hom
      (borelMap (restrictedEquiv (TopComb.Examples.Sphere d) (nextEquiv p u hu k j))
          (borelMk C2 e (s,c))) =
    TopPair.Hom.fst (productConeMap k d u hu j)
      (TopPair.Hom.fst (restrictedConePairIso F (p := p) (b := iterateCircle u j)).hom
          (borelMk C2 e (s,c)))
  rw [borelMap_mk]
  change TopPair.Hom.fst (restrictedConePairIso F (p := p) (b := iterateCircle u (j+1))).hom
      (borelMk C2 e (s,coneMap (nextEquiv p u hu k j) c)) = _
  rw [restrictedConePairIso_mk F,restrictedConePairIso_mk F,untwistCone_natural F]
  refine Eq.symm ?_
  exact fst_ofSubsetMap_apply _ _ _

/-- The map of ordinary cone pairs induced by the precomposition step. -/
def ordinaryPairMap (k : ℕ) (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    TopPair.ofSubset (X := TopCat.of (OrdinaryCone k p (iterateCircle u j)))
        (OrdinaryBase k p (iterateCircle u j)) ⟶
      TopPair.ofSubset (X := TopCat.of (OrdinaryCone k p (iterateCircle u (j+1))))
        (OrdinaryBase k p (iterateCircle u (j+1))) :=
  TopPair.ofSubsetMap (ordinaryConeMap k u hu j) (fun _ h => h)

include F in
/-- If precomposition is zero on the relative cohomology of the ordinary cone pairs in degrees at
most `n`, then it is zero on the relative cohomology of degree `n` of the cone pairs restricted to
`S^d`. This is the Künneth step in the proof of Lemma 7 of *Counterexamples to the topological
Hedetniemi conjecture*. -/
theorem restrictedPull_zero_of_ordinaryConePull_zero_at (u : C(FixedCircle,FixedCircle))
    (hu : u p=p) (j n : ℕ)
    (hz : ∀ i ≤ n, ∀ (a :
        (TopPair.ofSubset (X := TopCat.of (OrdinaryCone k p (iterateCircle u (j+1))))
      (OrdinaryBase k p (iterateCircle u (j+1)))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i),
      TopPair.singularCohomologyMap (ordinaryPairMap k u hu j) i a=0) :
    ∀ (z : RestrictedRel (TopComb.Examples.Sphere d) (Pj p u k (j+1)) n),
      restrictedPull (TopComb.Examples.Sphere d) (nextEquiv p u hu k j) n z=0 := by
  intro z
  let iso := restrictedConePairIso F (p := p) (b := iterateCircle u (j+1))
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
    (restrictedConePairIso_natural F u hu j)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at he
  have hp : TopPair.singularCohomologyMap (productConeMap k d u hu j) n z'=0 :=
    product_relative_cohomology_zero_at (Z := ParameterBorel d) (ordinaryConeMap k u hu j).hom
      (fun _ h => h) n hz z'
  refine (ConcreteCategory.congr_hom he z').trans ?_
  change TopPair.singularCohomologyMap (restrictedConePairIso F (p := p)
      (b := iterateCircle u j)).hom n
          (TopPair.singularCohomologyMap (productConeMap k d u hu j) n z') = 0
  rw [hp]
  exact map_zero (TopPair.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (restrictedConePairIso F (p := p) (b := iterateCircle u j)).hom n).hom

end TopComb.Hedetniemi.Height.SignLines
