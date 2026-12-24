module

public import TopComb.EquivariantHomotopy.PicardRealization.ConeBoundary
public import TopComb.EquivariantHomotopy.PicardRealization.HomologySpheres
public import TopComb.EquivariantHomotopy.PicardRealization.WedgeComplex

/-!
# The homology theory of the fixed point sets

For a pointed `G`-space `X` and a subgroup `H` the reduced groups of the theory
`integralFixedPointHomology H` are, in positive degrees, the integral homology groups of `X^H`
(`TopComb.PointedGSpace.fixedEquiv`), naturally in `X`. For the sphere `S^V` with `dim V^H ≥ 2`
these groups are infinite cyclic in the degree `dim V^H` and zero in the other degrees, and a
pointed self-map `f` acts as the multiplication by its degree `deg f^H`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory OnePoint Module AlgebraicTopology

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The homology theory `(X, A) ↦ H_*(X^H, A^H; ℤ)`. -/
abbrev fixTheory (H : Subgroup G) : GHomologyTheory.{0} G := integralFixedPointHomology H

variable (H : Subgroup G) {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The map `f^H : X^H → Y^H` of a pointed `G`-map. -/
abbrev fixMap (f : X ⟶ Y) : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y) :=
  FixedPointHomology.fixedMap H (map f).1

instance contractibleSpace_fixedPair_snd :
    ContractibleSpace (FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)).snd :=
  have : Unique (FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)).snd :=
    { default := ⟨⟨X.pt, fun k ↦ X.smul_pt k⟩, rfl⟩
      uniq := fun x ↦ Subtype.ext (Subtype.ext x.2) }
  inferInstance

variable (X) in
/-- The change of the coefficient category for the homology of `X^H`. -/
def coeffEquiv (q : ℕ) : HZ (q + 1) (MulAction.fixedPoints H X) ≃+
    ((singularHomologyFunctor AddCommGrpCat.{0} (q + 1)).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of (MulAction.fixedPoints H X)) :=
  (((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).singularHomologyFunctorObjCompIso
      (ModuleCat.of ℤ ℤ) (q + 1)).app
        (TopCat.of (MulAction.fixedPoints H X))).addCommGroupIsoToAddEquiv

variable (X) in
/-- The homomorphism `H_{q+1}(X^H; ℤ) → H_{q+1}(X^H, {x₀}; ℤ)`. -/
def relHom (q : ℕ) : ((singularHomologyFunctor AddCommGrpCat.{0} (q + 1)).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of (MulAction.fixedPoints H X)) →+
    red (fixTheory H) ((q + 1 : ℕ) : ℤ) X :=
  ((FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ
    (AddCommGrpCat.of ℤ) (q + 1)).hom

theorem bijective_relHom (q : ℕ) : Bijective (relHom H X q) :=
  @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ _
    (TopPair.isIso_singularHomologyπ_of_contractibleSpace
      (FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)) (AddCommGrpCat.of ℤ) q)

variable (X) in
/-- **The integral homology of `X^H`** in positive degrees is the reduced group of the theory. -/
def fixedEquiv (q : ℕ) :
    HZ (q + 1) (MulAction.fixedPoints H X) ≃+ red (fixTheory H) ((q + 1 : ℕ) : ℤ) X :=
  (coeffEquiv H X q).trans (AddEquiv.ofBijective (relHom H X q) (bijective_relHom H q))

/-- The isomorphism of the homology of `X^H` with the group of the theory is natural. -/
theorem fixedEquiv_map (f : X ⟶ Y) (q : ℕ) (x : HZ (q + 1) (MulAction.fixedPoints H X)) :
    fixedEquiv H Y q ((fixMap H f).singularHomologyMap ℤ (q + 1) x) =
      redMap (fixTheory H) ((q + 1 : ℕ) : ℤ) f (fixedEquiv H X q x) := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  have h1 := ConcreteCategory.congr_hom ((F.singularHomologyFunctorObjCompIso (ModuleCat.of ℤ ℤ)
    (q + 1)).hom.naturality (TopCat.ofHom (fixMap H f))) x
  have h1' : coeffEquiv H Y q ((fixMap H f).singularHomologyMap ℤ (q + 1) x) =
      ((singularHomologyFunctor AddCommGrpCat.{0} (q + 1)).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (fixMap H f)) (coeffEquiv H X q x) := h1
  have h2 := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
    (FixedPointHomology.fixedPairMap H (pointPairMap f)) (AddCommGrpCat.of ℤ) (q + 1))
      (coeffEquiv H X q x)
  exact (congrArg (relHom H Y q) h1').trans h2

theorem subsingleton_red_neg (q : ℤ) (hq : q < 0) (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    Subsingleton (red (fixTheory H) q X) := by
  obtain n | n := q
  · exact absurd hq (by simp)
  · exact inferInstanceAs (Subsingleton PUnit)

theorem subsingleton_red_zero [PathConnectedSpace (MulAction.fixedPoints H X)] :
    Subsingleton (red (fixTheory H) 0 X) := by
  have : PathConnectedSpace
      (FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)).fst := ‹_›
  have : Nonempty (FixedPointHomology.fixedPair H (⟨X, ptSub X⟩ : GTopPair G)).snd :=
    ⟨⟨⟨X.pt, fun k ↦ X.smul_pt k⟩, rfl⟩⟩
  exact subsingleton_of_isZero_addCommGrpCat (TopPair.isZero_singularHomology_zero _ _)

/-! ### Homology spheres -/

variable (X) in
/-- The fixed point set `X^H` has the reduced homology of the sphere of dimension `n`. -/
structure IsFixedSphere (n : ℕ) : Prop where
  exists_generator : ∃ x : red (fixTheory H) (n : ℤ) X, IsCyclicGenerator x
  subsingleton : ∀ q : ℤ, q ≠ n → Subsingleton (red (fixTheory H) q X)

/-- The isomorphism of homology groups induced by a homeomorphism. -/
def homeoHZ {U W : Type} [TopologicalSpace U] [TopologicalSpace W] (e : U ≃ₜ W) (q : ℕ) :
    HZ q U ≃+ HZ q W :=
  AddEquiv.ofBijective (e.toHomotopyEquiv.toFun.singularHomologyMap ℤ q).toAddMonoidHom
    (e.toHomotopyEquiv.bijective_singularHomologyMap ℤ q)

theorem subsingleton_HZ_sph {m q : ℕ} (hq : q + 1 ≠ m + 2) : Subsingleton (HZ (q + 1) (Sph m)) := by
  have h2 : IsZero ((intHomology (q + 1)).obj (TopCat.of (Sph m))) := by
    refine (isZero_singularHomologyFunctor_topCatSphere_of_ne.{0} (ModuleCat.of ℤ ℤ)
      (n := m + 2) (q := q) hq).of_iso ?_
    exact (intHomology (q + 1)).mapIso (TopCat.isoOfHomeo Homeomorph.ulift).symm
  exact ModuleCat.subsingleton_of_isZero h2

theorem isFixedSphere_of_homeomorph {m : ℕ} (e : MulAction.fixedPoints H X ≃ₜ Sph m) :
    IsFixedSphere H X (m + 2) := by
  refine ⟨⟨_, ((isCyclicGenerator_sphGen m).map (homeoHZ e (m + 2)).symm).map
    (fixedEquiv H X (m + 1))⟩, ?_⟩
  rintro ((_ | q) | q) hq
  · have : SimplyConnectedSpace (Sph m) :=
      simplyConnectedSpace_sphere_euclideanSpace (n := m + 2) (by omega)
    have : PathConnectedSpace (MulAction.fixedPoints H X) :=
      e.symm.surjective.pathConnectedSpace e.symm.continuous
    exact subsingleton_red_zero H
  · have h3 : Subsingleton (HZ (q + 1) (Sph m)) :=
      subsingleton_HZ_sph fun h ↦ hq (congrArg Int.ofNat h)
    have h4 : Subsingleton (HZ (q + 1) (MulAction.fixedPoints H X)) :=
      (homeoHZ e (q + 1)).injective.subsingleton
    exact (fixedEquiv H X q).symm.injective.subsingleton
  · exact subsingleton_red_neg H _ (Int.negSucc_lt_zero q) _

/-! ### Spheres of representations -/

section Representation

variable [DiscreteTopology G] [Finite G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousConstSMul G V]

/-- The fixed point set of `S^V` as a sphere. -/
def fixedSphHomeomorph {m : ℕ} (h : finrank ℝ (repFixed V H) = m + 2) :
    MulAction.fixedPoints H (OnePoint V) ≃ₜ Sph m :=
  (onePointFixedHomeomorph H).symm.trans (onePointSphereHomeomorph h)

theorem isFixedSphere_repSphere (h : 2 ≤ finrank ℝ (repFixed V H)) :
    IsFixedSphere H (repSphere G V) (finrank ℝ (repFixed V H)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
  rw [hm]
  exact isFixedSphere_of_homeomorph H (fixedSphHomeomorph H hm)

/-- **A pointed self-map `f` of `S^V`** acts on the reduced homology of `(S^V)^H` as the
multiplication by the degree `deg f^H`. -/
theorem redMap_sphereSelfMap (h : 2 ≤ finrank ℝ (repFixed V H)) {n : ℕ}
    (hn : finrank ℝ (repFixed V H) = n) (f : repSphere G V ⟶ repSphere G V)
    (x : red (fixTheory H) (n : ℤ) (repSphere G V)) :
    redMap (fixTheory H) (n : ℤ) f x =
      sphereFixedDegree (V := V) (show SphereSelfMap G V from map f) H • x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hn ▸ h)
  obtain ⟨y, rfl⟩ := (fixedEquiv H (repSphere G V) (m + 1)).surjective x
  refine (fixedEquiv_map H f (m + 1) y).symm.trans (Eq.trans ?_ (map_zsmul _ _ _))
  have h1 : sphereFixedDegree (V := V) (show SphereSelfMap G V from map f) H =
      selfMapDegree (m + 2) (fixMap H f) :=
    congrArg (fun k ↦ selfMapDegree k (fixMap H f)) hn
  rw [h1]
  exact congrArg (fixedEquiv H (repSphere G V) (m + 1))
    (singularHomologyMap_eq_selfMapDegree_smul (fixedSphHomeomorph H hn) (fixMap H f) y)

end Representation

end TopComb.PointedGSpace
