module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.GradedCommutativity
public import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange
public import TopComb.EquivariantHomotopy.LocalizationFamilies.CofinalExistence
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Units of the stable cohomotopy ring from real isomorphisms

Let `G` be a finite group and let `K` be the kernel of the homomorphism `R(G) × ℤ → RO(G)` which
forgets the complex structure and maps `1 ∈ ℤ` to the trivial representation. An element of `K` is
the degree of a pair `(V ⊕ ℝᵐ, W ⊕ ℝⁿ)` of isomorphic real representations, and a real isomorphism
gives a unit of this degree in the ring `ω` of the stable cohomotopy of a point. The integral parts
of the elements of `K` are even, so that these units are central. Since `K` is a free abelian group,
the units can be chosen as the values of a homomorphism `K → ωˣ`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 145).

* `exists_realIso_of_degree`: the real isomorphism.
* `CohomotopyRing.exists_unit_of_gradingToReal`: the unit of an element of `K`.
* `CohomotopyRing.exists_unitHom`: the homomorphism `K → ωˣ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint Module

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-! ### Real isomorphisms -/

/-- For a finite group, real representations with the same class in `RO(G)` are isomorphic. -/
theorem exists_iso_of_realClass_eq [Finite G] {V W : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (h : realClass (G := G) V = realClass W) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ (g : G) v, e (g • v) = g • e v := by
  have h1 : (FDRep.of (Representation.ofDistribMulAction ℝ G V)).character =
      (FDRep.of (Representation.ofDistribMulAction ℝ G W)).character := by
    have h2 := congrArg (repRingCharacter ℝ G) h
    rwa [realClass, realClass, repRingCharacter_of, repRingCharacter_of] at h2
  obtain ⟨i⟩ := FDRep.nonempty_iso_of_character_eq _ _ h1
  refine ⟨FDRep.isoToLinearEquiv i, fun g u ↦ ?_⟩
  have h3 := LinearMap.congr_fun (FDRep.Iso.conj_ρ i g) (FDRep.isoToLinearEquiv i u)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h3
  exact h3.symm

/-- The class of `V ⊕ ℝⁿ` in `RO(G)` is the image of the degree `(V, n)`. -/
theorem gradingToReal_degree [Finite G] (A : GradedRep G) :
    gradingToReal G A.degree = realClass (G := G) A.Space := by
  have h1 : A.degree = (A.rep.repClass, 0) + (0, (A.n : ℤ)) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [h1, map_add, gradingToReal_repClass, gradingToReal_int]
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, realClass, realClass, realClass,
    repRingCharacter_of, repRingCharacter_of, repRingCharacter_of]
  have h2 : ∀ n, (FDRep.of (Representation.ofDistribMulAction ℝ G (TrivialRep G n))).character g =
      n := fun n ↦ (LinearMap.trace_id ℝ (TrivialRep G n)).trans
        (congrArg Nat.cast (finrank_trivialRep n))
  have h3 : (FDRep.of (Representation.ofDistribMulAction ℝ G A.Space)).character g =
      (FDRep.of (Representation.ofDistribMulAction ℝ G A.rep)).character g +
        (FDRep.of (Representation.ofDistribMulAction ℝ G (TrivialRep G A.n))).character g :=
    (congrArg (LinearMap.trace ℝ A.Space) (LinearMap.ext fun _ ↦ rfl)).trans
      (LinearMap.trace_prodMap' (Representation.ofDistribMulAction ℝ G A.rep g)
        (Representation.ofDistribMulAction ℝ G (TrivialRep G A.n) g))
  rw [h3, h2, h2, Nat.cast_one, zsmul_one, Int.cast_natCast]

/-- **The real isomorphism** of an element of the kernel of `R(G) × ℤ → RO(G)`. -/
theorem exists_realIso_of_degree [Finite G] {P : DegreePair G}
    (h : gradingToReal G P.degree = 0) :
    ∃ e : P.1.Space ≃ₗ[ℝ] P.2.Space, ∀ (g : G) v, e (g • v) = g • e v := by
  refine exists_iso_of_realClass_eq ?_
  rwa [DegreePair.degree, map_sub, gradingToReal_degree, gradingToReal_degree, sub_eq_zero] at h

/-- The integral part of an element of the kernel is even. -/
theorem sign_eq_one_of_gradingToReal [Finite G] {P : DegreePair G}
    (h : gradingToReal G P.degree = 0) : P.sign = 1 := by
  have h1 : ∀ A : GradedRep G, gradingToInt G A.degree = 2 * finrank ℂ A.rep + A.n := fun A ↦ by
    have h2 : A.degree = (A.rep.repClass, 0) + (0, (A.n : ℤ)) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [h2, map_add, gradingToInt_repClass, gradingToInt_int]
  have h2 : gradingToInt G P.degree = 0 := by
    rw [← realDimension_gradingToReal, h, map_zero]
  rw [DegreePair.degree, map_sub, h1, h1] at h2
  have h3 : P.degree.2 = 2 * ((finrank ℂ P.2.rep : ℤ) - finrank ℂ P.1.rep) := by
    change (P.1.n : ℤ) - P.2.n = _
    linarith
  rw [DegreePair.sign, h3, Int.negOnePow_two_mul, Units.val_one]

/-! ### The units -/

/-- The map of spheres of an equivariant linear isomorphism. -/
def isoSphereMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction G W] (e : V ≃ₗ[ℝ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    PointedEquivariantMap G (OnePoint V) (OnePoint W) ∞ ∞ :=
  ⟨⟨⟨OnePoint.map e, (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
    fun g x ↦ by
      cases x with
      | infty => rfl
      | coe x => exact congrArg OnePoint.some (he g x)⟩, rfl⟩

theorem isoSphereMap_symm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction G W] (e : V ≃ₗ[ℝ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) (he' : ∀ (g : G) v, e.symm (g • v) = g • e.symm v)
    (x : OnePoint V) : (isoSphereMap e.symm he').1 ((isoSphereMap e he).1 x) = x := by
  cases x with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (e.symm_apply_apply x)

namespace CohomotopyRing

variable [Finite G]

/-- The element of the ring of an equivariant isomorphism `V ⊕ ℝᵐ ≅ W ⊕ ℝⁿ` of real
representations. -/
def ofRealIso {A B : GradedRep G} (e : A.Space ≃ₗ[ℝ] B.Space)
    (he : ∀ (g : G) v, e (g • v) = g • e v) : CohomotopyRing G :=
  ofPair (A, B) (StableClasses.classOfMap _ _ (smashLeft onePoint_smul_infty onePoint_smul_infty
    (ZeroSphere.fix.{u} G) (isoSphereMap e he)))

theorem ofRealIso_symm_mul {A B : GradedRep G} (e : A.Space ≃ₗ[ℝ] B.Space)
    (he : ∀ (g : G) v, e (g • v) = g • e v) (he' : ∀ (g : G) v, e.symm (g • v) = g • e.symm v) :
    ofRealIso e.symm he' * ofRealIso e he = 1 := by
  refine (ofPair_mul _ _).trans (Eq.trans (congrArg (ofPair (A, A)) ?_) (one_eq A).symm)
  refine ((StableClasses.classOfMap_compose _ _).trans
    (StableClasses.map_classOfMap _ _ _ _ _)).trans ?_
  refine congrArg (StableClasses.classOfMap _ _) (Smash.map_ext fun x y ↦ ?_)
  exact congrArg (fun z : OnePoint A.Space ↦
    (Smash.mk z y : RepSuspension G A.Space (ZeroSphere.fix.{u} G)))
      (isoSphereMap_symm_apply e he he' x)

/-- The even homogeneous units of a degree `k ∈ R(G) × ℤ`: the element is homogeneous of the degree
`k`, its inverse is homogeneous of the degree `-k`, and both are invariant under the involution
`sign`. -/
structure IsEvenUnit (k : repRing ℂ G × ℤ) (u : (CohomotopyRing G)ˣ) : Prop where
  exists_eq : ∃ z, (u : CohomotopyRing G) = ofDegree k z
  exists_inv_eq : ∃ z, ((u⁻¹ : (CohomotopyRing G)ˣ) : CohomotopyRing G) = ofDegree (-k) z
  sign_eq : sign (u : CohomotopyRing G) = u
  sign_inv_eq : sign ((u⁻¹ : (CohomotopyRing G)ˣ) : CohomotopyRing G) =
    ((u⁻¹ : (CohomotopyRing G)ˣ) : CohomotopyRing G)

namespace IsEvenUnit

variable {k l : repRing ℂ G × ℤ} {u v : (CohomotopyRing G)ˣ}

theorem one : IsEvenUnit (0 : repRing ℂ G × ℤ) 1 where
  exists_eq := one_eq_ofDegree
  exists_inv_eq := by
    rw [inv_one, neg_zero]
    exact one_eq_ofDegree
  sign_eq := map_one _
  sign_inv_eq := by
    rw [inv_one]
    exact map_one _

theorem mul (hu : IsEvenUnit k u) (hv : IsEvenUnit l v) : IsEvenUnit (k + l) (u * v) where
  exists_eq := by
    obtain ⟨z, hz⟩ := hu.exists_eq
    obtain ⟨w, hw⟩ := hv.exists_eq
    obtain ⟨y, hy⟩ := ofDegree_mul _ _ z w
    exact ⟨y, (congrArg₂ (· * ·) hz hw).trans hy⟩
  exists_inv_eq := by
    obtain ⟨z, hz⟩ := hu.exists_inv_eq
    obtain ⟨w, hw⟩ := hv.exists_inv_eq
    obtain ⟨y, hy⟩ := ofDegree_mul _ _ w z
    rw [mul_inv_rev, neg_add_rev]
    exact ⟨y, (congrArg₂ (· * ·) hw hz).trans hy⟩
  sign_eq := (map_mul _ _ _).trans (congrArg₂ (· * ·) hu.sign_eq hv.sign_eq)
  sign_inv_eq := by
    rw [mul_inv_rev]
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) hv.sign_inv_eq hu.sign_inv_eq)

theorem inv (hu : IsEvenUnit k u) : IsEvenUnit (-k) u⁻¹ where
  exists_eq := hu.exists_inv_eq
  exists_inv_eq := by
    rw [inv_inv, neg_neg]
    exact hu.exists_eq
  sign_eq := hu.sign_inv_eq
  sign_inv_eq := by
    rw [inv_inv]
    exact hu.sign_eq

end IsEvenUnit

/-- **The unit of an element of the kernel** of `R(G) × ℤ → RO(G)`: it is homogeneous, its inverse
is homogeneous of the opposite degree, and both are even. -/
theorem exists_unit_of_gradingToReal (k : repRing ℂ G × ℤ) (hk : gradingToReal G k = 0) :
    ∃ u : (CohomotopyRing G)ˣ, IsEvenUnit k u := by
  have h1 : gradingToReal G (pairOf k).degree = 0 := by rwa [degree_pairOf]
  obtain ⟨e, he⟩ := exists_realIso_of_degree h1
  have he' : ∀ (g : G) v, e.symm (g • v) = g • e.symm v := fun g v ↦ e.injective (by
    rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have h2 : DegreePair.degree ((pairOf k).2, (pairOf k).1) = -k := by
    rw [degree_mk, ← neg_sub, ← degree_mk]
    exact congrArg Neg.neg (degree_pairOf k)
  have h3 : gradingToReal G (DegreePair.degree ((pairOf k).2, (pairOf k).1)) = 0 := by
    rw [h2, map_neg, hk, neg_zero]
  refine ⟨⟨ofRealIso e he, ofRealIso e.symm he', ofRealIso_symm_mul e.symm he' he,
    ofRealIso_symm_mul e he he'⟩, ⟨_, ofPair_pairOf k _⟩,
      ⟨_, (ofPair_transition (h2.trans (degree_pairOf _).symm) _).symm.trans (ofPair_pairOf _ _)⟩,
        ?_, ?_⟩
  · refine (sign_ofPair _ _).trans ?_
    rw [sign_eq_one_of_gradingToReal h1, one_smul]
    rfl
  · refine (sign_ofPair _ _).trans ?_
    rw [sign_eq_one_of_gradingToReal h3, one_smul]
    rfl

variable (G) in
/-- The pairs of an element `k` of the kernel of `R(G) × ℤ → RO(G)` and an even homogeneous unit of
degree `k`. -/
def evenUnits : Subgroup (Multiplicative (gradingToReal G).ker × (CohomotopyRing G)ˣ) where
  carrier := {p | IsEvenUnit (p.1.toAdd : repRing ℂ G × ℤ) p.2}
  one_mem' := IsEvenUnit.one
  mul_mem' hu hv := IsEvenUnit.mul hu hv
  inv_mem' hu := IsEvenUnit.inv hu

instance : CommGroup (evenUnits G) :=
  { (inferInstance : Group (evenUnits G)) with
    mul_comm := fun p _ ↦ Subtype.ext (Prod.ext (mul_comm _ _)
      (Units.ext (commute_of_sign_eq p.2.sign_eq _))) }

omit [Group G] [Finite G] in
/-- The kernel of a homomorphism on the product of a free abelian group of finite rank with `ℤ` is
free. -/
theorem free_ker {M L : Type*} [AddCommGroup M] [AddCommGroup L] [Module.Free ℤ M]
    [Module.Finite ℤ M] (f : M × ℤ →+ L) : Module.Free ℤ f.ker := by
  let N : Submodule ℤ (M × ℤ) := LinearMap.ker f.toIntLinearMap
  have h : Module.Free ℤ N := inferInstance
  let e : N ≃+ f.ker := .refl _
  exact .of_equiv e.toIntLinearEquiv

/-- **The homomorphism** from the kernel of `R(G) × ℤ → RO(G)` to the units of the graded ring: the
value on `k` is a homogeneous unit of the degree `k`, which is invariant under the involution `sign`
and hence central. -/
theorem exists_unitHom : ∃ u : Multiplicative (gradingToReal G).ker →* (CohomotopyRing G)ˣ,
    ∀ k, IsEvenUnit (k.toAdd : repRing ℂ G × ℤ) (u k) := by
  have := Fintype.ofFinite G
  let p : Additive (evenUnits G) →+ (gradingToReal G).ker :=
    ((MonoidHom.fst _ _).comp (evenUnits G).subtype).toAdditiveLeft
  have hp : Function.Surjective p := fun k ↦ by
    obtain ⟨u, h⟩ := exists_unit_of_gradingToReal (k : repRing ℂ G × ℤ) k.2
    exact ⟨.ofMul ⟨(.ofAdd k, u), h⟩, rfl⟩
  have hR : Module.Free ℤ (repRing ℂ G) := .of_basis BorelSmith.Adams.simpleBasis
  have hR' : Module.Finite ℤ (repRing ℂ G) := .of_basis BorelSmith.Adams.simpleBasis
  have hK := free_ker (gradingToReal G)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p.toIntLinearMap (.id (R := ℤ)) hp
  let s' : Multiplicative (gradingToReal G).ker →* evenUnits (G := G) :=
    s.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨(MonoidHom.snd _ _).comp ((evenUnits G).subtype.comp s'), fun k ↦ ?_⟩
  have h1 : (s' k).1.1 = k := LinearMap.congr_fun hs k.toAdd
  have h2 : IsEvenUnit ((s' k).1.1.toAdd : repRing ℂ G × ℤ) (s' k).1.2 := (s' k).2
  rw [h1] at h2
  exact h2

end CohomotopyRing

end TopComb
