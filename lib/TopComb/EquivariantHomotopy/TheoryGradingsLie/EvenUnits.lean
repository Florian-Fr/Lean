module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealUnits
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.GradedCommutativity
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Even units of the ring of stable maps of spheres over a class of representations

Let `𝒜` be a class of complex representations of a group `G` and let `ω` be the graded ring
`CohomotopyRingOver 𝒜` of the stable maps `S^U → S^V` over `𝒜`. An isomorphism
`V ⊕ ℝᵐ ≅ W ⊕ ℝⁿ` of *real* representations with `V, W ∈ 𝒜` gives a homogeneous unit of the degree
`(V - W, m - n)`. The number `m - n` is even and therefore the unit is central. If each element of a
free subgroup `K` of the group of degrees is the degree of such a unit, then the units can be chosen
as the values of a homomorphism `K → ωˣ` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II §6, p. 145). No topology on `G` is used.

* `CohomotopyRingOver.ofRealIso`: the element of a real isomorphism.
* `CohomotopyRingOver.IsEvenUnit`, `CohomotopyRingOver.isEvenUnit_of_realIso`: even units.
* `CohomotopyRingOver.exists_evenUnitHom`: the homomorphism `K → ωˣ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint Module

universe u

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-- If the real representations of a pair are isomorphic, the integral part of the degree is
even. -/
theorem DegreePairOver.sign_eq_one_of_realEquiv {P : DegreePairOver 𝒜}
    (e : P.1.Space ≃ₗ[ℝ] P.2.Space) : P.sign = 1 := by
  have h1 : ∀ A : GradedRepOver 𝒜, finrank ℝ A.Space = 2 * finrank ℂ A.rep + A.n := fun A ↦
    (finrank_prod (R := ℝ) (M := A.rep) (M' := TrivialRep G A.n)).trans
      (congrArg₂ (· + ·) (finrank_real_of_complex _) (finrank_trivialRep _))
  have h2 := e.finrank_eq
  rw [h1, h1] at h2
  have h3 : P.degree.2 = 2 * ((finrank ℂ P.2.rep : ℤ) - finrank ℂ P.1.rep) := by
    change (P.1.n : ℤ) - P.2.n = _
    omega
  rw [DegreePairOver.sign, h3, Int.negOnePow_two_mul, Units.val_one]

namespace CohomotopyRingOver

/-- **The element of the ring of an isomorphism** `V ⊕ ℝᵐ ≅ W ⊕ ℝⁿ` of real representations. -/
def ofRealIso {A B : GradedRepOver 𝒜} (e : A.Space ≃ₗ[ℝ] B.Space)
    (he : ∀ (g : G) v, e (g • v) = g • e v) : CohomotopyRingOver 𝒜 :=
  ofPair (A, B) (StableClassesOver.ofMap 𝒜 _ _ (smashLeft onePoint_smul_infty onePoint_smul_infty
    (ZeroSphere.fix.{u} G) (isoSphereMap e he)))

/-- The elements of an isomorphism and of its inverse are inverse to each other. -/
theorem ofRealIso_symm_mul {A B : GradedRepOver 𝒜} (e : A.Space ≃ₗ[ℝ] B.Space)
    (he : ∀ (g : G) v, e (g • v) = g • e v) (he' : ∀ (g : G) v, e.symm (g • v) = g • e.symm v) :
    ofRealIso e.symm he' * ofRealIso e he = 1 := by
  refine (ofPair_mul _ _).trans (Eq.trans (congrArg (ofPair (A, A)) ?_) (one_eq A).symm)
  refine (StableClassesOver.ofMap_comp _ _).symm.trans ?_
  refine congrArg (StableClassesOver.ofMap 𝒜 _ _) (Smash.map_ext fun x y ↦ ?_)
  exact congrArg (fun z : OnePoint A.Space ↦
    (Smash.mk z y : RepSuspension G A.Space (ZeroSphere.fix.{u} G)))
      (isoSphereMap_symm_apply e he he' x)

/-- **The even homogeneous units** of a degree `k ∈ R × ℤ`: the element is homogeneous of the degree
`k`, its inverse is homogeneous of the degree `-k`, and both are invariant under the involution
`sign`. -/
structure IsEvenUnit (k : 𝒜.RepGroup × ℤ) (u : (CohomotopyRingOver 𝒜)ˣ) : Prop where
  exists_eq : ∃ z, (u : CohomotopyRingOver 𝒜) = ofDegree k z
  exists_inv_eq : ∃ z, ((u⁻¹ : (CohomotopyRingOver 𝒜)ˣ) : CohomotopyRingOver 𝒜) = ofDegree (-k) z
  sign_eq : sign (u : CohomotopyRingOver 𝒜) = u
  sign_inv_eq : sign ((u⁻¹ : (CohomotopyRingOver 𝒜)ˣ) : CohomotopyRingOver 𝒜) =
    ((u⁻¹ : (CohomotopyRingOver 𝒜)ˣ) : CohomotopyRingOver 𝒜)

namespace IsEvenUnit

variable {k l : 𝒜.RepGroup × ℤ} {u v : (CohomotopyRingOver 𝒜)ˣ}

/-- The unit element is an even unit of the degree zero. -/
theorem one : IsEvenUnit (0 : 𝒜.RepGroup × ℤ) 1 where
  exists_eq := one_eq_ofDegree
  exists_inv_eq := by
    rw [inv_one, neg_zero]
    exact one_eq_ofDegree
  sign_eq := map_one _
  sign_inv_eq := by
    rw [inv_one]
    exact map_one _

/-- The degrees of even units add under multiplication. -/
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

/-- The inverse of an even unit is an even unit of the opposite degree. -/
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

/-- **The unit of a real isomorphism**: an isomorphism `V ⊕ ℝᵐ ≅ W ⊕ ℝⁿ` of real representations
gives an even homogeneous unit of the degree `(V - W, m - n)`. -/
theorem exists_isEvenUnit_of_realIso (P : DegreePairOver 𝒜) (e : P.1.Space ≃ₗ[ℝ] P.2.Space)
    (he : ∀ (g : G) v, e (g • v) = g • e v) : ∃ u, IsEvenUnit P.degree u := by
  have he' : ∀ (g : G) v, e.symm (g • v) = g • e.symm v := fun g v ↦ e.injective (by
    rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have h2 : DegreePairOver.degree ((P.2, P.1) : DegreePairOver 𝒜) = -P.degree :=
    (neg_sub _ _).symm
  refine ⟨⟨ofRealIso e he, ofRealIso e.symm he', ofRealIso_symm_mul e.symm he' he,
    ofRealIso_symm_mul e he he'⟩,
      ⟨_, (ofPair_transition (StableOver.degree_pairOf _).symm _).symm.trans (ofPair_pairOf _ _)⟩,
      ⟨_, (ofPair_transition (h2.trans (StableOver.degree_pairOf _).symm) _).symm.trans
        (ofPair_pairOf _ _)⟩, ?_, ?_⟩
  · refine (sign_ofPair _ _).trans ?_
    rw [DegreePairOver.sign_eq_one_of_realEquiv e, one_smul]
    rfl
  · refine (sign_ofPair _ _).trans ?_
    rw [DegreePairOver.sign_eq_one_of_realEquiv (P := (P.2, P.1)) e.symm, one_smul]
    rfl

/-- The pairs of an element `k` of a subgroup `K` of the group of degrees and an even homogeneous
unit of degree `k`. -/
def evenUnits (K : AddSubgroup (𝒜.RepGroup × ℤ)) :
    Subgroup (Multiplicative K × (CohomotopyRingOver 𝒜)ˣ) where
  carrier := {p | IsEvenUnit (p.1.toAdd : 𝒜.RepGroup × ℤ) p.2}
  one_mem' := IsEvenUnit.one
  mul_mem' hu hv := IsEvenUnit.mul hu hv
  inv_mem' hu := IsEvenUnit.inv hu

instance (K : AddSubgroup (𝒜.RepGroup × ℤ)) : CommGroup (evenUnits K) :=
  { (inferInstance : Group (evenUnits K)) with
    mul_comm := fun p _ ↦ Subtype.ext (Prod.ext (mul_comm _ _)
      (Units.ext (commute_of_sign_eq p.2.sign_eq _))) }

/-- **The homomorphism to the units**: if each element of a free subgroup `K` of the group of
degrees is the degree of an even unit, the units can be chosen as the values of a homomorphism. -/
theorem exists_evenUnitHom (K : AddSubgroup (𝒜.RepGroup × ℤ)) [Module.Free ℤ K]
    (hK : ∀ k ∈ K, ∃ u, IsEvenUnit k u) :
    ∃ u : Multiplicative K →* (CohomotopyRingOver 𝒜)ˣ,
      ∀ k, IsEvenUnit (k.toAdd : 𝒜.RepGroup × ℤ) (u k) := by
  let p : Additive (evenUnits K) →+ K :=
    ((MonoidHom.fst _ _).comp (evenUnits K).subtype).toAdditiveLeft
  have hp : Function.Surjective p := fun k ↦ by
    obtain ⟨u, h⟩ := hK (k : 𝒜.RepGroup × ℤ) k.2
    exact ⟨.ofMul ⟨(.ofAdd k, u), h⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p.toIntLinearMap (.id (R := ℤ)) hp
  let s' : Multiplicative K →* evenUnits K := s.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨(MonoidHom.snd _ _).comp ((evenUnits K).subtype.comp s'), fun k ↦ ?_⟩
  have h1 : (s' k).1.1 = k := LinearMap.congr_fun hs k.toAdd
  have h2 : IsEvenUnit ((s' k).1.1.toAdd : 𝒜.RepGroup × ℤ) (s' k).1.2 := (s' k).2
  rw [h1] at h2
  exact h2

end CohomotopyRingOver

end TopComb
