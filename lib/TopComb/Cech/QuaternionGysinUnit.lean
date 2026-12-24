module

public import TopComb.Cech.QuaternionGysinSequence
public import TopComb.CompactLie.LieBridge
public import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The Thom isomorphism of semifree actions of the unit quaternions

The group `G = S³` of unit quaternions, `unitary ℍ[ℝ]`, is a compact simply connected Lie group,
and the cone over it is the unit ball of `ℍ`, which has a Thom class of degree `4`
(`Cech.EvenThom.exists_isThomFibre_cone`). So the results of `Cech/QuaternionThomSemifree.lean`
apply with `d = 4`: for a semifree action of `G` on a paracompact Hausdorff space `X` with
finitistic orbit space `X*` and `A ⊆ X` closed and invariant,
`Ȟⁱ⁺⁴(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^G; M)` for every coefficient module `M`, and the groups of
degree `< 4` vanish. These are the isomorphisms of the sequence of Exercise III.12 of Bredon,
*Introduction to Compact Transformation Groups* (p. 169).

* `Cech.EvenThom.isFiniteDimRealLieGroup_unitQuaternion`: the unit quaternions are a Lie group.
* `Cech.EvenThom.quaternionFibreClass`, `Cech.EvenThom.isThomGroup_unitQuaternion`: the Thom class
  of degree `4` of the pair of the cone over `G` and `G`.
* `Cech.EvenThom.quaternionThomIso`: `Ȟⁱ⁺⁴(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^G; M)`.
* `Cech.EvenThom.subsingleton_cohomology_unitQuaternion`: the vanishing in degrees `< 4`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TauCeti TauCeti.MappingCylinder Quaternion Pointwise
open scoped Manifold ContDiff

universe u v

namespace TopComb.Cech.EvenThom

instance compactSpace_unitQuaternion : CompactSpace (unitary ℍ[ℝ]) :=
  Quaternion.unitaryHomeomorphSphere.symm.compactSpace

/-- The unit quaternions in the group of units of the real endomorphisms of `ℍ`, acting by the
multiplication from the left. -/
def unitQuaternionToUnits : unitary ℍ[ℝ] →* (ℍ[ℝ] →L[ℝ] ℍ[ℝ])ˣ :=
  (Units.map
    { toFun := fun q => ContinuousLinearMap.mul ℝ ℍ[ℝ] q
      map_one' := by ext1 v; exact one_mul v
      map_mul' := fun p q => by ext1 v; exact mul_assoc p q v }).comp Unitary.toUnits

theorem continuous_unitQuaternionToUnits : Continuous unitQuaternionToUnits :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp continuous_subtype_val)

theorem injective_unitQuaternionToUnits : Function.Injective unitQuaternionToUnits := by
  intro p q h
  have h' : (p : ℍ[ℝ]) * 1 = q * 1 :=
    congrArg (fun f : (ℍ[ℝ] →L[ℝ] ℍ[ℝ])ˣ => (f : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 1) h
  rw [mul_one, mul_one] at h'
  exact Subtype.ext h'

/-- **Compact groups of linear automorphisms are Lie groups**: a compact group with an injective
continuous homomorphism to the general linear group of a finite-dimensional real vector space is a
Lie group, by the closed-subgroup theorem. -/
theorem isFiniteDimRealLieGroup_of_injective_toUnits {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : G →* (E →L[ℝ] E)ˣ} (hψ : Continuous ψ) (hinj : Function.Injective ψ) :
    TopologicalGroup.IsFiniteDimRealLieGroup G := by
  have hcl : IsClosed (SetLike.coe ψ.range) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hψ).isClosed
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let I := 𝓘(ℝ, E →L[ℝ] E)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hcl
  let _ := d.chartedSpace
  have _ := d.lieGroup
  exact (isFiniteDimRealLieGroup_of_lieGroup
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) ψ.range).toSubmodule)
      ψ.range).of_continuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩ (hψ.isClosedEmbedding hinj).isEmbedding)

/-- **The unit quaternions are a Lie group**, isomorphic to a closed subgroup of the general linear
group of `ℍ` over `ℝ`. -/
theorem isFiniteDimRealLieGroup_unitQuaternion :
    TopologicalGroup.IsFiniteDimRealLieGroup (unitary ℍ[ℝ]) := by
  have : FiniteDimensional ℝ ℍ[ℝ] := Module.finite_of_finrank_eq_succ Quaternion.finrank_eq_four
  exact isFiniteDimRealLieGroup_of_injective_toUnits continuous_unitQuaternionToUnits
    injective_unitQuaternionToUnits

variable (R : Type v) [CommRing R]

/-- **The Thom class of degree `4`** of the pair of the cone over the unit quaternions and its
base. -/
def quaternionFibreClass : cohomology PUnit.{1}
    (PUnit.{u + 1} × OrbitCyl (unitary ℍ[ℝ]) (unitary ℍ[ℝ]))
    (Prod.snd ⁻¹' orbitCylBottom (unitary ℍ[ℝ]) (unitary ℍ[ℝ])) (Smith.fieldCoeff.{v, u} R) 4 :=
  (exists_isThomFibre_cone Quaternion.unitaryHomeomorphSphere R Quaternion.finrank_eq_four).choose

theorem isThomGroup_unitQuaternion :
    IsThomGroup (unitary ℍ[ℝ]) (quaternionFibreClass.{u, v} R) where
  isLie := isFiniteDimRealLieGroup_unitQuaternion
  isThomFibre := (exists_isThomFibre_cone Quaternion.unitaryHomeomorphSphere R
    Quaternion.finrank_eq_four).choose_spec
  even := by decide
  pos := by norm_num

variable {X : Type u} [TopologicalSpace X] [MulAction (unitary ℍ[ℝ]) X]
  [ContinuousSMul (unitary ℍ[ℝ]) X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) X)]
  [ParacompactSpace (orbitRel.Quotient (unitary ℍ[ℝ]) X)] {R} (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : unitary ℍ[ℝ]) (x : X), x ∉ fixedPoints (unitary ℍ[ℝ]) X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient (unitary ℍ[ℝ]) X))
  {A : Set X} (hA : ∀ g : unitary ℍ[ℝ], g • A ⊆ A) (hAc : IsClosed A)

/-- **The isomorphism of Lemma III.10.4 for the unit quaternions**: for a semifree action on a
paracompact Hausdorff space with finitistic orbit space and a closed invariant `A ⊆ X`,
`Ȟⁱ⁺⁴(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^G; M)` for every coefficient module `M`. -/
def quaternionThomIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl (unitary ℍ[ℝ]) X)
        (orbitCylAug (unitary ℍ[ℝ]) X ∪ orbitCylOver (unitary ℍ[ℝ]) X A) M (i + 3 + 1) ≅
      cohomology PUnit.{1} (orbitRel.Quotient (unitary ℍ[ℝ]) X)
        (orbitMk (unitary ℍ[ℝ]) X '' A ∪ orbitMk (unitary ℍ[ℝ]) X '' fixedPoints (unitary ℍ[ℝ]) X)
        M i :=
  eqToIso (congrArg (cohomology PUnit.{1} (OrbitCyl (unitary ℍ[ℝ]) X)
    (orbitCylAug (unitary ℍ[ℝ]) X ∪ orbitCylOver (unitary ℍ[ℝ]) X A) M) (Nat.add_comm i 4)) ≪≫
    semifreeThomIso M (isThomGroup_unitQuaternion R) hfree hB hA hAc i

include hfree hB hA hAc in
/-- **The vanishing in degrees `< 4`** for the unit quaternions: `Ȟʲ(M_π, X' ∪ M_A; M) = 0`. -/
theorem subsingleton_cohomology_unitQuaternion {j : ℕ} (hj : j < 4) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl (unitary ℍ[ℝ]) X)
      (orbitCylAug (unitary ℍ[ℝ]) X ∪ orbitCylOver (unitary ℍ[ℝ]) X A) M j) :=
  subsingleton_cohomology_semifree M (isThomGroup_unitQuaternion R) hfree hB hA hAc hj

end TopComb.Cech.EvenThom
