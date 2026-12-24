module

public import TopComb.BorelCech.CircleExamples.SphereFactors
public import TopComb.BorelCech.GysinProducts
public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryCohomology

/-!
# Restriction to an orbit of a free action of the unit quaternions

Let the group `S³` of the unit quaternions act freely on the compact Hausdorff space `P`, let the
orbit space `B` be connected and let `Ȟ³(B; ℤ) = Ȟ⁴(B; ℤ) = 0`. Then the map
`Ȟ³(P; ℤ) → Ȟ³(S³; ℤ)` of an orbit map `q ↦ q x` is bijective
(`BorelCech.bijective_groupMap_orbit`).

**Proof.** The boundary map `Ȟ³(P; ℤ) → Ȟ⁰(B; ℤ)` of the Gysin sequence is bijective, and so is the
boundary map `Ȟ³(S³; ℤ) → Ȟ⁰(pt; ℤ)` for the action of `S³` on itself. The boundary map is natural,
and `Ȟ⁰(B; ℤ) → Ȟ⁰(pt; ℤ)` is bijective.

For `SU(3)` this shows that the restriction `Ȟ³(SU(3); ℤ) → Ȟ³(SU(2); ℤ)` to the subgroup of the
matrices `diag(1, B)` is bijective (`BorelCech.bijective_groupMap_quaternionBlock`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion Matrix

namespace TopComb.BorelCech

section Free

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] [MulAction (unitary ℍ[ℝ]) P]
  [ContinuousSMul (unitary ℍ[ℝ]) P] (hfree : ∀ (q : unitary ℍ[ℝ]) (x : P), q • x = x → q = 1)

include hfree

/-- The boundary map `Ȟ³(P; ℤ) → Ȟ⁰(P/S³; ℤ)` of the Gysin sequence is bijective if
`Ȟ³(P/S³; ℤ) = Ȟ⁴(P/S³; ℤ) = 0`. -/
theorem bijective_boundary_three
    [Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 3)]
    [Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 4)]
    [T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) P)] :
    Function.Bijective (FreeGysin.boundary (Smith.fieldCoeff.{0, 0} ℤ)
      (isClosed_empty (X := orbitRel.Quotient (unitary ℍ[ℝ]) P))
      (EvenThom.isThom_freeThomClass (EvenThom.isThomGroup_unitQuaternion.{0, 0} ℤ) hfree
        finitistic_of_compactSpace isClosed_empty) (i := 0) (n := 3) rfl) := by
  have hu := EvenThom.isThom_freeThomClass (EvenThom.isThomGroup_unitQuaternion.{0, 0} ℤ) hfree
    finitistic_of_compactSpace (isClosed_empty (X := orbitRel.Quotient (unitary ℍ[ℝ]) P))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨b, rfl⟩ := (FreeGysin.exact_pullback_boundary (Smith.fieldCoeff.{0, 0} ℤ)
      isClosed_empty hu (i := 0) (n := 3) rfl x).1 hx
    rw [Subsingleton.elim (α := CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 3) b 0,
      map_zero]
  · exact (FreeGysin.exact_boundary_eulerCup (Smith.fieldCoeff.{0, 0} ℤ) isClosed_empty hu (i := 0)
      (n := 3) rfl y).1 (Subsingleton.elim
        (α := CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 4) _ _)

omit hfree [CompactSpace P] [T2Space P] [MulAction (unitary ℍ[ℝ]) P]
  [ContinuousSMul (unitary ℍ[ℝ]) P] in
/-- Maps of connected Hausdorff spaces induce bijections in degree `0`. -/
theorem bijective_groupMap_zero {Q : Type} [TopologicalSpace Q] [T2Space P] [T2Space Q]
    [ConnectedSpace P] [ConnectedSpace Q] {f : Q → P} (hf : Continuous f) :
    Function.Bijective (groupMap (R := ℤ) hf 0) := by
  have hP := bijective_smul_one (R := ℤ) (X := P)
    ((nonempty_cohomology_zero_equiv (X := P) (Smith.fieldCoeff.{0, 0} ℤ)).some.trans
      ULift.moduleEquiv)
  have hQ := bijective_smul_one (R := ℤ) (X := Q)
    ((nonempty_cohomology_zero_equiv (X := Q) (Smith.fieldCoeff.{0, 0} ℤ)).some.trans
      ULift.moduleEquiv)
  have h : ∀ r : ℤ, groupMap (R := ℤ) hf 0 (LinearMap.toSpanSingleton ℤ (CohomologyGroup ℤ P 0)
      (Cech.one PUnit.{1} P ℤ) r) = LinearMap.toSpanSingleton ℤ (CohomologyGroup ℤ Q 0)
        (Cech.one PUnit.{1} Q ℤ) r := fun r => by
    refine ((groupMap (R := ℤ) hf 0).map_smul r _).trans ?_
    rw [groupMap_one]
    rfl
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨r, rfl⟩ := hP.2 x
    obtain ⟨s, rfl⟩ := hP.2 y
    rw [h, h] at hxy
    rw [hQ.1 hxy]
  · obtain ⟨r, rfl⟩ := hQ.2 y
    exact ⟨_, h r⟩

/-- **Restriction to an orbit**: let the group `S³` of the unit quaternions act freely on the
compact Hausdorff space `P` with connected orbit space `B` and `Ȟ³(B; ℤ) = Ȟ⁴(B; ℤ) = 0`. Then the
orbit map `q ↦ q x` induces an isomorphism `Ȟ³(P; ℤ) ≅ Ȟ³(S³; ℤ)`. -/
theorem bijective_groupMap_orbit [ConnectedSpace (orbitRel.Quotient (unitary ℍ[ℝ]) P)]
    [Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 3)]
    [Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) P) 4)] (x : P)
    (hx : Continuous fun q : unitary ℍ[ℝ] => q • x) :
    Function.Bijective (groupMap (R := ℤ) hx 3) := by
  have hT := EvenThom.isThomGroup_unitQuaternion.{0, 0} ℤ
  have : T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) P) := t2Space_orbitRel_quotient
  have : T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) (unitary ℍ[ℝ])) := t2Space_orbitRel_quotient
  let e : orbitRel.Quotient (unitary ℍ[ℝ]) (unitary ℍ[ℝ]) ≃ₜ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Quotient.mk _ 1
      left_inv := fun z => Quotient.inductionOn z fun q => Quotient.sound ⟨q⁻¹, by simp⟩
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have : ConnectedSpace (orbitRel.Quotient (unitary ℍ[ℝ]) (unitary ℍ[ℝ])) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hpt : ∀ n, n ≠ 0 → Subsingleton
      (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ]) (unitary ℍ[ℝ])) n) := fun n hn => by
    have := subsingleton_cohomologyGroup_point.{0} ℤ hn
    exact (bijective_groupMap_homeomorph (R := ℤ) e.symm n).1.subsingleton
  have := hpt 3 (by decide)
  have := hpt 4 (by decide)
  have hfree' : ∀ q x : unitary ℍ[ℝ], q • x = x → q = 1 := fun q x h => by
    simpa using h
  have hfe : ∀ q y : unitary ℍ[ℝ], (q • y) • x = q • y • x := fun q y => mul_smul q y x
  have h₁ := bijective_boundary_three hfree
  have h₂ := bijective_boundary_three hfree'
  have key := FreeGysin.boundary_naturality (Smith.fieldCoeff.{0, 0} ℤ)
    (isClosed_empty (X := orbitRel.Quotient (unitary ℍ[ℝ]) P))
    (isClosed_empty (X := orbitRel.Quotient (unitary ℍ[ℝ]) (unitary ℍ[ℝ]))) hx hfe
    (EvenThom.cohomologyMap_freeThomClass hT hfree finitistic_of_compactSpace hx hfe hfree'
      finitistic_of_compactSpace) (empty_subset _)
    (EvenThom.isThom_freeThomClass hT hfree finitistic_of_compactSpace isClosed_empty)
    (EvenThom.isThom_freeThomClass hT hfree' finitistic_of_compactSpace isClosed_empty)
    (i := 0) (n := 3) rfl
  have h₃ := (bijective_groupMap_zero (EvenThom.orbitQuotientMap hx hfe).continuous).comp h₁
  exact (Function.Bijective.of_comp_iff' h₂ (groupMap (R := ℤ) hx 3)).1
    ((congrArg Function.Bijective (funext key)).mpr h₃)

end Free

section SpecialUnitary

attribute [local instance] quaternionBlockAction

/-- **The restriction** `Ȟ³(SU(3); ℤ) → Ȟ³(SU(2); ℤ)` to the subgroup of the matrices `diag(1, B)`
is bijective. -/
theorem bijective_groupMap_quaternionBlock :
    Function.Bijective (groupMap (R := ℤ) continuous_quaternionBlock 3) := by
  have := continuousSMul_quaternionBlock
  have hG := cohomology_orbit_five blockOrbitHomeomorph (Smith.fieldCoeff.{0, 0} ℤ)
  have : Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ])
    (specialUnitaryGroup (Fin 3) ℂ)) 3) := (hG 3).2 (by omega)
  have : Subsingleton (CohomologyGroup ℤ (orbitRel.Quotient (unitary ℍ[ℝ])
    (specialUnitaryGroup (Fin 3) ℂ)) 4) := (hG 4).2 (by omega)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) := by
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 3)) := InnerProductSpace.rclikeToReal ℂ _
    exact isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have : ConnectedSpace (orbitRel.Quotient (unitary ℍ[ℝ]) (specialUnitaryGroup (Fin 3) ℂ)) :=
    blockOrbitHomeomorph.symm.surjective.connectedSpace blockOrbitHomeomorph.symm.continuous
  have hx : Continuous fun q : unitary ℍ[ℝ] => q • (1 : specialUnitaryGroup (Fin 3) ℂ) :=
    continuous_id.smul continuous_const
  have h := bijective_groupMap_orbit quaternionBlock_free 1 hx
  have h' := (bijective_groupMap_homeomorph (R := ℤ) (Homeomorph.inv (unitary ℍ[ℝ])) 3).comp h
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp h'
  exact groupMap_groupMap _ hx _ (fun q => by
    change (1 : specialUnitaryGroup (Fin 3) ℂ) * (quaternionBlock q⁻¹)⁻¹ = _
    rw [map_inv, inv_inv, one_mul]) y

end SpecialUnitary

end TopComb.BorelCech
