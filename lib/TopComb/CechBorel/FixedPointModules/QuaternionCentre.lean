module

public import TopComb.CechBorel.FixedPointModules.FixedSubpair
public import TopComb.Cohomology.BorelDimension.QuaternionCoset
public import TopComb.Cohomology.QuaternionPairs

/-!
# Pairs of spaces with an action of a quaternion group and the fixed pair of the centre

Let `G` be a generalized quaternion group, `C ⊂ G` its subgroup of order two, and `(X, A)` a pair of
`G`-spaces with `A ⊂ X` closed, where `X` is a finitistic paracompact Hausdorff space.

* A homomorphism of algebras `η : H*(BG; 𝔽₂) → 𝔽₂` which vanishes on the classes of degree not
  divisible by four and has the value one on a class of degree four exists and is unique
  (`TopComb.FixedPointModules.existsUnique_isPeriodicCharacter`): it is the restriction to `C`
  followed by the evaluation of `H*(BC; 𝔽₂) = 𝔽₂[s]` at `s = 1`.
* The restriction to the fixed pair of `C` and the evaluation at `s = 1` give a homomorphism
  `Θ : H*_G(X, A; 𝔽₂) → H*(X^C, A^C; 𝔽₂)`
  (`TopComb.FixedPointModules.quaternionEvaluation`) with `Θ(b x) = η(b) Θ(x)`.
* The restriction `H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η → H*_G(X^C, A^C) ⊗_{H*(BG)} (𝔽₂)_η` is an
  isomorphism, for every action (`TopComb.FixedPointModules.bijective_restrictCentral`).
* If `H*_G(X^C, A^C) → H*(X^C, A^C)` is surjective with finite dimensional groups on the right, in
  particular if `G` acts trivially on `X^C`, then `Θ` induces an isomorphism
  `H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η ≅ H*(X^C, A^C)`
  (`TopComb.FixedPointModules.bijective_quaternionSpecialized`,
  `TopComb.FixedPointModules.quaternionSpecialized_part_of_trivial`).

This is T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.33) and (4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)
open BorelCyclicDegrees (eta)
open QuaternionAction CyclicPairs RelativeDouble
open QuaternionAction.Specialization (Evaluation PeriodicRing)

/-! ### The evaluation for the group of order two -/

section OrderTwo

/-- In every positive degree there is a nonzero class of the group of order two. -/
theorem exists_coh_ne_zero (i : ℕ) : ∃ x : Coh 2 i, x ≠ 0 := by
  have : Nontrivial (Coh 2 i) := (Module.finrank_pos_iff (R := ZMod 2)).1
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  exact exists_ne 0

/-- The nonzero class of degree two of the group of order two. -/
def orderTwoT : Coh 2 2 := (exists_coh_ne_zero 2).choose

/-- The class of degree two is not zero. -/
theorem orderTwoT_ne : orderTwoT ≠ 0 := (exists_coh_ne_zero 2).choose_spec

/-- The nonzero class of degree one of the group of order two. -/
def orderTwoS : Coh 2 1 := (exists_coh_ne_zero 1).choose

/-- The class of degree one is not zero. -/
theorem orderTwoS_ne : orderTwoS ≠ 0 := (exists_coh_ne_zero 1).choose_spec

/-- For the group of order two the evaluation at `s = 1` is injective in every degree. -/
theorem eta_two_injective {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1} (hs : s ≠ 0) (i : ℕ) :
    Function.Injective (eta 2 ht hs i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact LinearEquiv.injective _
  | one => rw [eta, ite_eq_left rfl]; exact LinearEquiv.injective _
  | more i ih _ => exact ih.comp (LinearEquiv.injective _)

end OrderTwo

/-! ### The homomorphism on the cohomology of the classifying space -/

section Character

variable {G : Type} [Group G]

/-- **The homomorphism `η` of III.(4.34)**: a homomorphism of algebras `H*(BG; 𝔽₂) → 𝔽₂` that has
the value one on some class of degree four and vanishes on the classes of degree not divisible by
four. -/
structure IsPeriodicCharacter (η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2) : Prop where
  period : ∃ u : DegreeFour G, η (cohomologyOf 4 u) = 1
  off : ∀ a, ¬ 4 ∣ a → ∀ b, η (cohomologyOf a b) = 0

/-- The components of a homomorphism `η` as in III.(4.34) form an evaluation. -/
theorem IsPeriodicCharacter.exists_evaluation {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) :
    ∃ (u : DegreeFour G) (v : Evaluation G u), ∀ a x, v.value a x = η (cohomologyOf a x) := by
  obtain ⟨u, hu⟩ := hη.period
  refine ⟨u, ⟨fun a ↦ η.toLinearMap ∘ₗ cohomologyOf a, ?_, hu, fun {a b c} h x y ↦ ?_,
    fun {a} ha x ↦ hη.off a ha x⟩, fun _ _ ↦ rfl⟩
  · exact (congrArg η cohomologyOf_one).trans (map_one η)
  · exact (congrArg η (cohomologyOf_mul h x y).symm).trans (map_mul η _ _)

variable [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

/-- The functional `η` of a generalized quaternion group: restriction to the subgroup of order two
and evaluation at `s = 1`. -/
def quaternionEta : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2 :=
  centralEta (centralHom e) orderTwoT_ne orderTwoS_ne

/-- The functional vanishes in the degrees that are not divisible by four. -/
theorem quaternionEta_off (a : ℕ) (ha : ¬ 4 ∣ a)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a) :
    quaternionEta e (cohomologyOf a b) = 0 := by
  refine (centralEta_of (centralHom e) orderTwoT_ne orderTwoS_ne b).trans ?_
  exact (congrArg (eta 2 orderTwoT_ne orderTwoS_ne a)
    (restrict_center_eq_zero e ha b)).trans (map_zero _)

/-- The evaluations of the cohomology ring of a generalized quaternion group are all equal to the
restriction to the subgroup of order two followed by the evaluation at `s = 1`. -/
theorem evaluation_eq_quaternionEta {u : DegreeFour G} (v : Evaluation G u) (a : ℕ)
    (x : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) a) :
    v.value a x = quaternionEta e (cohomologyOf a x) := by
  by_cases ha : 4 ∣ a
  · obtain ⟨t, ht, ht'⟩ := exists_periodicClass e
    have h₀ : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    have h₁ : quaternionEta e (cohomologyOf a x) =
        eta 2 orderTwoT_ne orderTwoS_ne a (resCenter e a x) :=
      centralEta_of (centralHom e) orderTwoT_ne orderTwoS_ne x
    refine h₀ _ _ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [v.eq_zero_of_value_eq_zero e ha h, map_zero, map_zero]
    · rw [h₁] at h
      have h₂ : resCenter e a x = 0 :=
        eta_two_injective orderTwoT_ne orderTwoS_ne a (h.trans (map_zero _).symm)
      rw [resCenter_injective e ht ht' ha h₂, map_zero]
  · rw [v.off ha, quaternionEta_off e a ha]

/-- A homomorphism `η` as in III.(4.34) is the restriction to the subgroup of order two followed by
the evaluation at `s = 1`. -/
theorem IsPeriodicCharacter.toLinearMap_eq {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) : η.toLinearMap = quaternionEta e := by
  obtain ⟨u, v, hv⟩ := hη.exists_evaluation
  refine DirectSum.linearMap_ext _ fun a ↦ LinearMap.ext fun x ↦ ?_
  exact (hv a x).symm.trans (evaluation_eq_quaternionEta e v a x)

include e in
/-- **The homomorphism `η` exists and is unique**, for a generalized quaternion group. -/
theorem existsUnique_isPeriodicCharacter :
    ∃! η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2, IsPeriodicCharacter η := by
  obtain ⟨u, h⟩ := exists_periodicRing e
  let v := Specialization.evaluation G h
  have hv (a : ℕ) (x) : quaternionEta e (cohomologyOf a x) = v.value a x :=
    (evaluation_eq_quaternionEta e v a x).symm
  let η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2 :=
    AlgHom.ofLinearMap (quaternionEta e)
      ((congrArg (quaternionEta e) cohomologyOf_one.symm).trans ((hv 0 _).trans v.unit))
      fun x y ↦ by
        induction x using DirectSum.induction_on with
        | zero => rw [zero_mul, map_zero, zero_mul]
        | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
        | of a x =>
          induction y using DirectSum.induction_on with
          | zero => rw [mul_zero, map_zero, mul_zero]
          | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
          | of b y =>
            refine (congrArg (quaternionEta e) (cohomologyOf_mul rfl x y)).trans
              ((hv _ _).trans ((v.mul rfl x y).trans ?_))
            exact congrArg₂ (· * ·) (hv a x).symm (hv b y).symm
  have hη : IsPeriodicCharacter η :=
    ⟨⟨u, (hv 4 u).trans v.period⟩, fun a ha b ↦ quaternionEta_off e a ha b⟩
  refine ⟨η, hη, fun η' hη' ↦ AlgHom.toLinearMap_injective ?_⟩
  exact (hη'.toLinearMap_eq e).trans (hη.toLinearMap_eq e).symm

/-- There is a class of degree four on which the functional has the value one. -/
theorem exists_quaternionEta_eq_one :
    ∃ u : DegreeFour G, quaternionEta e (cohomologyOf 4 u) = 1 := by
  obtain ⟨η, hη, -⟩ := existsUnique_isPeriodicCharacter e
  obtain ⟨u, hu⟩ := hη.period
  exact ⟨u, (LinearMap.congr_fun (hη.toLinearMap_eq e) _).symm.trans hu⟩

end Character

/-! ### The fixed pair of the centre -/

section Pair

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (A : SubMulAction G X)

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- The subgroup of order two acts trivially on its fixed point set. -/
theorem centralHom_smul (a : Cg 2) (x : X) (hx : x ∈ fixedSpace e X) : centralHom e a • x = x :=
  hx a

/-- The subspace `A^C = X^C ∩ A` of `X^C`. -/
abbrev centralPart : SubMulAction G (fixedSpace e X) := partIn A (fixedSpace e X)

/-- **The homomorphism** `Θ : H*_G(X, A; 𝔽₂) → H*(X^C, A^C; 𝔽₂)`: restriction to the pair
`(X^C, A^C)` and to the group `C`, followed by the evaluation of `H*_C(X^C, A^C) =
𝔽₂[s] ⊗ H*(X^C, A^C)` at `s = 1`. -/
def quaternionEvaluation :
    PairTotal (ZMod 2) A →ₗ[ZMod 2] PlainTotal 2 (centralPart e A) :=
  fixedPairEvaluation (centralHom e) orderTwoT_ne orderTwoS_ne A (fixedSpace e X)
    (centralHom_smul e)

variable (X) in
/-- The homomorphism of algebras `Θ : H*_G(X; 𝔽₂) → H*(X^C; 𝔽₂)`. -/
def quaternionRingEvaluation : CohomologyRing (ZMod 2) (TopCat.of (borelSpace G X)) →ₐ[ZMod 2]
    CohomologyRing (ZMod 2) (TopCat.of (fixedSpace e X)) :=
  fixedEvaluation (centralHom e) orderTwoT_ne orderTwoS_ne (fixedSpace e X) (centralHom_smul e)

/-- `Θ(b x) = η(b) Θ(x)` for a class `b` of `BG`. -/
theorem quaternionEvaluation_pairAction {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) (b : BaseRing (ZMod 2) G) (x : PairTotal (ZMod 2) A) :
    quaternionEvaluation e A (pairAction (ZMod 2) A b x) = η b • quaternionEvaluation e A x := by
  have h : η b = quaternionEta e b := LinearMap.congr_fun (hη.toLinearMap_eq e) b
  rw [h]
  exact fixedPairEvaluation_pairAction _ _ _ _ _ _ b x

/-- **The homomorphism of III.(4.34)**,
`H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η → H*(X^C, A^C; 𝔽₂)`, induced by `Θ`. -/
def quaternionSpecialized {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) :
    PairSpecialized (ZMod 2) A η.toLinearMap →ₗ[ZMod 2] PlainTotal 2 (centralPart e A) :=
  ScalarQuotient.lift (quaternionEvaluation e A) (quaternionEvaluation_pairAction e A hη)

/-- The map induced by `Θ` on the extension of scalars at the restriction to the subgroup of order
two. -/
theorem lift_eq_specializedFixed
    (H : ∀ b x, quaternionEvaluation e A (pairAction (ZMod 2) A b x) =
      quaternionEta e b • quaternionEvaluation e A x) :
    ScalarQuotient.lift (quaternionEvaluation e A) H =
      specializedFixed (centralHom e) orderTwoT_ne orderTwoS_ne A (fixedSpace e X)
        (centralHom_smul e) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

variable [T2Space X] [ParacompactSpace X] {A}

/-- **Restriction to the fixed pair of the centre**: the first step of III.(4.34), which holds for
every action. Let `X` be a finitistic paracompact Hausdorff space, `A ⊂ X` closed and invariant, and
let `X^C` be taut in `X` and `A^C` in `A`. For every linear map `η : H*(BG; 𝔽₂) → 𝔽₂` with the value
one on a class of degree four the restriction
`H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η → H*_G(X^C, A^C) ⊗_{H*(BG)} (𝔽₂)_η` is an isomorphism. -/
theorem bijective_restrictCentral {η : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2} {u : DegreeFour G}
    (hu : η (cohomologyOf 4 u) = 1) (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
    (hx : IsBorelTaut (Fp 2) (fixedSpace e X)) (ha : IsBorelTaut (Fp 2) (fixedSpace e A)) :
    Function.Bijective (PairSpecialized.map (ZMod 2) (η := η) (A := A) (B := centralPart e A)
      (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) := by
  have : ParacompactSpace A := hA.isClosedEmbedding_subtypeVal.paracompactSpace
  refine PairSpecialized.bijective_map_of_local (n := 4) (F' := fixedSpace e A) hu (by decide)
    (fun a ↦ ?_) (localization e u (Fp 2) hfin hx)
    (localization e u (Fp 2) (hfin.subtype_of_isClosed hA) ha)
  rw [mem_fixedSpace, mem_fixedSpace]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

variable {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2} (hη : IsPeriodicCharacter η)
  (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
  (hx : IsBorelTaut (Fp 2) (fixedSpace e X)) (ha : IsBorelTaut (Fp 2) (fixedSpace e A))

include hη hfin hA hx ha

/-- The restriction to the fixed pair of the centre respects the grading by `ℤ/4`. -/
theorem restrictCentral_part (d : ZMod 4) :
    (PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 d).map
        (PairSpecialized.map (ZMod 2) (B := centralPart e A)
          (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) =
      PairSpecialized.part (ZMod 2) (A := centralPart e A) 4 d := by
  obtain ⟨u, hu⟩ := hη.period
  exact PairSpecialized.map_part_eq hη.off _ _
    (bijective_restrictCentral e (η := η.toLinearMap) (u := u) hu hfin hA hx ha) d

variable (hfd : ∀ n, Module.Finite (ZMod 2) (PlainGroup (ZMod 2) (centralPart e A) n))

include hfd

/-- **III.(4.34) for pairs if the cohomology of the fixed pair lifts.** If the restriction to the
fibre `H*_G(X^C, A^C; 𝔽₂) → H*(X^C, A^C; 𝔽₂)` is surjective, then `Θ` induces an isomorphism
`H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η ≅ H*(X^C, A^C; 𝔽₂)`. -/
theorem bijective_quaternionSpecialized
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod 2) (centralPart e A) n)) :
    Function.Bijective (quaternionSpecialized e A hη) := by
  obtain ⟨u, hu⟩ := hη.period
  have hr := bijective_restrictCentral e (η := η.toLinearMap) (u := u) hu hfin hA hx ha
  have key : ∀ (ζ : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2) (_ : ζ = quaternionEta e)
      (H : ∀ b x, quaternionEvaluation e A (pairAction (ZMod 2) A b x) =
        ζ b • quaternionEvaluation e A x),
      Function.Bijective (PairSpecialized.map (ZMod 2) (η := ζ) (A := A) (B := centralPart e A)
        (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) →
      Function.Bijective (ScalarQuotient.lift (quaternionEvaluation e A) H) := by
    rintro _ rfl H hr
    rw [lift_eq_specializedFixed e A H]
    exact bijective_specializedFixed (centralHom e) orderTwoT_ne orderTwoS_ne
      (centralHom_smul e) hr hfd h
  exact key _ (hη.toLinearMap_eq e) _ hr

omit hη hfd in
/-- The homomorphism `η` in terms of the subgroup of order two, for statements that depend on `η`
only through the extension of scalars. -/
theorem quaternionEta_restrict_bijective :
    Function.Bijective (PairSpecialized.map (ZMod 2) (η := quaternionEta e) (A := A)
      (B := centralPart e A) (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) := by
  obtain ⟨u, hu⟩ := exists_quaternionEta_eq_one e
  exact bijective_restrictCentral e hu hfin hA hx ha

/-- **The grading of III.(4.34) for pairs if the cohomology of the fixed pair lifts**: there is an
isomorphism `H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η ≅ H*(X^C, A^C; 𝔽₂)` that maps the part of degree
`d ∈ ℤ/4` onto the sum of the groups `Hⁿ(X^C, A^C; 𝔽₂)` with `n ≡ d` modulo four. -/
theorem exists_quaternionGradedEquiv
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod 2) (centralPart e A) n)) :
    ∃ E : PairSpecialized (ZMod 2) A η.toLinearMap ≃ₗ[ZMod 2] PlainTotal 2 (centralPart e A),
      ∀ d : ZMod 4, (PairSpecialized.part (ZMod 2) (A := A) 4 d).map E.toLinearMap =
        LinearMap.range
          (residueProjection (K := ZMod 2) 4 (PlainGroup (ZMod 2) (centralPart e A)) d) := by
  rw [hη.toLinearMap_eq e]
  exact exists_gradedEquiv_of_surjective (centralHom e) orderTwoT_ne orderTwoS_ne
    (centralHom_smul e) (quaternionEta_restrict_bijective e hfin hA hx ha) hfd
    (quaternionEta_off e) h

variable (hG : ∀ (g : G) (x : fixedSpace e X), g • x = x)

include hG

/-- **III.(4.34) for pairs, for a trivial action on the fixed point set of the centre**: `Θ` induces
an isomorphism `H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η ≅ H*(X^C, A^C; 𝔽₂)`. -/
theorem bijective_quaternionSpecialized_of_trivial :
    Function.Bijective (quaternionSpecialized e A hη) :=
  bijective_quaternionSpecialized e hη hfin hA hx ha hfd fun n y ↦
    ⟨trivialLift hG (centralPart e A) (ZMod 2) n y,
      fibreRestriction_trivialLift hG (centralPart e A) (ZMod 2) n y⟩

/-- **The grading of III.(4.34) for pairs, for a trivial action on the fixed point set of the
centre**: `Θ` maps the part of degree `d ∈ ℤ/4` onto the sum of the groups `Hⁿ(X^C, A^C; 𝔽₂)` with
`n ≡ d` modulo four. -/
theorem quaternionSpecialized_part_of_trivial (d : ZMod 4) :
    (PairSpecialized.part (ZMod 2) (A := A) 4 d).map (quaternionSpecialized e A hη) =
      LinearMap.range
        (residueProjection (K := ZMod 2) 4 (PlainGroup (ZMod 2) (centralPart e A)) d) := by
  have key : ∀ (ζ : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2) (_ : ζ = quaternionEta e)
      (H : ∀ b x, quaternionEvaluation e A (pairAction (ZMod 2) A b x) =
        ζ b • quaternionEvaluation e A x),
      (PairSpecialized.part (ZMod 2) (A := A) (η := ζ) 4 d).map
          (ScalarQuotient.lift (quaternionEvaluation e A) H) =
        LinearMap.range
          (residueProjection (K := ZMod 2) 4 (PlainGroup (ZMod 2) (centralPart e A)) d) := by
    rintro _ rfl H
    rw [lift_eq_specializedFixed e A H]
    exact specializedFixed_part_of_trivial (centralHom e) orderTwoT_ne orderTwoS_ne
      (centralHom_smul e) (quaternionEta_restrict_bijective e hfin hA hx ha) hfd
      (quaternionEta_off e) hG d
  exact key _ (hη.toLinearMap_eq e) _

end Pair

end TopComb.FixedPointModules
