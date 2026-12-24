module

public import TopComb.Cohomology.BorelDimension.QuaternionClass
public import TopComb.Cohomology.BorelInduction
public import TopComb.Cohomology.QuaternionGrading

/-!
# Specialization for the homogeneous space of the center of a quaternion group

Let `G` be a generalized quaternion group with center `C` of order two and `X = G/C`, written as the
twisted product `G ×_C pt`. Then `H*_G(X; 𝔽₂) ≅ H*(BC; 𝔽₂)`, on which the classes of `H*(BG; 𝔽₂)` of
degree not divisible by four act by zero. The specialization of `H*_G(X)` at a homomorphism
`η : H*(BG) → 𝔽₂` with `η(t) = 1` is therefore not zero in any degree modulo four, whereas the
ordinary cohomology of the finite discrete space `X = X^C` is concentrated in degree zero.

* `TopComb.QuaternionAction.Specialization.Evaluation.eq_zero_of_value_eq_zero`: an evaluation is
  injective in the degrees divisible by four;
* `TopComb.QuaternionAction.specializedGrade_coset_ne_zero`;
* `TopComb.QuaternionAction.ordinaryGrade_eq_zero`;
* `TopComb.QuaternionAction.isEmpty_gradedEquiv_coset`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Topology Set
open scoped MonoidalCategory

namespace TopComb.QuaternionAction

open BorelEuler BorelDimension
open Volovikov.Periodicity (Fp Cg)
open BorelCyclicDegrees (H)
open Specialization

/-! ### The coset space -/

section Space

variable {G : Type} [Group G] (K : Subgroup G)

theorem coset_surjective : Function.Surjective
    fun g : G ↦ (TwistedProduct.mk g PUnit.unit : TwistedProduct K PUnit.{1}) := fun z ↦ by
  induction z using TwistedProduct.ind with
  | hp g a => exact ⟨g, rfl⟩

instance [Finite G] : Finite (TwistedProduct K PUnit.{1}) :=
  Finite.of_surjective _ (coset_surjective K)

instance [TopologicalSpace G] [DiscreteTopology G] :
    DiscreteTopology (TwistedProduct K PUnit.{1}) :=
  discreteTopology_iff_forall_isOpen.2 fun _ ↦
    (TwistedProduct.isOpenQuotientMap_mk' (H := K) (A := PUnit.{1})).isQuotientMap.isOpen_preimage.1
      (isOpen_discrete _)

end Space

/-! ### Restriction to the subgroup -/

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (K : Subgroup G)

/-- The map `BC → EC ×_C pt`, `[x] ↦ [x, pt]`. -/
def pointBorelMap (C : Type) [Group C] [MulAction C PUnit.{1}] :
    C(classifyingSpace C, borelSpace C PUnit.{1}) :=
  classifyingSpaceLift ⟨fun x ↦ borelMk C x PUnit.unit, by
    exact continuous_quotient_mk'.comp (by fun_prop)⟩ fun g x ↦ borelMk_smul_diag g x PUnit.unit

theorem borelBaseProj_pointBorelMap (C : Type) [Group C] [MulAction C PUnit.{1}] :
    (borelBaseProj C PUnit.{1}).comp (pointBorelMap C) = ContinuousMap.id _ := by
  ext y
  obtain ⟨y, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj C).surjective y
  refine (congrArg (borelBaseProj C PUnit.{1}) (classifyingSpaceLift_apply _ _ y)).trans ?_
  exact borelBaseProj_mk y PUnit.unit

/-- The map `BC → EG ×_G (G ×_C pt)`. -/
def cosetBorelMap : C(classifyingSpace K, borelSpace G (TwistedProduct K PUnit.{1})) :=
  (borelInductionMap K PUnit.{1}).comp (pointBorelMap K)

theorem borelBaseProj_cosetBorelMap :
    (borelBaseProj G (TwistedProduct K PUnit.{1})).comp (cosetBorelMap K) =
      K.subtype.classifyingSpaceMap := by
  have h := borelBaseProj_comp_borelChangeOfGroup (X := TwistedProduct K PUnit.{1}) K.subtype
        ⟨fun x => TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩
        fun k x => TwistedProduct.mk_one_smul k x
  rw [cosetBorelMap, ← ContinuousMap.comp_assoc]
  refine (congrArg (·.comp (pointBorelMap K)) h).trans ?_
  rw [ContinuousMap.comp_assoc, borelBaseProj_pointBorelMap, ContinuousMap.comp_id]

/-- `H*_G(G ×_C pt) → H*(BC)` is surjective. -/
theorem surjective_cosetBorelMap (n : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (TopCat.ofHom (cosetBorelMap K)) n) := by
  intro z
  obtain ⟨v, hv⟩ := (bijective_borelInduction K PUnit.{1} (ZMod 2) n).2
    (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj K PUnit.{1})) n z)
  refine ⟨v, ?_⟩
  rw [cosetBorelMap, Volovikov.singularCohomologyMap_ofHom_comp_apply]
  refine (congrArg _ hv).trans ?_
  rw [← Volovikov.singularCohomologyMap_ofHom_comp_apply, borelBaseProj_pointBorelMap]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) z

end Restriction

/-! ### Evaluations -/

section Evaluations

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))
  {s : DegreeFour G} (η : Evaluation G s)

include e in
/-- A homomorphism `η : H*(BG; 𝔽₂) → 𝔽₂` with value one on a class of degree four is injective in
the degrees divisible by four. -/
theorem Specialization.Evaluation.eq_zero_of_value_eq_zero {i : ℕ} (hi : 4 ∣ i) {x : Coh G i}
    (hx : η.value i x = 0) : x = 0 := by
  obtain ⟨t, ht, -⟩ := exists_periodicClass e
  have ht1 : η.value 4 t ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := (ht 0).2 s
    exact zero_ne_one (((η.mul _ t y).trans (by rw [h0, zero_mul])).symm.trans
      ((congrArg (η.value 4) hy).trans η.period))
  obtain ⟨d, rfl⟩ := hi
  induction d with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_smul_unit (G := G) (k := ZMod 2) x
    have h1 : η.value 0 (c • (BG G).singularCohomologyZeroOne) = c := by
      rw [map_smul, η.unit, smul_eq_mul, mul_one]
    rw [h1.symm.trans hx, zero_smul]
  | succ d ih =>
    generalize hj : 4 * (d + 1) = j at x hx
    obtain rfl : j = 4 + 4 * d := by omega
    obtain ⟨y, rfl⟩ := (ht _).2 x
    rw [ih ((mul_eq_zero.1 ((η.mul rfl t y).symm.trans hx)).resolve_left ht1), map_zero]

end Evaluations

/-! ### The cohomology of the group of order two has no zero divisors -/

/-- A nonzero class of `H*(Bℤ/2; 𝔽₂)` is not a zero divisor. -/
theorem injective_cup_order_two {a b c : ℕ} (h : a + b = c) {u : Coh (Cg 2) a} (hu : u ≠ 0) :
    Function.Injective (cup (Cg 2) a b c h u) := by
  have : Nontrivial (CyclicCohomologyRing.Coh 2 1) := (Module.finrank_pos_iff (R := ZMod 2)).1
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨s, hs⟩ := exists_ne (0 : CyclicCohomologyRing.Coh 2 1)
  refine CyclicCohomologyRing.injective_cup_of_ne_zero 2 (CyclicCohomologyRing.sPow 2 s a) u
    ?_ hu h
  clear hu u h
  induction a with
  | zero =>
    intro i m h x y hxy
    obtain rfl : i = m := by omega
    exact (CyclicCohomologyRing.one_cup 2 h x).symm.trans
      (hxy.trans (CyclicCohomologyRing.one_cup 2 h y))
  | succ a ih =>
    intro i m h x y hxy
    refine ih i (a + i) rfl ((CyclicCohomologyRing.bijective_cup_of_ne_zero_one hs
      (show 1 + (a + i) = m by omega)).1 ?_)
    have hh (z) := CyclicCohomologyRing.cup_assoc 2 (show 1 + a = a + 1 by omega) h rfl
      (show 1 + (a + i) = m by omega) s (CyclicCohomologyRing.sPow 2 s a) z
    exact (hh x).symm.trans (hxy.trans (hh y))

/-! ### The specialization of the coset space -/

section Coset

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {k : ℕ}
  (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

/-- The coset space `G/C` of the center `C`, written as `G ×_C pt`. -/
abbrev CenterCoset : Type := TwistedProduct (centralHom e).range PUnit.{1}

/-- The map `Bℤ/2 → EG ×_G G/C` over `BG`. -/
def centerCosetMap : C(classifyingSpace (Cg 2), borelSpace G (CenterCoset e)) :=
  (cosetBorelMap (centralHom e).range).comp (centralHom e).rangeRestrict.classifyingSpaceMap

theorem borelBaseProj_centerCosetMap :
    (borelBaseProj G (CenterCoset e)).comp (centerCosetMap e) =
      (centralHom e).classifyingSpaceMap := by
  rw [centerCosetMap, ← ContinuousMap.comp_assoc, borelBaseProj_cosetBorelMap,
    ← MonoidHom.classifyingSpaceMap_comp, MonoidHom.subtype_comp_rangeRestrict]

/-- The restriction `H*_G(G/C) → H*(Bℤ/2)`. -/
def centerCosetRes (n : ℕ) : H 2 (Base G (CenterCoset e)) n →ₗ[ZMod 2] Coh (Cg 2) n :=
  (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (TopCat.ofHom (centerCosetMap e)) n).hom

theorem surjective_centerCosetRes (n : ℕ) : Function.Surjective (centerCosetRes e n) := by
  let ψ : Cg 2 ≃* (centralHom e).range := MonoidHom.ofInjective (centralHom_injective e)
  have h (z : Coh (Cg 2) n) : ∃ w : Coh (centralHom e).range n, TopCat.singularCohomologyMap
      (TopCat.ofHom (centralHom e).rangeRestrict.classifyingSpaceMap) n w = z := by
    refine ⟨TopCat.singularCohomologyMap
      (TopCat.ofHom ψ.symm.toMonoidHom.classifyingSpaceMap) n z, ?_⟩
    rw [← Volovikov.singularCohomologyMap_ofHom_comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
      show ψ.symm.toMonoidHom.comp (centralHom e).rangeRestrict = MonoidHom.id _ from
        MonoidHom.ext fun a ↦ ψ.symm_apply_apply a, MonoidHom.classifyingSpaceMap_id]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) z
  intro z
  obtain ⟨w, rfl⟩ := h z
  obtain ⟨v, rfl⟩ := surjective_cosetBorelMap (centralHom e).range n w
  exact ⟨v, Volovikov.singularCohomologyMap_ofHom_comp_apply _ _ _ _⟩

theorem centerCosetRes_action {a b c : ℕ} (h : a + b = c) (u : Coh G a)
    (x : H 2 (Base G (CenterCoset e)) b) :
    centerCosetRes e c (action G (CenterCoset e) u b c h x) =
      cup (Cg 2) a b c h (resCenter e a u) (centerCosetRes e b x) := by
  refine (TopCat.singularCup_naturality ..).symm.trans ?_
  refine congrArg (fun z ↦ cup (Cg 2) a b c h z (centerCosetRes e b x)) ?_
  refine (Volovikov.singularCohomologyMap_ofHom_comp_apply _ _ _ _).symm.trans ?_
  rw [borelBaseProj_centerCosetMap]

variable {s : DegreeFour G} (η : Evaluation G s)

/-- The specialization of `H*_G(G/C)` is not zero in any residue class of degrees. -/
theorem specializedGrade_coset_ne_zero (i : ℕ) :
    ∃ z ∈ LinearMap.range (specializedGrade G η (CenterCoset e) (i : ZMod 4)), z ≠ 0 := by
  let κ (n : ℕ) : Coh (Cg 2) n ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofFinrankEq _ _
    ((CyclicCohomologyRing.finrank_coh 2 n).trans (Module.finrank_self _).symm)
  let f (n : ℕ) : H 2 (Base G (CenterCoset e)) n →ₗ[ZMod 2] ZMod 2 :=
    (κ n).toLinearMap.comp (centerCosetRes e n)
  obtain ⟨t, ht, ht'⟩ := exists_periodicClass e
  have h01 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hf (a b c : ℕ) (h : a + b = c) (u : Coh G a) (x : H 2 (Base G (CenterCoset e)) b) :
      f c (action G (CenterCoset e) u b c h x) = η.value a u • f b x := by
    refine h01 _ _ ?_
    change κ c (centerCosetRes e c _) = 0 ↔ η.value a u * κ b (centerCosetRes e b x) = 0
    rw [centerCosetRes_action, mul_eq_zero, LinearEquiv.map_eq_zero_iff,
      LinearEquiv.map_eq_zero_iff]
    by_cases ha : 4 ∣ a
    · constructor
      · intro h0
        by_cases hu : u = 0
        · exact .inl (by rw [hu, map_zero])
        · refine .inr (injective_cup_order_two h (fun h1 ↦ hu ?_) (h0.trans (map_zero _).symm))
          exact resCenter_injective e ht ht' ha h1
      · rintro (h0 | h0)
        · rw [η.eq_zero_of_value_eq_zero e ha h0, map_zero, map_zero, LinearMap.zero_apply]
        · rw [h0, map_zero]
    · have h1 : resCenter e a u = 0 := restrict_center_eq_zero e ha u
      rw [h1, map_zero, LinearMap.zero_apply]
      exact iff_of_true rfl (.inl (η.off ha u))
  obtain ⟨x, hx⟩ := surjective_centerCosetRes e i ((κ i).symm 1)
  refine ⟨specialize G η _ i x, ⟨specialize G η _ i x, ?_⟩, fun h0 ↦ ?_⟩
  · rw [specializedGrade_apply, gradeCoeff, ite_eq_left rfl, one_smul]
  · have h1 := liftSpecialized_apply G η _ f hf i x
    rw [h0, map_zero] at h1
    have h2 : f i x = 1 := (congrArg (κ i) hx).trans ((κ i).apply_symm_apply 1)
    exact zero_ne_one (h1.trans h2)

/-- The ordinary cohomology of a finite discrete space is concentrated in degree zero. -/
theorem ordinaryGrade_eq_zero (F : Type) [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    {d : ZMod 4} (hd : d ≠ 0) : ordinaryGrade F d = 0 := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
  refine (ordinaryGrade_apply F d i x).trans ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [gradeCoeff, Nat.cast_zero, ite_eq_right hd.symm, zero_smul]
    rfl
  · have hF (y : F) : ∃ j ≤ 0, IsLocallyEuclideanAt y j :=
      ⟨0, le_rfl, fun _ ↦ y, .of_continuous_injective_isOpenMap continuous_const
        (Function.injective_of_subsingleton _) fun _ _ ↦ isOpen_discrete _, 0, rfl⟩
    have := subsingleton_singularCohomology_of_isLocallyEuclideanAt hF (ZMod 2) hi
    rw [show x = 0 from Subsingleton.elim (α := (TopCat.of F).singularCohomology (Fp 2) (ZMod 2)
      (Fp 2) i) _ _, map_zero, smul_zero, map_zero]

/-- **The specialization at the center for `X = G/C`.** The space `X` is finite and discrete, and it
is its own fixed space `X^C`. For every evaluation `η` and every residue class `d ≠ 0` of degrees
modulo four, the part of degree `d` of the specialization of `H*_G(X)` is not isomorphic to the part
of degree `d` of `H*(X^C)`. -/
theorem isEmpty_gradedEquiv_coset {d : ZMod 4} (hd : d ≠ 0) :
    IsEmpty (LinearMap.range (specializedGrade G η (CenterCoset e) d) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryGrade (fixedSpace e (CenterCoset e)) d)) := by
  refine ⟨fun E ↦ ?_⟩
  obtain ⟨z, hz, h0⟩ := specializedGrade_coset_ne_zero e η d.val
  rw [ZMod.natCast_zmod_val] at hz
  have : DiscreteTopology (fixedSpace e (CenterCoset e)) :=
    inferInstanceAs (DiscreteTopology {x // x ∈ fixedSpace e (CenterCoset e)})
  have : Finite (fixedSpace e (CenterCoset e)) :=
    inferInstanceAs (Finite {x // x ∈ fixedSpace e (CenterCoset e)})
  obtain ⟨w, hw⟩ := (E ⟨z, hz⟩).2
  have h1 : E ⟨z, hz⟩ = 0 := Subtype.ext (hw.symm.trans (by
    rw [ordinaryGrade_eq_zero _ hd]; rfl))
  exact h0 (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff E).1 h1))

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Every point of `G/C` is fixed by the center. -/
theorem mem_fixedSpace_coset (x : CenterCoset e) : x ∈ fixedSpace e (CenterCoset e) := by
  obtain ⟨g, rfl⟩ := coset_surjective _ x
  intro a
  refine (TwistedProduct.smul_mk (H := (centralHom e).range) (A := PUnit.{1})
    (centralHom e a) g PUnit.unit).trans ?_
  have hc : centralHom e a * g = g * centralHom e a := by
    rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) a with rfl | rfl
    · rw [map_one, one_mul, mul_one]
    · rw [centralHom_generator]
      exact (Subgroup.mem_center_iff.1 (centralElement_spec e).1 g).symm
  rw [hc]
  exact TwistedProduct.mk_mul_smul (H := (centralHom e).range) (A := PUnit.{1}) g
    ⟨centralHom e a, a, rfl⟩ PUnit.unit

end Coset

end TopComb.QuaternionAction
