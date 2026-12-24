module

public import TopComb.CechBorel.FixedPointModules.InvariantSpecialization

/-!
# Quaternion groups acting on the cohomology of the fixed points of the centre

Let `G` be a generalized quaternion group with centre `C` of order two, and let `(X, A)` be a pair
of `G`-spaces. The group `G/C` acts on `H*(X^C, A^C; 𝔽₂)`.

* The homomorphism `Θ : H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η → H*(X^C, A^C; 𝔽₂)` has values in the
  invariant classes (`TopComb.FixedPointModules.quaternionSpecialized_mem_invariants`). If it is
  surjective, the action on `H*(X^C, A^C; 𝔽₂)` is trivial
  (`TopComb.FixedPointModules.plainRep_eq_one_of_quaternionSpecialized`).
* If the groups `Hⁿ(X^C, A^C; 𝔽₂)` are projective modules over `𝔽₂[G/C]`, then `Θ` maps the part of
  degree `d` isomorphically onto `H*(X^C, A^C; 𝔽₂)^{G/C}`, for **every** `d ∈ ℤ/4`
  (`TopComb.FixedPointModules.exists_quaternionInvariantEquiv_of_projective`).

This is a part of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open QuaternionAction CyclicPairs RelativeDouble

/-! ### Restriction to a fixed subspace -/

section Fixed

open CyclicCohomologyRing (Coh)

variable {G : Type} [Group G] {ι : Cg 2 →* G} (hι : Function.Injective ι)
  (hc : ∀ (a : Cg 2) (g : G), ι a * g = g * ι a) {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1}
  (hs : s ≠ 0) {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {A : SubMulAction G X} {F : SubMulAction G X} (hF : ∀ (a : Cg 2), ∀ x ∈ F, ι a • x = x)
  (hres : Function.Bijective (PairSpecialized.map (ZMod 2) (η := centralEta ι ht hs)
    (A := A) (B := partIn A F) (Volovikov.subMulActionIncl F) fun _ h ↦ h))
  [Fintype (G ⧸ ι.range)] (hT : ∀ n, HasTraceOne ι.range (plainRep (ZMod 2) (partIn A F) n))
  {m : ℕ} (hm : 0 < m)

include hι hc hres hT hm

/-- `Θ_F` is injective on the parts of the extension of scalars, if restriction to `F` is an
isomorphism after extension of scalars and the representations on `H*(F, F ∩ A; 𝔽₂)` have
endomorphisms of trace one. -/
theorem specializedFixed_injective_part
    {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) m}
    (hu : centralEta ι ht hs (cohomologyOf m u) = 1) (d : ZMod m)
    {q : PairSpecialized (ZMod 2) A (centralEta ι ht hs)}
    (hq : q ∈ PairSpecialized.part (ZMod 2) m d) (h : specializedFixed ι ht hs A F hF q = 0) :
    q = 0 := by
  refine hres.1 (Eq.trans ?_ (map_zero _).symm)
  exact specializedEvaluation_injective_part hι hc ht hs (smul_subspace ι hF) (partIn A F) hT hm hu
    d (PairSpecialized.map_mem_part (ZMod 2) m (Volovikov.subMulActionIncl F) (fun _ h ↦ h) d hq) h

/-- Every invariant class is a value of `Θ_F` on the part of degree `d`, for every `d`. -/
theorem exists_specializedFixed_eq (hη : ∀ a, ¬ m ∣ a → ∀ b, centralEta ι ht hs
      (cohomologyOf a b) = 0) (d : ZMod m) {y : PlainTotal 2 (partIn A F)}
    (hy : y ∈ plainInvariants (ZMod 2) (partIn A F)) :
    ∃ q ∈ PairSpecialized.part (ZMod 2) (A := A) (η := centralEta ι ht hs) m d,
      specializedFixed ι ht hs A F hF q = y := by
  have := NeZero.of_pos hm
  rw [← map_specializedEvaluation_part hι hc ht hs (smul_subspace ι hF) (partIn A F) hT hm d] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have h₁ : q ∈ (PairSpecialized.part (ZMod 2) (A := A) (η := centralEta ι ht hs) m d).map
      (PairSpecialized.map (ZMod 2) (B := partIn A F) (Volovikov.subMulActionIncl F)
        fun _ h ↦ h) := by
    rw [PairSpecialized.map_part_eq hη _ _ hres d]
    exact hq
  obtain ⟨q', hq', rfl⟩ := h₁
  exact ⟨q', hq', rfl⟩

end Fixed

/-! ### Quaternion groups -/

section Quaternion

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

/-- The subgroup of order two is central. -/
theorem centralHom_mul_comm (a : Cg 2) (g : G) : centralHom e a * g = g * centralHom e a := by
  rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) a with rfl | rfl
  · rw [map_one, one_mul, mul_one]
  · rw [centralHom_generator]
    exact (Subgroup.mem_center_iff.1 (centralElement_spec e).1 g).symm

/-- The subgroup of order two is a normal subgroup. -/
instance normal_range_centralHom : (centralHom e).range.Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ g
    exact ⟨a, by rw [← centralHom_mul_comm, mul_inv_cancel_right]⟩

/-- The quotient by the subgroup of order two is finite. -/
instance fintypeQuotientCentralHom : Fintype (G ⧸ (centralHom e).range) := Fintype.ofFinite _

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The representation of `G` on `Hⁿ(X^C, A^C; 𝔽₂)`.** -/
abbrev centralRep (A : SubMulAction G X) (n : ℕ) :
    Representation (ZMod 2) G (PlainGroup (ZMod 2) (centralPart e A) n) :=
  plainRep (ZMod 2) (centralPart e A) n

/-- The subgroup of order two acts trivially on `Hⁿ(X^C, A^C; 𝔽₂)`. -/
instance isTrivial_centralRep (A : SubMulAction G X) (n : ℕ) :
    Representation.IsTrivial ((centralRep e A n).comp (centralHom e).range.subtype) where
  out := by
    rintro ⟨_, a, rfl⟩
    refine LinearMap.ext fun y ↦ ?_
    have h : smulPairMap (centralPart e A) (centralHom e a)⁻¹ = 𝟙 _ := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x : fixedSpace e X ↦
        (smulPairMap_fst_apply (centralPart e A) (centralHom e a)⁻¹ x).trans (Subtype.ext ?_))
      rw [← map_inv]
      exact x.2 a⁻¹
    change PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2))
      (smulPairMap (centralPart e A) (centralHom e a)⁻¹) n y = y
    rw [h]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (TopPair.singularCohomologyMap_id _ n)) y

variable (A : SubMulAction G X) {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
  (hη : IsPeriodicCharacter η)

/-- **The values of `Θ` are invariant** under the action of `G/C` on `H*(X^C, A^C; 𝔽₂)`. -/
theorem quaternionEvaluation_mem_invariants (x : PairTotal (ZMod 2) A) :
    quaternionEvaluation e A x ∈ plainInvariants (ZMod 2) (centralPart e A) :=
  centralPairEvaluation_mem_invariants (centralHom_injective e) (centralHom_mul_comm e)
    orderTwoT_ne orderTwoS_ne (smul_subspace (centralHom e) (centralHom_smul e)) (centralPart e A) _

/-- The values of the homomorphism of III.(4.34) are invariant classes. -/
theorem quaternionSpecialized_mem_invariants (q : PairSpecialized (ZMod 2) A η.toLinearMap) :
    quaternionSpecialized e A hη q ∈ plainInvariants (ZMod 2) (centralPart e A) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact quaternionEvaluation_mem_invariants e A x

/-- **Nontrivial actions**: if `Θ` is surjective, then `G` acts trivially on `H*(X^C, A^C; 𝔽₂)`. -/
theorem plainRep_eq_one_of_quaternionSpecialized
    (h : Function.Surjective (quaternionSpecialized e A hη)) (n : ℕ) (g : G) :
    centralRep e A n g = 1 := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨q, hq⟩ := h (PairCohomology.of n y)
  have h₁ := quaternionSpecialized_mem_invariants e A hη q
  rw [hq] at h₁
  have h₂ := mem_plainInvariants_iff.1 h₁ n g
  have h₃ : PairCohomology.of (K := ZMod 2)
      (P := pair (centralPart e A : Set (fixedSpace e X))) n y n = y := DirectSum.of_eq_same _ _
  exact (congrArg _ h₃.symm).trans (h₂.trans h₃)

variable [T2Space X] [ParacompactSpace X] {A} (hfin : Cech.Finitistic X)
  (hA : IsClosed (A : Set X)) (hx : IsBorelTaut (Fp 2) (fixedSpace e X))
  (ha : IsBorelTaut (Fp 2) (fixedSpace e A))

include hfin hA hx ha

section TraceOne

variable (hT : ∀ n, HasTraceOne (centralHom e).range (centralRep e A n))

include hT

/-- **The extension of scalars and the invariant classes**: let the representations of `G` on
`Hⁿ(X^C, A^C; 𝔽₂)` have endomorphisms of trace one relative to `C`. For every `d ∈ ℤ/4` the
homomorphism `Θ` maps the part of degree `d` of `H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η`
isomorphically onto the space `H*(X^C, A^C; 𝔽₂)^G` of all invariant classes. -/
theorem exists_quaternionInvariantEquiv (d : ZMod 4) :
    ∃ E : PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 d ≃ₗ[ZMod 2]
        plainInvariants (ZMod 2) (centralPart e A),
      ∀ q, (E q : PlainTotal 2 (centralPart e A)) = quaternionSpecialized e A hη q := by
  let P : Submodule (ZMod 2) (PairSpecialized (ZMod 2) A η.toLinearMap) :=
    PairSpecialized.part (ZMod 2) 4 d
  let L : P →ₗ[ZMod 2] plainInvariants (ZMod 2) (centralPart e A) :=
    (quaternionSpecialized e A hη ∘ₗ P.subtype).codRestrict _
      fun q ↦ quaternionSpecialized_mem_invariants e A hη q
  suffices h : (∀ q ∈ P, quaternionSpecialized e A hη q = 0 → q = 0) ∧
      plainInvariants (ZMod 2) (centralPart e A) ≤ P.map (quaternionSpecialized e A hη) by
    refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero _).2 fun q hq ↦ ?_, ?_⟩,
      fun q ↦ rfl⟩
    · exact Subtype.ext (h.1 q q.2 (congrArg Subtype.val hq))
    · rintro ⟨y, hy⟩
      obtain ⟨q, hq, rfl⟩ := h.2 hy
      exact ⟨⟨q, hq⟩, rfl⟩
  have key : ∀ (ζ : BaseRing (ZMod 2) G →ₗ[ZMod 2] ZMod 2) (_ : ζ = quaternionEta e)
      (H : ∀ b x, quaternionEvaluation e A (pairAction (ZMod 2) A b x) =
        ζ b • quaternionEvaluation e A x),
      (∀ q ∈ PairSpecialized.part (ZMod 2) (A := A) (η := ζ) 4 d,
        ScalarQuotient.lift (quaternionEvaluation e A) H q = 0 → q = 0) ∧
      plainInvariants (ZMod 2) (centralPart e A) ≤
        (PairSpecialized.part (ZMod 2) (A := A) (η := ζ) 4 d).map
          (ScalarQuotient.lift (quaternionEvaluation e A) H) := by
    rintro _ rfl H
    rw [lift_eq_specializedFixed e A H]
    have hres := quaternionEta_restrict_bijective e hfin hA hx ha
    obtain ⟨u, hu⟩ := exists_quaternionEta_eq_one e
    exact ⟨fun q hq h ↦ specializedFixed_injective_part (centralHom_injective e)
        (centralHom_mul_comm e) orderTwoT_ne orderTwoS_ne (centralHom_smul e) hres hT (by decide) hu
        d hq h,
      fun y hy ↦ exists_specializedFixed_eq (centralHom_injective e) (centralHom_mul_comm e)
        orderTwoT_ne orderTwoS_ne (centralHom_smul e) hres hT (by decide) (quaternionEta_off e) d
        hy⟩
  exact key _ (hη.toLinearMap_eq e) _

end TraceOne

/-- **III.(4.34) for a projective module of cohomology classes**: let the groups
`Hⁿ(X^C, A^C; 𝔽₂)` be projective modules over the group ring `𝔽₂[G/C]`. For every `d ∈ ℤ/4` the
homomorphism `Θ` maps the part of degree `d` of `H*_G(X, A; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η`
isomorphically onto the space `H*(X^C, A^C; 𝔽₂)^{G/C}` of all invariant classes. -/
theorem exists_quaternionInvariantEquiv_of_projective
    (hP : ∀ n, Module.Projective (MonoidAlgebra (ZMod 2) (G ⧸ (centralHom e).range))
      ((centralRep e A n).ofQuotient (centralHom e).range).asModule) (d : ZMod 4) :
    ∃ E : PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 d ≃ₗ[ZMod 2]
        plainInvariants (ZMod 2) (centralPart e A),
      ∀ q, (E q : PlainTotal 2 (centralPart e A)) = quaternionSpecialized e A hη q :=
  exists_quaternionInvariantEquiv e hη hfin hA hx ha
    (fun n ↦ hasTraceOne_of_projective (centralRep e A n) (hP n)) d

end Quaternion

end TopComb.FixedPointModules
