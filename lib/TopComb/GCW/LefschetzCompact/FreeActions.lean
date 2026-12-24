module

public import TopComb.GCW.LefschetzCompact.CechLefschetz
public import TopComb.GCW.LefschetzCompact.RepresentationClass
public import TopComb.TransformationGroups.OnePointAction

@[expose] public section

/-!
# Euler characteristics with compact support of free actions of finite groups

Cohomology with compact support of a locally compact Hausdorff space `X` is the Čech cohomology of
the pair `(X⁺, ∞)`, with `X⁺` the one-point compactification; more generally, a compact Hausdorff
space `Y` with a closed subset `B` gives the cohomology with compact support of `Y ∖ B`. Let a
finite group `G` act on `Y`, freely outside of the closed invariant subset `B`.

* `Cech.gradedEulerChar_eq_card_mul_of_isPGroup`: for a `p`-group `G`, if `Ȟ*(Y, B; 𝔽_p)` is
  finite-dimensional, so is `Ȟ*(Y/G, B/G; 𝔽_p)`, and `χ(Y, B; 𝔽_p) = |G| χ(Y/G, B/G; 𝔽_p)`;
* `Cech.repEulerClass_cohomologyRep_eq`: if `Ȟ*(Y, B; ℤ)` is finitely generated, then
  `∑ (-1)ⁱ [Ȟⁱ(Y, B; ℚ)] = χ(Y/G, B/G) [ℚG]` in the representation ring `R(G; ℚ)`;
* `onePointQuotientHomeomorph`: `X⁺/G ≃ₜ (X/G)⁺`, so that these statements apply to
  `(Y, B) = (X⁺, ∞)` and `(Y/G, B/G) = ((X/G)⁺, ∞)` for a free action on `X`.

See T. tom Dieck, *Transformation Groups*, III (6.17), Exercises 1 and 2 (pp. 223–225).
-/

noncomputable section

open Set Topology CategoryTheory MulAction TauCeti
open scoped Pointwise OnePoint

universe u v

namespace TopComb

namespace Cech

/-! ### Free actions of `p`-groups -/

section Normal

variable {G : Type v} [Group G] {Y : Type u} [TopologicalSpace Y] [MulAction G Y]

/-- Under `(Y/Z)/(G/Z) ≃ₜ Y/G` the images of an invariant subset `B` correspond. -/
theorem preimage_quotientQuotientHomeomorph_image (Z : Subgroup G) [Z.Normal] {B : Set Y}
    (hB : ∀ g : G, g • B ⊆ B) :
    quotientQuotientHomeomorph Y Z ⁻¹' (Quotient.mk (orbitRel G Y) '' B) =
      Quotient.mk (orbitRel (G ⧸ Z) (orbitRel.Quotient Z Y))
        '' (Quotient.mk (orbitRel Z Y) '' B) := by
  ext q
  induction q using Quotient.inductionOn with | h ξ => ?_
  induction ξ using Quotient.inductionOn with | h y => ?_
  refine Iff.trans (mk_mem_image_mk_iff hB) (Iff.trans ?_
    (mk_mem_image_mk_iff (smul_image_mk_subset Z hB)).symm)
  exact (mk_mem_image_mk_iff fun z : Z => hB z).symm

omit [TopologicalSpace Y] in
/-- If `G` acts freely outside of `B`, then `G/Z` acts freely on `Y/Z` outside of `B/Z`. -/
theorem free_quotient_of_normal (Z : Subgroup G) [Z.Normal] {B : Set Y}
    (hfree : ∀ g : G, g ≠ 1 → ∀ y ∉ B, g • y ≠ y) (a : G ⧸ Z) (ha : a ≠ 1)
    (ξ : orbitRel.Quotient Z Y) (hξ : ξ ∉ Quotient.mk (orbitRel Z Y) '' B) : a • ξ ≠ ξ := by
  intro haξ
  induction a using QuotientGroup.induction_on with | H g => ?_
  induction ξ using Quotient.inductionOn with | h y => ?_
  obtain ⟨z, hz⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact haξ))
  have hy : y ∉ B := fun hy => hξ ⟨y, hy, rfl⟩
  have hzg : ((z : G)⁻¹ * g) • y = y := by
    rw [mul_smul, inv_smul_eq_iff]
    exact hz.symm
  by_cases h1 : (z : G)⁻¹ * g = 1
  · refine ha ((QuotientGroup.eq_one_iff g).2 ?_)
    rw [← inv_mul_eq_one.1 h1]
    exact z.2
  · exact hfree _ h1 y hy hzg

end Normal

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- A graded vector space of finite total rank is finitely generated. -/
theorem gradedFG_of_tsum_rankENat_lt_top {k : Type v} [Field k] {V : ℕ → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (h : ∑' j, rankENat k (V j) < ⊤) :
    GradedFG k V := by
  refine ⟨fun i => ?_, ?_⟩
  · have hi : rankENat k (V i) < ⊤ := (le_tsum_Ici (fun j => rankENat k (V j)) i).trans_lt
      (tsum_Ici_lt_top_of_tsum_lt_top h i)
    rwa [rankENat, Cardinal.toENat_lt_top, Module.rank_lt_aleph0_iff] at hi
  · obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_tsum_Ici_lt_top
      (f := fun j => rankENat k (V j)) (n := 0)
      (tsum_Ici_lt_top_of_tsum_lt_top (f := fun j => rankENat k (V j)) h 0)
    exact ⟨N, fun i hi => Smith.subsingleton_of_rankENat_eq_zero (hN i hi.le)⟩

/-- **Free quotients by a group of prime order `p`, with coefficients `𝔽_p`**: if `K` acts freely
outside of the closed invariant set `B` and `Ȟ*(Y, B; 𝔽_p)` is finite-dimensional, so is
`Ȟ*(Y/K, B/K; 𝔽_p)`, and `χ(Y, B; 𝔽_p) = p χ(Y/K, B/K; 𝔽_p)`. -/
theorem gradedEulerChar_eq_prime_mul {K : Type v} [Group K] [Finite K] (hK : Nat.card K = p)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction K Y]
    [ContinuousConstSMul K Y] (hY : Finitistic Y) {B : Set Y} (hBc : IsClosed B)
    (hB : ∀ g : K, g • B ⊆ B) (hfree : ∀ g : K, g ≠ 1 → ∀ y ∉ B, g • y ≠ y)
    (h : GradedFG (ZMod p) fun j =>
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :
    (GradedFG (ZMod p) fun j => (cohomology PUnit.{1} (orbitRel.Quotient K Y)
        (Quotient.mk (orbitRel K Y) '' B) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) ∧
      gradedEulerChar (ZMod p)
          (fun j => (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        p * gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} (orbitRel.Quotient K Y)
          (Quotient.mk (orbitRel K Y) '' B) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨g, hg⟩ : ∃ g : K, ∀ h : K, h ∈ Subgroup.zpowers g :=
    (isCyclic_of_prime_card hK).exists_generator
  obtain ⟨-, h₂, key⟩ := floyd_euler hB (Smith.fieldCoeff.{0, u} (ZMod p)) hBc hK hg hY
    (tsum_rankENat_lt_top_of_gradedFG h)
  have hfix : (Subtype.val ⁻¹' B : Set ↥(fixedPoints K Y)) = univ := by
    refine eq_univ_of_forall fun y => by_contra fun hy => ?_
    have : Nontrivial K := by
      rw [← Finite.one_lt_card_iff_nontrivial, hK]
      exact hp.one_lt
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    exact hfree k hk y hy (y.2 k)
  have hzero : gradedEulerChar (ZMod p) (fun j => (fixedPointsCohomology K Y p
      (Smith.fieldCoeff.{0, u} (ZMod p)) B j : Type u)) = 0 := by
    rw [gradedEulerChar_eq_sum 0 fun j _ => subsingleton_cohomology_of_eq_univ hfix .rel _ j]
    rfl
  rw [hzero, mul_zero, add_zero] at key
  exact ⟨gradedFG_of_tsum_rankENat_lt_top h₂, key⟩

/-- **Free quotients by finite `p`-groups** (T. tom Dieck, *Transformation Groups*, III (6.17),
Exercise 1, p. 223): let the finite `p`-group `G` act on a paracompact Hausdorff finitistic space
`Y`, freely outside of the closed invariant set `B`. If `Ȟ*(Y, B; 𝔽_p)` is finite-dimensional, so is
`Ȟ*(Y/G, B/G; 𝔽_p)`, and `χ(Y, B; 𝔽_p) = |G| χ(Y/G, B/G; 𝔽_p)`. -/
theorem gradedEulerChar_eq_card_mul_of_isPGroup (G : Type v) [Group G] [Finite G]
    (hG : IsPGroup p G) (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (hY : Finitistic Y) {B : Set Y} (hBc : IsClosed B)
    (hB : ∀ g : G, g • B ⊆ B) (hfree : ∀ g : G, g ≠ 1 → ∀ y ∉ B, g • y ≠ y)
    (h : GradedFG (ZMod p) fun j =>
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :
    (GradedFG (ZMod p) fun j => (cohomology PUnit.{1} (orbitRel.Quotient G Y)
        (Quotient.mk (orbitRel G Y) '' B) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) ∧
      gradedEulerChar (ZMod p)
          (fun j => (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        Nat.card G * gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1}
          (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B)
            (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have hhomeo : ∀ {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] (e : Z ≃ₜ W) {C : Set Z}
      {D : Set W}, e ⁻¹' D = C →
      (GradedFG (ZMod p) fun j => (cohomology PUnit.{1} Z C
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) →
      GradedFG (ZMod p) fun j => (cohomology PUnit.{1} W D
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u) := fun e _ _ he hC =>
    hC.of_linearEquiv fun j => (cohomologyIsoOfHomeomorph .rel _ j e he).symm.toLinearEquiv
  induction hm : Nat.card G using Nat.strong_induction_on generalizing G Y with
  | _ m ih =>
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · have he : (orbitMkHomeomorphOfSubsingleton (G := G) (Y := Y)) ⁻¹'
        (Quotient.mk (orbitRel G Y) '' B) = B := by
      ext y
      exact mk_mem_image_mk_iff hB
    refine ⟨hhomeo _ he h, ?_⟩
    rw [← hm, Nat.card_unique, Nat.cast_one, one_mul,
      gradedEulerChar_cohomology_homeomorph _ orbitMkHomeomorphOfSubsingleton he]
  obtain ⟨Z, hZn, hZ⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
  have hY' := finitistic_orbitRel_quotient (G := Z) hY
  have i₁ := t2Space_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₂ := paracompactSpace_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₃ := continuousConstSMul_quotient_orbitRel (X := Y) Z
  obtain ⟨hf₁, hχ₁⟩ := gradedEulerChar_eq_prime_mul hZ hY hBc (fun z => hB z)
    (fun z hz y hy => hfree z (fun hz' => hz (Subtype.ext hz')) y hy) h
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [hZ, hm] at hmul
  obtain ⟨hf₂, hχ₂⟩ := @ih _ (hm ▸ card_quotient_lt_of_card_eq_prime Z hZ) (G ⧸ Z) _ _
    (hG.to_quotient Z) (orbitRel.Quotient Z Y) _ _ _ _ i₃ hY'
    (Quotient.mk (orbitRel Z Y) '' B) (isClosed_image_mk hBc fun z => hB z)
    (smul_image_mk_subset Z hB) (free_quotient_of_normal Z hfree) hf₁ rfl
  have he := preimage_quotientQuotientHomeomorph_image Z hB
  refine ⟨hhomeo _ he hf₂, ?_⟩
  rw [hχ₁, hχ₂, gradedEulerChar_cohomology_homeomorph _ (quotientQuotientHomeomorph Y Z) he, hmul]
  push_cast
  ring

end PGroup

/-! ### Free actions and the regular representation -/

section Regular

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hAc : IsClosed A) (hfree : ∀ g : G, g ≠ 1 → ∀ x ∉ A, g • x ≠ x)
  (h : CohomologyFG X A intCoeff.{u})

include hA h in
/-- If `(X, A)` is of finite type, then `Ȟ*(X/G, A/G; ℚ)` is finite-dimensional for every action of
a finite group `G`. -/
theorem gradedFG_cohomology_quotient_rat : GradedFG ℚ fun i =>
    (cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A)
      ratCoeff.{u} i : Type u) := by
  have := Fintype.ofFinite G
  have hunit : IsUnit (Fintype.card G : ℚ) := by
    rw [Fintype.card_eq_nat_card]
    exact (Nat.cast_ne_zero.2 Nat.card_pos.ne' : (Nat.card G : ℚ) ≠ 0).isUnit
  obtain ⟨h₁, n, hn⟩ := gradedFG_cohomology_rat h
  refine ⟨fun i => ?_, n, fun i hi => ?_⟩
  · have := h₁ i
    exact Module.Finite.of_injective _ (injective_quotientProjCohomologyMap (A := A) hA hunit)
  · have := hn i hi
    exact (injective_quotientProjCohomologyMap (A := A) hA hunit).subsingleton

include hA hAc hfree h in
/-- **Free quotients by finite groups**: if the finite group `G` acts on the compact Hausdorff space
`X`, freely outside of the closed invariant set `A`, and if `(X, A)` is of finite type, then
`χ(X, A) = |G| χ(X/G, A/G)`. -/
theorem eulerChar_eq_card_mul_quotient :
    eulerChar X A =
      Nat.card G * eulerChar (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) := by
  have := Fintype.ofFinite G
  have hsum := sum_lefschetzNumber_smul (G := G) hA h
  rw [Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _) fun g _ hg =>
    lefschetzNumber_smul_eq_zero hA h hAc hfree hg, lefschetzNumber_smul_one hA h] at hsum
  exact_mod_cast hsum

omit [T2Space X] in
/-- The character of `∑ (-1)ⁱ [Ȟⁱ(X, A; ℚ)]` at `g` is the Lefschetz number of `l_{g⁻¹}`; here `g`
acts on cohomology by the map induced by `l_{g⁻¹}`, so that `G` acts from the left. -/
theorem character_repEulerClass_cohomologyRep (h : CohomologyFG X A intCoeff.{u}) (g : G) :
    repRingCharacter ℚ G (repEulerClass fun i => cohomologyRep ratCoeff.{u} i hA) g =
      lefschetzNumber A (smulMap g⁻¹) (subset_preimage_smul hA g⁻¹) := by
  rw [character_repEulerClass _ (gradedFG_cohomology_rat h), lefschetzNumber_smul_eq_finsum hA,
    inv_inv]

include hAc hfree h in
/-- **The equivariant Euler characteristic of a free action** (T. tom Dieck, *Transformation
Groups*, III (6.17), Exercise 2, p. 224): if the finite group `G` acts on the compact Hausdorff
space `X`, freely outside of the closed invariant set `A`, and if `Ȟ*(X, A; ℤ)` is finitely
generated, then `∑ (-1)ⁱ [Ȟⁱ(X, A; ℚ)] = χ(X/G, A/G) [ℚG]` in `R(G; ℚ)`. -/
theorem repEulerClass_cohomologyRep_eq :
    repEulerClass (fun i => cohomologyRep ratCoeff.{u} i hA) =
      eulerChar (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) •
        classOfRep (Representation.leftRegular ℚ G) := by
  classical
  refine repRingCharacter_injective (funext fun g => ?_)
  rw [character_repEulerClass_cohomologyRep hA h, map_zsmul, Pi.smul_apply,
    character_classOfRep_leftRegular]
  split_ifs with hg
  · subst hg
    simp only [inv_one]
    rw [lefschetzNumber_smul_one hA h, eulerChar_eq_card_mul_quotient hA hAc hfree h, zsmul_eq_mul]
    push_cast
    ring
  · rw [lefschetzNumber_smul_eq_zero hA h hAc hfree (inv_ne_one.2 hg), smul_zero]

end Regular

end Cech

/-! ### One-point compactifications of orbit spaces -/

section OnePoint

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- **`X⁺/G ≃ₜ (X/G)⁺`** for a compact group `G` and a locally compact Hausdorff `G`-space `X`. -/
def onePointQuotientHomeomorph :
    orbitRel.Quotient G (OnePoint X) ≃ₜ OnePoint (orbitRel.Quotient G X) :=
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : LocallyCompactSpace (orbitRel.Quotient G X) :=
    locallyCompactSpace_iff_orbitRel_quotient.1 inferInstance
  have hπ : IsProperMap (Quotient.mk (orbitRel G X)) := isProperMap_orbitRel_mk
  let f : OnePoint X → OnePoint (orbitRel.Quotient G X) := OnePoint.map (Quotient.mk (orbitRel G X))
  have hf : Continuous f := OnePoint.continuous_map hπ.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.1 hπ).2)
  have hsmul : ∀ (g : G) (x : OnePoint X), f (g • x) = f x := fun g x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Quotient.sound ⟨g, rfl⟩)
  let F : orbitRel.Quotient G (OnePoint X) → OnePoint (orbitRel.Quotient G X) :=
    Quotient.lift f (by
      rintro _ x ⟨g, rfl⟩
      exact hsmul g x)
  have hF : Function.Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      intro hxy
      have hxy : f x = f y := hxy
      induction x using OnePoint.rec with
      | infty =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe y => exact absurd hxy (OnePoint.infty_ne_coe _)
      | coe x =>
        induction y using OnePoint.rec with
        | infty => exact absurd hxy (OnePoint.coe_ne_infty _)
        | coe y =>
          obtain ⟨g, hg⟩ := Quotient.exact (OnePoint.coe_injective hxy)
          exact Quotient.sound ⟨g, congrArg OnePoint.some hg⟩
    · intro q
      induction q using OnePoint.rec with
      | infty => exact ⟨Quotient.mk _ ∞, rfl⟩
      | coe q =>
        induction q using Quotient.inductionOn with | h x => ?_
        exact ⟨Quotient.mk _ (x : OnePoint X), rfl⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) (hf.quotient_lift _)

/-- Under `X⁺/G ≃ₜ (X/G)⁺` the points at infinity correspond. -/
theorem preimage_onePointQuotientHomeomorph_infty :
    onePointQuotientHomeomorph G X ⁻¹' {∞} =
      Quotient.mk (orbitRel G (OnePoint X)) '' {(∞ : OnePoint X)} := by
  have h0 : onePointQuotientHomeomorph G X (Quotient.mk _ ∞) = ∞ := rfl
  ext q
  rw [mem_preimage, mem_singleton_iff, image_singleton, mem_singleton_iff, ← h0]
  exact (onePointQuotientHomeomorph G X).injective.eq_iff

end OnePoint

namespace Cech

/-! ### Cohomology with compact support -/

section CompactSupport

/-- **Čech cohomology with compact support** of a locally compact Hausdorff space `X`: the
cohomology of the pair `(X⁺, ∞)`, with `X⁺` the one-point compactification. -/
abbrev cohomologyCompactSupport (X : Type u) [TopologicalSpace X] {R : Type} [CommRing R]
    (M : ModuleCat.{u} R) (i : ℕ) : ModuleCat.{u} R :=
  cohomology PUnit.{1} (OnePoint X) {∞} M i

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {X : Type u}
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]

omit [T2Space X] [LocallyCompactSpace X] [Finite G] [DiscreteTopology G] [TopologicalSpace G]
  [ContinuousSMul G X] [TopologicalSpace X] in
/-- The point at infinity is fixed. -/
theorem smul_infty_subset (g : G) : g • ({∞} : Set (OnePoint X)) ⊆ {∞} := by
  rintro _ ⟨_, rfl, rfl⟩
  rfl

omit [T2Space X] [LocallyCompactSpace X] [Finite G] [DiscreteTopology G] [TopologicalSpace G]
  [ContinuousSMul G X] [TopologicalSpace X] in
/-- A free action on `X` is free on `X⁺` outside of the point at infinity. -/
theorem onePoint_smul_ne (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x) (g : G) (hg : g ≠ 1) :
    ∀ y ∉ ({∞} : Set (OnePoint X)), g • y ≠ y := by
  intro y hy
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe x => exact fun h => hfree g hg x (OnePoint.coe_injective h)

/-- **Free quotients by finite `p`-groups, cohomology with compact support** (T. tom Dieck,
*Transformation Groups*, III (6.17), Exercise 1, p. 223): if the finite `p`-group `G` acts freely on
the locally compact Hausdorff space `X` and `H_c*(X; 𝔽_p)` is finite-dimensional, so is
`H_c*(X/G; 𝔽_p)`, and `χ(X; 𝔽_p) = |G| χ(X/G; 𝔽_p)`. -/
theorem gradedEulerChar_compactSupport_eq_card_mul {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x)
    (h : GradedFG (ZMod p) fun j =>
      (cohomologyCompactSupport X (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :
    (GradedFG (ZMod p) fun j => (cohomologyCompactSupport (orbitRel.Quotient G X)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) ∧
      gradedEulerChar (ZMod p) (fun j =>
          (cohomologyCompactSupport X (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        Nat.card G * gradedEulerChar (ZMod p) (fun j => (cohomologyCompactSupport
          (orbitRel.Quotient G X) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have he := preimage_onePointQuotientHomeomorph_infty G X
  obtain ⟨h₁, h₂⟩ := gradedEulerChar_eq_card_mul_of_isPGroup G hG (OnePoint X)
    finitistic_of_compactSpace isClosed_singleton smul_infty_subset (onePoint_smul_ne hfree) h
  refine ⟨h₁.of_linearEquiv fun j =>
    (cohomologyIsoOfHomeomorph .rel _ j _ he).symm.toLinearEquiv, ?_⟩
  rw [h₂, gradedEulerChar_cohomology_homeomorph _ _ he]

/-- **The equivariant Euler characteristic of a free action, cohomology with compact support** (T.
tom Dieck, *Transformation Groups*, III (6.17), Exercise 2, p. 224): if the finite group `G` acts
freely on the locally compact Hausdorff space `X` and `H_c*(X; ℤ)` is finitely generated, then
`H_c*(X/G; ℚ)` is finite-dimensional and `∑ (-1)ⁱ [H_cⁱ(X; ℚ)] = χ(X/G; ℚ) [ℚG]` in `R(G; ℚ)`. -/
theorem repEulerClass_compactSupport_eq (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x)
    (h : CohomologyFG (OnePoint X) {∞} intCoeff.{u}) :
    (GradedFG ℚ fun i =>
        (cohomologyCompactSupport (orbitRel.Quotient G X) ratCoeff.{u} i : Type u)) ∧
      repEulerClass (fun i => cohomologyRep ratCoeff.{u} i
          (smul_infty_subset (G := G) (X := X))) =
        gradedEulerChar ℚ (fun i =>
            (cohomologyCompactSupport (orbitRel.Quotient G X) ratCoeff.{u} i : Type u)) •
          classOfRep (Representation.leftRegular ℚ G) := by
  have he := preimage_onePointQuotientHomeomorph_infty G X
  refine ⟨(gradedFG_cohomology_quotient_rat (G := G) smul_infty_subset h).of_linearEquiv fun j =>
    (cohomologyIsoOfHomeomorph .rel _ j _ he).symm.toLinearEquiv, ?_⟩
  rw [repEulerClass_cohomologyRep_eq smul_infty_subset isClosed_singleton
      (onePoint_smul_ne hfree) h,
    eulerChar_eq_gradedEulerChar_rat]
  refine congrArg (· • classOfRep (Representation.leftRegular ℚ G)) (finsum_congr fun j => ?_)
  rw [(cohomologyIsoOfHomeomorph .rel ratCoeff.{u} j _ he).toLinearEquiv.finrank_eq]

end CompactSupport

end Cech

end TopComb
