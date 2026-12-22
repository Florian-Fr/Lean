module

public import TopComb.Cech.FreeActions
public import TopComb.Cech.SmithFixedNaturality
import TopComb.Cech.QuotientIntegral

/-!
# The semifree action obstruction for an elementary abelian group of rank two

Let `A` and `B` be distinct subgroups of order `p`. For a semifree action, the map
`X → X/A` is a homeomorphism on `B`-fixed sets. If these are mod p cohomology spheres
of dimension smaller than that of `X`, the Smith connecting maps for `B` imply that
the projection acts nontrivially on top cohomology. The Smith sequence for `A` forces
it to vanish.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech

open CategoryTheory MulAction Set
open scoped Pointwise

universe u

section SmithMaps

variable {G : Type*} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [T2Space Y] [ParacompactSpace X] [ParacompactSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
  {S : Set X} {T : Set Y} (hS : ∀ c : G, c • S ⊆ S) (hT : ∀ c : G, c • T ⊆ T)
  (hST : S ⊆ f ⁻¹' T) (hSc : IsClosed S) (hTc : IsClosed T)
  {p : ℕ} [Fact p.Prime] {g : G} (M : ModuleCat.{u} (ZMod p))
  (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hSc hG hg in
/-- If the fixed pair has zero cohomology in degree `n`, the generator acts trivially on
`Ȟⁿ(X, S; M)` and `Ȟⁿ⁺¹_τ(X, S; M)` vanishes, the orbit projection induces the zero map in
degree `n`. The coefficient module can be any vector space over `𝔽_p`. -/
theorem orbitProjectionCohomology_eq_zero_of_subsingleton {n : ℕ}
    (hfix : Subsingleton (fixedPointsCohomology G X p M S n))
    (htriv : cohomologySmul hS .rel M n g = 𝟙 _)
    (hτ : Subsingleton (smithCohomology G X hS .rel p g 1 M (n + 1))) :
    orbitProjectionCohomology (G := G) (A := S) M n = 0 := by
  have hp1 := Smith.one_le_prime_sub_one p
  have hσ : smithCohomologyProjection G X hS .rel p g M (p - 1) n = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨x, rfl⟩ := surjective_smithInclusionFst hS hSc M hG hg rfl le_rfl hp1 n hτ z
    exact smithCohomologyProjection_inclusion_eq_zero hS .rel g M n htriv hp1 x
  have : Epi (orbitTripleProjection hS M n) := (ModuleCat.epi_iff_surjective _).mpr fun z =>
    (exact_orbitTripleProjection_restriction hS M hSc n z).mp (Subsingleton.elim _ _)
  rw [← cancel_epi (orbitTripleProjection hS M n),
    orbitTripleProjection_comp_orbitProjectionCohomology hS M hG hg, hσ]
  simp

include hS hSc hTc hG hg in
/-- A class in the fixed set which cannot come from the space starts a nonzero
chain of Smith classes. An equivariant map which hits that class and whose source
and target have the indicated cohomological gaps cannot vanish in degree `n`. -/
theorem cohomologyMap_ne_zero_of_smith_fixed {r n : ℕ} (hrn : r < n)
    (hr : rankENat (ZMod p) (cohomology PUnit.{1} X S M r) <
      rankENat (ZMod p) (fixedPointsCohomology G X p M S r))
    (hsurj : Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M r
      (continuous_fixedPointsRestrict hfe hf) (fun _ _ => rfl)
      (preimage_subset_fixedPointsRestrict hfe hST)).hom)
    (hX : ∀ m, r < m → m < n → Subsingleton (cohomology PUnit.{1} X S M m))
    (hY : ∀ i, 1 ≤ i → i ≤ p - 1 → Subsingleton (smithCohomology G Y hT .rel p g i M (n + 1))) :
    cohomologyMap .rel M n hf hfe hST ≠ 0 := by
  have hp1 := Smith.one_le_prime_sub_one p
  have hex : ∃ z, smithConnectingInr hS hSc M hG hg hp1 le_rfl r z ≠ 0 := by
    by_contra! hv
    let l := LinearMap.snd (ZMod p) _ _ ∘ₗ (smithCohomologyFixedInclusion G X hS p g M hSc
      (p - (p - 1)) r).hom
    have hl : Function.Surjective l := by
      intro z
      obtain ⟨y, hy⟩ := (exact_smithCohomologyFixedInclusion_connecting X hS p M hSc hG hg
        hp1 le_rfl r (0, z)).mp (hv z)
      exact ⟨y, congrArg Prod.snd hy⟩
    apply hr.not_ge
    rw [← rankENat_congr (cohomologyIsoCovering (G := G) .rel S M r).toLinearEquiv]
    exact OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _ hl)
  obtain ⟨z, hz⟩ := hex
  obtain ⟨y, rfl⟩ := hsurj z
  have claim : ∀ k, r + 1 + k ≤ n →
      ∃ w : smithCohomology G Y hT .rel p g (smithChainIndex p k) M (r + 1 + k),
        (smithCohomologyMap .rel p g (smithChainIndex p k) M (r + 1 + k) hf hfe hST hS hT).hom w
          ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨smithConnectingInr hT hTc M hG hg hp1 le_rfl r y, ?_⟩
      rw [smithConnectingInr_naturality_map hf hfe hS hT hST hSc hTc M hG hg hp1 le_rfl r y] at hz
      exact hz
    | succ k ih =>
      intro h
      obtain ⟨w, hw⟩ := ih (by omega)
      obtain ⟨hi, hip⟩ := smithChainIndex_mem p (k + 1)
      have hij := smithChainIndex_eq p k
      refine ⟨smithConnectingInl hT hTc M hG hg hij hi hip (r + 1 + k) w, fun hzero => hw ?_⟩
      apply injective_smithConnectingInl hS hSc M hG hg hij hi hip (r + 1 + k)
        (hX _ (by omega) (by omega))
      rw [map_zero, smithConnectingInl_naturality_map hf hfe hS hT hST hSc hTc M hG hg hij hi hip]
      exact hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrn
  obtain ⟨w, hw⟩ := claim k le_rfl
  obtain ⟨hi, hip⟩ := smithChainIndex_mem p (k + 1)
  obtain ⟨v, rfl⟩ := surjective_smithInclusionFst hT hTc M hG hg (smithChainIndex_eq p k)
    hi hip _ (hY _ hi hip) w
  intro hzero
  apply hw
  rw [← smithInclusionFst_naturality_map hf hfe hS hT hST hSc hTc M, hzero,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

end SmithMaps

section Semifree

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]
  (hsemi : ∀ (g : G) (x : X), g ≠ 1 → g • x = x → x ∈ fixedPoints G X)

include hsemi

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
    [Finite G] in
private theorem fixed_eq_of_semifree (A : Subgroup G) {a : A} (ha : a ≠ 1) :
    fixedPoints A X = fixedPoints G X := by
  ext x
  exact ⟨fun h => hsemi a x (fun h' => ha (Subtype.ext h')) (h a), fun h c => h c⟩

omit [ParacompactSpace X] in
/-- For `B` generated by `b ∉ A`, the orbit map identifies the two `B`-fixed sets.
A fixed orbit contains a point fixed by an element of the coset `A b`. -/
private theorem fixed_orbit_equiv_of_semifree (A : Subgroup G) [A.Normal] (B : Subgroup G)
    {b : B} (hb : (b : G) ∉ A) [MulAction B (orbitRel.Quotient A X)]
    (hfe : ∀ (c : B) (x : X), Quotient.mk (orbitRel A X) (c • x) =
      c • Quotient.mk (orbitRel A X) x) :
    ∃ e : fixedPoints B X ≃ₜ fixedPoints B (orbitRel.Quotient A X),
      ⇑e = fixedPointsRestrict hfe := by
  have hb1 : b ≠ 1 := fun h => hb (by rw [h]; exact A.one_mem)
  have hbij : Function.Bijective (fixedPointsRestrict hfe) := by
    constructor
    · intro x y h
      have hy : (y : X) ∈ fixedPoints G X := (fixed_eq_of_semifree hsemi B hb1) ▸ y.property
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        (Quotient.exact (show Quotient.mk (orbitRel A X) x.val =
          Quotient.mk (orbitRel A X) y.val from congrArg Subtype.val h)))
      exact Subtype.ext (ha.symm.trans (hy a))
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h x =>
        have he := (hfe b x).trans (hq b)
        obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact he))
        have hne : (a : G)⁻¹ * b ≠ 1 := fun h => hb (by
          rw [← inv_mul_eq_one.mp h]; exact a.property)
        have hfix := hsemi ((a : G)⁻¹ * b) x hne (by
          rw [mul_smul, ← show (a : G) • x = (b : G) • x from ha, inv_smul_smul])
        exact ⟨⟨x, fun c => hfix c⟩, rfl⟩
  have hc : IsClosedMap (Quotient.mk (orbitRel A X)) := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have : CompactSpace A := Finite.compactSpace
    have : ContinuousSMul A X :=
      ⟨continuous_prod_of_discrete_left.mpr fun c => continuous_const_smul c⟩
    exact isClosedMap_orbitRel_mk
  have hclosed : IsClosed (fixedPoints B X) := by
    rw [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  have hc' : IsClosedMap (fixedPointsRestrict hfe) :=
    (hc.comp hclosed.isClosedMap_subtype_val).codRestrict fun x => (fixedPointsRestrict hfe x).property
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    (continuous_fixedPointsRestrict hfe continuous_quotient_mk') hc', rfl⟩

private theorem false_of_semifree_of_lt (hX : Finitistic X) (A : Subgroup G) [A.Normal]
    (hA : Nat.card A = p) {b : G} (hbA : b ∉ A) (hbp : b ^ p = 1) {r n : ℕ} (hrn : r < n)
    (hsph : IsModCohomologySphere p X n)
    (hfix : IsModCohomologySphere p (fixedPoints G X) r) : False := by
  let M := Smith.fieldCoeff.{0, u} (ZMod p)
  have h0A : ∀ c : A, c • (∅ : Set X) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have : T2Space (orbitRel.Quotient A X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient A X) := paracompactSpace_orbitRel_quotient_of_finite
  have hXN : ∀ m, n + 1 ≤ m → Subsingleton (cohomology PUnit.{1} X ∅ M m) :=
    fun _ _ => subsingleton_of_isModCohomologySphere hsph (by omega) (by omega)
  have hYN := subsingleton_quotient_modCohomology_of_finitistic hA hX isClosed_empty h0A
    (n := n) hXN
  -- The first Smith sequence forces the map on top cohomology to vanish.
  obtain ⟨a, ha⟩ := Smith.exists_generator_of_card_eq_prime hA
  have hfixA : IsModCohomologySphere p (fixedPoints A X) r := by
    rw [fixed_eq_of_semifree hsemi A (Smith.ne_one_of_generator hA ha)]
    exact hfix
  have hvan : Subsingleton (cohomology PUnit.{1} ↥(fixedPoints A X)
      (Subtype.val ⁻¹' (∅ : Set X)) M n) := by
    rw [preimage_empty]
    exact subsingleton_of_isModCohomologySphere hfixA (by omega) (by omega)
  have hap : a ^ p = 1 := by rw [← hA]; exact pow_card_eq_one'
  have htriv := cohomologySmul_eq_id_of_rank_eq_one h0A .rel n M hap
    (rank_cohomology_of_isModCohomologySphere hsph (by omega) (Or.inr rfl))
  have hτ : Subsingleton (smithCohomology A X h0A .rel p a 1 M (n + 1)) :=
    subsingleton_smithCohomology_of_finitistic h0A .rel _ hA ha hX hXN le_rfl
      (Smith.one_le_prime_sub_one p) le_rfl
  have hzero := orbitProjectionCohomology_eq_zero_of_subsingleton h0A isClosed_empty M hA ha
    hvan htriv hτ
  -- The second group acts on X and its orbit space.
  let B := Subgroup.zpowers b
  let b' : B := ⟨b, Subgroup.mem_zpowers b⟩
  have hb1 : b ≠ 1 := fun h => hbA (h ▸ A.one_mem)
  have hB : Nat.card B = p := by rw [Nat.card_zpowers, orderOf_eq_prime hbp hb1]
  have hgB : ∀ h : B, h ∈ Subgroup.zpowers b' := Smith.mem_zpowers_self_zpowers b
  have hb'1 : b' ≠ 1 := fun h => hb1 (congrArg Subtype.val h)
  let φ : B →* G ⧸ A := (QuotientGroup.mk' A).comp B.subtype
  let _ : MulAction B (orbitRel.Quotient A X) := MulAction.compHom _ φ
  have : ContinuousConstSMul B (orbitRel.Quotient A X) :=
    ⟨fun c => continuous_const_smul (φ c)⟩
  have hf : Continuous (Quotient.mk (orbitRel A X)) := continuous_quotient_mk'
  have hfe : ∀ (c : B) (x : X), Quotient.mk (orbitRel A X) (c • x) =
      c • Quotient.mk (orbitRel A X) x := fun _ _ => rfl
  have hST : (∅ : Set X) ⊆ Quotient.mk (orbitRel A X) ⁻¹' (Quotient.mk (orbitRel A X) '' ∅) :=
    subset_preimage_image _ _
  have h0B : ∀ c : B, c • (∅ : Set X) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have hT : ∀ c : B, c • (Quotient.mk (orbitRel A X) '' (∅ : Set X)) ⊆
      Quotient.mk (orbitRel A X) '' (∅ : Set X) := fun c => by simp
  have hfixB : IsModCohomologySphere p (fixedPoints B X) r := by
    rw [fixed_eq_of_semifree hsemi B hb'1]
    exact hfix
  have hr : rankENat (ZMod p) (cohomology PUnit.{1} X ∅ M r) <
      rankENat (ZMod p) (fixedPointsCohomology B X p M ∅ r) := by
    unfold fixedPointsCohomology
    rw [preimage_empty, hsph r, hfixB r]
    by_cases h : r = 0 <;> simp [h, hrn.ne, show 0 ≠ n by omega]
  obtain ⟨e, he⟩ := fixed_orbit_equiv_of_semifree hsemi A B (b := b') hbA hfe
  have hsurj : Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M r
      (continuous_fixedPointsRestrict hfe hf) (fun _ _ => rfl)
      (preimage_subset_fixedPointsRestrict hfe hST)).hom := by
    have hpre : e ⁻¹' (Subtype.val ⁻¹' (Quotient.mk (orbitRel A X) '' (∅ : Set X))) =
        Subtype.val ⁻¹' (∅ : Set X) := by simp
    have h := (cohomologyIsoOfHomeomorph .rel M r e hpre).toLinearEquiv.surjective
    change Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M r
      e.continuous (fun _ _ => rfl) hpre.ge).hom at h
    simp only [he] at h
    exact h
  apply cohomologyMap_ne_zero_of_smith_fixed hf hfe h0B hT hST isClosed_empty (by simp) M
    hB hgB hrn hr hsurj (fun _ _ _ => subsingleton_of_isModCohomologySphere hsph
      (by omega) (by omega)) (fun _ hi hip =>
        subsingleton_smithCohomology_of_finitistic hT .rel _ hB hgB
          (finitistic_orbitRel_quotient hX) hYN hi hip le_rfl)
  -- Forget the equivariant covers to compare the same projection in the two sequences.
  rw [← cancel_mono (cohomologyIsoCovering (G := B) .rel (∅ : Set X) M n).hom,
    cohomologyIsoCovering_naturality]
  change _ ≫ quotientProjCohomologyMap A (∅ : Set X) M n = _
  rw [← orbitProjectionCohomology_comp_cohomologyIsoCovering_hom (G := A) (A := ∅) M n, hzero]
  simp

/-- For a noncyclic group of order `p²` acting semifreely on a finitistic mod p Čech
cohomology n-sphere, the fixed point set is a cohomology sphere of the same dimension. -/
theorem fixed_sphere_of_semifree_of_card_eq_prime_sq (hX : Finitistic X)
    (hG : Nat.card G = p ^ 2) (hcyc : ¬ IsCyclic G) {n : ℕ}
    (hsph : IsModCohomologySphere p X n) :
    IsModCohomologySphere p (fixedPoints G X) n := by
  rcases fixed_isModCohomologySphere (IsPGroup.of_card hG) hX hsph with
    ⟨hempty, -⟩ | ⟨r, hle, hr, -⟩
  · apply (not_free_of_card_eq_prime_sq hX hG hcyc hsph _).elim
    intro g x hx
    by_contra hne
    exact isEmptyElim (⟨x, hsemi g x hne hx⟩ : fixedPoints G X)
  · rcases hle.eq_or_lt with rfl | hlt
    · exact hr
    obtain ⟨A, hAn, hA, -, b, hbA, hbp⟩ := Smith.exists_tower_of_card_eq_prime_sq hG hcyc
    exact (false_of_semifree_of_lt hsemi hX A hA hbA hbp hlt hsph hr).elim

end Semifree

end TopComb.Cech
