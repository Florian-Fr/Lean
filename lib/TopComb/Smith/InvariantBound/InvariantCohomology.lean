module

public import TopComb.Cech.FloydEuler
public import TopComb.Cech.SmithNaturality
public import TopComb.Cech.SmithOrbit
public import TopComb.Cech.Transfer
public import TopComb.Smith.InvariantBound.RankSteps

/-!
# Floyd's inequality with the invariants of the cohomology

Let `G` be cyclic of prime order `p` with generator `g`, acting on a finitistic paracompact
Hausdorff space `X`, let `A ⊆ X` be closed and invariant, and let `Ȟ*(X, A)` have finite total
dimension over `𝔽_p`. Then

`dim Ȟⁿ(X/G, A/G ∪ X^G) + ∑_{i ≥ n} dim Ȟⁱ(X^G, A^G) ≤ ∑_{i ≥ n} dim Ȟⁱ(X, A)^G`

(`Cech.rank_orbit_add_tsum_fixed_le_invariants`; T. tom Dieck, *Transformation Groups*, III (6.6)).
It sharpens Floyd's inequality `Cech.floyd_rank_inequality`, where the right-hand side is the total
dimension of `Ȟⁱ(X, A)`, `i ≥ n`. The invariants are those of the representation
`Cech.cohomologyRep` of `G` on `Ȟⁱ(X, A)`.

* `Cech.cohomologyIsoCovering_mem_invariants`: a class over the `G`-coverings that is fixed by a
  generator of `G` is invariant;
* `Cech.range_id_sub_cohomologySmul_le`: the composite `Ȟⁿ(X, A) → Ȟⁿ_τ(X, A) → Ȟⁿ(X, A)` of the maps
  of the Smith sequences for `τ = 1 - g` is `1 - g^*`, so the image of `Ȟⁿ_τ(X, A)` contains the
  image of `1 - g^*`; the inequality follows with `TopComb.rank_add_tsum_le_tsum_ker`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits
open scoped Pointwise

namespace TopComb.Cech

universe u

section Invariants

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : ℕ}
  (M : ModuleCat.{u} (ZMod p)) (n : ℕ) [Finite G] [ParacompactSpace X] [T2Space X]

/-- The action of `g` on the Čech cohomology through the nerves of the `G`-coverings corresponds to
the map `g^*` induced by the translation `x ↦ g x`. -/
theorem cohomologySmul_comp_cohomologyIsoCovering (g : G) :
    cohomologySmul hA .rel M n g ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom =
      (cohomologyIsoCovering (G := G) .rel A M n).hom ≫ smulCohomologyMap M n hA g := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cohomologySmul_assoc]
  exact (toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap M n hA 𝒰 g).symm

/-- If `g` generates `G`, then the classes over the `G`-coverings that are fixed by `g` correspond to
invariant classes of the Čech cohomology. -/
theorem cohomologyIsoCovering_mem_invariants {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)
    {x : cohomology G X A M n} (hx : (cohomologySmul hA .rel M n g).hom x = x) :
    (cohomologyIsoCovering (G := G) .rel A M n).hom.hom x ∈
      (cohomologyRep M n hA).invariants := by
  have hpow : ∀ m : ℕ, (cohomologySmul hA .rel M n (g ^ m)).hom x = x := by
    intro m
    rw [cohomologySmul_pow]
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, hx, ih]
  refine (mem_cohomologyRep_invariants_iff M n hA _).2 fun c => ?_
  obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg c)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologySmul_comp_cohomologyIsoCovering hA M n (g ^ m))) x).symm.trans
      (congrArg (cohomologyIsoCovering (G := G) .rel A M n).hom.hom (hpow m))

/-- The classes over the `G`-coverings fixed by a generator have at most the rank of the
invariants. -/
theorem rankENat_ker_id_sub_cohomologySmul_le [Fact p.Prime] {g : G}
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) :
    rankENat (ZMod p) (LinearMap.ker (LinearMap.id - (cohomologySmul hA .rel M n g).hom)) ≤
      rankENat (ZMod p) (cohomologyRep M n hA).invariants := by
  let e := (cohomologyIsoCovering (G := G) .rel A M n).toLinearEquiv
  have h : (LinearMap.ker (LinearMap.id - (cohomologySmul hA .rel M n g).hom)).map
      (e : _ →ₗ[ZMod p] _) ≤ (cohomologyRep M n hA).invariants := by
    rintro _ ⟨x, hx, rfl⟩
    refine cohomologyIsoCovering_mem_invariants hA M n hg ?_
    have hx' : x - (cohomologySmul hA .rel M n g).hom x = 0 := hx
    exact (sub_eq_zero.1 hx').symm
  exact (rankENat_congr (e.submoduleMap _)).trans_le (rankENat_mono h)

end Invariants

section Composite

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (k : NerveKind) {p : ℕ} (g : G) (M : ModuleCat.{u} (ZMod p)) (n : ℕ)

/-- **The composite `Ȟⁿ(X, A) → Ȟⁿ_τ(X, A) → Ȟⁿ(X, A)`** of the maps of the Smith sequences for
`τ = 1 - g` is `1 - g^*` (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 125). -/
theorem smithCohomologyProjection_inclusion_one (x : cohomology G X A M n k) :
    (smithCohomologyProjection G X hA k p g M 1 n).hom
      ((smithCohomologyInclusion G X hA k p g M 1 n).hom x).1 =
        x - (cohomologySmul hA k M n g).hom x := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomology_eq x
  have := 𝒰.isInvariant_subnerve k hA
  have h0 : Smith.smithProjection (K := 𝒰.nerve) (L := 𝒰.subnerve k A) (p := p) g 0 ≫
      Smith.smithInclusion g 0 = 𝟙 _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [smithCohomologyInclusion_toCohomology, smithCohomologyProjection_toSmithCohomology]
  change (toCohomology k A M n 𝒰).hom ((Smith.cohomologyMap (Smith.smithProjection
    (K := 𝒰.nerve) (L := 𝒰.subnerve k A) g (0 + 1)) M n).hom ((Smith.cohomologyMap
      (Smith.smithInclusion g (0 + 1)) M n).hom y)) = _
  rw [Smith.cohomologyMap_comp_apply, Smith.smithProjection_comp_smithInclusion_succ, h0,
    Category.comp_id, Smith.tauChainComplexMap, Smith.cohomologyMap_id_sub_apply, map_sub]
  congr 1
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_cohomologySmul hA k M n g 𝒰)) y).symm

/-- The image of `Ȟⁿ_τ(X, A) → Ȟⁿ(X, A)`, `τ = 1 - g`, contains the image of `1 - g^*`. -/
theorem range_id_sub_cohomologySmul_le :
    LinearMap.range (LinearMap.id - (cohomologySmul hA k M n g).hom) ≤
      LinearMap.range (smithCohomologyProjection G X hA k p g M 1 n).hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, smithCohomologyProjection_inclusion_one hA k g M n x⟩

end Composite

section Inequality

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} [Fact p.Prime] {g : G}
  (M : ModuleCat.{u} (ZMod p)) [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
  [T2Space X] (hAc : IsClosed A) (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hAc hG hg in
/-- **Floyd's inequality with invariants** (T. tom Dieck, *Transformation Groups*, III (6.6),
`p ≠ 0`): let `G` be cyclic of prime order `p`, acting on a finitistic paracompact Hausdorff space
`X`, let `A ⊆ X` be closed and invariant, and let `Ȟ*(X, A)` have finite total dimension. Then
`dim Ȟⁿ(X/G, A/G ∪ X^G) + ∑_{i ≥ n} dim Ȟⁱ(X^G, A^G) ≤ ∑_{i ≥ n} dim Ȟⁱ(X, A)^G`. -/
theorem rank_orbit_add_tsum_fixed_le_invariants (hX : Finitistic X)
    (hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) < ⊤) (n : ℕ) :
    rankENat (ZMod p) (cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n) +
        ∑' j : Set.Ici n, rankENat (ZMod p) (cohomology PUnit.{1} (MulAction.fixedPoints G X)
          (Subtype.val ⁻¹' A) M j) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (cohomologyRep M j hA).invariants := by
  have hp := (Fact.out : p.Prime).two_le
  have hV : ∀ m, rankENat (ZMod p) (cohomology G X A M m) < ⊤ := fun m =>
    (rankENat_congr (cohomologyIsoCovering (G := G) .rel A M m).toLinearEquiv).trans_lt
      ((le_tsum (fun j => rankENat (ZMod p) (cohomology PUnit.{1} X A M j)) m).trans_lt hfin)
  obtain ⟨N, hN⟩ : ∃ N, ∀ m, N ≤ m → Subsingleton (cohomology PUnit.{1} X A M m) := by
    obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_tsum_Ici_lt_top (n := 0)
      (f := fun j => rankENat (ZMod p) (cohomology PUnit.{1} X A M j))
      (tsum_Ici_lt_top_of_tsum_lt_top hfin 0)
    exact ⟨N, fun m hm => rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hN m hm))⟩
  have hS : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ m, N ≤ m →
      Subsingleton (smithCohomology G X hA .rel p g i M m) := fun i hi hip m hm =>
    subsingleton_smithCohomology_of_finitistic hA .rel M hG hg hX hN hi hip hm
  have h1 : 1 ≤ p - 1 := by omega
  -- the second Smith sequence, for `ρ = σ = τ^{p-1}`, `ρ̄ = τ`
  have h' : ∀ m, ∀ j, j = p - (p - 1) → ∃ (ι' : cohomology G X A M m →ₗ[ZMod p]
      smithCohomology G X hA .rel p g j M m × fixedPointsCohomology G X p M A m)
      (δ' : smithCohomology G X hA .rel p g j M m × fixedPointsCohomology G X p M A m →ₗ[ZMod p]
        smithCohomology G X hA .rel p g (p - 1) M (m + 1)), Function.Exact ι' δ' := by
    rintro m _ rfl
    exact ⟨(smithCohomologyFixedInclusion G X hA p g M hAc (p - (p - 1)) m).hom,
      (smithCohomologyFixedConnecting G X hA p g M hAc hG hg h1 le_rfl m).hom,
      exact_smithCohomologyFixedInclusion_connecting X hA p M hAc hG hg h1 le_rfl m⟩
  choose ι' δ' h' using fun m => h' m 1 (by omega)
  have h := rank_add_tsum_le_tsum_ker
    (A := fun m => smithCohomology G X hA .rel p g (p - 1) M m)
    (B := fun m => smithCohomology G X hA .rel p g 1 M m)
    (V := fun m => cohomology G X A M m) (F := fun m => fixedPointsCohomology G X p M A m)
    (fun m => (smithCohomologyProjection G X hA .rel p g M 1 m).hom)
    (fun m => (smithCohomologyFixedInclusion G X hA p g M hAc (p - 1) m).hom)
    (fun m => (smithCohomologyFixedConnecting G X hA p g M hAc hG hg le_rfl h1 m).hom)
    ι' δ' (fun m => exact_smithCohomologyProjection_fixedInclusion X hA p M hAc hG hg le_rfl h1 m)
    (fun m => exact_smithCohomologyFixedInclusion_connecting X hA p M hAc hG hg le_rfl h1 m)
    (fun m => exact_smithCohomologyFixedConnecting_projection X hA p M hAc hG hg le_rfl h1 m) h'
    (fun m => LinearMap.id - (cohomologySmul hA .rel M m g).hom)
    (fun m => range_id_sub_cohomologySmul_le hA .rel g M m) hV ⟨N, hS _ h1 le_rfl⟩
    ⟨N, hS _ le_rfl h1⟩ n
  rw [rankENat_congr (smithSigmaOrbitCohomologyIso hA M hG hg n).toLinearEquiv] at h
  exact h.trans (tsum_le_tsum fun j =>
    rankENat_ker_id_sub_cohomologySmul_le hA M j hg)

end Inequality

end TopComb.Cech
