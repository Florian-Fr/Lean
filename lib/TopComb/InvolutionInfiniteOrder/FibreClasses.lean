module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.Orientation.Cover.FundamentalGroup
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import Mathlib.GroupTheory.IndexNormal
public import TopComb.AdditiveInvariant.RetractsOver.Fibre
public import TopComb.FramedManifolds.PairMaps
public import TopComb.TransformationGroups.ComplementaryDimensionSectionContractible
public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedCohomology

@[expose] public section

/-!
# Classes that are nonzero on each fibre, over a base with `H₁(K; ℤ/2) = 0`

If `H₁(K; ℤ/2) = 0`, then every element of `H₁(K; ℤ)` is divisible by `2`, so that the fundamental
group of `K` has no subgroup of index two
(`TopComb.InvolutionInfiniteOrder.index_ne_two_of_subsingleton_homology`). Hence every vector bundle
over `K` is orientable. For the bundle of the images of a family `P` of idempotent operators on a
vector space `V`, the Thom class with real coefficients is a class of the pair
`({(k, v) | P(k) v = v}, {v ≠ 0})` that is not zero on any fibre
(`TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero`). By the theorem of P. A. Smith, the
fixed set of a smooth involution of `ℝᴺ` satisfies the hypotheses on `K`
(`TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero_fixed`).
-/

noncomputable section

open Set Topology Module CategoryTheory Limits TauCeti Bundle AlgebraicTopology
open TopComb.FramedManifolds

open scoped ContDiff

namespace TopComb.InvolutionInfiniteOrder

section IndexTwo

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

omit [PathConnectedSpace X] in
/-- If `H₁(X; ℤ/2) = 0`, every class of `H₁(X; ℤ)` is twice a class. -/
theorem exists_add_self_eq
    (h : Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of X)).homology 1))
    (a : ((singularChains ℤ).obj (TopCat.of X)).homology 1) :
    ∃ b : ((singularChains ℤ).obj (TopCat.of X)).homology 1, a = b + b := by
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)).toLinearEquiv
  have h1 : IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) :=
    ModuleCat.isZero_iff_subsingleton.2 h
  rw [← (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app
      (TopCat.of X)).isZero_iff, ← TopCat.isZero_singularHomology_modTwo_iff,
    ModuleCat.isZero_iff_subsingleton] at h1
  have h2 : e.symm a ∈ LinearMap.ker ((TopCat.of X).singularHomologyReductionModTwo 1).hom :=
    LinearMap.mem_ker.2 (h1.elim _ _)
  rw [TopCat.ker_singularHomologyReductionModTwo] at h2
  obtain ⟨b, hb⟩ := h2
  refine ⟨e b, (e.apply_symm_apply a).symm.trans ((congrArg e hb.symm).trans ?_)⟩
  rw [LinearMap.lsmul_apply, two_smul]
  exact map_add e b b

/-- **Subgroups of index two**: if `H₁(X; ℤ/2) = 0`, the fundamental group of the path connected
space `X` has no subgroup of index two. -/
theorem index_ne_two_of_subsingleton_homology
    (h : Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of X)).homology 1)) (x : X)
    (G : Subgroup (FundamentalGroup X x)) : G.index ≠ 2 := by
  intro hG
  have hn : G.Normal := G.normal_of_index_eq_two hG
  have hcomm : commutator (FundamentalGroup X x) ≤ G := by
    have h2 : Nat.card (FundamentalGroup X x ⧸ G) = 2 := hG
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (FundamentalGroup X x ⧸ G) := isCyclic_of_prime_card h2
    let : CommGroup (FundamentalGroup X x ⧸ G) := IsCyclic.commGroup
    have h3 := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' G)
    rwa [QuotientGroup.ker_mk'] at h3
  have htop : G = ⊤ := by
    refine (Subgroup.eq_top_iff' G).2 fun g => ?_
    let E := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x
    obtain ⟨b, hb⟩ := exists_add_self_eq h (E (Additive.ofMul (Group.Abelianization.of g)))
    obtain ⟨c, rfl⟩ := E.surjective b
    obtain ⟨k, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of c
    have h3 : Group.Abelianization.of g = Group.Abelianization.of (k ^ 2) := by
      have h4 : E (Additive.ofMul (Group.Abelianization.of g)) =
          E (Additive.ofMul (Group.Abelianization.of k) +
            Additive.ofMul (Group.Abelianization.of k)) := by
        rw [hb, map_add]
      rw [pow_two, map_mul]
      exact congrArg Additive.toMul (E.injective h4)
    have h5 : g / k ^ 2 ∈ G := hcomm (by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_div, h3, div_self'])
    simpa using G.mul_mem h5 (Subgroup.sq_mem_of_index_two hG k)
  rw [htop, Subgroup.index_top] at hG
  exact absurd hG (by norm_num)

end IndexTwo

section ThomClasses

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- The restriction of a Thom class along a frame `φ : F → E_x` of a fibre is not zero. -/
theorem pairPull_ne_zero_of_isThomClass {u : (thomPair F E).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
    (ModuleCat.of ℝ ℝ) (finrank ℝ F)} (hu : IsThomClass F E u) {x : B} (φ : F ≃L[ℝ] E x)
    (c : C(F, TotalSpace F E)) (hc : ∀ y, c y = ⟨x, φ y⟩)
    (hm : MapsTo c {0}ᶜ (zeroSectionCompl F E)) : pairPull c hm (finrank ℝ F) u ≠ 0 := by
  obtain ⟨hF, hu⟩ := isThomClass_iff.1 hu
  let v : PairH ℝ (E x) {0}ᶜ (finrank ℝ F) :=
    pairPull ⟨TotalSpace.mk x, FiberBundle.continuous_totalSpaceMk F E x⟩
      (fun _ hy => mem_zeroSectionCompl.2 hy) _ u
  let Φ : PairH ℝ (E x) {0}ᶜ (finrank ℝ F) →ₗ[ℝ] PairH ℝ F {0}ᶜ (finrank ℝ F) :=
    (TopPair.singularCohomologyMap φ.complZeroPairIso.hom (finrank ℝ F)).hom
  have hΦ : Function.Bijective Φ := by
    refine Function.bijective_iff_has_inverse.2
      ⟨(TopPair.singularCohomologyMap φ.complZeroPairIso.inv (finrank ℝ F)).hom, fun w => ?_,
        fun w => ?_⟩
    · refine (TopPair.singularCohomologyMap_comp_apply _ _ _ w).symm.trans ?_
      rw [Iso.inv_hom_id, TopPair.singularCohomologyMap_id]
      rfl
    · refine (TopPair.singularCohomologyMap_comp_apply _ _ _ w).symm.trans ?_
      rw [Iso.hom_inv_id, TopPair.singularCohomologyMap_id]
      rfl
  have hx : MapsTo (⟨TotalSpace.mk x, FiberBundle.continuous_totalSpaceMk F E x⟩ :
      C(E x, TotalSpace F E)) {0}ᶜ (zeroSectionCompl F E) :=
    fun y hy => (mem_zeroSectionCompl (v := (⟨x, y⟩ : TotalSpace F E))).2 hy
  have hΦv : Φ v = pairPull c hm (finrank ℝ F) u := by
    obtain rfl : c = (⟨TotalSpace.mk x, FiberBundle.continuous_totalSpaceMk F E x⟩ :
      C(E x, TotalSpace F E)).comp ⟨φ, φ.continuous⟩ := ContinuousMap.ext hc
    refine Eq.trans ?_ (pairPull_pairPull ⟨φ, φ.continuous⟩ φ.mapsTo_compl_zero _ hx _ u)
    simp only [Φ, φ.complZeroPairIso_hom]
    rfl
  intro h₀
  have hv : v = 0 := hΦ.1 ((hΦv.trans h₀).trans (map_zero Φ).symm)
  have h1 : Submodule.span ℝ {v} = ⊤ := by
    have h2 := hu x
    rwa [fiberThomPairMap_eq_ofSubsetMap] at h2
  rw [hv, Submodule.span_zero_singleton] at h1
  have h2 : Subsingleton (PairH ℝ (E x) {0}ᶜ (finrank ℝ F)) :=
    (Submodule.subsingleton_iff ℝ).1 (subsingleton_of_bot_eq_top h1)
  have h3 : Subsingleton (PairH ℝ F {0}ᶜ (finrank ℝ F)) := hΦ.2.subsingleton
  let e : PairH ℝ F {0}ᶜ (finrank ℝ F) ≃ₗ[ℝ] ℝ :=
    singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
      (OpenPartialHomeomorph.refl F) (mem_univ 0)
  exact one_ne_zero (e.symm.injective (h3.elim (e.symm 1) (e.symm 0)))

end ThomClasses

section Classes

variable {K V F : Type} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A frame `ι : F → V` of the fibre over `x` of a family `P` of operators, as a map to the space of
the pairs `(k, v)` with `P(k) v = v`. -/
def frameMap (P : C(K, V →L[ℝ] V)) (x : K) (ι : F →L[ℝ] V) (hι : ∀ y, P x (ι y) = ι y) :
    C(F, {z : K × V | P z.1 z.2 = z.2}) :=
  ⟨fun y => ⟨(x, ι y), hι y⟩, by fun_prop⟩

omit [FiniteDimensional ℝ V] in
theorem mapsTo_frameMap {P : C(K, V →L[ℝ] V)} {x : K} {ι : F →L[ℝ] V}
    (hι : ∀ y, P x (ι y) = ι y) (hi : Function.Injective ι) :
    MapsTo (frameMap P x ι hι) {0}ᶜ {z | z.1.2 ≠ 0} :=
  fun _ hy h₀ => hy (hi (h₀.trans (map_zero ι).symm))

/-- **Classes that are nonzero on each fibre**: let `K` be a path connected and locally path
connected space with `H₁(K; ℤ/2) = 0`, and let `P` be a family over `K` of idempotent operators of
rank `r = dim F` on `V`. There is a class of `Hʳ({(k, v) | P(k) v = v}, {v ≠ 0}; ℝ)` whose
restriction along each frame `F → V` of each fibre is not zero. -/
theorem exists_fibrewise_ne_zero [PathConnectedSpace K] [LocallyPathConnectedSpace K]
    (h : Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of K)).homology 1))
    (P : C(K, V →L[ℝ] V)) (hP : ∀ k, IsIdempotentElem (P k)) [FiniteDimensional ℝ F]
    (hr : ∀ k, finrank ℝ (P k : V →ₗ[ℝ] V).range = finrank ℝ F) :
    ∃ Θ : PairH ℝ {z : K × V | P z.1 z.2 = z.2} {z | z.1.2 ≠ 0} (finrank ℝ F),
      ∀ (x : K) (ι : F →L[ℝ] V) (hι : ∀ y, P x (ι y) = ι y) (hi : Function.Injective ι),
        pairPull (frameMap P x ι hι) (mapsTo_frameMap hι hi) (finrank ℝ F) Θ ≠ 0 := by
  have hF (x : K) : Nonempty (F ≃L[ℝ] (P x).range) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (hr x).symm⟩
  let := rangeFiberBundle P.continuous hP hF
  have := rangeVectorBundle P.continuous hP hF
  obtain ⟨b⟩ := (inferInstance : Nonempty K)
  obtain ⟨o⟩ := VectorBundleOrientation.nonempty_of_forall_index_ne_two (F := F)
    (E := fun x => (P x).range) (Fintype.card_fin (finrank ℝ F)) b
      (index_ne_two_of_subsingleton_homology h b)
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass (Fintype.card_fin (finrank ℝ F)) o ℝ
  let m : C({z : K × V | P z.1 z.2 = z.2}, TotalSpace F fun x => (P x).range) :=
    ⟨fun z => ⟨z.1.1, ⟨z.1.2, ⟨z.1.2, z.2⟩⟩⟩,
      (isEmbedding_totalSpace_range F P).continuous_iff.2 continuous_subtype_val⟩
  have hm : MapsTo m {z | z.1.2 ≠ 0} (zeroSectionCompl F fun x => (P x).range) :=
    fun z hz => mem_zeroSectionCompl.2 fun h₀ => hz (congrArg Subtype.val h₀)
  refine ⟨pairPull m hm _ u, fun x ι hι hi h₀ => ?_⟩
  let φ : F ≃L[ℝ] (P x).range := (LinearEquiv.ofInjectiveOfFinrankEq
    ((ι : F →ₗ[ℝ] V).codRestrict (P x).range fun y => ⟨ι y, hι y⟩)
      (fun y z hyz => hi (congrArg Subtype.val hyz)) (hr x).symm).toContinuousLinearEquiv
  rw [pairPull_pairPull] at h₀
  exact pairPull_ne_zero_of_isThomClass hu φ (m.comp (frameMap P x ι hι)) (fun y => rfl) _ h₀

/-- The fixed set `F` of a smooth involution of `ℝᴺ` has `H₁(F; ℤ/2) = 0`. -/
theorem subsingleton_homology_one_fixed {N : ℕ} {J : Euc N → Euc N} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) :
    Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of {x | J x = x})).homology 1) := by
  have h2 : Subsingleton (Cech.cohomology PUnit.{1} {x | J x = x} ∅
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) :=
    Smith.subsingleton_of_rankENat_eq_zero
      ((isModCohomologyDisk_fixed (N := N) hi hJ.continuous 1).trans (by simp))
  exact (isENR_fixed_euclidean hJ hi).subsingleton_singularHomology_of_cohomology (ZMod 2) 1

/-- **Classes over the fixed set of an involution**: for a family `P` of idempotent operators of
rank `r = dim F` on `V` over the fixed set of a smooth involution of `ℝᴺ`, there is a class of
`Hʳ({(k, v) | P(k) v = v}, {v ≠ 0}; ℝ)` whose restriction to each fibre is not zero. -/
theorem exists_fibrewise_ne_zero_fixed {N : ℕ} {J : Euc N → Euc N} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) (P : C({x | J x = x}, V →L[ℝ] V))
    (hP : ∀ k, IsIdempotentElem (P k)) [FiniteDimensional ℝ F]
    (hr : ∀ k, finrank ℝ (P k : V →ₗ[ℝ] V).range = finrank ℝ F) :
    ∃ Θ : PairH ℝ {z : {x | J x = x} × V | P z.1 z.2 = z.2} {z | z.1.2 ≠ 0} (finrank ℝ F),
      ∀ (x : {x | J x = x}) (ι : F →L[ℝ] V) (hι : ∀ y, P x (ι y) = ι y)
        (hi : Function.Injective ι),
          pairPull (frameMap P x ι hι) (mapsTo_frameMap hι hi) (finrank ℝ F) Θ ≠ 0 := by
  have := (isENR_fixed_euclidean hJ hi).locallyPathConnectedSpace
  have := connectedSpace_fixed_euclidean hi hJ.continuous
  have : PathConnectedSpace {x | J x = x} := PathConnectedSpace.of_locallyPathConnectedSpace
  exact exists_fibrewise_ne_zero (subsingleton_homology_one_fixed hJ hi) P hP hr

end Classes

end TopComb.InvolutionInfiniteOrder
