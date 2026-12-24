module

public import TopComb.BurnsideRing.FamilyHomology.MackeyTorsion
public import TopComb.Mackey.StableNaturality

/-!
# Blocks of the localized Burnside ring and maps with torsion kernel and cokernel

Let `G` be a finite group, `p` a prime, `H` a subgroup with `p ∤ |WH|`, and `e(H) ∈ A(G)_(p)` the
idempotent of the prime ideal `q(H, p)`.

* `block_smul_eq_self`: `e(H)` acts as the identity on a module which is torsion for the other prime
  ideals `q(K, p)`.
* `bijective_relativeMap`: a linear map whose kernel and cokernel are torsion for `q(H, p)` induces
  an isomorphism of the relative modules `F_H X / F'_H X`.
* `MackeyFunctor.relativeComparison`: let `M ← P → N` be morphisms of Mackey functors whose kernels
  and cokernels are torsion for `q(H, p)`, and suppose that `e(H)` acts as the identity on the
  localized values of `N`. Then the relative modules of `M` are isomorphic to the localized values
  of `N`, naturally for restrictions and transfers.
* `MackeyFunctor.stableComparison`, `MackeyFunctor.relativeRestriction`: the resulting isomorphism
  of the stable parts at `G/H` and the restriction `r_H` to the stable part of `N(G/H)_(p)`, with
  its properties.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.14)–(10.17), pp. 289–290.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}

local notation "ι" => algebraMap (BurnsideRing G) (PLocal G p)

/-- The idempotent depends only on the prime ideal. -/
theorem blockIdempotent_congr {K : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)
    (hK : ¬ p ∣ Nat.card K.WeylGroup) (h : primeIdeal H p = primeIdeal K p) :
    blockIdempotent hH = blockIdempotent hK := by
  refine ext_pMark fun L ↦ ?_
  by_cases hL : primeIdeal L p = primeIdeal H p
  · rw [pMark_blockIdempotent_eq_one hH hL, pMark_blockIdempotent_eq_one hK (hL.trans h)]
  · rw [pMark_blockIdempotent_eq_zero hH hL,
      pMark_blockIdempotent_eq_zero hK fun h' ↦ hL (h'.trans h.symm)]

variable {X Y : Type*} [AddCommGroup X] [Module (PLocal G p) X] [AddCommGroup Y]
  [Module (PLocal G p) Y] (hH : ¬ p ∣ Nat.card H.WeylGroup)

/-- The idempotent `e(H)` kills the elements which are torsion for `q(H, p)`. -/
theorem block_smul_eq_zero_of_smul {a : BurnsideRing G} (ha : a ∉ primeIdeal H p) {y : Y}
    (h : ι a • y = 0) : blockIdempotent hH • y = 0 := by
  obtain ⟨w, hw⟩ := exists_mul_blockIdempotent hH ha
  rw [← hw, mul_assoc, mul_comm, mul_smul, h, smul_zero]

/-- The idempotent `e(H)` acts as the identity on a module which is torsion for the prime ideals
`q(K, p) ≠ q(H, p)`. -/
theorem block_smul_eq_self (h : ∀ K : Subgroup G, primeIdeal K p ≠ primeIdeal H p →
    ∀ y : Y, ∃ a ∉ primeIdeal K p, ι a • y = 0) (y : Y) : blockIdempotent hH • y = y := by
  let := Fintype.ofFinite (DefiningClass G p)
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) H
  have h1 : ∑ j : DefiningClass G p, blockIdempotent j.2 • y = y := by
    rw [← Finset.sum_smul, sum_blockIdempotent, one_smul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h' ↦ (h' (Finset.mem_univ i)).elim] at h1
  · rwa [blockIdempotent_congr hH i.2 hi]
  · obtain ⟨a, ha, h2⟩ := h j.val.out (fun h' ↦ hj (definingClass_eq (h'.trans hi))) y
    exact block_smul_eq_zero_of_smul j.2 ha h2

/-- A linear map whose kernel and cokernel are torsion for `q(H, p)` induces an isomorphism of the
relative modules. -/
theorem bijective_relativeMap (f : X →ₗ[PLocal G p] Y)
    (hker : ∀ x, f x = 0 → ∃ a ∉ primeIdeal H p, ι a • x = 0)
    (hcoker : ∀ y, ∃ a ∉ primeIdeal H p, ∃ x, f x = ι a • y) :
    Function.Bijective (relativeMap hH f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h1 : f (relativeInclusion hH X u) = 0 := by
      rw [← relativeInclusion_relativeMap, hu, map_zero]
    obtain ⟨a, ha, h2⟩ := hker _ h1
    apply relativeInclusion_injective hH
    rw [map_zero, ← block_smul_relativeInclusion]
    exact block_smul_eq_zero_of_smul hH ha h2
  · intro v
    obtain ⟨a, ha, x, hx⟩ := hcoker (relativeInclusion hH Y v)
    obtain ⟨w, hw⟩ := exists_mul_blockIdempotent hH ha
    refine ⟨relativeProjection hH X (w • x), ?_⟩
    apply relativeInclusion_injective hH
    rw [relativeMap_relativeProjection, relativeInclusion_relativeProjection, map_smul, hx,
      ← mul_smul, ← mul_smul, show blockIdempotent hH * w * ι a = ι a * w * blockIdempotent hH
        from by ring, hw, block_smul_relativeInclusion]

/-- If `e(H)` acts as the identity on `X`, then `X` is its own relative module. -/
theorem bijective_relativeInclusion (h : ∀ x : X, blockIdempotent hH • x = x) :
    Function.Bijective (relativeInclusion hH X) :=
  ⟨relativeInclusion_injective hH, fun x ↦ ⟨relativeProjection hH X x,
    (relativeInclusion_relativeProjection hH x).trans (h x)⟩⟩

variable (X) in
/-- The summand `e(H) X` of the module `X`. -/
def blockSummand : Submodule (PLocal G p) X :=
  LinearMap.range (blockIdempotent hH • (LinearMap.id : X →ₗ[PLocal G p] X))

theorem mem_blockSummand {x : X} : x ∈ blockSummand X hH ↔ blockIdempotent hH • x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨x, rfl⟩
  change blockIdempotent hH • blockIdempotent hH • x = blockIdempotent hH • x
  rw [← mul_smul, (isIdempotentElem_blockIdempotent hH).eq]

lemma relativeMap_comp_apply {Z : Type*} [AddCommGroup Z] [Module (PLocal G p) Z]
    (f : X →ₗ[PLocal G p] Y) (g : Y →ₗ[PLocal G p] Z) (u : relativeModule H p X) :
    relativeMap hH (g ∘ₗ f) u = relativeMap hH g (relativeMap hH f u) := by
  apply relativeInclusion_injective hH
  rw [relativeInclusion_relativeMap, relativeInclusion_relativeMap, relativeInclusion_relativeMap]
  rfl

end BurnsideRing

namespace MackeyFunctor

open FinGSet BurnsideRing BurnsideCat

universe u

variable {G : Type u} [Group G] [Finite G] {M N P : MackeyFunctor.{u, u, u} G}
  {p : ℕ} [Fact p.Prime] {H : Subgroup G}

local notation "ι" => algebraMap (BurnsideRing G) (PLocal G p)

/-- The composite of morphisms of Mackey functors. -/
def Hom.comp (ψ : Hom N P) (φ : Hom M N) : Hom M P where
  app S := (ψ.app S).comp (φ.app S)
  app_pull f x := (congrArg (ψ.app _) (φ.app_pull f x)).trans (ψ.app_pull f _)
  app_push f x := (congrArg (ψ.app _) (φ.app_push f x)).trans (ψ.app_push f _)

/-- The kernels and the cokernels of the components of the morphism `φ` of Mackey functors are
`D`-torsion. -/
def Hom.IsTorsionIso (φ : Hom M N) (D : Submonoid (BurnsideRing G)) : Prop :=
  ∀ S : Action FintypeCat.{u} G, (∀ x, φ.app S x = 0 → x ∈ M.torsionPart D S) ∧
    ∀ y, ∃ d ∈ D, ∃ x, φ.app S x = d • y

/-- Torsion values give torsion localized values. -/
theorem exists_smul_pValue_eq_zero {K : Subgroup G} {S : Action FintypeCat.{u} G}
    (h : N.IsTorsionAt (primeIdeal K p).primeCompl S) (y : N.pValue p S) :
    ∃ a ∉ primeIdeal K p, ι a • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h y d =>
    obtain ⟨a, ha, h1⟩ := mem_torsionPart.1 (h y)
    refine ⟨a, ha, ?_⟩
    rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    exact (congrArg (fun z ↦ LocalizedModule.mk z d) h1).trans (LocalizedModule.zero_mk d)

variable (hH : ¬ p ∣ Nat.card H.WeylGroup)

theorem Hom.IsTorsionIso.bijective_relativeMap {φ : Hom M N}
    (h : φ.IsTorsionIso (primeIdeal H p).primeCompl) (S : Action FintypeCat.{u} G) :
    Function.Bijective (relativeMap hH (φ.loc p S)) := by
  refine BurnsideRing.bijective_relativeMap hH _ (fun x hx ↦ ?_) fun y ↦ ?_
  · induction x using LocalizedModule.induction_on with
    | h x d =>
      rw [Hom.loc, LocalizedModule.map_mk, ← LocalizedModule.zero_mk d, LocalizedModule.mk_eq] at hx
      obtain ⟨c', hc⟩ := hx
      let c := c' * d
      have h1 : φ.app S ((c : BurnsideRing G) • x) = 0 := by
        refine ((φ.linear S).map_smul (c : BurnsideRing G) x).trans ((mul_smul _ _ _).trans ?_)
        exact hc.trans ((congrArg (c' • ·) (smul_zero d)).trans (smul_zero c'))
      obtain ⟨a, ha, h2⟩ := mem_torsionPart.1 ((h S).1 _ h1)
      refine ⟨a * c, fun h' ↦ (Ideal.IsPrime.mem_or_mem inferInstance h').elim ha
        (pSubmonoid_le_primeCompl H c.2), ?_⟩
      rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk, mul_smul, h2,
        LocalizedModule.zero_mk]
  · induction y using LocalizedModule.induction_on with
    | h y d =>
      obtain ⟨a, ha, x, hx⟩ := (h S).2 y
      refine ⟨a, ha, LocalizedModule.mk x d, ?_⟩
      rw [Hom.loc, LocalizedModule.map_mk, IsScalarTower.algebraMap_smul,
        LocalizedModule.smul'_mk]
      exact congrArg (fun z ↦ LocalizedModule.mk z d) hx

/-! ### The comparison -/

section Comparison

variable {π : Hom P M} {φ : Hom P N} (hπ : π.IsTorsionIso (primeIdeal H p).primeCompl)
  (hφ : φ.IsTorsionIso (primeIdeal H p).primeCompl)
  (hN : ∀ S (y : N.pValue p S), blockIdempotent hH • y = y)

/-- **The comparison** of the relative module of `M(S)_(p)` with `N(S)_(p)`. -/
def relativeComparison (S : Action FintypeCat.{u} G) :
    relativeModule H p (M.pValue p S) ≃ₗ[PLocal G p] N.pValue p S :=
  (LinearEquiv.ofBijective _ (hπ.bijective_relativeMap hH S)).symm.trans
    ((LinearEquiv.ofBijective _ (hφ.bijective_relativeMap hH S)).trans
      (LinearEquiv.ofBijective _ (bijective_relativeInclusion hH (hN S))))

theorem relativeComparison_relativeMap (S : Action FintypeCat.{u} G)
    (u : relativeModule H p (P.pValue p S)) :
    relativeComparison hH hπ hφ hN S (relativeMap hH (π.loc p S) u) =
      φ.loc p S (relativeInclusion hH _ u) := by
  rw [relativeComparison, LinearEquiv.trans_apply]
  have h1 : (LinearEquiv.ofBijective _ (hπ.bijective_relativeMap hH S)).symm
      (relativeMap hH (π.loc p S) u) = u :=
    (LinearEquiv.ofBijective _ (hπ.bijective_relativeMap hH S)).symm_apply_apply u
  rw [h1, LinearEquiv.trans_apply]
  exact relativeInclusion_relativeMap hH _ u

/-- The comparison is characterized by the two morphisms `M ← P → N`. -/
theorem relativeComparison_relativeProjection (S : Action FintypeCat.{u} G) (x : P.pValue p S) :
    relativeComparison hH hπ hφ hN S (relativeProjection hH _ (π.loc p S x)) = φ.loc p S x := by
  rw [← relativeMap_relativeProjection, relativeComparison_relativeMap,
    relativeInclusion_relativeProjection, map_smul, hN]

/-- The comparison commutes with restrictions. -/
theorem relativeComparison_locPull {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (u : relativeModule H p (M.pValue p T)) :
    relativeComparison hH hπ hφ hN S (relativeMap hH (M.locPull (pSubmonoid G p) f) u) =
      N.locPull (pSubmonoid G p) f (relativeComparison hH hπ hφ hN T u) := by
  obtain ⟨v, rfl⟩ := (hπ.bijective_relativeMap hH T).2 u
  have h1 : relativeMap hH (M.locPull (pSubmonoid G p) f) (relativeMap hH (π.loc p T) v) =
      relativeMap hH (π.loc p S) (relativeMap hH (P.locPull (pSubmonoid G p) f) v) := by
    apply relativeInclusion_injective hH
    simp only [relativeInclusion_relativeMap, π.loc_pull]
  rw [h1, relativeComparison_relativeMap, relativeComparison_relativeMap, ← φ.loc_pull,
    relativeInclusion_relativeMap]

/-- The comparison commutes with transfers. -/
theorem relativeComparison_locPush {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (u : relativeModule H p (M.pValue p S)) :
    relativeComparison hH hπ hφ hN T (relativeMap hH (M.locPush (pSubmonoid G p) f) u) =
      N.locPush (pSubmonoid G p) f (relativeComparison hH hπ hφ hN S u) := by
  obtain ⟨v, rfl⟩ := (hπ.bijective_relativeMap hH S).2 u
  have h1 : relativeMap hH (M.locPush (pSubmonoid G p) f) (relativeMap hH (π.loc p S) v) =
      relativeMap hH (π.loc p T) (relativeMap hH (P.locPush (pSubmonoid G p) f) v) := by
    apply relativeInclusion_injective hH
    simp only [relativeInclusion_relativeMap, π.loc_push]
  rw [h1, relativeComparison_relativeMap, relativeComparison_relativeMap, ← φ.loc_push,
    relativeInclusion_relativeMap]

/-- **The comparison of the stable parts at `G/H`.** -/
def stableComparison : M.stableBlock hH ≃ₗ[PLocal G p]
    N.stableValues (pSubmonoid G p) (quotObj G H) :=
  (relativeComparison hH hπ hφ hN (quotObj G H)).ofSubmodules _ _ (by
    ext y
    let c := relativeComparison hH hπ hφ hN (quotObj G H)
    rw [Submodule.mem_map_equiv, mem_stableValues, stableBlock, LinearMap.mem_ker,
      LinearMap.sub_apply, sub_eq_zero]
    rw [← (relativeComparison hH hπ hφ hN _).injective.eq_iff, relativeComparison_locPull,
      relativeComparison_locPull]
    rw [LinearEquiv.apply_symm_apply])

theorem coe_stableComparison (y : M.stableBlock hH) :
    (stableComparison hH hπ hφ hN y).val = relativeComparison hH hπ hφ hN (quotObj G H) y.val :=
  rfl

/-- **The restriction `r_H : M(pt)_(p) → N(G/H)_(p)^inv`.** -/
def relativeRestriction : M.pValue p (point G) →ₗ[PLocal G p]
    N.stableValues (pSubmonoid G p) (quotObj G H) :=
  (stableComparison hH hπ hφ hN).toLinearMap ∘ₗ M.blockRestriction hH

/-- If `x` restricts to the image of `y ∈ P(G/H)_(p)`, then `r_H(x)` is the image of `y`. -/
theorem relativeRestriction_eq {x : M.pValue p (point G)} {y : P.pValue p (quotObj G H)}
    (h : π.loc p _ y = M.locPull (pSubmonoid G p) (terminal.from (quotObj G H)) x) :
    (relativeRestriction hH hπ hφ hN x).val = φ.loc p _ y := by
  rw [relativeRestriction, LinearMap.comp_apply, LinearEquiv.coe_coe, coe_stableComparison,
    blockRestriction_apply, ← h, relativeComparison_relativeProjection]

/-- The section of `r_H` given by the weighted transfer. -/
def relativeTransfer : N.stableValues (pSubmonoid G p) (quotObj G H) →ₗ[PLocal G p]
    M.pValue p (point G) :=
  M.weightedTransfer hH ∘ₗ (stableComparison hH hπ hφ hN).symm.toLinearMap

theorem relativeRestriction_relativeTransfer (y) :
    relativeRestriction hH hπ hφ hN (relativeTransfer hH hπ hφ hN y) = y := by
  rw [relativeRestriction, relativeTransfer, LinearMap.comp_apply, LinearMap.comp_apply,
    blockRestriction_weightedTransfer]
  exact LinearEquiv.apply_symm_apply _ y

theorem relativeTransfer_relativeRestriction (x) :
    relativeTransfer hH hπ hφ hN (relativeRestriction hH hπ hφ hN x) = blockIdempotent hH • x := by
  rw [relativeRestriction, relativeTransfer, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg (M.weightedTransfer hH) (LinearEquiv.symm_apply_apply _ _)).trans
    (M.weightedTransfer_blockRestriction hH x)

/-- The restriction `r_H` is a localization at `q(H, p)`. -/
theorem isLocalizedModule_relativeRestriction :
    IsLocalizedModule (primeIdeal H p).primeCompl
      ((relativeRestriction hH hπ hφ hN).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_of_block hH _ (relativeTransfer hH hπ hφ hN)
    (relativeRestriction_relativeTransfer hH hπ hφ hN)
    (relativeTransfer_relativeRestriction hH hπ hφ hN)

theorem relativeTransfer_mem_blockSummand (y) :
    relativeTransfer hH hπ hφ hN y ∈ blockSummand (M.pValue p (point G)) hH := by
  have h1 := relativeTransfer_relativeRestriction hH hπ hφ hN (relativeTransfer hH hπ hφ hN y)
  rw [relativeRestriction_relativeTransfer] at h1
  exact (mem_blockSummand hH).2 h1.symm

theorem relativeTransfer_relativeRestriction_of_mem {x : M.pValue p (point G)}
    (hx : x ∈ blockSummand (M.pValue p (point G)) hH) :
    relativeTransfer hH hπ hφ hN (relativeRestriction hH hπ hφ hN x) = x := by
  rw [relativeTransfer_relativeRestriction]
  exact (mem_blockSummand hH).1 hx

/-- **`e(H) M(pt)_(p) ≅ N(G/H)_(p)^inv`**, induced by the restriction `r_H`. -/
def blockSummandEquiv : blockSummand (M.pValue p (point G)) hH ≃ₗ[PLocal G p]
    N.stableValues (pSubmonoid G p) (quotObj G H) :=
  LinearEquiv.ofBijective ((relativeRestriction hH hπ hφ hN).domRestrict _)
    ⟨fun x y h ↦ Subtype.ext (by
      rw [← relativeTransfer_relativeRestriction_of_mem hH hπ hφ hN x.2,
        ← relativeTransfer_relativeRestriction_of_mem hH hπ hφ hN y.2]
      exact congrArg _ h), fun y ↦ ⟨⟨_, relativeTransfer_mem_blockSummand hH hπ hφ hN y⟩,
        relativeRestriction_relativeTransfer hH hπ hφ hN y⟩⟩

theorem blockSummandEquiv_apply (x : blockSummand (M.pValue p (point G)) hH) :
    blockSummandEquiv hH hπ hφ hN x = relativeRestriction hH hπ hφ hN x.val := rfl

/-- **Naturality.** Morphisms `M → M'`, `P → P'`, `N → N'` which commute with the given morphisms
commute with the comparisons. -/
theorem relativeComparison_naturality {M' N' P' : MackeyFunctor.{u, u, u} G} {π' : Hom P' M'}
    {φ' : Hom P' N'} (hπ' : π'.IsTorsionIso (primeIdeal H p).primeCompl)
    (hφ' : φ'.IsTorsionIso (primeIdeal H p).primeCompl)
    (hN' : ∀ S (y : N'.pValue p S), blockIdempotent hH • y = y) (α : Hom M M') (β : Hom P P')
    (γ : Hom N N') (h1 : ∀ S x, π'.app S (β.app S x) = α.app S (π.app S x))
    (h2 : ∀ S x, φ'.app S (β.app S x) = γ.app S (φ.app S x)) (S : Action FintypeCat.{u} G)
    (u : relativeModule H p (M.pValue p S)) :
    relativeComparison hH hπ' hφ' hN' S (relativeMap hH (α.loc p S) u) =
      γ.loc p S (relativeComparison hH hπ hφ hN S u) := by
  obtain ⟨v, rfl⟩ := (hπ.bijective_relativeMap hH S).2 u
  have key {A B C D : MackeyFunctor.{u, u, u} G} (f : Hom A B) (g : Hom B D) (f' : Hom A C)
      (g' : Hom C D) (h : ∀ S x, g.app S (f.app S x) = g'.app S (f'.app S x)) (x : A.pValue p S) :
      g.loc p S (f.loc p S x) = g'.loc p S (f'.loc p S x) := by
    induction x using LocalizedModule.induction_on with
    | h x d =>
      simp only [Hom.loc, LocalizedModule.map_mk]
      exact congrArg (fun y ↦ LocalizedModule.mk y d) (h S x)
  have h3 : relativeMap hH (α.loc p S) (relativeMap hH (π.loc p S) v) =
      relativeMap hH (π'.loc p S) (relativeMap hH (β.loc p S) v) := by
    apply relativeInclusion_injective hH
    simp only [relativeInclusion_relativeMap, key β π' π α h1]
  rw [h3, relativeComparison_relativeMap, relativeComparison_relativeMap,
    relativeInclusion_relativeMap, key β φ' φ γ h2]

/-- The restrictions `r_H` are natural. -/
theorem relativeRestriction_naturality {M' N' P' : MackeyFunctor.{u, u, u} G} {π' : Hom P' M'}
    {φ' : Hom P' N'} (hπ' : π'.IsTorsionIso (primeIdeal H p).primeCompl)
    (hφ' : φ'.IsTorsionIso (primeIdeal H p).primeCompl)
    (hN' : ∀ S (y : N'.pValue p S), blockIdempotent hH • y = y) (α : Hom M M') (β : Hom P P')
    (γ : Hom N N') (h1 : ∀ S x, π'.app S (β.app S x) = α.app S (π.app S x))
    (h2 : ∀ S x, φ'.app S (β.app S x) = γ.app S (φ.app S x)) (x : M.pValue p (point G)) :
    (relativeRestriction hH hπ' hφ' hN' (α.loc p _ x)).val =
      γ.loc p _ (relativeRestriction hH hπ hφ hN x).val := by
  refine Eq.trans ?_ (relativeComparison_naturality hH hπ hφ hN hπ' hφ' hN' α β γ h1 h2 _
    (M.blockRestriction hH x).val)
  refine congrArg (relativeComparison hH hπ' hφ' hN' _) ?_
  exact (congrArg Subtype.val (α.stable_blockRestriction hH x)).symm

end Comparison

/-- **The product of the restrictions `r_H`** over the classes `(H)` with `p ∤ |WH|`. -/
def relativeRestrictionProductEquiv {P N : DefiningClass G p → MackeyFunctor.{u, u, u} G}
    {π : ∀ i, Hom (P i) M} {φ : ∀ i, Hom (P i) (N i)}
    (hπ : ∀ i, (π i).IsTorsionIso (primeIdeal i.val.out p).primeCompl)
    (hφ : ∀ i, (φ i).IsTorsionIso (primeIdeal i.val.out p).primeCompl)
    (hN : ∀ i S (y : (N i).pValue p S), blockIdempotent i.2 • y = y) :
    M.pValue p (point G) ≃ₗ[PLocal G p]
      ∀ i : DefiningClass G p, (N i).stableValues (pSubmonoid G p) (quotObj G i.val.out) :=
  splitBlockProductEquiv (G := G) (p := p) (X := M.pValue p (point G))
    (Y := fun i ↦ ↥((N i).stableValues (pSubmonoid G p) (quotObj G i.val.out)))
    (fun i ↦ relativeRestriction i.2 (hπ i) (hφ i) (hN i))
    (fun i ↦ relativeTransfer i.2 (hπ i) (hφ i) (hN i))
    (fun i ↦ relativeRestriction_relativeTransfer i.2 (hπ i) (hφ i) (hN i))
    (fun i ↦ relativeTransfer_relativeRestriction i.2 (hπ i) (hφ i) (hN i))

theorem relativeRestrictionProductEquiv_apply {P N : DefiningClass G p → MackeyFunctor.{u, u, u} G}
    {π : ∀ i, Hom (P i) M} {φ : ∀ i, Hom (P i) (N i)}
    (hπ : ∀ i, (π i).IsTorsionIso (primeIdeal i.val.out p).primeCompl)
    (hφ : ∀ i, (φ i).IsTorsionIso (primeIdeal i.val.out p).primeCompl)
    (hN : ∀ i S (y : (N i).pValue p S), blockIdempotent i.2 • y = y) (x) (i : DefiningClass G p) :
    relativeRestrictionProductEquiv hπ hφ hN x i =
      relativeRestriction i.2 (hπ i) (hφ i) (hN i) x := rfl

end MackeyFunctor

end TopComb
