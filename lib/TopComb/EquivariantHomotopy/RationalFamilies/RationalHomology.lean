module

public import TopComb.BurnsideRing.FamilyHomology.RelativeRestriction
public import TopComb.EquivariantHomotopy.RationalFamilies.RationalBlocks

/-!
# Rational homology with families

Let `h` be an additive stable equivariant homology theory for the finite group `G` and `H` a
subgroup of `G`. We consider the localizations at the prime ideal `q(H, 0) = ker φ_H` of `A(G)`; the
index `(0)` denotes the localization at the nonzero integers, that is, the tensor product with `ℚ`.
For a pair `E = (E₁, E₂)` of classifying spaces for the families `𝔉₁` and `𝔉₂` let `h_*[𝔉₁, 𝔉₂](X)`
be the groups `h_*(E ∧ X)`.

* `bijective_smul_smashObj_zero`, `isLocalizedModule_smashObj_zero`: if `q(K, 0) = q(H, 0)` for all
  `K ∈ 𝔉₁ ∖ 𝔉₂`, then the elements outside `q(H, 0)` act bijectively on `h_*[𝔉₁, 𝔉₂](X)_(0)`, and
  the map to the localization at `q(H, 0)` is an isomorphism.
* `rationalRestriction`: the map
  `r_H : h^G_a(X)_(0) → h^H_a(X)_(0)^inv → h^H_a[F_H, F'_H](X)_(0)^inv`, where `F_H` consists of the
  subgroups subconjugate to `H` and `F'_H` of those which are not conjugate to `H`. It is the
  localization at `q(H, 0)`, natural in `X`, and compatible with suspension.

No condition on the order of `NH/H` is needed. The statements for the prime ideals `q(H, p)` are in
`TopComb.BurnsideRing.FamilyHomology.RelativeRestriction`. See T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, IV.(10.3), (10.16), (10.17), pp. 286–290.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

namespace BurnsideRing

variable {G : Type u} [Group G] [Finite G] {H : Subgroup G}

theorem exists_mem_primeCompl_mark_eq_zero_zero {K : Subgroup G}
    (h : primeIdeal K 0 ≠ primeIdeal H 0) :
    ∃ y ∈ (primeIdeal H 0).primeCompl, mark K y = 0 :=
  ⟨orbitMultiplier H, orbitMultiplier_notMem,
    mark_orbitMultiplier_of_ne fun h' ↦ h (primeIdeal_zero_eq_iff.2 h')⟩

theorem primeIdeal_zero_ne_of_notMem {K : Subgroup G} (hK : K ∉ subconjFamily H) :
    primeIdeal K 0 ≠ primeIdeal H 0 :=
  fun h ↦ hK (primeIdeal_zero_eq_iff.1 h).le

theorem classOf_quotObj_mem_zero (H : Subgroup G) :
    classOf (quotObj G H).V ∈ (primeIdeal H 0).primeCompl := by
  rw [show classOf (quotObj G H).V = orbitClass (OrbitType.mk H) from classOf_quotient H]
  exact orbitClass_notMem_zero H

/-- If a module is torsion for the prime ideals `q(K, 0) ≠ q(H, 0)`, then `e(H)` acts as the
identity on its localization at the nonzero integers. -/
theorem rationalBlock_smul_eq_self {N : Type*} [AddCommGroup N] [Module (BurnsideRing G) N]
    (h : ∀ K : Subgroup G, primeIdeal K 0 ≠ primeIdeal H 0 →
      ∀ y : N, ∃ a ∈ (primeIdeal K 0).primeCompl, a • y = 0)
    (y : LocalizedModule (rationalSubmonoid G) N) : rationalBlock H • y = y := by
  let := Fintype.ofFinite (OrbitType G)
  have h1 : rationalBlock H = rationalBlock (OrbitType.mk H).out := by
    classical
    refine ext_localizedMark fun K ↦ ?_
    rw [localizedMark_rationalBlock, localizedMark_rationalBlock, OrbitType.mk_out]
  rw [h1]
  refine smul_eq_self_of_torsion (fun o : OrbitType G ↦ isLocalBlock_rationalBlock o.out)
    sum_rationalBlock (OrbitType.mk H) (fun o ho ↦ h _ fun h' ↦ ho ?_) y
  rw [← primeIdeal_zero_eq_iff.1 h', OrbitType.mk_out]

end BurnsideRing

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)
  {H : Subgroup G}

/-! ### Families in the difference of which the prime ideal is constant -/

section Local

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
  (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
  (hq : ∀ K ∈ 𝔉₁ \ 𝔉₂, primeIdeal K 0 = primeIdeal H 0) (X : C.FullSubcategory) (a : A)

include hT hE h𝔉₁ h𝔉₂ hq

/-- The idempotent `e(H)` acts as the identity on `h_a(S⁺ ∧ (E ∧ X))_(0)`. -/
theorem rationalBlock_smul_smashObj (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locValue
      (rationalSubmonoid G) S) : rationalBlock H • y = y :=
  rationalBlock_smul_eq_self (fun _ hK y ↦ mem_torsionPart.1 (isBurnsideTorsion_smashObj hC hcof hT
    hE h𝔉₁ h𝔉₂ (fun L hL hL' ↦ exists_mem_primeCompl_mark_eq_zero_zero
      ((hq L ⟨hL, hL'⟩).trans_ne hK.symm)) X a S y)) y

/-- **Multiplication by an element outside `q(H, 0)` is an automorphism of `h_*[𝔉₁, 𝔉₂]_(0)`.** -/
theorem bijective_smul_smashObj_zero (S : Action FintypeCat.{u} G) {y : BurnsideRing G}
    (hy : y ∉ primeIdeal H 0) : Function.Bijective fun x :
      (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locValue
        (rationalSubmonoid G) S ↦ y • x :=
  (isLocalBlock_rationalBlock H).bijective_smul
    (rationalBlock_smul_smashObj hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S) hy

/-- **The groups `h_*[𝔉₁, 𝔉₂](X)_(0)` are the localization of `h_*[𝔉₁, 𝔉₂](X)` at `q(H, 0)`.** -/
theorem isLocalizedModule_smashObj_zero (S : Action FintypeCat.{u} G) :
    IsLocalizedModule (primeIdeal H 0).primeCompl
      (LocalizedModule.mkLinearMap (rationalSubmonoid G)
        ((T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj S)) :=
  (isLocalBlock_rationalBlock H).isLocalizedModule_mkLinearMap
    (rationalBlock_smul_smashObj hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S)

end Local

/-! ### The families of a prime ideal -/

section Restriction

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H 0) E)
  (X : C.FullSubcategory) (a : A)

include hT hE

theorem isTorsionIso_projHom_zero :
    (T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).IsTorsionIso
      (primeIdeal H 0).primeCompl :=
  isTorsionIso_familyProjection hC hT hE.space subconjFamily_closed (fun _ hK ↦
    exists_mem_primeCompl_mark_eq_zero_zero (primeIdeal_zero_ne_of_notMem hK)) X a

theorem isTorsionIso_toPairHom_zero :
    (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).IsTorsionIso
      (primeIdeal H 0).primeCompl :=
  isTorsionIso_relativeMap hC hcof hT hE sdiff_primeFamily_zero_closed (fun _ hK ↦
    exists_mem_primeCompl_mark_eq_zero_zero hK.2) X a

theorem isLocalizedModule_smashObj_subconjFamily_zero (S : Action FintypeCat.{u} G) :
    IsLocalizedModule (primeIdeal H 0).primeCompl
      (LocalizedModule.mkLinearMap (rationalSubmonoid G)
        ((T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj S)) :=
  isLocalizedModule_smashObj_zero hC hT hcof hE subconjFamily_closed
    sdiff_primeFamily_zero_closed (fun _ hK ↦ by
      by_contra h
      exact hK.2 ⟨hK.1, h⟩) X a S

/-- The isomorphisms `h_a(S⁺ ∧ X)_q ≅ h_a(S⁺ ∧ (E ∧ X))_q`, `q = q(H, 0)`, given by the maps
`h_a(S⁺ ∧ X) ← h_a(S⁺ ∧ (E₁⁺ ∧ X)) → h_a(S⁺ ∧ (E ∧ X))`. -/
def rationalFamilyEquiv : LocalEquiv (T.mackeyFunctor hC.isTransferStable a X)
    (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)) (primeIdeal H 0).primeCompl :=
  .ofSpan (isTorsionIso_projHom_zero hC hT hE X a) (isTorsionIso_toPairHom_zero hC hT hcof hE X a)

/-- **The map `r_H : h^G_a(X)_(0) → h^H_a[F_H, F'_H](X)_(0)^inv`.** -/
def rationalRestriction :
    (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G) →ₗ[
      Rational G] (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
        (rationalSubmonoid G) (quotObj G H) :=
  localRestriction (rationalSubmonoid_le H) (rationalFamilyEquiv hC hT hcof hE X a)
    (isLocalizedModule_smashObj_subconjFamily_zero hC hT hcof hE X a) _ (classOf_quotObj_mem_zero H)

/-- **`r_H` is the localization at `q(H, 0)`.** -/
theorem isLocalizedModule_rationalRestriction : IsLocalizedModule (primeIdeal H 0).primeCompl
    ((rationalRestriction hC hT hcof hE X a).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_localRestriction _ _ _ _ _

omit hT in
/-- The value of the isomorphism of the localizations at `G/H` is given by `orbitPassage`. -/
theorem rationalFamilyEquiv_apply (hT : T.IsAdditive)
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue (primeIdeal H 0).primeCompl
      (quotObj G H)) :
    (rationalFamilyEquiv hC hT hcof hE X a).equiv (quotObj G H) x =
      LocalizedModule.map _ (orbitPassage hC hcof hE X a) x := by
  obtain ⟨z, rfl⟩ := ((isTorsionIso_projHom_zero hC hT hE X a).bijective_locAt _).2 x
  refine (LocalEquiv.ofSpan_apply _ _ _ z).trans ?_
  induction z using LocalizedModule.induction_on with
  | h z d =>
    rw [Hom.locAt_mk, Hom.locAt_mk, LocalizedModule.map_mk, orbitPassage_projHom]

/-- **`r_H` is the restriction to `H`, followed by the map to the relative groups.** -/
theorem rationalRestriction_apply
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G)) :
    (rationalRestriction hC hT hcof hE X a x).val =
      LocalizedModule.map (rationalSubmonoid G) (orbitPassage hC hcof hE X a)
        ((T.mackeyFunctor hC.isTransferStable a X).locPull (rationalSubmonoid G)
          (terminal.from (quotObj G H)) x) := by
  refine (localRestriction_eq_iff _ _ _ _ _ _ _).2 ?_
  rw [rationalFamilyEquiv_apply, map_coarsen]

/-- `r_H` is natural in `X`. -/
theorem rationalRestriction_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G)) :
    (rationalRestriction hC hT hcof hE Y a
      ((T.mackeyMap hC.isTransferStable a f).locAt (rationalSubmonoid G) _ x)).val =
      (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)).locAt (rationalSubmonoid G) _
        (rationalRestriction hC hT hcof hE X a x).val := by
  refine localRestriction_naturality _ _ _ _ _ _ _ _ _ (LocalEquiv.ofSpan_naturality
    (T.mackeyMap hC.isTransferStable a f)
    (T.mackeyMap hC.isTransferStable a (smashHom hC (isGCofibration_bot G) f))
    (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)) _ _ _ _ (fun S x ↦ ?_) (fun S x ↦ ?_)
    _) x
  · refine (mackeyMap_comp hC _ _ a S x).symm.trans (Eq.trans ?_ (mackeyMap_comp hC _ _ a S x))
    exact mackeyMap_congr hC (.of_eq (RelSmash.proj_naturality E.carrier f.hom)) a S x
  · refine (mackeyMap_comp hC _ _ a S x).symm.trans (Eq.trans ?_ (mackeyMap_comp hC _ _ a S x))
    exact mackeyMap_congr hC (.of_eq (RelSmash.map_comp_map (GTopPair.toPair E) f.hom)) a S x

/-- `r_H` commutes with the suspension isomorphisms. -/
theorem rationalRestriction_line
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G)) :
    (rationalRestriction hC hT hcof hE (hC.lineObj X) (a + T.ι 1)
      ((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).locAt
        (rationalSubmonoid G) _ x)).val =
      (smashLine hC hcof X a).locAt (rationalSubmonoid G) _
        (rationalRestriction hC hT hcof hE X a x).val := by
  refine localRestriction_naturality _ _ _ _ _ _ _ _ _ (LocalEquiv.ofSpan_naturality
    (T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property)
    (smashLine hC (isGCofibration_bot G) X a) (smashLine hC hcof X a) _ _ _ _ (fun S x ↦ ?_)
    (fun S x ↦ ?_) _) x
  · refine (mackeyMap_comp hC _ _ _ S _).symm.trans (Eq.trans ?_
      (mackeyLine_naturality hC (projHom hC E.carrier X) a S x))
    refine mackeyMap_congr hC (.of_eq (hom_ext_apply fun z ↦ ?_)) _ S _
    induction z using Smash.mk_induction with
    | h v z =>
      induction z using RelSmash.induction with
      | h e x => rfl
      | hpt => exact (Smash.mk_right v).symm
  · refine (mackeyMap_comp hC _ _ _ S _).symm.trans (Eq.trans ?_ (congrArg
      ((T.mackeyMap hC.isTransferStable _ (smashLineTwistHom hC hcof X)).app S)
      (mackeyLine_naturality hC (toPairHom hC hcof X) a S x)))
    refine Eq.trans ?_ (mackeyMap_comp hC _ _ _ S _)
    refine mackeyMap_congr hC (.of_eq (hom_ext_apply fun z ↦ ?_)) _ S _
    induction z using Smash.mk_induction with
    | h v z =>
      induction z using RelSmash.induction with
      | h e x => rfl
      | hpt => rfl

end Restriction

/-- **The product of the maps `r_H`** over all conjugacy classes of subgroups. -/
def rationalRestrictionProductEquiv {E : OrbitType G → GTopPair G}
    (hcof : ∀ o, IsGCofibration G ((E o).sub : Set (E o).carrier))
    (hE : ∀ o : OrbitType G, IsFamilyPair (subconjFamily o.out)
      (subconjFamily o.out \ primeFamily o.out 0) (E o)) (X : C.FullSubcategory) (a : A) :
    (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G) ≃ₗ[
      Rational G] ∀ o : OrbitType G, (T.mackeyFunctor hC.isTransferStable a
        (hC.smashObj (E o) (hcof o) X)).stableValues (rationalSubmonoid G) (quotObj G o.out) :=
  letI := Fintype.ofFinite (OrbitType G)
  localRestrictionProductEquiv (fun o : OrbitType G ↦ isLocalBlock_rationalBlock o.out)
    sum_rationalBlock (fun o o' ho ↦ rationalBlock_mul_eq_zero (by
      rwa [OrbitType.mk_out, OrbitType.mk_out]))
    (fun o ↦ rationalFamilyEquiv hC hT (hcof o) (hE o) X a)
    (fun o ↦ isLocalizedModule_smashObj_subconjFamily_zero hC hT (hcof o) (hE o) X a)
    (fun o ↦ quotObj G o.out) fun o ↦ classOf_quotObj_mem_zero o.out

end StableHomologyTheory

end TopComb
