module

public import TopComb.BurnsideRing.FamilyHomology.RelativeRestriction
public import TopComb.EquivariantHomotopy.FamilyCohomology.FamilyAnnihilators
public import TopComb.EquivariantHomotopy.RationalFamilies.RationalBlocks

/-!
# Localization at prime ideals of the Burnside ring and cohomology with families

Let `h` be an additive stable equivariant cohomology theory for the finite group `G` and `H` a
subgroup of `G`. Let `p` be a prime number with `p ∤ |WH|`, or `p = 0`. We assume that the groups
`h^a(X)` have no torsion prime to `p` (`HasNoTorsionPrimeTo`); this holds if they are modules over
`ℤ_(p)`. For a pair `E = (E₁, E₂)` of classifying spaces for the families `𝔉₁` and `𝔉₂` let
`h^*[𝔉₁, 𝔉₂](X)` be the groups `h^*(E ∧ X)`.

* `BurnsideRing.IsPrimeBlock H p D₀ D e`: the properties of the prime ideal `q(H, p)`, with
  complement `D`, and of the idempotent `e = e(H)` which are used here. They hold in both cases
  (`isPrimeBlock_blockIdempotent`, `isPrimeBlock_rationalBlock`).
* `isLocalizedModule_cohomology_smashObj`: if `q(K, p) = q(H, p)` for all `K ∈ 𝔉₁ ∖ 𝔉₂`, then
  `h^*[𝔉₁, 𝔉₂](X)_(p)` is the localization of `h^*[𝔉₁, 𝔉₂](X)` at `q(H, p)`.
* `cohomologyRestriction`: the map `r_H : h_G^a(X)_(p) → h_H^a[F_H, F'_H](X)_(p)^inv`. It is the
  localization at `q(H, p)`, natural in `X`, and compatible with suspension. The map
  `j : h_H^a[F_H, F'_H](X) → h_H^a(X)`, `cohomologyPassage`, of the cohomology sequence of the pair
  is injective after localization at `(p)`, and `r_H(x)` is the element with
  `j(r_H(x)) = e(H) res_H(x)` (`cohomologyPassage_restriction`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.3), (10.16), (10.17),
pp. 286–290, where the statements are given for homology theories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

/-! ### Blocks of the prime ideals -/

namespace BurnsideRing

variable {G : Type u} [Group G] [Finite G] {H : Subgroup G} {p : ℕ}
  {D₀ D : Submonoid (BurnsideRing G)} {e : Localization D₀}

variable (H p D₀ D e) in
/-- The properties of the prime ideal `q(H, p)`, with complement `D`, and of the idempotent `e` of
`D₀⁻¹A(G)` which are used for cohomology with families: `e` is a local block for `D`; there is an
element `b = n e` of `A(G)`, with an integer `n` prime to `p`, whose marks are `n` at the subgroups
`K` with `q(K, p) = q(H, p)` and `0` at the other subgroups; `[G/H]` belongs to `D`; and `H` is
maximal, up to conjugacy, among the subgroups `K` with `q(K, p) = q(H, p)`. -/
structure IsPrimeBlock : Prop extends IsLocalBlock D₀ D e where
  exists_multiplier : ∃ (b : BurnsideRing G) (n : ℤ), ¬ (p : ℤ) ∣ n ∧ (n : BurnsideRing G) ∈ D₀ ∧
    b ∈ D ∧
    algebraMap _ (Localization D₀) (n : BurnsideRing G) * e = algebraMap _ (Localization D₀) b ∧
    ∀ K : Subgroup G, (primeIdeal K p = primeIdeal H p → mark K b = n) ∧
      (primeIdeal K p ≠ primeIdeal H p → mark K b = 0)
  classOf_mem : classOf (quotObj G H).V ∈ D
  mem_subconjFamily : ∀ K : Subgroup G, primeIdeal K p = primeIdeal H p → K ∈ subconjFamily H
  closed : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K →
    K ∈ subconjFamily H \ primeFamily H p → L ∈ subconjFamily H \ primeFamily H p

/-- The idempotent `e(H)` of `A(G)_(0)` and the prime ideal `q(H, 0)`. -/
theorem isPrimeBlock_rationalBlock (H : Subgroup G) :
    IsPrimeBlock H 0 (rationalSubmonoid G) (primeIdeal H 0).primeCompl (rationalBlock H) where
  toIsLocalBlock := isLocalBlock_rationalBlock H
  exists_multiplier := by
    refine ⟨orbitMultiplier H, Nat.card G, ?_, ⟨_, ?_, rfl⟩, orbitMultiplier_notMem,
      card_mul_rationalBlock H, fun K ↦ ⟨fun h ↦ mark_orbitMultiplier (primeIdeal_zero_eq_iff.1 h),
        fun h ↦ mark_orbitMultiplier_of_ne fun h' ↦ h (primeIdeal_zero_eq_iff.2 h')⟩⟩
    · rw [Nat.cast_zero, zero_dvd_iff, Nat.cast_eq_zero]
      exact Nat.card_pos.ne'
    · exact_mod_cast Nat.card_pos.ne'
  classOf_mem := by
    rw [show classOf (quotObj G H).V = orbitClass (OrbitType.mk H) from classOf_quotient H]
    exact orbitClass_notMem_zero H
  mem_subconjFamily _ h := (primeIdeal_zero_eq_iff.1 h).le
  closed := sdiff_primeFamily_zero_closed

/-- The idempotent `e(H)` of `A(G)_(p)` and the prime ideal `q(H, p)`, for a prime number `p` with
`p ∤ |WH|`. -/
theorem isPrimeBlock_blockIdempotent [Fact p.Prime] (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    IsPrimeBlock H p (pSubmonoid G p) (primeIdeal H p).primeCompl (blockIdempotent hH) where
  toIsLocalBlock := isLocalBlock_blockIdempotent hH
  exists_multiplier := by
    obtain ⟨⟨b, ⟨_, n, hn, rfl⟩⟩, hb⟩ := IsLocalization.surj (pSubmonoid G p) (blockIdempotent hH)
    have hb : blockIdempotent hH * algebraMap _ (PLocal G p) (n : BurnsideRing G) =
      algebraMap _ (PLocal G p) b := hb
    have hm (K : Subgroup G) : (mark K b : ℚ) = pMark p K (blockIdempotent hH) * n := by
      rw [← pMark_algebraMap (p := p), ← hb, map_mul, pMark_algebraMap, map_intCast, Int.cast_id]
    have h1 (K : Subgroup G) (h : primeIdeal K p = primeIdeal H p) : mark K b = n := by
      have := hm K
      rw [pMark_blockIdempotent_eq_one hH h, one_mul] at this
      exact_mod_cast this
    refine ⟨b, n, hn, ⟨n, hn, rfl⟩, fun h ↦ ?_, (mul_comm _ _).trans hb, fun K ↦ ⟨h1 K, fun h ↦ ?_⟩⟩
    · rw [SetLike.mem_coe, mem_primeIdeal, h1 H rfl] at h
      exact hn h
    · have := hm K
      rw [pMark_blockIdempotent_eq_zero hH h, zero_mul] at this
      exact_mod_cast this
  classOf_mem := by
    rw [show classOf (quotObj G H).V = orbitClass (OrbitType.mk H) from classOf_quotient H]
    change _ ∉ primeIdeal H p
    rw [mem_primeIdeal, mark_orbitClass_mk_self]
    exact not_dvd_int hH
  mem_subconjFamily _ h := ((primeIdeal_eq_iff hH _).1 h.symm).2
  closed := sdiff_primeFamily_closed hH

end BurnsideRing

/-- The inverse of a bijective morphism of Mackey functors. -/
def MackeyFunctor.Hom.inverse {G : Type u} [Group G] {M N : MackeyFunctor.{u, u, u} G}
    (φ : MackeyFunctor.Hom M N) (h : ∀ S, Function.Bijective (φ.app S)) :
    MackeyFunctor.Hom N M where
  app S := (AddEquiv.ofBijective (φ.app S) (h S)).symm.toAddMonoidHom
  app_pull f x := (AddEquiv.symm_apply_eq (AddEquiv.ofBijective (φ.app _) (h _))).2
    (((φ.app_pull f _).trans (congrArg (N.pull f)
      ((AddEquiv.ofBijective (φ.app _) (h _)).apply_symm_apply x))).symm)
  app_push f x := (AddEquiv.symm_apply_eq (AddEquiv.ofBijective (φ.app _) (h _))).2
    (((φ.app_push f _).trans (congrArg (N.push f)
      ((AddEquiv.ofBijective (φ.app _) (h _)).apply_symm_apply x))).symm)

theorem MackeyFunctor.Hom.app_inverse {G : Type u} [Group G]
    {M N : MackeyFunctor.{u, u, u} G} (φ : MackeyFunctor.Hom M N)
    (h : ∀ S, Function.Bijective (φ.app S)) (S : Action FintypeCat.{u} G) (x : N.obj S) :
    φ.app S ((φ.inverse h).app S x) = x :=
  (AddEquiv.ofBijective (φ.app S) (h S)).apply_symm_apply x

namespace StableCohomologyTheory

open StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableCohomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)
  {H : Subgroup G} {p : ℕ} {D₀ D : Submonoid (BurnsideRing G)} {e : Localization D₀}
  (hB : IsPrimeBlock H p D₀ D e) (hp : T.HasNoTorsionPrimeTo p)

omit [TopologicalSpace G] [DiscreteTopology G] in
include hp in
/-- Elements of `A(G)` whose marks are `0` and a fixed integer prime to `p`. -/
theorem HasNoTorsionPrimeTo.isQuasiIdempotent {b : BurnsideRing G} {n : ℤ} (hn : ¬ (p : ℤ) ∣ n)
    (hb : ∀ K : Subgroup G, mark K b = n ∨ mark K b = 0) : T.IsQuasiIdempotent b := by
  refine ⟨n, ext_mark fun K ↦ ?_, hp n hn⟩
  rw [map_mul, map_zsmul]
  rcases hb K with h | h <;> simp [h]

/-- **The value at the one-point set** is the group `h^a(X)`: the projection `pt⁺ ∧ X → X` induces
an isomorphism `h^a(X) → h^a(pt⁺ ∧ X)`. -/
theorem bijective_map_op_fold (X : C.FullSubcategory) (a : A) : Function.Bijective
    ((T.h a).map (Quiver.Hom.op (ObjectProperty.homMk
      (SetSmash.fold (MackeyFunctor.point G).V X.obj) :
      hC.isTransferStable.obj (MackeyFunctor.point G).V X ⟶ X))) := by
  let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (MackeyFunctor.point G))
  have h (g : G) : g • (default : (MackeyFunctor.point G).V) = default := Subsingleton.elim _ _
  refine T.bijective_map_op_of_homotopic a _ (ObjectProperty.homMk (SetSmash.point
    (default : (MackeyFunctor.point G).V) h X.obj)) (.of_eq ?_)
      (.of_eq (SetSmash.point_comp_fold _ h _))
  refine SetSmash.hom_ext fun s x ↦ ?_
  rw [Subsingleton.elim s (default : (MackeyFunctor.point G).V)]
  rfl

/-! ### Families in the difference of which the prime ideal is constant -/

section Local

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
  (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
  (hq : ∀ K ∈ 𝔉₁ \ 𝔉₂, primeIdeal K p = primeIdeal H p) (X : C.FullSubcategory) (a : A)

include hB in
omit [TopologicalSpace G] [DiscreteTopology G] in
/-- If the element `n - b` with the marks `0` at the subgroups `K` with `q(K, p) = q(H, p)` and `n`
at the other subgroups annihilates a module, then `e(H)` acts as the identity on its localization.
-/
theorem _root_.TopComb.BurnsideRing.IsPrimeBlock.smul_eq_self {N : Type*} [AddCommGroup N]
    [Module (BurnsideRing G) N] (hN : ∀ b : BurnsideRing G, (∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧
      ∀ K : Subgroup G, (primeIdeal K p = primeIdeal H p → mark K b = 0) ∧
        (primeIdeal K p ≠ primeIdeal H p → mark K b = n)) → ∀ y : N, b • y = 0)
    (y : LocalizedModule D₀ N) : e • y = y := by
  obtain ⟨b, n, hn, hn', -, hbe, hb⟩ := hB.exists_multiplier
  have h1 (y : N) : b • y = (n : BurnsideRing G) • y := by
    have h2 := hN (n - b) ⟨n, hn, fun K ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ y
    · rw [sub_smul, sub_eq_zero] at h2
      exact h2.symm
    · rw [map_sub, map_intCast, (hb K).1 h, Int.cast_id, sub_self]
    · rw [map_sub, map_intCast, (hb K).2 h, Int.cast_id, sub_zero]
  induction y using LocalizedModule.induction_on with
  | h y d =>
    have h2 := congrArg (· • LocalizedModule.mk y d) hbe
    simp only [mul_smul, algebraMap_smul] at h2
    have h3 := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap D₀ N) ⟨_, hn'⟩
    refine ((Module.End.isUnit_iff _).1 h3).1 (h2.trans ?_)
    change b • LocalizedModule.mk y d = (n : BurnsideRing G) • LocalizedModule.mk y d
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, h1]

include hT hB hp hE h𝔉₁ h𝔉₂ hq

/-- The idempotent `e(H)` acts as the identity on `h^a(S⁺ ∧ (E ∧ X))_(p)`. -/
theorem block_smul_cohomology_smashObj (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locValue D₀ S) :
    e • y = y := by
  refine hB.smul_eq_self (fun b ⟨n, hn, hb⟩ ↦ ?_) y
  refine isAnnihilated_smashObj hC hcof hT (hp.isQuasiIdempotent hn fun K ↦ ?_) hE h𝔉₁ h𝔉₂
    (fun K hK hK' ↦ (hb K).1 (hq K ⟨hK, hK'⟩)) X a S
  by_cases h : primeIdeal K p = primeIdeal H p
  · exact .inr ((hb K).1 h)
  · exact .inl ((hb K).2 h)

/-- **The groups `h^*[𝔉₁, 𝔉₂](X)_(p)` are the localization of `h^*[𝔉₁, 𝔉₂](X)` at `q(H, p)`.** -/
theorem isLocalizedModule_cohomology_smashObj (S : Action FintypeCat.{u} G) :
    IsLocalizedModule D (LocalizedModule.mkLinearMap D₀
      ((T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj S)) :=
  hB.isLocalizedModule_mkLinearMap
    (block_smul_cohomology_smashObj hC hT hB hp hcof hE h𝔉₁ h𝔉₂ hq X a S)

end Local

/-! ### The families of a prime ideal -/

section Restriction

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H p) E)
  (X : C.FullSubcategory) (a : A)

section Passage

include hE

/-- The projection induces an isomorphism `h_H^a(X) → h_H^a(E₁⁺ ∧ X)`, since `E₁` is
`H`-contractible. -/
theorem bijective_cohomologyProjection_quotObj : Function.Bijective
    ((T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).app (quotObj G H)) :=
  bijective_cohomologyProjection hC hE.space X a _
    (stabilizer_quotient_mem subconjFamily_closed (le_refl (OrbitType.mk H)))

/-- **The map `j : h_H^a[F_H, F'_H](X) → h_H^a(X)`**: the map
`h_H^a(E ∧ X) → h_H^a(E₁⁺ ∧ X)`, followed by the inverse of `h_H^a(X) ≅ h_H^a(E₁⁺ ∧ X)`. -/
def cohomologyPassage :
    (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj (quotObj G H) →ₗ[
      BurnsideRing G] (T.mackeyFunctor hC.isTransferStable a X).obj (quotObj G H) :=
  (LinearEquiv.ofBijective ((T.cohomologyMap hC.isTransferStable a
      (projHom hC E.carrier X)).linear (quotObj G H))
        (bijective_cohomologyProjection_quotObj hC hE X a)).symm.toLinearMap ∘ₗ
    (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).linear (quotObj G H)

theorem projection_cohomologyPassage
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj (quotObj G H)) :
    (T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).app (quotObj G H)
        (cohomologyPassage hC hcof hE X a y) =
      (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).app (quotObj G H) y :=
  (LinearEquiv.ofBijective ((T.cohomologyMap hC.isTransferStable a
      (projHom hC E.carrier X)).linear (quotObj G H))
        (bijective_cohomologyProjection_quotObj hC hE X a)).apply_symm_apply _

theorem locAt_projection_cohomologyPassage (D' : Submonoid (BurnsideRing G))
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locValue D'
      (quotObj G H)) :
    (T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).locAt D' (quotObj G H)
        (LocalizedModule.map D' (cohomologyPassage hC hcof hE X a) y) =
      (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).locAt D' (quotObj G H) y := by
  induction y using LocalizedModule.induction_on with
  | h y d => rw [LocalizedModule.map_mk, Hom.locAt_mk, Hom.locAt_mk, projection_cohomologyPassage]

end Passage

include hT hB hp hE

theorem isTorsionIso_cohomology_projHom :
    (T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).IsTorsionIso D := by
  obtain ⟨b, n, hn, -, hbD, -, hb⟩ := hB.exists_multiplier
  refine isTorsionIso_cohomologyProjection hC hbD hT (hp.isQuasiIdempotent hn fun K ↦ ?_) hE.space
    subconjFamily_closed (fun K hK ↦ (hb K).2 fun h ↦ hK (hB.mem_subconjFamily K h)) X a
  by_cases h : primeIdeal K p = primeIdeal H p
  · exact .inl ((hb K).1 h)
  · exact .inr ((hb K).2 h)

theorem isTorsionIso_cohomology_toPairHom :
    (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).IsTorsionIso D := by
  obtain ⟨b, n, hn, -, hbD, -, hb⟩ := hB.exists_multiplier
  refine isTorsionIso_cohomologyRelativeMap hC hcof hbD hT (hp.isQuasiIdempotent hn fun K ↦ ?_) hE
    hB.closed (fun K hK ↦ (hb K).2 hK.2) X a
  by_cases h : primeIdeal K p = primeIdeal H p
  · exact .inl ((hb K).1 h)
  · exact .inr ((hb K).2 h)

theorem block_smul_cohomology_subconjFamily (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locValue D₀ S) :
    e • y = y :=
  block_smul_cohomology_smashObj hC hT hB hp hcof hE subconjFamily_closed hB.closed (fun _ hK ↦ by
    by_contra h
    exact hK.2 ⟨hK.1, h⟩) X a S y

theorem isLocalizedModule_cohomology_subconjFamily (S : Action FintypeCat.{u} G) :
    IsLocalizedModule D (LocalizedModule.mkLinearMap D₀
      ((T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj S)) :=
  hB.isLocalizedModule_mkLinearMap
    (block_smul_cohomology_subconjFamily hC hT hB hp hcof hE X a S)

/-- The isomorphisms `h^a(S⁺ ∧ X)_q ≅ h^a(S⁺ ∧ (E ∧ X))_q`, `q = q(H, p)`, given by the maps
`h^a(S⁺ ∧ X) → h^a(S⁺ ∧ (E₁⁺ ∧ X)) ← h^a(S⁺ ∧ (E ∧ X))`. -/
def cohomologyFamilyEquiv : LocalEquiv (T.mackeyFunctor hC.isTransferStable a X)
    (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)) D :=
  .ofCospan (isTorsionIso_cohomology_projHom hC hT hB hp hE X a)
    (isTorsionIso_cohomology_toPairHom hC hT hB hp hcof hE X a)

/-- **The map `r_H : h_G^a(X)_(p) → h_H^a[F_H, F'_H](X)_(p)^inv`.** -/
def cohomologyRestriction :
    (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G) →ₗ[Localization D₀]
      (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues D₀
        (quotObj G H) :=
  localRestriction hB.le (cohomologyFamilyEquiv hC hT hB hp hcof hE X a)
    (isLocalizedModule_cohomology_subconjFamily hC hT hB hp hcof hE X a) _ hB.classOf_mem

/-- **`r_H` is the localization at `q(H, p)`.** -/
theorem isLocalizedModule_cohomologyRestriction : IsLocalizedModule D
    ((cohomologyRestriction hC hT hB hp hcof hE X a).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_localRestriction _ _ _ _ _

/-- The characterization of `r_H` by the maps
`h_H^a(X)_q → h_H^a(E₁⁺ ∧ X)_q ← h_H^a(E ∧ X)_q`. -/
theorem locAt_cohomologyRestriction
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G)) :
    (T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).locAt D (quotObj G H)
        (coarsen hB.le _ ((T.mackeyFunctor hC.isTransferStable a X).locPull D₀
          (terminal.from (quotObj G H)) x)) =
      (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).locAt D (quotObj G H)
        (coarsen hB.le _ (cohomologyRestriction hC hT hB hp hcof hE X a x).val) :=
  (LocalEquiv.ofCospan_apply_eq_iff _ _ _ _ _).1
    ((localRestriction_eq_iff hB.le _ _ _ hB.classOf_mem x _).1 rfl)

/-- The map `j` is injective on the localizations at `(p)`. -/
theorem injective_map_cohomologyPassage :
    Function.Injective (LocalizedModule.map D₀ (cohomologyPassage (T := T) hC hcof hE X a)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h1 := locAt_projection_cohomologyPassage (T := T) hC hcof hE X a D₀ y
  rw [hy, map_zero] at h1
  refine (injective_iff_map_eq_zero _).1 (bijective_coarsen hB.le _
    (isLocalizedModule_cohomology_subconjFamily hC hT hB hp hcof hE X a _)).1 y ?_
  refine (injective_iff_map_eq_zero _).1
    ((isTorsionIso_cohomology_toPairHom hC hT hB hp hcof hE X a).bijective_locAt _).1 _ ?_
  rw [Hom.locAt_coarsen, ← h1, map_zero]

/-- **The element `r_H(x)` is the inverse image under `j` of the component `e(H) res_H(x)`** of the
restriction of `x` to `H`. -/
theorem cohomologyPassage_restriction
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G)) :
    LocalizedModule.map D₀ (cohomologyPassage (T := T) hC hcof hE X a)
        (cohomologyRestriction hC hT hB hp hcof hE X a x).val =
      e • (T.mackeyFunctor hC.isTransferStable a X).locPull D₀ (terminal.from (quotObj G H)) x := by
  let z := (T.mackeyFunctor hC.isTransferStable a X).locPull D₀ (terminal.from (quotObj G H)) x
  let y := (cohomologyRestriction hC hT hB hp hcof hE X a x).val
  let j := LocalizedModule.map D₀ (cohomologyPassage (T := T) hC hcof hE X a)
  have h1 : coarsen hB.le _ z = coarsen hB.le _ (j y) := by
    refine ((isTorsionIso_cohomology_projHom hC hT hB hp hE X a).bijective_locAt _).1 ?_
    refine (locAt_cohomologyRestriction hC hT hB hp hcof hE X a x).trans ?_
    rw [Hom.locAt_coarsen, Hom.locAt_coarsen]
    exact congrArg _ (locAt_projection_cohomologyPassage hC hcof hE X a D₀ y).symm
  have := isLocalizedModule_coarsen hB.le
    ((T.mackeyFunctor hC.isTransferStable a X).obj (quotObj G H))
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff D (coarsen hB.le _)).1
    ((map_sub (coarsen hB.le _) z (j y)).trans (sub_eq_zero.2 h1))
  have h2 : e • (z - j y) = 0 := hB.smul_eq_zero_of_smul c.2 hc
  rw [smul_sub, sub_eq_zero] at h2
  refine Eq.trans ?_ h2.symm
  rw [← map_smul, block_smul_cohomology_subconjFamily hC hT hB hp hcof hE X a]

/-- `r_H` is natural in `X`. -/
theorem cohomologyRestriction_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (y : (T.mackeyFunctor hC.isTransferStable a Y).locValue D₀ (point G)) :
    (cohomologyRestriction hC hT hB hp hcof hE X a
      ((T.cohomologyMap hC.isTransferStable a f).locAt D₀ _ y)).val =
      (T.cohomologyMap hC.isTransferStable a (smashHom hC hcof f)).locAt D₀ _
        (cohomologyRestriction hC hT hB hp hcof hE Y a y).val := by
  refine localRestriction_naturality _ _ _ _ _ _ _ _ _ (LocalEquiv.ofCospan_naturality
    (T.cohomologyMap hC.isTransferStable a f)
    (T.cohomologyMap hC.isTransferStable a (smashHom hC (isGCofibration_bot G) f))
    (T.cohomologyMap hC.isTransferStable a (smashHom hC hcof f)) _ _ _ _ (fun S x ↦ ?_)
    (fun S x ↦ ?_) _) y
  · exact cohomologyMap_square hC (projHom hC E.carrier X) f
      (smashHom hC (isGCofibration_bot G) f) (projHom hC E.carrier Y)
      (.of_eq (RelSmash.proj_naturality E.carrier f.hom).symm) a S x
  · exact cohomologyMap_square hC (toPairHom hC hcof X) (smashHom hC hcof f)
      (smashHom hC (isGCofibration_bot G) f) (toPairHom hC hcof Y)
      (.of_eq (RelSmash.map_comp_map (GTopPair.toPair E) f.hom).symm) a S x

/-! ### Suspension -/

omit hT hB hp hE in
/-- The inverse `h^{a+1}(S⁺ ∧ S¹ ∧ X) → h^a(S⁺ ∧ X)` of the suspension isomorphism. -/
def cohomologyDesuspension : Hom (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.lineObj X))
    (T.mackeyFunctor hC.isTransferStable a X) :=
  (T.cohomologyLine hC.isTransferStable a X (hC.lineObj X).property).inverse
    (T.bijective_cohomologyLine hC.isTransferStable a (hC.lineObj X).property)

omit hT hB hp hE in
/-- The map `h^{a+1}(S⁺ ∧ E ∧ S¹ ∧ X) → h^{a+1}(S⁺ ∧ S¹ ∧ E ∧ X) ≅ h^a(S⁺ ∧ E ∧ X)` given by the
exchange `v ∧ e ∧ x ↦ e ∧ v ∧ x` and the inverse of the suspension isomorphism. -/
def cohomologySmashDesuspension :
    Hom (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.smashObj E hcof (hC.lineObj X)))
      (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)) :=
  (cohomologyDesuspension hC (hC.smashObj E hcof X) a).comp
    (T.cohomologyMap hC.isTransferStable _ (smashLineTwistHom hC hcof X))

omit hT hB hp hE in
/-- The inverses of the suspension isomorphisms commute with the induced maps. -/
theorem cohomologyDesuspension_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.lineObj Y)).obj S) :
    (T.cohomologyMap hC.isTransferStable a f).app S ((cohomologyDesuspension hC Y a).app S y) =
      (cohomologyDesuspension hC X a).app S
        ((T.cohomologyMap hC.isTransferStable _ (lineMap hC f)).app S y) := by
  refine (T.bijective_cohomologyLine hC.isTransferStable a (hC.lineObj X).property S).1 ?_
  rw [← cohomologyLine_naturality hC]
  refine (congrArg _ (Hom.app_inverse _ _ S y)).trans (Hom.app_inverse _ _ S _).symm

/-- `r_H` commutes with the suspension isomorphisms. -/
theorem cohomologyRestriction_line
    (y : (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.lineObj X)).locValue D₀ (point G)) :
    (cohomologyRestriction hC hT hB hp hcof hE X a
      ((cohomologyDesuspension hC X a).locAt D₀ _ y)).val =
      (cohomologySmashDesuspension hC hcof X a).locAt D₀ _
        (cohomologyRestriction hC hT hB hp hcof hE (hC.lineObj X) (a + T.ι 1) y).val := by
  refine localRestriction_naturality _ _ _ _ _ _ _ _ _ (LocalEquiv.ofCospan_naturality
    (cohomologyDesuspension hC X a) (cohomologySmashDesuspension hC (isGCofibration_bot G) X a)
    (cohomologySmashDesuspension hC hcof X a) _ _ _ _ (fun S x ↦ ?_) (fun S x ↦ ?_) _) y
  · refine (cohomologyDesuspension_naturality hC a (projHom hC E.carrier X) S x).trans
      (congrArg _ (Eq.trans ?_ (cohomologyMap_comp hC _ _ _ S x)))
    refine cohomologyMap_congr hC (.of_eq (hom_ext_apply fun z ↦ ?_)) _ S _
    induction z using Smash.mk_induction with
    | h v z =>
      induction z using RelSmash.induction with
      | h e x => rfl
      | hpt => exact Smash.mk_right v
  · refine (cohomologyDesuspension_naturality hC a (toPairHom hC hcof X) S _).trans
      (congrArg _ (cohomologyMap_square hC (lineMap hC (toPairHom hC hcof X))
        (smashLineTwistHom hC hcof X) (smashLineTwistHom hC (isGCofibration_bot G) X)
          (toPairHom hC hcof (hC.lineObj X)) (.of_eq (hom_ext_apply fun z ↦ ?_)) _ S x))
    induction z using Smash.mk_induction with
    | h v z =>
      induction z using RelSmash.induction with
      | h e x => rfl
      | hpt => rfl

end Restriction

/-- **The product of the maps `r_H`** for a complete family of orthogonal blocks. -/
def cohomologyRestrictionProductEquiv {J : Type*} [Fintype J] {H : J → Subgroup G}
    {D : J → Submonoid (BurnsideRing G)} {e : J → Localization D₀}
    (hB : ∀ j, IsPrimeBlock (H j) p D₀ (D j) (e j)) (hp : T.HasNoTorsionPrimeTo p)
    (hsum : ∑ j, e j = 1) (horth : ∀ i j, i ≠ j → e i * e j = 0) {E : J → GTopPair G}
    (hcof : ∀ j, IsGCofibration G ((E j).sub : Set (E j).carrier))
    (hE : ∀ j, IsFamilyPair (subconjFamily (H j)) (subconjFamily (H j) \ primeFamily (H j) p) (E j))
    (X : C.FullSubcategory) (a : A) :
    (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G) ≃ₗ[Localization D₀]
      ∀ j, (T.mackeyFunctor hC.isTransferStable a
        (hC.smashObj (E j) (hcof j) X)).stableValues D₀ (quotObj G (H j)) :=
  localRestrictionProductEquiv (fun j ↦ (hB j).toIsLocalBlock) hsum horth
    (fun j ↦ cohomologyFamilyEquiv hC hT (hB j) hp (hcof j) (hE j) X a)
    (fun j ↦ isLocalizedModule_cohomology_subconjFamily hC hT (hB j) hp (hcof j) (hE j) X a)
    (fun j ↦ quotObj G (H j)) fun j ↦ (hB j).classOf_mem

theorem cohomologyRestrictionProductEquiv_apply {J : Type*} [Fintype J] {H : J → Subgroup G}
    {D : J → Submonoid (BurnsideRing G)} {e : J → Localization D₀}
    (hB : ∀ j, IsPrimeBlock (H j) p D₀ (D j) (e j)) (hp : T.HasNoTorsionPrimeTo p)
    (hsum : ∑ j, e j = 1) (horth : ∀ i j, i ≠ j → e i * e j = 0) {E : J → GTopPair G}
    (hcof : ∀ j, IsGCofibration G ((E j).sub : Set (E j).carrier))
    (hE : ∀ j, IsFamilyPair (subconjFamily (H j)) (subconjFamily (H j) \ primeFamily (H j) p) (E j))
    (X : C.FullSubcategory) (a : A)
    (x : (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G)) (j : J) :
    cohomologyRestrictionProductEquiv hC hT hB hp hsum horth hcof hE X a x j =
      cohomologyRestriction hC hT (hB j) hp (hcof j) (hE j) X a x := rfl

end StableCohomologyTheory

end TopComb
