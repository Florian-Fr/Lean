module

public import TopComb.BurnsideRing.FamilyHomology.TorsionIsomorphisms
public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationSuspension

/-!
# Localization at prime ideals of the Burnside ring and homology with families

Let `h` be an additive stable equivariant homology theory for the finite group `G`, `p` a prime, `H`
a subgroup of `G`, and `q(H, p)` the prime ideal of the marks `φ_H(x) ≡ 0 mod p`. For a pair
`E = (E₁, E₂)` of classifying spaces for the families `𝔉₁` and `𝔉₂` let `h_*[𝔉₁, 𝔉₂](X)` be the
groups `h_*(E ∧ X)`, and more generally `S ↦ h_a(S⁺ ∧ (E ∧ X))` the corresponding Mackey functor.

* `bijective_smul_smashObj`, `isLocalizedModule_smashObj`: if `q(K, p) = q(H, p)` for all
  `K ∈ 𝔉₁ ∖ 𝔉₂`, then the elements outside `q(H, p)` act bijectively on `h_*[𝔉₁, 𝔉₂](X)_(p)`, and
  the map to the localization at `q(H, p)` is an isomorphism.
* `familyComparison`: for `p ∤ |WH|` and the families `F_H` of the subgroups subconjugate to `H` and
  `F'_H = {L ∈ F_H | q(L, p) ≠ q(H, p)}`, **the algebraic quotient
  `A(G; F_H) M / A(G; F'_H) M` of `M = h_a(S⁺ ∧ X)_(p)` is isomorphic to
  `h_a(S⁺ ∧ (E ∧ X))_(p)`**, naturally in `S`.
* `familyRestriction`: the map
  `r_H : h^G_a(X)_(p) → h^H_a(X)_(p)^inv → h^H_a[F_H, F'_H](X)_(p)^inv`, where `h^H_a(X)` is
  `h_a((G/H)⁺ ∧ X)` and `inv` denotes the elements with equal restrictions along the two projections
  `G/H × G/H → G/H`; its section, its naturality in `X`, and its compatibility with suspension.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.3), (10.16), (10.17),
pp. 286–290.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}

/-- If `q(K, p) ≠ q(H, p)`, then some `y ∉ q(H, p)` has the mark `φ_K(y) = 0`. -/
theorem exists_mem_primeCompl_mark_eq_zero {K : Subgroup G}
    (h : primeIdeal K p ≠ primeIdeal H p) : ∃ y ∈ (primeIdeal H p).primeCompl, mark K y = 0 := by
  by_contra! h1
  exact h (primeIdeal_eq_of_ker_mark_le fun x hx ↦ by
    by_contra h2
    exact h1 x h2 (RingHom.mem_ker.1 hx))

theorem primeIdeal_ne_of_notMem_subconjFamily (hH : ¬ p ∣ Nat.card H.WeylGroup) {K : Subgroup G}
    (hK : K ∉ subconjFamily H) : primeIdeal K p ≠ primeIdeal H p := fun h ↦
  hK ((primeIdeal_eq_iff hH K).1 h.symm).2

omit [Finite G] in
theorem subconjFamily_closed {L K : Subgroup G} (h : OrbitType.mk L ≤ OrbitType.mk K)
    (hK : K ∈ subconjFamily H) : L ∈ subconjFamily H :=
  h.trans (show OrbitType.mk K ≤ OrbitType.mk H from hK)

theorem sdiff_primeFamily_closed (hH : ¬ p ∣ Nat.card H.WeylGroup) {L K : Subgroup G}
    (h : OrbitType.mk L ≤ OrbitType.mk K) (hK : K ∈ subconjFamily H \ primeFamily H p) :
    L ∈ subconjFamily H \ primeFamily H p := by
  refine ⟨subconjFamily_closed h hK.1, fun h' ↦ primeIdeal_ne_of_le hH hK.1 hK.2 h ?_⟩
  exact (primeIdeal_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 (OrbitType.mk_out _)) p).trans h'

end BurnsideRing

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)
  {p : ℕ} [Fact p.Prime] {H : Subgroup G}

/-- The suspension isomorphisms commute with the maps induced by morphisms. -/
theorem mackeyLine_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)
    (S : Action FintypeCat.{u} G) (x : (T.mackeyFunctor hC.isTransferStable a X).obj S) :
    (T.mackeyMap hC.isTransferStable (a + T.ι 1) (lineHom hC f)).app S
        ((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).app S x) =
      (T.mackeyLine hC.isTransferStable a Y (hC.lineObj Y).property).app S
        ((T.mackeyMap hC.isTransferStable a f).app S x) :=
  (ConcreteCategory.congr_hom ((T.smashSet hC.isTransferStable S.V).σ_naturality a f
    (hC.lineObj X).property (hC.lineObj Y).property) x).symm

/-- **The value at the one-point set** is the group `h_a(X)`: the projection
`h_a(pt⁺ ∧ X) → h_a(X)` is an isomorphism. -/
theorem bijective_map_fold (X : C.FullSubcategory) (a : A) : Function.Bijective
    ((T.h a).map (ObjectProperty.homMk (SetSmash.fold (MackeyFunctor.point G).V X.obj) :
      hC.isTransferStable.obj (MackeyFunctor.point G).V X ⟶ X)) := by
  let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (MackeyFunctor.point G))
  have h (g : G) : g • (default : (MackeyFunctor.point G).V) = default := Subsingleton.elim _ _
  refine bijective_map_of_homotopic (T := T) _ (ObjectProperty.homMk (SetSmash.point
    (default : (MackeyFunctor.point G).V) h X.obj)) (.of_eq ?_) ?_ a
  swap
  · exact .of_eq (SetSmash.point_comp_fold _ h _)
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

include hT hE h𝔉₁ h𝔉₂ hq

/-- The idempotent `e(H)` acts as the identity on `h_a(S⁺ ∧ (E ∧ X))_(p)`. -/
theorem block_smul_smashObj (hH : ¬ p ∣ Nat.card H.WeylGroup) (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).pValue p S) :
    blockIdempotent hH • y = y :=
  block_smul_eq_self hH (fun _ hK y ↦ exists_smul_pValue_eq_zero
    (isBurnsideTorsion_smashObj hC hcof hT hE h𝔉₁ h𝔉₂ (fun L hL hL' ↦
      exists_mem_primeCompl_mark_eq_zero ((hq L ⟨hL, hL'⟩).trans_ne hK.symm)) X a S) y) y

/-- **Multiplication by an element outside `q(H, p)` is an automorphism of `h_*[𝔉₁, 𝔉₂]_(p)`**
(T. tom Dieck, *Transformation Groups*, IV.(10.3), p. 286). -/
theorem bijective_smul_smashObj (S : Action FintypeCat.{u} G) {y : BurnsideRing G}
    (hy : y ∉ primeIdeal H p) : Function.Bijective fun x :
      (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).pValue p S ↦ y • x := by
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) H
  exact bijective_smul_of_block i.2 (block_smul_smashObj hC hT hcof hE h𝔉₁ h𝔉₂
    (fun K hK ↦ (hq K hK).trans hi) X a i.2 S) (hi ▸ hy)

/-- **The groups `h_*[𝔉₁, 𝔉₂](X)_(p)` are the localization of `h_*[𝔉₁, 𝔉₂](X)` at `q(H, p)`**
(T. tom Dieck, *Transformation Groups*, IV.(10.3), p. 286). -/
theorem isLocalizedModule_smashObj (S : Action FintypeCat.{u} G) :
    IsLocalizedModule (primeIdeal H p).primeCompl (LocalizedModule.mkLinearMap (pSubmonoid G p)
      ((T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj S)) where
  map_units y := (Module.End.isUnit_iff _).2
    (bijective_smul_smashObj hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S y.2)
  surj y := by
    induction y using LocalizedModule.induction_on with
    | h y d =>
      refine ⟨⟨y, ⟨d, pSubmonoid_le_primeCompl H d.2⟩⟩, ?_⟩
      change (d : BurnsideRing G) • LocalizedModule.mk y d = LocalizedModule.mk y 1
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel d y
  exists_of_eq {x y} h := by
    obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.1 h
    rw [one_smul, one_smul] at hc
    exact ⟨⟨c, pSubmonoid_le_primeCompl H c.2⟩, hc⟩

end Local

/-! ### The families of a prime ideal -/

section Restriction

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hH : ¬ p ∣ Nat.card H.WeylGroup)
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H p) E)
  (X : C.FullSubcategory) (a : A)

include hT hH hE

theorem isTorsionIso_projHom_subconjFamily :
    (T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).IsTorsionIso
      (primeIdeal H p).primeCompl :=
  isTorsionIso_familyProjection hC hT hE.space subconjFamily_closed (fun _ hK ↦
    exists_mem_primeCompl_mark_eq_zero (primeIdeal_ne_of_notMem_subconjFamily hH hK)) X a

theorem isTorsionIso_toPairHom_subconjFamily :
    (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).IsTorsionIso
      (primeIdeal H p).primeCompl :=
  isTorsionIso_relativeMap hC hcof hT hE (sdiff_primeFamily_closed hH) (fun _ hK ↦
    exists_mem_primeCompl_mark_eq_zero hK.2) X a

theorem block_smul_subconjFamily (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).pValue p S) :
    blockIdempotent hH • y = y :=
  block_smul_smashObj hC hT hcof hE subconjFamily_closed (sdiff_primeFamily_closed hH)
    (fun _ hK ↦ by
      by_contra h
      exact hK.2 ⟨hK.1, h⟩) X a hH S y

/-- **The algebraic and the topological relative groups agree.** For each finite `G`-set `S` the
quotient `A(G; F_H) M / A(G; F'_H) M` of `M = h_a(S⁺ ∧ X)_(p)` is isomorphic to
`h_a(S⁺ ∧ (E ∧ X))_(p)`, where `E` is a pair of classifying spaces for the families `F_H` and
`F'_H`. -/
def familyComparison (S : Action FintypeCat.{u} G) :
    relativeModule H p ((T.mackeyFunctor hC.isTransferStable a X).pValue p S) ≃ₗ[PLocal G p]
      (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).pValue p S :=
  relativeComparison hH (isTorsionIso_projHom_subconjFamily hC hT hH hE X a)
    (isTorsionIso_toPairHom_subconjFamily hC hT hcof hH hE X a)
    (block_smul_subconjFamily hC hT hcof hH hE X a) S

/-- The comparison is characterized by the maps `h_a(S⁺ ∧ X) ← h_a(S⁺ ∧ (E₁⁺ ∧ X)) →
h_a(S⁺ ∧ (E ∧ X))`. -/
theorem familyComparison_relativeProjection (S : Action FintypeCat.{u} G)
    (x : (T.mackeyFunctor hC.isTransferStable a (hC.halfObj E.carrier X)).pValue p S) :
    familyComparison hC hT hcof hH hE X a S (relativeProjection hH _
      ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).loc p S x)) =
        (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).loc p S x :=
  relativeComparison_relativeProjection hH _ _ _ S x

theorem familyComparison_locPull {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (u : relativeModule H p ((T.mackeyFunctor hC.isTransferStable a X).pValue p S')) :
    familyComparison hC hT hcof hH hE X a S (relativeMap hH
      ((T.mackeyFunctor hC.isTransferStable a X).locPull (pSubmonoid G p) f) u) =
        (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locPull (pSubmonoid G p) f
          (familyComparison hC hT hcof hH hE X a S' u) :=
  relativeComparison_locPull hH _ _ _ f u

theorem familyComparison_locPush {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (u : relativeModule H p ((T.mackeyFunctor hC.isTransferStable a X).pValue p S)) :
    familyComparison hC hT hcof hH hE X a S' (relativeMap hH
      ((T.mackeyFunctor hC.isTransferStable a X).locPush (pSubmonoid G p) f) u) =
        (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).locPush (pSubmonoid G p) f
          (familyComparison hC hT hcof hH hE X a S u) :=
  relativeComparison_locPush hH _ _ _ f u

/-- **The map `r_H : h^G_a(X)_(p) → h^H_a[F_H, F'_H](X)_(p)^inv`** (T. tom Dieck, *Transformation
Groups*, IV.(10.16), p. 289). -/
def familyRestriction : (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G) →ₗ[PLocal G p]
    (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues (pSubmonoid G p)
      (quotObj G H) :=
  relativeRestriction hH (isTorsionIso_projHom_subconjFamily hC hT hH hE X a)
    (isTorsionIso_toPairHom_subconjFamily hC hT hcof hH hE X a)
    (block_smul_subconjFamily hC hT hcof hH hE X a)

/-- The section of `r_H` given by the transfer. -/
def familyTransfer : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
    (pSubmonoid G p) (quotObj G H) →ₗ[PLocal G p]
      (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G) :=
  relativeTransfer hH (isTorsionIso_projHom_subconjFamily hC hT hH hE X a)
    (isTorsionIso_toPairHom_subconjFamily hC hT hcof hH hE X a)
    (block_smul_subconjFamily hC hT hcof hH hE X a)

omit [Fact p.Prime] hT hH in
/-- **Restriction to the family.** The projection
`h^H_a(E₁⁺ ∧ X) → h^H_a(X)` is an isomorphism, since `E₁` is `H`-contractible. -/
theorem bijective_projHom_quotObj : Function.Bijective
    ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).app (quotObj G H)) :=
  bijective_familyProjection hC hE.space X a _
    (stabilizer_quotient_mem subconjFamily_closed (le_refl (OrbitType.mk H)))

omit [Fact p.Prime] hT hH in
/-- **The map `h^H_a(X) → h^H_a[F_H, F'_H](X)`**: the inverse of `h^H_a(E₁⁺ ∧ X) ≅ h^H_a(X)`,
followed by the map `h^H_a(E₁⁺ ∧ X) → h^H_a(E ∧ X)`. -/
def orbitPassage : (T.mackeyFunctor hC.isTransferStable a X).obj (quotObj G H) →ₗ[BurnsideRing G]
    (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).obj (quotObj G H) :=
  ((T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).linear (quotObj G H)) ∘ₗ
    (LinearEquiv.ofBijective ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).linear
      (quotObj G H)) (bijective_projHom_quotObj hC hE X a)).symm.toLinearMap

omit [Fact p.Prime] hT hH in
theorem orbitPassage_projHom
    (x : (T.mackeyFunctor hC.isTransferStable a (hC.halfObj E.carrier X)).obj (quotObj G H)) :
    orbitPassage hC hcof hE X a ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).app
      (quotObj G H) x) = (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).app
        (quotObj G H) x :=
  congrArg ((T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).linear (quotObj G H))
    (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective ((T.mackeyMap hC.isTransferStable a
      (projHom hC E.carrier X)).linear (quotObj G H)) (bijective_projHom_quotObj hC hE X a)) x)

/-- **`r_H` is the restriction to `H`, followed by the map to the relative groups.** -/
theorem familyRestriction_apply (x : (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G)) :
    (familyRestriction hC hT hcof hH hE X a x).val =
      LocalizedModule.map (pSubmonoid G p) (orbitPassage hC hcof hE X a)
        ((T.mackeyFunctor hC.isTransferStable a X).locPull (pSubmonoid G p)
          (terminal.from (quotObj G H)) x) := by
  let y := (T.mackeyFunctor hC.isTransferStable a X).locPull (pSubmonoid G p)
    (terminal.from (quotObj G H)) x
  obtain ⟨z, hz⟩ : ∃ z, (T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).loc p _ z =
      y := by
    induction y using LocalizedModule.induction_on with
    | h y d =>
      obtain ⟨z, hz⟩ := (bijective_projHom_quotObj (T := T) hC hE X a).2 y
      exact ⟨LocalizedModule.mk z d, (LocalizedModule.map_mk _ _ _ _).trans
        (congrArg (fun z ↦ LocalizedModule.mk z d) hz)⟩
  refine (relativeRestriction_eq hH _ _ _ hz).trans ?_
  change _ = LocalizedModule.map (pSubmonoid G p) (orbitPassage hC hcof hE X a) y
  rw [← hz]
  induction z using LocalizedModule.induction_on with
  | h z d =>
    refine (LocalizedModule.map_mk _ _ _ _).trans (Eq.trans ?_ ((congrArg (LocalizedModule.map
      (pSubmonoid G p) (orbitPassage hC hcof hE X a)) (LocalizedModule.map_mk _ _ _ _)).trans
        (LocalizedModule.map_mk _ _ _ _)).symm)
    exact congrArg (fun z ↦ LocalizedModule.mk z d) (orbitPassage_projHom hC hcof hE X a z).symm

/-- `r_H` is natural in `X`. -/
theorem familyRestriction_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (x : (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G)) :
    (familyRestriction hC hT hcof hH hE Y a ((T.mackeyMap hC.isTransferStable a f).loc p _ x)).val =
      (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)).loc p _
        (familyRestriction hC hT hcof hH hE X a x).val := by
  refine relativeRestriction_naturality hH _ _ _ _ _ _ (T.mackeyMap hC.isTransferStable a f)
    (T.mackeyMap hC.isTransferStable a (smashHom hC (isGCofibration_bot G) f))
    (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)) (fun S x ↦ ?_) (fun S x ↦ ?_) x
  · refine (mackeyMap_comp hC _ _ a S x).symm.trans (Eq.trans ?_ (mackeyMap_comp hC _ _ a S x))
    exact mackeyMap_congr hC (.of_eq (RelSmash.proj_naturality E.carrier f.hom)) a S x
  · refine (mackeyMap_comp hC _ _ a S x).symm.trans (Eq.trans ?_ (mackeyMap_comp hC _ _ a S x))
    exact mackeyMap_congr hC (.of_eq (RelSmash.map_comp_map (GTopPair.toPair E) f.hom)) a S x

/-- The suspension isomorphisms of `h_*[𝔉₁, 𝔉₂]`, as a morphism of Mackey functors. -/
def smashLine : Hom (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X))
    (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.smashObj E hcof (hC.lineObj X))) :=
  (T.mackeyMap hC.isTransferStable _ (smashLineTwistHom hC hcof X)).comp
    (T.mackeyLine hC.isTransferStable a _ (hC.lineObj (hC.smashObj E hcof X)).property)

/-- `r_H` commutes with the suspension isomorphisms. -/
theorem familyRestriction_line (x : (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G)) :
    (familyRestriction hC hT hcof hH hE (hC.lineObj X) (a + T.ι 1)
      ((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).loc p _ x)).val =
      (smashLine hC hcof X a).loc p _ (familyRestriction hC hT hcof hH hE X a x).val := by
  refine relativeRestriction_naturality hH _ _ _ _ _ _
    (T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property)
    (smashLine hC (isGCofibration_bot G) X a) (smashLine hC hcof X a) (fun S x ↦ ?_)
    (fun S x ↦ ?_) x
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

end StableHomologyTheory

end TopComb
