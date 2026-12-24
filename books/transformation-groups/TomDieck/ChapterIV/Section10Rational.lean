module

public import TopComb.EquivariantHomotopy.RationalFamilies.RationalHomology

/-!
# Chapter IV, Section 10. Localization at the prime ideals `q(H, 0)`

T. tom Dieck, *Transformation Groups*, IV.(10.3), p. 286, (10.16) and (10.17), pp. 290–291, and
(10.22), Exercise 4, p. 292, for a finite group `G`, homology groups with families, and the prime
ideals `q(H, 0)` of `A(G)`. The statements for `q(H, p)` with a prime `p` are in
`TomDieck.ChapterIV.Section10Families`, where also the setting is described.

* `q(H, 0) = primeIdeal H 0` is the kernel of the mark `φ_H`, and `q(K, 0) = q(H, 0)` if and only if
  `K` and `H` are conjugate (`primeIdeal_IV_10_zero`).
* The index `(0)` is the localization at the prime ideal `(0)` of `ℤ`, that is, at the submonoid
  `rationalSubmonoid G` of the nonzero integers in `A(G)`. For a Mackey functor `M` the group
  `M(S)_(0)` is `M.locValue (rationalSubmonoid G) S`, a module over `A(G)_(0) = Rational G`.
* `F_H = subconjFamily H` is the family of the subgroups subconjugate to `H`, and
  `F'_H = subconjFamily H \ primeFamily H 0` consists of the `L ∈ F_H` with `q(L, 0) ≠ q(H, 0)`,
  that is, of the `L ∈ F_H` which are not conjugate to `H`.
* The book requires that `NH/H` is finite, of order prime to `p` if `p ≠ 0`. For the finite group
  `G` and `p = 0` this is no condition on `H`, and the product in (10.17)(iii) is over all
  conjugacy classes `(H)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopComb TopComb.BurnsideRing TopComb.FinGSet TopComb.MackeyFunctor
  TopComb.StableHomologyTheory

namespace TomDieck

universe u

/-- The prime ideals `q(K, 0)` and `q(H, 0)` are equal if and only if `K` and `H` are conjugate, and
an element belongs to `q(H, 0)` if and only if its mark at `H` is zero. -/
theorem primeIdeal_IV_10_zero {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (primeIdeal H 0).IsPrime ∧ (∀ x, x ∈ primeIdeal H 0 ↔ mark H x = 0) ∧
      ∀ K : Subgroup G, primeIdeal K 0 = primeIdeal H 0 ↔ Subgroup.IsConjugate K H :=
  ⟨inferInstance, fun _ ↦ mem_primeIdeal_zero,
    fun _ ↦ primeIdeal_zero_eq_iff.trans OrbitType.mk_eq_mk_iff⟩

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)
  {H : Subgroup G}

include hT

/-! ### Proposition (10.3) -/

/-- **Proposition (10.3)**, p. 286, for `p = 0`. Let `𝔉₁` and `𝔉₂` be closed under subconjugation,
and `q(K, 0) = q(H, 0)` for all `K ∈ 𝔉₁ ∖ 𝔉₂`. For all finite `G`-sets `S`, in particular for the
point, multiplication by `y ∉ q(H, 0)` is an automorphism of `h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(0)`, and the
canonical map `h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(0) → h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_q`, `q = q(H, 0)`, is an isomorphism.
-/
theorem proposition_IV_10_3_rational {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hq : ∀ K ∈ 𝔉₁ \ 𝔉₂, primeIdeal K 0 = primeIdeal H 0) (X : C.FullSubcategory) (a : A)
    (S : Action FintypeCat.{u} G) :
    let N := T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)
    (∀ y ∉ primeIdeal H 0, Function.Bijective
        fun x : N.locValue (rationalSubmonoid G) S ↦ y • x) ∧
      ∃ e : N.locValue (rationalSubmonoid G) S ≃ₗ[BurnsideRing G]
          LocalizedModule (primeIdeal H 0).primeCompl (N.obj S),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  intro N
  have h1 := isLocalizedModule_smashObj_zero hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S
  refine ⟨fun y hy ↦ bijective_smul_smashObj_zero hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S hy,
    LinearEquiv.ofBijective _ (bijective_coarsen (rationalSubmonoid_le H) (N.obj S) h1),
    fun x ↦ coarsen_mk (rationalSubmonoid_le H) (N.obj S) x 1⟩

/-! ### The maps `r_H` and Proposition (10.17) -/

section Restriction

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H 0) E)

include hE

/-- **(10.16)**, p. 290, for `p = 0`. The map
`r_H : h^G_a(X)_(0) → h^H_a(X)_(0)^inv → h^H_a[F_H, F'_H](X)_(0)^inv`, `rationalRestriction`,
is the restriction followed by the map `j`, `orbitPassage`, of the homology sequence of the pair.
Here `h^H_a(X) ≅ h^H_a(E₁⁺ ∧ X)`, since `E₁ = EF_H` is `H`-contractible, and `j` is the map
`h^H_a(E₁⁺ ∧ X) → h^H_a(E ∧ X)`. The maps `r_H` are natural in `X` and commute with the suspension
isomorphisms. -/
theorem display_IV_10_16_rational (X : C.FullSubcategory) (a : A) :
    let M := T.mackeyFunctor hC.isTransferStable a X
    let D₀ := rationalSubmonoid G
    let r := rationalRestriction hC hT hcof hE
    Function.Bijective ((T.mackeyMap hC.isTransferStable a
        (projHom hC E.carrier X)).app (quotObj G H)) ∧
      (∀ x, orbitPassage hC hcof hE X a ((T.mackeyMap hC.isTransferStable a
        (projHom hC E.carrier X)).app (quotObj G H) x) =
          (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).app (quotObj G H) x) ∧
      (∀ x : M.locValue D₀ (point G), (r X a x).val =
        LocalizedModule.map D₀ (orbitPassage hC hcof hE X a)
          (M.locPull D₀ (terminal.from (quotObj G H)) x)) ∧
      (∀ {Y : C.FullSubcategory} (f : X ⟶ Y) (x : M.locValue D₀ (point G)),
        (r Y a ((T.mackeyMap hC.isTransferStable a f).locAt D₀ _ x)).val =
          (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)).locAt D₀ _ (r X a x).val) ∧
      ∀ x : M.locValue D₀ (point G), (r (hC.lineObj X) (a + T.ι 1)
        ((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).locAt D₀ _ x)).val =
          (smashLine hC hcof X a).locAt D₀ _ (r X a x).val :=
  ⟨bijective_projHom_quotObj hC hE X a, orbitPassage_projHom hC hcof hE X a,
    rationalRestriction_apply hC hT hcof hE X a, rationalRestriction_naturality hC hT hcof hE a,
    rationalRestriction_line hC hT hcof hE X a⟩

variable (X : C.FullSubcategory) (a : A)

/-- **Proposition (10.17)(i)**, p. 290, for `p = 0`: `(r_H)_q` is an isomorphism, `q = q(H, 0)`. The
target of `r_H` is already local at `q`, and `r_H` is the localization map. -/
theorem proposition_IV_10_17_i_rational :
    IsLocalizedModule (primeIdeal H 0).primeCompl
      ((rationalRestriction hC hT hcof hE X a).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_rationalRestriction hC hT hcof hE X a

/-- **Proposition (10.17)(ii)**, p. 290, for `p = 0`: `r_H` is split surjective. -/
theorem proposition_IV_10_17_ii_rational :
    ∃ s : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
        (rationalSubmonoid G) (quotObj G H) →ₗ[Rational G]
          (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G),
      Function.RightInverse s (rationalRestriction hC hT hcof hE X a) :=
  ⟨(isLocalBlock_rationalBlock H).section _ (isLocalizedModule_rationalRestriction hC hT hcof hE
    X a), (isLocalBlock_rationalBlock H).apply_section _ _⟩

/-- **(10.22), Exercise 4**, p. 292, for `p = 0`: the map `r_H` induces an isomorphism
`e(H) h^G_a(X)_(0) ≅ h^H_a[F_H, F'_H](X)_(0)^inv`. Here `e(H) ∈ A(G)_(0)` is the idempotent
`rationalBlock H` with the mark `1` at the subgroups conjugate to `H` and the mark `0` at the other
subgroups. -/
theorem exercise_IV_10_22_4_rational :
    (IsIdempotentElem (rationalBlock H) ∧
      (∀ K : Subgroup G, OrbitType.mk K = OrbitType.mk H →
        localizedMark K (rationalBlock H) = 1) ∧
      ∀ K : Subgroup G, OrbitType.mk K ≠ OrbitType.mk H →
        localizedMark K (rationalBlock H) = 0) ∧
    ∃ e : LinearMap.range (rationalBlock H • (LinearMap.id :
        (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G) →ₗ[
          Rational G] _)) ≃ₗ[Rational G] (T.mackeyFunctor hC.isTransferStable a
            (hC.smashObj E hcof X)).stableValues (rationalSubmonoid G) (quotObj G H),
      ∀ x, e x = rationalRestriction hC hT hcof hE X a x.val := by
  classical
  refine ⟨⟨isIdempotentElem_rationalBlock, fun K hK ↦ ?_, fun K hK ↦ ?_⟩,
    (isLocalBlock_rationalBlock H).summandEquiv _ (isLocalizedModule_rationalRestriction hC hT hcof
      hE X a), fun _ ↦ rfl⟩
  · rw [localizedMark_rationalBlock, ite_eq_left hK]
  · rw [localizedMark_rationalBlock, ite_eq_right hK]

end Restriction

/-- **Proposition (10.17)(iii)**, p. 290, for `p = 0`: the product of the maps `r_H` over the
conjugacy classes `(H)` of subgroups is an isomorphism
`h^G_a(X)_(0) ≅ ∏_(H) h^H_a[F_H, F'_H](X)_(0)^inv`. -/
theorem proposition_IV_10_17_iii_rational {E : OrbitType G → GTopPair G}
    (hcof : ∀ o, IsGCofibration G ((E o).sub : Set (E o).carrier))
    (hE : ∀ o : OrbitType G, IsFamilyPair (subconjFamily o.out)
      (subconjFamily o.out \ primeFamily o.out 0) (E o)) (X : C.FullSubcategory) (a : A) :
    ∃ e : (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G)
        ≃ₗ[Rational G] ∀ o : OrbitType G, (T.mackeyFunctor hC.isTransferStable a
          (hC.smashObj (E o) (hcof o) X)).stableValues (rationalSubmonoid G) (quotObj G o.out),
      ∀ x o, e x o = rationalRestriction hC hT (hcof o) (hE o) X a x :=
  ⟨rationalRestrictionProductEquiv hC hT hcof hE X a, fun _ _ ↦ rfl⟩

end TomDieck
