module

public import TopComb.BurnsideRing.FamilyHomology.FamilyStem
public import TopComb.BurnsideRing.FamilyHomology.RelativeRestriction

/-!
# Chapter IV, Section 10. Localization and homology with families

T. tom Dieck, *Transformation Groups*, IV.(10.3), (10.16), (10.17) and (10.22), Exercises 3 and 4,
pp. 286–292, for a finite group `G`, a prime `p`, and the homology groups
`h_*[𝔉₁, 𝔉₂](X)` of II.(7.7) and III.3 with pairs of classifying spaces of families.

The setting is that of `TomDieck.ChapterIII.Section3Families`:

* `T` is an additive stable equivariant homology theory `h` (II.(6.8)) on a full subcategory `C` of
  the category of pointed `G`-spaces, graded over an abelian group `A`. The category `C` is closed
  under suspensions, mapping cones, wedges and the formation of `E ∧ X`
  (`hC : IsFamilyStable C`).
* `E = (E₁, E₂)` is a pair of classifying spaces for the families `𝔉₁` and `𝔉₂` (`IsFamilyPair`),
  with `E₂ ⊆ E₁` a closed `G`-cofibration, and `h_a[𝔉₁, 𝔉₂](X)` is the group `h_a(E ∧ X)`,
  `E ∧ X = E₁ × X / (E₂ × X ∪ E₁ × {x₀})`. Such pairs exist (`familyPair_IV_10`).
* The Mackey structure is `S ↦ h_a(S⁺ ∧ X)` for the finite `G`-sets `S`, the functor
  `T.mackeyFunctor hC.isTransferStable a X`. Its value at the point is `h_a(X) = h^G_a(X)`
  (`value_IV_10_point`), and `h^H_a(X)` is its value at `G/H`. The value at `S` for the object
  `E ∧ X` is accordingly `h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)`.
* The action of `A(G)` comes from this Mackey structure, the index `(p)` is the localization
  `pValue p`, and `h^H_a(X)_(p)^inv` is the group `stableValues` of the elements of
  `h_a((G/H)⁺ ∧ X)_(p)` with equal images under the two projections `G/H × G/H → G/H`.
* `F_H = subconjFamily H` is the family of the subgroups subconjugate to `H`, and
  `F'_H = subconjFamily H \ primeFamily H p` consists of the `L ∈ F_H` with `q(L, p) ≠ q(H, p)`.
  The condition `(H) ∈ φ_p(G)` is `p ∤ |NH/H|`.

`Section10Mackey` contains the corresponding statements for the algebraic quotients
`A(G; 𝔉₁) M / A(G; 𝔉₂) M`; `comparison_IV_10_16` identifies both versions.

For Exercise 3 the theory is stable equivariant homotopy `ω_*ᴳ`, `stableHomotopy C`, and `ω₀ᴳ` is
its group in the degree `(0, 0) ∈ R(G) × ℤ`. The isomorphism `ω₀ᴳ(S⁰) ≅ A(G)` is that of II.(8.4).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopComb TopComb.BurnsideRing TopComb.FinGSet TopComb.MackeyFunctor
  TopComb.StableHomologyTheory

namespace TomDieck

universe u

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-! ### The setting -/

omit [Finite G] in
/-- **Pairs of classifying spaces exist**: for `𝔉₂ ⊆ 𝔉₁` there is a pair `(E₁, E₂)` of classifying
spaces for `𝔉₁` and `𝔉₂` with a closed cofibration `E₂ ⊆ E₁`. -/
theorem familyPair_IV_10 {𝔉₁ 𝔉₂ : Set (Subgroup G)} (h : 𝔉₂ ⊆ 𝔉₁) :
    ∃ E : GTopPair G, IsFamilyPair 𝔉₁ 𝔉₂ E ∧ IsGCofibration G (E.sub : Set E.carrier) :=
  ⟨familyPair 𝔉₁ 𝔉₂, isFamilyPair_familyPair h, isGCofibration_familyPair 𝔉₁ 𝔉₂⟩

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)

/-- The value of the Mackey functor `S ↦ h_a(S⁺ ∧ X)` at the point is `h_a(X)`: the projection
`pt⁺ ∧ X → X` induces an isomorphism. -/
theorem value_IV_10_point (X : C.FullSubcategory) (a : A) :
    ∃ e : (T.mackeyFunctor hC.isTransferStable a X).obj (point G) ≃+ (T.h a).obj X, ∀ x,
      e x = (T.h a).map (ObjectProperty.homMk (SetSmash.fold (point G).V X.obj) :
        hC.isTransferStable.obj (point G).V X ⟶ X) x :=
  ⟨AddEquiv.ofBijective ((T.h a).map (ObjectProperty.homMk (SetSmash.fold (point G).V X.obj) :
      hC.isTransferStable.obj (point G).V X ⟶ X)).hom (bijective_map_fold hC X a),
    fun _ ↦ rfl⟩

variable {p : ℕ} [Fact p.Prime] {H : Subgroup G}

include hT

/-! ### Proposition (10.3) -/

section Localization

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition (10.3)**, p. 286. Let `𝔉₁` and `𝔉₂` be closed under subconjugation, and
`q(K, p) = q(H, p)` for all `K ∈ 𝔉₁ ∖ 𝔉₂`. For all finite `G`-sets `S`, in particular for the point,
multiplication by `y ∉ q(H, p)` is an automorphism of `h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(p)`, and the canonical
map `h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(p) → h_a[𝔉₁, 𝔉₂](S⁺ ∧ X)_q`, `q = q(H, p)`, is an isomorphism. -/
theorem proposition_IV_10_3_homology (hcof : IsGCofibration G (E.sub : Set E.carrier))
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hq : ∀ K ∈ 𝔉₁ \ 𝔉₂, primeIdeal K p = primeIdeal H p) (X : C.FullSubcategory) (a : A)
    (S : Action FintypeCat.{u} G) :
    let N := T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)
    (∀ y ∉ primeIdeal H p, Function.Bijective fun x : N.pValue p S ↦ y • x) ∧
      ∃ e : N.pValue p S ≃ₗ[BurnsideRing G]
          LocalizedModule (primeIdeal H p).primeCompl (N.obj S),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  intro N
  have h : IsLocalizedModule (primeIdeal H p).primeCompl
      (LocalizedModule.mkLinearMap (pSubmonoid G p) (N.obj S)) :=
    isLocalizedModule_smashObj hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S
  refine ⟨fun y hy ↦ bijective_smul_smashObj hC hT hcof hE h𝔉₁ h𝔉₂ hq X a S hy,
    (IsLocalizedModule.iso (primeIdeal H p).primeCompl
      (LocalizedModule.mkLinearMap (pSubmonoid G p) (N.obj S))).symm, fun x ↦ ?_⟩
  exact IsLocalizedModule.iso_symm_apply' _ (LocalizedModule.mkLinearMap (pSubmonoid G p)
    (N.obj S)) (LocalizedModule.mk x 1) x 1 (one_smul _ _)

end Localization

/-! ### The maps `r_H` and Proposition (10.17) -/

section Restriction

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hH : ¬ p ∣ Nat.card H.WeylGroup)
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H p) E)

include hH hE

/-- **The algebraic and the topological families.** For `M = h_a(S⁺ ∧ X)_(p)` the quotient of
`A(G; F_H) M` by `A(G; F'_H) M` is isomorphic to `h_a[F_H, F'_H](S⁺ ∧ X)_(p)`. The isomorphism is
determined by the maps `h_a(S⁺ ∧ X) ← h_a(S⁺ ∧ (E₁⁺ ∧ X)) → h_a(S⁺ ∧ (E ∧ X))`, and it is
compatible with restriction and transfer. -/
theorem comparison_IV_10_16 (X : C.FullSubcategory) (a : A) :
    let M := T.mackeyFunctor hC.isTransferStable a X
    let P := T.mackeyFunctor hC.isTransferStable a (hC.halfObj E.carrier X)
    let N := T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)
    ∃ θ : ∀ S, relativeModule H p (M.pValue p S) ≃ₗ[PLocal G p] N.pValue p S,
      (∀ S (x : P.pValue p S), θ S (relativeProjection hH _
        ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).loc p S x)) =
          (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).loc p S x) ∧
      (∀ S, Function.Surjective fun x : P.pValue p S ↦ relativeProjection hH _
        ((T.mackeyMap hC.isTransferStable a (projHom hC E.carrier X)).loc p S x)) ∧
      ∀ {S S' : Action FintypeCat.{u} G} (f : S ⟶ S'),
        (∀ u, θ S (relativeMap hH (M.locPull (pSubmonoid G p) f) u) =
          N.locPull (pSubmonoid G p) f (θ S' u)) ∧
        ∀ u, θ S' (relativeMap hH (M.locPush (pSubmonoid G p) f) u) =
          N.locPush (pSubmonoid G p) f (θ S u) := by
  refine ⟨familyComparison hC hT hcof hH hE X a,
    familyComparison_relativeProjection hC hT hcof hH hE X a, fun S u ↦ ?_, fun f ↦
      ⟨familyComparison_locPull hC hT hcof hH hE X a f,
        familyComparison_locPush hC hT hcof hH hE X a f⟩⟩
  obtain ⟨v, hv⟩ := ((isTorsionIso_projHom_subconjFamily hC hT hH hE X a).bijective_relativeMap
    hH S).2 u
  exact ⟨relativeInclusion hH _ v, (relativeMap_relativeProjection hH _ _).symm.trans
    ((congrArg (relativeMap hH _) (relativeProjection_relativeInclusion hH v)).trans hv)⟩

/-- **(10.16)**, p. 290. The map
`r_H : h^G_a(X)_(p) → h^H_a(X)_(p)^inv → h^H_a[F_H, F'_H](X)_(p)^inv`, `familyRestriction`,
is the restriction followed by the map `j`, `orbitPassage`, of the homology sequence of the pair.
Here `h^H_a(X) ≅ h^H_a(E₁⁺ ∧ X)`, since `E₁ = EF_H` is `H`-contractible, and `j` is the map
`h^H_a(E₁⁺ ∧ X) → h^H_a(E ∧ X)`. The maps `r_H` are natural in `X` and commute with the suspension
isomorphisms. -/
theorem display_IV_10_16_homology (X : C.FullSubcategory) (a : A) :
    let M := T.mackeyFunctor hC.isTransferStable a X
    let r := familyRestriction hC hT hcof hH hE
    Function.Bijective ((T.mackeyMap hC.isTransferStable a
        (projHom hC E.carrier X)).app (quotObj G H)) ∧
      (∀ x, orbitPassage hC hcof hE X a ((T.mackeyMap hC.isTransferStable a
        (projHom hC E.carrier X)).app (quotObj G H) x) =
          (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).app (quotObj G H) x) ∧
      (∀ x : M.pValue p (point G), (r X a x).val =
        LocalizedModule.map (pSubmonoid G p) (orbitPassage hC hcof hE X a)
          (M.locPull (pSubmonoid G p) (terminal.from (quotObj G H)) x)) ∧
      (∀ {Y : C.FullSubcategory} (f : X ⟶ Y) (x : M.pValue p (point G)),
        (r Y a ((T.mackeyMap hC.isTransferStable a f).loc p _ x)).val =
          (T.mackeyMap hC.isTransferStable a (smashHom hC hcof f)).loc p _ (r X a x).val) ∧
      ∀ x : M.pValue p (point G), (r (hC.lineObj X) (a + T.ι 1)
        ((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).loc p _ x)).val =
          (smashLine hC hcof X a).loc p _ (r X a x).val :=
  ⟨bijective_projHom_quotObj hC hE X a, orbitPassage_projHom hC hcof hE X a,
    familyRestriction_apply hC hT hcof hH hE X a,
    familyRestriction_naturality hC hT hcof hH hE a,
    familyRestriction_line hC hT hcof hH hE X a⟩

variable (X : C.FullSubcategory) (a : A)

/-- **Proposition (10.17)(i)**, p. 290: `(r_H)_q` is an isomorphism, `q = q(H, p)`. The target of
`r_H` is already local at `q`, and `r_H` is the localization map. -/
theorem proposition_IV_10_17_i_homology :
    IsLocalizedModule (primeIdeal H p).primeCompl
      ((familyRestriction hC hT hcof hH hE X a).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_relativeRestriction hH _ _ _

/-- **Proposition (10.17)(ii)**, p. 290: `r_H` is split surjective. -/
theorem proposition_IV_10_17_ii_homology :
    ∃ s : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
        (pSubmonoid G p) (quotObj G H) →ₗ[PLocal G p]
          (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G),
      Function.RightInverse s (familyRestriction hC hT hcof hH hE X a) :=
  ⟨familyTransfer hC hT hcof hH hE X a, relativeRestriction_relativeTransfer hH _ _ _⟩

/-- **(10.22), Exercise 4**, p. 292: the map `r_H` induces an isomorphism
`e(H) h^G_a(X)_(p) ≅ h^H_a[F_H, F'_H](X)_(p)^inv`, where `e(H) ∈ A(G)_(p)` is the idempotent
`blockIdempotent hH` of (10.14). -/
theorem exercise_IV_10_22_4 :
    (∀ x, x ∈ blockSummand ((T.mackeyFunctor hC.isTransferStable a X).pValue p (point G)) hH ↔
      ∃ y, blockIdempotent hH • y = x) ∧
    ∃ e : blockSummand ((T.mackeyFunctor hC.isTransferStable a X).pValue p (point G)) hH
        ≃ₗ[PLocal G p] (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
          (pSubmonoid G p) (quotObj G H),
      ∀ x, e x = familyRestriction hC hT hcof hH hE X a x.val :=
  ⟨fun _ ↦ .rfl, blockSummandEquiv hH (isTorsionIso_projHom_subconjFamily hC hT hH hE X a)
    (isTorsionIso_toPairHom_subconjFamily hC hT hcof hH hE X a)
    (block_smul_subconjFamily hC hT hcof hH hE X a), fun _ ↦ rfl⟩

end Restriction

/-- **Proposition (10.17)(iii)**, p. 290: the product of the maps `r_H` over the conjugacy classes
`(H)` with `p ∤ |NH/H|` is an isomorphism
`h^G_a(X)_(p) ≅ ∏_(H) h^H_a[F_H, F'_H](X)_(p)^inv`. -/
theorem proposition_IV_10_17_iii_homology {E : DefiningClass G p → GTopPair G}
    (hcof : ∀ i, IsGCofibration G ((E i).sub : Set (E i).carrier))
    (hE : ∀ i, IsFamilyPair (subconjFamily i.val.out)
      (subconjFamily i.val.out \ primeFamily i.val.out p) (E i))
    (X : C.FullSubcategory) (a : A) :
    ∃ e : (T.mackeyFunctor hC.isTransferStable a X).pValue p (point G) ≃ₗ[PLocal G p]
        ∀ i : DefiningClass G p, (T.mackeyFunctor hC.isTransferStable a
          (hC.smashObj (E i) (hcof i) X)).stableValues (pSubmonoid G p) (quotObj G i.val.out),
      ∀ x i, e x i = familyRestriction hC hT (hcof i) i.2 (hE i) X a x :=
  ⟨relativeRestrictionProductEquiv
    (fun i ↦ isTorsionIso_projHom_subconjFamily hC hT i.2 (hE i) X a)
    (fun i ↦ isTorsionIso_toPairHom_subconjFamily hC hT (hcof i) i.2 (hE i) X a)
    (fun i ↦ block_smul_subconjFamily hC hT (hcof i) i.2 (hE i) X a), fun _ _ ↦ rfl⟩

omit hT

/-! ### Exercise 3 -/

/-- **(10.22), Exercise 3**, p. 292: `A(G; 𝔉₁, 𝔉₂) ≅ ω₀ᴳ[𝔉₁, 𝔉₂]` for families `𝔉₂ ⊆ 𝔉₁` with
classifying spaces `E = (E₁, E₂)`. The first two statements describe the canonical identification of
`ω₀ᴳ(E₁⁺)` with `A(G; 𝔉₁)`: the composite `ι : ω₀ᴳ(E₁⁺ ∧ S⁰) → ω₀ᴳ(S⁰) ≅ A(G)` is injective with
image `A(G; 𝔉₁)`. The isomorphism `θ` sends the class of `ι(y)` to the image of `y` under
`ω₀ᴳ(E₁⁺ ∧ S⁰) → ω₀ᴳ(E ∧ S⁰)`. -/
theorem exercise_IV_10_22_3 {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] {C : ObjectProperty (PointedGSpace.{0} G)} (hC : IsFamilyStable C)
    (hS : C (pointedZeroSphere G)) {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂) :
    let S₀ : C.FullSubcategory := ⟨pointedZeroSphere G, hS⟩
    let ω₀ := (stableHomotopy C).h ((stableHomotopy C).ι 0)
    ∃ ι : ω₀.obj (hC.halfObj E.carrier S₀) →+ BurnsideRing G,
      (∀ y, ι y = stemBurnsideEquiv hS (ω₀.map (projHom hC E.carrier S₀) y)) ∧
      Function.Injective ι ∧ ι.range = (familyIdeal 𝔉₁).toAddSubgroup ∧
      ∃ θ : FamilyQuotient 𝔉₁ 𝔉₂ ≃+ ω₀.obj (hC.smashObj E hcof S₀),
        ∀ y (h : ι y ∈ familyIdeal 𝔉₁),
          θ (Submodule.Quotient.mk ⟨ι y, h⟩) = ω₀.map (toPairHom hC hcof S₀) y :=
  ⟨familyIndex hC hS E.carrier, fun _ ↦ rfl, familyIndex_injective hC hS h𝔉₁ hE.space,
    range_familyIndex hC hS h𝔉₁ hE.space, exists_familyQuotientEquiv hC hS hcof hE h𝔉₁ h𝔉₂⟩

end TomDieck
