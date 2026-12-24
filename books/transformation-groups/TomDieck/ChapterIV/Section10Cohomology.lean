module

public import TopComb.EquivariantHomotopy.FamilyCohomology.CohomologyRestriction

/-!
# Chapter IV, Section 10. Cohomology with families and localization

T. tom Dieck, *Transformation Groups*, IV.(10.3), p. 286, (10.16) and (10.17), pp. 290–291, and
(10.22), Exercise 4, p. 292, for a finite group `G` and stable equivariant **cohomology** theories.
In the book the statements are given for homology theories; see
`TomDieck.ChapterIV.Section10Families` for the prime ideals `q(H, p)` with a prime `p` and
`TomDieck.ChapterIV.Section10Rational` for the prime ideals `q(H, 0)`. Here both cases are treated.

* `T : StableCohomologyTheory C A` is an additive theory: it takes wedges to products
  (`StableCohomologyTheory.IsAdditive`). The groups `h^*[𝔉₁, 𝔉₂](X)` are `h^*(E ∧ X)` for a pair
  `E = (E₁, E₂)` of classifying spaces with a `G`-cofibration `E₂ ⊆ E₁`.
* The groups `h^a(S⁺ ∧ X)`, `S` a finite `G`-set, are the values of the Mackey functor
  `T.mackeyFunctor hC.isTransferStable a X`. The value at the point is `h_G^a(X)`
  (`value_IV_10_point_cohomology`), and the value at `G/H` is `h_H^a(X)`.
* The hypothesis which is used here: **the groups `h^a(X)` have no torsion prime to `p`**, for
  `p = 0` they are torsion free (`StableCohomologyTheory.HasNoTorsionPrimeTo`). This holds if the
  groups are modules over `ℤ_(p)`, respectively over `ℚ`. Then the statements hold for all `X` in
  `C`. The condition is used as follows: the classifying spaces are infinite complexes, their
  cohomology is computed by means of infinite products, and localization does not commute with
  infinite products. This concerns the spaces `E₁` and `E₂`; no finiteness condition on `X` is used.
* The map `r_H : h_G^a(X)_(p) → h_H^a[F_H, F'_H](X)_(p)^inv` is `cohomologyRestriction`. In
  cohomology the map `j : h_H^a[F_H, F'_H](X) → h_H^a(X)` of the pair has the other direction. It is
  injective after localization at `(p)`, and `r_H(x)` is the element with
  `j(r_H(x)) = e(H) res_H(x)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopComb TopComb.BurnsideRing TopComb.FinGSet TopComb.MackeyFunctor
  TopComb.StableHomologyTheory TopComb.StableCohomologyTheory

namespace TomDieck

universe u

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableCohomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)

/-- The value of the Mackey functor `S ↦ h^a(S⁺ ∧ X)` at the point is `h^a(X)`: the projection
`pt⁺ ∧ X → X` induces an isomorphism. -/
theorem value_IV_10_point_cohomology (X : C.FullSubcategory) (a : A) :
    ∃ e : (T.h a).obj (.op X) ≃+ (T.mackeyFunctor hC.isTransferStable a X).obj (point G), ∀ x,
      e x = (T.h a).map (Quiver.Hom.op (ObjectProperty.homMk (SetSmash.fold (point G).V X.obj) :
        hC.isTransferStable.obj (point G).V X ⟶ X)) x :=
  ⟨AddEquiv.ofBijective ((T.h a).map (Quiver.Hom.op (ObjectProperty.homMk
      (SetSmash.fold (point G).V X.obj) : hC.isTransferStable.obj (point G).V X ⟶ X))).hom
        (bijective_map_op_fold hC X a), fun _ ↦ rfl⟩

variable {H : Subgroup G} {p : ℕ}

include hT

/-! ### Proposition (10.3) -/

section Families

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition (10.3)**, p. 286, for cohomology theories and a prime number `p`. Let `𝔉₁` and
`𝔉₂` be closed under subconjugation, and `q(K, p) = q(H, p)` for all `K ∈ 𝔉₁ ∖ 𝔉₂`. If the groups
`h^a(X)` have no torsion prime to `p`, then multiplication by `y ∉ q(H, p)` is an automorphism of
`h^a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(p)` for all finite `G`-sets `S`, and the canonical map
`h^a[𝔉₁, 𝔉₂](S⁺ ∧ X)_(p) → h^a[𝔉₁, 𝔉₂](S⁺ ∧ X)_q`, `q = q(H, p)`, is an isomorphism. -/
theorem proposition_IV_10_3_cohomology [Fact p.Prime] (hp : T.HasNoTorsionPrimeTo p)
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hq : ∀ K ∈ 𝔉₁ \ 𝔉₂, primeIdeal K p = primeIdeal H p) (X : C.FullSubcategory) (a : A)
    (S : Action FintypeCat.{u} G) :
    let N := T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)
    (∀ y ∉ primeIdeal H p, Function.Bijective
        fun x : N.locValue (pSubmonoid G p) S ↦ y • x) ∧
      ∃ e : N.locValue (pSubmonoid G p) S ≃ₗ[BurnsideRing G]
          LocalizedModule (primeIdeal H p).primeCompl (N.obj S),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  intro N
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) H
  rw [hi] at hq
  have hB := isPrimeBlock_blockIdempotent i.2
  suffices ∀ (q : Ideal (BurnsideRing G)) [q.IsPrime], q = primeIdeal i.val.out p →
      (∀ y ∉ q, Function.Bijective fun x : N.locValue (pSubmonoid G p) S ↦ y • x) ∧
        ∃ e : N.locValue (pSubmonoid G p) S ≃ₗ[BurnsideRing G]
          LocalizedModule q.primeCompl (N.obj S),
          ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 from this _ hi
  rintro _ _ rfl
  exact ⟨fun y hy ↦ hB.bijective_smul (block_smul_cohomology_smashObj hC hT hB hp hcof hE h𝔉₁ h𝔉₂
      hq X a S) hy,
    LinearEquiv.ofBijective _ (bijective_coarsen hB.le (N.obj S)
      (isLocalizedModule_cohomology_smashObj hC hT hB hp hcof hE h𝔉₁ h𝔉₂ hq X a S)),
    fun x ↦ coarsen_mk hB.le (N.obj S) x 1⟩

/-- **Proposition (10.3)**, p. 286, for cohomology theories and `p = 0`. If the groups `h^a(X)` are
torsion free, then the statement holds for the prime ideals `q(H, 0)`. -/
theorem proposition_IV_10_3_cohomology_rational (hp : T.HasNoTorsionPrimeTo 0)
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
  have hB := isPrimeBlock_rationalBlock H
  exact ⟨fun y hy ↦ hB.bijective_smul (block_smul_cohomology_smashObj hC hT hB hp hcof hE h𝔉₁ h𝔉₂
      hq X a S) hy,
    LinearEquiv.ofBijective _ (bijective_coarsen hB.le (N.obj S)
      (isLocalizedModule_cohomology_smashObj hC hT hB hp hcof hE h𝔉₁ h𝔉₂ hq X a S)),
    fun x ↦ coarsen_mk hB.le (N.obj S) x 1⟩

end Families

/-! ### The maps `r_H` and Proposition (10.17)

The statements are proved for a submonoid `D₀` of `A(G)`, the complement `D` of `q(H, p)` and an
idempotent `e ∈ D₀⁻¹A(G)` with `IsPrimeBlock H p D₀ D e`. By `block_IV_10_cohomology` this comprises
the prime numbers `p` with `p ∤ |WH|`, `D₀ = pSubmonoid G p`, and `p = 0`,
`D₀ = rationalSubmonoid G`. -/

omit [TopologicalSpace G] [DiscreteTopology G] hT in
/-- The two cases: for a prime number `p` with `p ∤ |NH/H|` the idempotent `e(H)` of `A(G)_(p)`, and
for `p = 0` the idempotent `e(H)` of `A(G)_(0)`. -/
theorem block_IV_10_cohomology (H : Subgroup G) :
    (∀ {p : ℕ} [Fact p.Prime] (hH : ¬ p ∣ Nat.card H.WeylGroup),
      IsPrimeBlock H p (pSubmonoid G p) (primeIdeal H p).primeCompl (blockIdempotent hH)) ∧
    IsPrimeBlock H 0 (rationalSubmonoid G) (primeIdeal H 0).primeCompl (rationalBlock H) :=
  ⟨isPrimeBlock_blockIdempotent, isPrimeBlock_rationalBlock H⟩

section Restriction

variable {D₀ D : Submonoid (BurnsideRing G)} {e : Localization D₀}
  (hB : IsPrimeBlock H p D₀ D e) (hp : T.HasNoTorsionPrimeTo p) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair (subconjFamily H) (subconjFamily H \ primeFamily H p) E)

include hB hp hE

/-- **(10.16)**, p. 290, for cohomology theories. Since `E₁ = EF_H` is `H`-contractible,
`h_H^a(X) ≅ h_H^a(E₁⁺ ∧ X)`, and the pair `(E₁, E₂)` gives a map
`j : h_H^a[F_H, F'_H](X) → h_H^a(X)`, `cohomologyPassage`. It is injective after localization at
`(p)`. The map `r_H : h_G^a(X)_(p) → h_H^a[F_H, F'_H](X)_(p)^inv`, `cohomologyRestriction`, is
determined by `j(r_H(x)) = e(H) res_H(x)`. The maps `r_H` are natural in `X` and commute with the
suspension isomorphisms. -/
theorem display_IV_10_16_cohomology (X : C.FullSubcategory) (a : A) :
    let M := fun a X ↦ T.mackeyFunctor hC.isTransferStable a X
    let r := cohomologyRestriction hC hT hB hp hcof hE
    let j := cohomologyPassage (T := T) hC hcof hE X a
    Function.Bijective ((T.cohomologyMap hC.isTransferStable a
        (projHom hC E.carrier X)).app (quotObj G H)) ∧
      (∀ y, (T.cohomologyMap hC.isTransferStable a (projHom hC E.carrier X)).app (quotObj G H)
        (j y) = (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).app
          (quotObj G H) y) ∧
      Function.Injective (LocalizedModule.map D₀ j) ∧
      (∀ x : (M a X).locValue D₀ (point G), LocalizedModule.map D₀ j (r X a x).val =
        e • (M a X).locPull D₀ (terminal.from (quotObj G H)) x) ∧
      (∀ {Y : C.FullSubcategory} (f : X ⟶ Y) (y : (M a Y).locValue D₀ (point G)),
        (r X a ((T.cohomologyMap hC.isTransferStable a f).locAt D₀ _ y)).val =
          (T.cohomologyMap hC.isTransferStable a (smashHom hC hcof f)).locAt D₀ _
            (r Y a y).val) ∧
      ∀ y : (M (a + T.ι 1) (hC.lineObj X)).locValue D₀ (point G),
        (r X a ((cohomologyDesuspension hC X a).locAt D₀ _ y)).val =
          (cohomologySmashDesuspension hC hcof X a).locAt D₀ _
            (r (hC.lineObj X) (a + T.ι 1) y).val :=
  ⟨bijective_cohomologyProjection_quotObj hC hE X a, projection_cohomologyPassage hC hcof hE X a,
    injective_map_cohomologyPassage hC hT hB hp hcof hE X a,
    cohomologyPassage_restriction hC hT hB hp hcof hE X a,
    cohomologyRestriction_naturality hC hT hB hp hcof hE a,
    cohomologyRestriction_line hC hT hB hp hcof hE X a⟩

variable (X : C.FullSubcategory) (a : A)

/-- **Proposition (10.17)(i)**, p. 290, for cohomology theories: `(r_H)_q` is an isomorphism,
`q = q(H, p)`. The target of `r_H` is already local at `q`, and `r_H` is the localization map. -/
theorem proposition_IV_10_17_i_cohomology : IsLocalizedModule D
    ((cohomologyRestriction hC hT hB hp hcof hE X a).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_cohomologyRestriction hC hT hB hp hcof hE X a

/-- **Proposition (10.17)(ii)**, p. 290, for cohomology theories: `r_H` is split surjective. -/
theorem proposition_IV_10_17_ii_cohomology :
    ∃ s : (T.mackeyFunctor hC.isTransferStable a (hC.smashObj E hcof X)).stableValues
        D₀ (quotObj G H) →ₗ[Localization D₀]
          (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G),
      Function.RightInverse s (cohomologyRestriction hC hT hB hp hcof hE X a) :=
  ⟨hB.section _ (isLocalizedModule_cohomologyRestriction hC hT hB hp hcof hE X a),
    hB.apply_section _ _⟩

/-- **(10.22), Exercise 4**, p. 292, for cohomology theories: the map `r_H` induces an isomorphism
`e(H) h_G^a(X)_(p) ≅ h_H^a[F_H, F'_H](X)_(p)^inv`. -/
theorem exercise_IV_10_22_4_cohomology :
    ∃ θ : LinearMap.range (e • (LinearMap.id :
        (T.mackeyFunctor hC.isTransferStable a X).locValue D₀ (point G) →ₗ[Localization D₀] _))
          ≃ₗ[Localization D₀] (T.mackeyFunctor hC.isTransferStable a
            (hC.smashObj E hcof X)).stableValues D₀ (quotObj G H),
      ∀ x, θ x = cohomologyRestriction hC hT hB hp hcof hE X a x.val :=
  ⟨hB.summandEquiv _ (isLocalizedModule_cohomologyRestriction hC hT hB hp hcof hE X a),
    fun _ ↦ rfl⟩

end Restriction

/-- **Proposition (10.17)(iii)**, p. 290, for cohomology theories and a prime number `p`: the
product of the maps `r_H` over the conjugacy classes `(H)` with `p ∤ |NH/H|` is an isomorphism
`h_G^a(X)_(p) ≅ ∏_(H) h_H^a[F_H, F'_H](X)_(p)^inv`. -/
theorem proposition_IV_10_17_iii_cohomology [Fact p.Prime] (hp : T.HasNoTorsionPrimeTo p)
    {E : DefiningClass G p → GTopPair G}
    (hcof : ∀ i, IsGCofibration G ((E i).sub : Set (E i).carrier))
    (hE : ∀ i, IsFamilyPair (subconjFamily i.val.out)
      (subconjFamily i.val.out \ primeFamily i.val.out p) (E i))
    (X : C.FullSubcategory) (a : A) :
    ∃ θ : (T.mackeyFunctor hC.isTransferStable a X).locValue (pSubmonoid G p) (point G)
        ≃ₗ[PLocal G p] ∀ i : DefiningClass G p, (T.mackeyFunctor hC.isTransferStable a
          (hC.smashObj (E i) (hcof i) X)).stableValues (pSubmonoid G p) (quotObj G i.val.out),
      ∀ x i, θ x i = cohomologyRestriction hC hT (isPrimeBlock_blockIdempotent i.2) hp (hcof i)
        (hE i) X a x := by
  have := Fintype.ofFinite (DefiningClass G p)
  exact ⟨cohomologyRestrictionProductEquiv hC hT (fun i ↦ isPrimeBlock_blockIdempotent i.2) hp
    sum_blockIdempotent (fun _ _ ↦ blockIdempotent_mul_eq_zero) hcof hE X a, fun x i ↦
      cohomologyRestrictionProductEquiv_apply hC hT _ hp sum_blockIdempotent _ hcof hE X a x i⟩

/-- **Proposition (10.17)(iii)**, p. 290, for cohomology theories and `p = 0`: the product of the
maps `r_H` over the conjugacy classes `(H)` of subgroups is an isomorphism
`h_G^a(X)_(0) ≅ ∏_(H) h_H^a[F_H, F'_H](X)_(0)^inv`. -/
theorem proposition_IV_10_17_iii_cohomology_rational (hp : T.HasNoTorsionPrimeTo 0)
    {E : OrbitType G → GTopPair G}
    (hcof : ∀ o, IsGCofibration G ((E o).sub : Set (E o).carrier))
    (hE : ∀ o : OrbitType G, IsFamilyPair (subconjFamily o.out)
      (subconjFamily o.out \ primeFamily o.out 0) (E o)) (X : C.FullSubcategory) (a : A) :
    ∃ θ : (T.mackeyFunctor hC.isTransferStable a X).locValue (rationalSubmonoid G) (point G)
        ≃ₗ[Rational G] ∀ o : OrbitType G, (T.mackeyFunctor hC.isTransferStable a
          (hC.smashObj (E o) (hcof o) X)).stableValues (rationalSubmonoid G) (quotObj G o.out),
      ∀ x o, θ x o = cohomologyRestriction hC hT (isPrimeBlock_rationalBlock o.out) hp (hcof o)
        (hE o) X a x := by
  have := Fintype.ofFinite (OrbitType G)
  have horth : ∀ o o' : OrbitType G, o ≠ o' →
      rationalBlock o.out * rationalBlock o'.out = 0 := fun o o' ho ↦
    rationalBlock_mul_eq_zero (by rwa [OrbitType.mk_out, OrbitType.mk_out])
  have hB := fun o : OrbitType G ↦ isPrimeBlock_rationalBlock o.out
  exact ⟨cohomologyRestrictionProductEquiv hC hT hB hp sum_rationalBlock horth hcof hE X a,
    cohomologyRestrictionProductEquiv_apply hC hT hB hp sum_rationalBlock horth hcof hE X a⟩

end TomDieck
