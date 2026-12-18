module

public import TopComb.Cech.ThomIsomorphism
public import TopComb.Cech.MappingCylinderOrbits

/-!
# The Gysin sequence of a free circle action

Let the circle group `T` act freely on a paracompact Hausdorff space `P` with finitistic orbit
space `B` and orbit map `π : P → B`, with Euler class `e ∈ Ȟ²(B; R)` (`Cech.eulerClass` of
`Cech.thomClass`). For a closed set `K ⊆ B` and an `R`-module `M`, the **Gysin sequence**

`⋯ → Ȟⁱ(B, K; M) --e ∪--> Ȟⁱ⁺²(B, K; M) --π^*--> Ȟⁱ⁺²(P, π⁻¹K; M) --δ--> Ȟⁱ⁺¹(B, K; M) → ⋯`

is exact (`Cech.exact_gysinCup_pullback`, `Cech.exact_pullback_gysinConnecting`,
`Cech.exact_gysinConnecting_gysinCup`), and `π^*` is bijective in degree `0` and injective in
degree `1` (`Cech.bijective_circlePullback_zero`, `Cech.injective_circlePullback_one`).

This is the Gysin sequence of Bredon, *Introduction to Compact Transformation Groups*, p. 161.

**Proof.** In the sequence of the triple `(D, P ∪ D|K, D|K)` of the disk bundle `D`, the Thom
isomorphism identifies `Ȟʲ(D, P ∪ D|K)` with `Ȟʲ⁻²(B, K)`, the projection `D → B`, a homotopy
equivalence of pairs `(D, D|K) → (B, K)`, identifies `Ȟʲ(D, D|K)` with `Ȟʲ(B, K)`, and excision
identifies `Ȟʲ_D(P ∪ D|K, D|K)` with `Ȟʲ(P, π⁻¹K)`. Under these identifications the restriction
`Ȟʲ(D, P ∪ D|K) → Ȟʲ(D, D|K)` is the cup product with `e` (`Cech.cylPullback_gysinCup`), since
`u` restricts to the pull-back of `e` on `D` and the cup product is natural.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u v

/-- **Exactness along a ladder**: an exact pair `f, g` and maps `α, β, γ` from a pair `f', g'`
with `β ∘ f' = f ∘ α`, `γ ∘ g' = g ∘ β`, `α` surjective and `β, γ` injective. -/
theorem exact_of_ladder {A B C A' B' C' : Type*} [Zero C] [Zero C'] {f : A → B} {g : B → C}
    {f' : A' → B'} {g' : B' → C'} {α : A' → A} {β : B' → B} {γ : C' → C}
    (h : Function.Exact f g) (hα : Function.Surjective α) (hβ : Function.Injective β)
    (hγ : Function.Injective γ) (hγ0 : γ 0 = 0) (h₁ : ∀ a, β (f' a) = f (α a))
    (h₂ : ∀ b, γ (g' b) = g (β b)) : Function.Exact f' g' := by
  intro y
  rw [← hγ.eq_iff, hγ0, h₂, h (β y)]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨a', rfl⟩ := hα a
    exact ⟨a', hβ ((h₁ a').trans ha)⟩
  · rintro ⟨a', rfl⟩
    exact ⟨α a', (h₁ a').symm⟩

section Cup

variable {Z : Type u} [TopologicalSpace Z] {R : Type v} [CommRing R]

/-- **The cup product with a class** `e ∈ Ȟ²(Z; R)`: `Ȟⁱ(Z, K; M) → Ȟⁱ⁺²(Z, K; M)`,
`a ↦ e ∪ a`. -/
def gysinCup (e : cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{v, u} R) 2)
    (M : ModuleCat.{max u v} R) (K : Set Z) (i : ℕ) :
    cohomology PUnit.{1} Z K M i →ₗ[R] cohomology PUnit.{1} Z K M (i + 2) :=
  cup (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K) (Nat.add_comm 2 i) e

end Cup

section Identity

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  (n : ℕ)

/-- The identity map of pairs `(X, B) → (X, A)` induces the restriction
`Ȟⁿ(X, A) → Ȟⁿ(X, B)`. -/
theorem cohomologyMap_id_eq_cohomologyMapOfSubset {A B : Set X} (h : B ⊆ A)
    (h' : B ⊆ id ⁻¹' A) :
    cohomologyMap .rel M n continuous_id (punit_equivariant _) h' =
      cohomologyMapOfSubset PUnit.{1} .rel h M n := by
  have e := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := n) (f := id) (A := B) (A' := A) (B := B) (B' := B) continuous_id
    (punit_equivariant _) (hBA := subset_refl B) (hBA' := h) h' preimage_id.ge
  rw [cohomologyMapOfSubset_refl, Category.comp_id, cohomologyMap_id, Category.comp_id] at e
  exact e

end Identity

section Slide

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

theorem proj_slide (s : unitInterval) (m : MappingCylinder f) :
    proj f (TopComb.MappingCylinder.slide f (s, m)) = proj f m := by
  induction m using ind with
  | cyl q => rw [TopComb.MappingCylinder.slide_apply, TopComb.MappingCylinder.slideMap_mkCyl,
      proj_mkCyl, proj_mkCyl]
  | base y => rw [TopComb.MappingCylinder.slide_apply, TopComb.MappingCylinder.slideMap_mkBase]

/-- **The projection of a mapping cylinder is a homotopy equivalence of pairs**
`(M_f, proj⁻¹K) → (Y, K)`. -/
theorem bijective_cohomologyMap_proj [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)
    (K : Set Y) :
    Function.Bijective (cohomologyMap .rel M n (proj f).continuous (punit_equivariant _)
      (subset_rfl : proj f ⁻¹' K ⊆ _)).hom :=
  (ConcreteCategory.isIso_iff_bijective (cohomologyIsoOfHomotopyEquivPair .rel M n (proj f)
    (mkBase f) (subset_rfl : proj f ⁻¹' K ⊆ _)
    (fun y hy => by rwa [mem_preimage, mem_preimage, proj_mkBase])
    (TopComb.MappingCylinder.slide f).symm
    (fun t m hm => by
      rw [ContinuousMap.Homotopy.symm_apply, mem_preimage, proj_slide]
      exact hm)
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).cast (proj_comp_mkBase (f := f)).symm rfl)
    (fun _ _ hy => hy)).hom).1 inferInstance

end Slide

section Gysin

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {K : Set (orbitRel.Quotient Circle P)}

/-- `π^* : Ȟⁿ(B, K; M) → Ȟⁿ(P, π⁻¹K; M)`. -/
abbrev circlePullback (n : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M n ⟶
      cohomology PUnit.{1} P (circleProj P ⁻¹' K) M n :=
  cohomologyMap .rel M n (circleProj P).continuous (punit_equivariant _) subset_rfl

/-- `π_D^* : Ȟⁿ(B, K; M) → Ȟⁿ(D, D|K; M)`. -/
abbrev cylPullback (n : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M n ⟶
      cohomology PUnit.{1} (CircleCyl P) (cylOver P K) M n :=
  cohomologyMap .rel M n (circleCylProj P).continuous (punit_equivariant _) subset_rfl

theorem preimage_incl_cylOver :
    incl (circleProj P) ⁻¹' cylOver P K = circleProj P ⁻¹' K := by
  ext x
  rw [mem_preimage, mem_preimage, mem_preimage, incl_apply, proj_mkCyl]

/-- The restriction `Ȟⁿ_D(P ∪ D|K, D|K; M) → Ȟⁿ_P(P, π⁻¹K; M)` to the face `P`. -/
abbrev faceRestrict (n : ℕ) :
    cohomologyIn PUnit.{1} (CircleCyl P)
        (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M n ⟶
      cohomologyIn PUnit.{1} P (subset_univ (circleProj P ⁻¹' K)) M n :=
  cohomologyInMap .rel M n (incl (circleProj P)).continuous (punit_equivariant _)
    (subset_univ _) subset_union_right
    (fun y _ => (subset_union_left : circleFace P ⊆ _) (mem_range_self y))
    preimage_incl_cylOver.ge

variable [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P]

theorem bijective_faceRestrict (hK : IsClosed K) (n : ℕ) :
    Function.Bijective (faceRestrict M (K := K) n).hom := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  exact bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n
    (isClosedEmbedding_incl (f := circleProj P))
    (isClosed_cylOver hK) subset_union_right subset_union_left subset_rfl preimage_incl_cylOver

/-- `Ȟⁿ(P, π⁻¹K; M) ≅ Ȟⁿ_D(P ∪ D|K, D|K; M)`, by excision. -/
def faceEquiv (hK : IsClosed K) (n : ℕ) :
    cohomology PUnit.{1} P (circleProj P ⁻¹' K) M n ≃ₗ[R]
      cohomologyIn PUnit.{1} (CircleCyl P)
        (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M n :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)).trans
    (LinearEquiv.ofBijective _ (bijective_faceRestrict M hK n)).symm

theorem faceRestrict_faceEquiv (hK : IsClosed K) (n : ℕ)
    (y : cohomology PUnit.{1} P (circleProj P ⁻¹' K) M n) :
    (faceRestrict M n).hom (faceEquiv M hK n y) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom y :=
  LinearEquiv.apply_ofBijective_symm_apply (h := bijective_faceRestrict M hK n) _ _

/-- The square of `π^*` and the restriction `Ȟⁿ(D, D|K) → Ȟⁿ_D(P ∪ D|K, D|K)`. -/
theorem faceEquiv_circlePullback (hK : IsClosed K) (n : ℕ)
    (b : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M n) :
    faceEquiv M hK n ((circlePullback M n).hom b) =
      (cohomologyToIn PUnit.{1} .rel subset_union_right M n).hom ((cylPullback M n).hom b) := by
  apply (bijective_faceRestrict M hK n).1
  rw [faceRestrict_faceEquiv]
  have e := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n)
    (incl (circleProj P)).continuous (punit_equivariant (incl (circleProj P)))
    (hBA := subset_univ (circleProj P ⁻¹' K))
    (hBA' := (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K))
    (fun y _ => (subset_union_left : circleFace P ⊆ _) (mem_range_self y))
    preimage_incl_cylOver.ge
  have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) ((cylPullback M n).hom b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
  rw [← e', cohomologyMap_cohomologyMap_apply M n (incl (circleProj P)).continuous
    (circleCylProj P).continuous (circleProj P).continuous
    (fun x => by rw [incl_apply, proj_mkCyl]) preimage_incl_cylOver.ge subset_rfl subset_rfl]

variable (R) (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P))

/-- **The Thom isomorphism** `Ȟⁱ(B, K; M) ≅ Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`. -/
def thomEquiv (hK : IsClosed K) (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i ≃ₗ[R]
      cohomology PUnit.{1} (CircleCyl P) (circleFace P ∪ cylOver P K) M (i + 2) :=
  LinearEquiv.ofBijective _ (bijective_thomMap_thomClass R hfree hB hK M i)

theorem thomEquiv_apply (hK : IsClosed K) (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i) :
    thomEquiv R M hfree hB hK i a =
      thomMap (circleCylProj P).continuous (thomClass R hfree hB) M K i a :=
  rfl

/-- **The connecting map of the Gysin sequence** `Ȟⁱ⁺¹(P, π⁻¹K; M) → Ȟⁱ(B, K; M)`: the
connecting map of the triple `(D, P ∪ D|K, D|K)` followed by the inverse Thom isomorphism. -/
def gysinConnecting (hK : IsClosed K) (i : ℕ) :
    cohomology PUnit.{1} P (circleProj P ⁻¹' K) M (i + 1) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i :=
  (thomEquiv R M hfree hB hK i).symm.toLinearMap ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel
      (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 1)).hom ∘ₗ
    (faceEquiv M hK (i + 1)).toLinearMap

theorem thomEquiv_gysinConnecting (hK : IsClosed K) (i : ℕ)
    (y : cohomology PUnit.{1} P (circleProj P ⁻¹' K) M (i + 1)) :
    thomEquiv R M hfree hB hK i (gysinConnecting R M hfree hB hK i y) =
      (cohomologyInConnecting PUnit.{1} .rel
        (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 1)).hom
        (faceEquiv M hK (i + 1) y) :=
  LinearEquiv.apply_symm_apply _ _

end Gysin

section Euler

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] {R : Type v} [CommRing R]

/-- **The Euler class pulled back to the disk bundle** is the restriction of `u` to
`Ȟ²(D; R)`. -/
theorem cylPullback_eulerClass
    (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2) :
    (cohomologyMap .rel _ 2 (circleCylProj P).continuous (punit_equivariant _)
      (empty_subset _)).hom (eulerClass u) =
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset (circleFace P)) _ 2).hom u := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have hF := cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{v, u} R) (n := 2)
    (TopComb.MappingCylinder.slide (circleProj P)).symm (A := ∅) (B := circleFace P)
    (fun _ _ hx => hx.elim) (empty_subset _) (empty_subset _)
  rw [eulerClass, cohomologyMap_cohomologyMap_apply _ 2 (circleCylProj P).continuous
    (mkBase (circleProj P)).continuous ((mkBase (circleProj P)).comp (circleCylProj P)).continuous
    (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _),
    ← cohomologyMap_id_eq_cohomologyMapOfSubset _ 2 (empty_subset _) (empty_subset _)]
  exact congrArg (fun φ => (ModuleCat.Hom.hom φ) u) hF

variable (M : ModuleCat.{max u v} R) {K : Set (orbitRel.Quotient Circle P)}

/-- **The restriction `Ȟⁱ⁺²(D, P ∪ D|K) → Ȟⁱ⁺²(D, D|K)` is the cup product with the Euler class**
under the Thom isomorphism and `π_D^* : Ȟ(B, K) ≅ Ȟ(D, D|K)`. -/
theorem cylPullback_gysinCup
    (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2)
    (i : ℕ) (a : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i) :
    (cylPullback M (i + 2)).hom (gysinCup (eulerClass u) M K i a) =
      (cohomologyMapOfSubset PUnit.{1} .rel
        (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 2)).hom
        (thomMap (circleCylProj P).continuous u M K i a) := by
  have h₁ := cohomologyMap_cup (circleCylProj P).continuous (punit_equivariant _)
    (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K)
    (subset_union_right : cylOver P K ⊆ ∅ ∪ cylOver P K) (empty_subset _) subset_rfl subset_rfl
    (Nat.add_comm 2 i) (eulerClass u) a
  have h₂ := cohomologyMapOfSubset_cup (G := PUnit.{1}) (Smith.smulPairing R M)
    (subset_rfl : circleFace P ∪ cylOver P K ⊆ _)
    (subset_union_right : cylOver P K ⊆ ∅ ∪ cylOver P K) (empty_subset _) subset_rfl
    (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) (Nat.add_comm 2 i) u
    ((cylPullback M i).hom a)
  rw [cylPullback_eulerClass] at h₁
  rw [cohomologyMapOfSubset_refl, ModuleCat.hom_id, LinearMap.id_apply] at h₂
  rw [thomMap_apply]
  exact h₁.trans h₂.symm

end Euler

section Sequence

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] (R : Type v) [CommRing R] (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P)) {K : Set (orbitRel.Quotient Circle P)}
  (hK : IsClosed K)

omit [ContinuousSMul Circle P] in
theorem bijective_cylPullback [ContinuousSMul Circle P] (n : ℕ) :
    Function.Bijective (cylPullback M (K := K) n).hom := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  exact bijective_cohomologyMap_proj (circleProj P) M n K

include hK in
/-- **The Gysin sequence, exactness at `Ȟⁱ⁺²(B, K; M)`**:
`Ȟⁱ(B, K) --e ∪--> Ȟⁱ⁺²(B, K) --π^*--> Ȟⁱ⁺²(P, π⁻¹K)`. -/
theorem exact_gysinCup_pullback (i : ℕ) :
    Function.Exact (gysinCup (eulerClass (thomClass R hfree hB)) M K i)
      (circlePullback M (i + 2)).hom :=
  exact_of_ladder (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
      (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 2))
    (thomEquiv R M hfree hB hK i).surjective (bijective_cylPullback R M (i + 2)).1
    (faceEquiv M hK (i + 2)).injective (map_zero _)
    (fun a => cylPullback_gysinCup M (thomClass R hfree hB) i a)
    (fun b => faceEquiv_circlePullback M hK (i + 2) b)

/-- **The Gysin sequence, exactness at `Ȟⁱ⁺¹(P, π⁻¹K; M)`**:
`Ȟⁱ⁺¹(B, K) --π^*--> Ȟⁱ⁺¹(P, π⁻¹K) --δ--> Ȟⁱ(B, K)`. -/
theorem exact_pullback_gysinConnecting (i : ℕ) :
    Function.Exact (circlePullback M (i + 1)).hom (gysinConnecting R M hfree hB hK i) :=
  exact_of_ladder (exact_cohomologyToIn_connecting PUnit.{1} .rel
      (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 1))
    (bijective_cylPullback R M (i + 1)).2 (faceEquiv M hK (i + 1)).injective
    (thomEquiv R M hfree hB hK i).injective (map_zero _)
    (fun b => faceEquiv_circlePullback M hK (i + 1) b)
    (fun y => thomEquiv_gysinConnecting R M hfree hB hK i y)

/-- **The Gysin sequence, exactness at `Ȟⁱ(B, K; M)`**:
`Ȟⁱ⁺¹(P, π⁻¹K) --δ--> Ȟⁱ(B, K) --e ∪--> Ȟⁱ⁺²(B, K)`. -/
theorem exact_gysinConnecting_gysinCup (i : ℕ) :
    Function.Exact (gysinConnecting R M hfree hB hK i)
      (gysinCup (eulerClass (thomClass R hfree hB)) M K i) :=
  exact_of_ladder (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
      (subset_union_right : cylOver P K ⊆ circleFace P ∪ cylOver P K) M (i + 1))
    (faceEquiv M hK (i + 1)).surjective (thomEquiv R M hfree hB hK i).injective
    (bijective_cylPullback R M (i + 2)).1 (map_zero _)
    (fun y => thomEquiv_gysinConnecting R M hfree hB hK i y)
    (fun a => cylPullback_gysinCup M (thomClass R hfree hB) i a)

include hfree hB hK in
/-- **The Gysin sequence in degree `0`**: `π^* : Ȟ⁰(B, K; M) → Ȟ⁰(P, π⁻¹K; M)` is bijective. -/
theorem bijective_circlePullback_zero : Function.Bijective (circlePullback M (K := K) 0).hom := by
  have hQ : cylOver P K ⊆ circleFace P ∪ cylOver P K := subset_union_right
  have := subsingleton_cohomology_cylOver_zero R hfree hB hK M
  have := subsingleton_cohomology_cylOver_one R hfree hB hK M
  have hi : Function.Injective (cohomologyToIn PUnit.{1} .rel hQ M 0).hom := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hQ M 0 y).1 hy
    rw [Subsingleton.elim x 0, map_zero]
  have hs : Function.Surjective (cohomologyToIn PUnit.{1} .rel hQ M 0).hom := fun z =>
    (exact_cohomologyToIn_connecting PUnit.{1} .rel hQ M 0 z).1 (Subsingleton.elim _ _)
  have e : faceEquiv M hK 0 ∘ (circlePullback M 0).hom =
      (cohomologyToIn PUnit.{1} .rel hQ M 0).hom ∘ (cylPullback M 0).hom :=
    funext fun b => faceEquiv_circlePullback M hK 0 b
  refine (Function.Bijective.of_comp_iff' (faceEquiv M hK 0).bijective _).1 ?_
  rw [e]
  exact Function.Bijective.comp ⟨hi, hs⟩ (bijective_cylPullback R M 0)

include hfree hB hK in
/-- **The Gysin sequence in degree `1`**: `π^* : Ȟ¹(B, K; M) → Ȟ¹(P, π⁻¹K; M)` is injective. -/
theorem injective_circlePullback_one : Function.Injective (circlePullback M (K := K) 1).hom := by
  have hQ : cylOver P K ⊆ circleFace P ∪ cylOver P K := subset_union_right
  have := subsingleton_cohomology_cylOver_one R hfree hB hK M
  have hi : Function.Injective (cohomologyToIn PUnit.{1} .rel hQ M 1).hom := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hQ M 1 y).1 hy
    rw [Subsingleton.elim x 0, map_zero]
  have e : faceEquiv M hK 1 ∘ (circlePullback M 1).hom =
      (cohomologyToIn PUnit.{1} .rel hQ M 1).hom ∘ (cylPullback M 1).hom :=
    funext fun b => faceEquiv_circlePullback M hK 1 b
  refine Function.Injective.of_comp (f := faceEquiv M hK 1) ?_
  rw [e]
  exact hi.comp (bijective_cylPullback R M 1).1

end Sequence

end TopComb.Cech
