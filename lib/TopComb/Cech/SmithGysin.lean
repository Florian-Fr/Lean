module

public import TopComb.Cech.SemifreeThom
public import TopComb.Cech.TripleBraid
public import TopComb.Cech.Gysin

/-!
# The Smith–Gysin sequence

Bredon, *Introduction to Compact Transformation Groups*, Section III.10 (pp. 160–162): for a
semifree action of the circle `T` on a paracompact Hausdorff space `X` with finitistic orbit space
`X*` and a closed invariant `A ⊆ X`, the braid of the triple `(M_π, X' ∪ M_A, F ∪ M_A)` relative to
`M_A` (Figure III-3), after the replacements of p. 161 and Lemma III.10.4 (Figure III-4), gives the
Smith–Gysin sequence (10.6)

`⋯ → Ȟⁱ⁺¹(X*, A* ∪ X^T) → Ȟⁱ⁺¹(X, A) → Ȟⁱ(X*, A* ∪ X^T) ⊕ Ȟⁱ⁺¹(X^T, A^T) → Ȟⁱ⁺²(X*, A* ∪ X^T) → ⋯`

with the maps `π^*`, `(∂, restriction)` and `(a, h) ↦ μ^* a − δ h`, starting with
`0 → Ȟ⁰(X*, A* ∪ X^T) → Ȟ⁰(X, A) → Ȟ⁰(X^T, A^T) → Ȟ¹(X*, A* ∪ X^T)`; `A = ∅` gives (10.5). The
maps and their exactness are stated for any family `ψ` of isomorphisms
`Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^T)`, and in degrees `0` and `1` for `Ȟᵏ(M_π, X' ∪ M_A) = 0`,
`k < 2`; Lemma III.10.4 supplies both (`TopComb.Cech.semifreeThomIso`,
`TopComb.Cech.subsingleton_cohomology_orbitCylAug_union`, and the rational case in
`Cech/SmithGysinRational.lean`).

* `TopComb.Cech.smithGysinBaseEquiv`, `TopComb.Cech.smithGysinAugEquiv`,
  `TopComb.Cech.smithGysinFixedEquiv`: the replacements `Ȟ(M_π, F ∪ M_A) ≅ Ȟ(X*, A* ∪ X^T)`,
  `Ȟ_{M_π}(X' ∪ M_A, M_A) ≅ Ȟ(X, A)` and `Ȟ_{M_π}(F ∪ M_A, M_A) ≅ Ȟ(X^T, A^T)`.
* `TopComb.Cech.smithGysinPullback`, `TopComb.Cech.smithGysinBoundary`,
  `TopComb.Cech.smithGysinRestrict`, `TopComb.Cech.smithGysinEuler`,
  `TopComb.Cech.smithGysinFixedConnecting`: the maps of the sequence.
* `TopComb.Cech.exact_smithGysin₁`, `₂`, `₃`: its exactness;
  `TopComb.Cech.injective_smithGysinPullback_zero` and the exactness statements ending in `_zero`:
  its beginning.
* `TopComb.Cech.smithGysinEuler_restrictMap`: on the image of `Ȟⁱ(X*, A* ∪ N*)`, `μ^*` is the cup
  product with the Euler class of the free part over `B_N = X* ∖ int N*` after excision.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section Sets

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}

theorem orbitCylOver_subset_orbitCylFixed_union :
    orbitCylOver G X A ⊆ orbitCylFixed G X ∪ orbitCylOver G X A :=
  subset_union_right

theorem orbitCylFixed_union_subset_orbitCylAug_union :
    orbitCylFixed G X ∪ orbitCylOver G X A ⊆ orbitCylAug G X ∪ orbitCylOver G X A :=
  union_subset_union_left _ orbitCylFixed_subset_orbitCylAug

/-- `F ∪ M_A` lies over `A* ∪ X^G`. -/
theorem orbitCylFixed_union_eq_preimage (hA : ∀ g : G, g • A ⊆ A) :
    proj (orbitMk G X) ⁻¹' (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) =
      orbitCylFixed G X ∪ orbitCylOver G X A := by
  rw [orbitCylFixed_union_eq hA, union_comm]

theorem univ_subset_incl_preimage_orbitCylAug_union :
    univ ⊆ incl (orbitMk G X) ⁻¹' (orbitCylAug G X ∪ orbitCylOver G X A) :=
  fun x _ => Or.inl (incl_mem_orbitCylAug x)

theorem subset_incl_preimage_orbitCylOver (hA : ∀ g : G, g • A ⊆ A) :
    A ⊆ incl (orbitMk G X) ⁻¹' orbitCylOver G X A :=
  fun _ hx => (incl_mem_orbitCylOver hA).2 hx

theorem continuous_incl_fixedPoints :
    Continuous fun x : fixedPoints G X => incl (orbitMk G X) x :=
  (incl _).continuous.comp continuous_subtype_val

theorem univ_subset_incl_preimage_orbitCylFixed_union :
    univ ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹'
      (orbitCylFixed G X ∪ orbitCylOver G X A) :=
  fun x _ => Or.inl ((incl_mem_orbitCylOver smul_fixedPoints_subset).2 x.2)

theorem univ_subset_incl_preimage_orbitCylAug_union' :
    univ ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹'
      (orbitCylAug G X ∪ orbitCylOver G X A) :=
  fun x _ => Or.inl (incl_mem_orbitCylAug x.1)

theorem subset_incl_preimage_orbitCylOver' (hA : ∀ g : G, g • A ⊆ A) :
    (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆
      (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' orbitCylOver G X A :=
  fun _ hx => (incl_mem_orbitCylOver hA).2 hx

theorem subset_orbitMk_preimage_union :
    A ⊆ orbitMk G X ⁻¹' (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) :=
  fun x hx => Or.inl ⟨x, hx, rfl⟩

end Sets

section Replacements

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  (n : ℕ)

omit [ContinuousSMul Circle X] in
theorem bijective_cohomologyMap_proj_of_eq {K : Set (orbitRel.Quotient Circle X)}
    {T : Set (OrbitCyl Circle X)} (hT : proj (orbitMk Circle X) ⁻¹' K = T) :
    Function.Bijective (cohomologyMap .rel M n (proj (orbitMk Circle X)).continuous
      (punit_equivariant _) hT.ge).hom := by
  subst hT
  exact bijective_cohomologyMap_proj (orbitMk Circle X) M n K

/-- **`Ȟⁿ(X*, A* ∪ X^T) ≅ Ȟⁿ(M_π, F ∪ M_A)`** (Bredon, p. 160, "we may replace the pair `(M_π, F)`
by `(X*, X^T)`"), by the projection `M_π → X*`. -/
def smithGysinBaseEquiv :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M n ≃ₗ[R]
      cohomology PUnit.{1} (OrbitCyl Circle X)
        (orbitCylFixed Circle X ∪ orbitCylOver Circle X A) M n :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_proj_of_eq M n
    (orbitCylFixed_union_eq_preimage hA))

omit [ContinuousSMul Circle X] in
theorem smithGysinBaseEquiv_apply
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M n) :
    smithGysinBaseEquiv M hA n a = (cohomologyMap .rel M n (proj (orbitMk Circle X)).continuous
      (punit_equivariant _) (orbitCylFixed_union_eq_preimage hA).ge).hom a :=
  rfl

include hA hAc in
theorem bijective_smithGysinAug :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n
      (incl (orbitMk Circle X)).continuous (fun _ _ => rfl) (subset_univ A)
      (orbitCylOver_subset_orbitCylFixed_union.trans orbitCylFixed_union_subset_orbitCylAug_union)
      univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyInMap_orbitCylAug M n hA hAc rfl rfl _ _ _)

/-- **`Ȟⁿ_{M_π}(X' ∪ M_A, M_A) ≅ Ȟⁿ(X, A)`** (Bredon, p. 160, "we may replace the pair
`(X', F)` by `(X, X^T)`", relative to `A`), by the inclusion of the face `X`. -/
def smithGysinAugEquiv :
    cohomologyIn PUnit.{1} (OrbitCyl Circle X)
        ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
          orbitCylFixed_union_subset_orbitCylAug_union) M n ≃ₗ[R]
      cohomology PUnit.{1} X A M n :=
  (LinearEquiv.ofBijective _ (bijective_smithGysinAug M hA hAc n)).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n A)).symm

theorem cohomologyToIn_smithGysinAugEquiv
    (y : cohomologyIn PUnit.{1} (OrbitCyl Circle X)
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ A) M n).hom (smithGysinAugEquiv M hA hAc n y) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n
        (incl (orbitMk Circle X)).continuous (fun _ _ => rfl) (subset_univ A)
        (orbitCylOver_subset_orbitCylFixed_union.trans
          orbitCylFixed_union_subset_orbitCylAug_union)
        univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)).hom
        y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n A)) _

include hA hAc in
theorem bijective_smithGysinFixed :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_incl_fixedPoints
      (fun _ _ => rfl) (subset_univ _) orbitCylOver_subset_orbitCylFixed_union
      univ_subset_incl_preimage_orbitCylFixed_union (subset_incl_preimage_orbitCylOver' hA)).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyInMap_orbitCylFixed M n hA hAc rfl rfl _ _ _ _)

/-- **`Ȟⁿ_{M_π}(F ∪ M_A, M_A) ≅ Ȟⁿ(X^T, A^T)`** (Bredon, p. 160, "we may replace … the absolute
groups of … `F` by those of … `X^T`", relative to `A`), by the inclusion `X^T → M_π`. -/
def smithGysinFixedEquiv :
    cohomologyIn PUnit.{1} (OrbitCyl Circle X) (orbitCylOver_subset_orbitCylFixed_union (A := A))
        M n ≃ₗ[R]
      cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M n :=
  (LinearEquiv.ofBijective _ (bijective_smithGysinFixed M hA hAc n)).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)).symm

theorem cohomologyToIn_smithGysinFixedEquiv
    (y : cohomologyIn PUnit.{1} (OrbitCyl Circle X)
      (orbitCylOver_subset_orbitCylFixed_union (A := A)) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom (smithGysinFixedEquiv M hA hAc n y) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_incl_fixedPoints
        (fun _ _ => rfl) (subset_univ _) orbitCylOver_subset_orbitCylFixed_union
        univ_subset_incl_preimage_orbitCylFixed_union (subset_incl_preimage_orbitCylOver' hA)).hom
        y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)) _

end Replacements

section Sequence

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  (ψ : ∀ i : ℕ, cohomology PUnit.{1} (OrbitCyl Circle X)
    (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i)

/-- **The map `π^* : Ȟⁿ(X*, A* ∪ X^T) → Ȟⁿ(X, A)`** of the Smith–Gysin sequence (the map `q^*` of
Bredon, p. 162). -/
def smithGysinPullback (n : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M n →ₗ[R]
      cohomology PUnit.{1} X A M n :=
  (cohomologyMap .rel M n (orbitMk Circle X).continuous (punit_equivariant _)
    subset_orbitMk_preimage_union).hom

/-- **The restriction `Ȟⁿ(X, A) → Ȟⁿ(X^T, A^T)`** of the Smith–Gysin sequence. -/
def smithGysinRestrict (n : ℕ) :
    cohomology PUnit.{1} X A M n →ₗ[R]
      cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M n :=
  (cohomologyMap .rel M n continuous_subtype_val (punit_equivariant _)
    (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints Circle X)) ⊆ _)).hom

/-- **The map `Ȟⁱ⁺¹(X, A) → Ȟⁱ(X*, A* ∪ X^T)`** of the Smith–Gysin sequence (Bredon, p. 161): the
connecting map of the triple `(M_π, X' ∪ M_A, M_A)` followed by the isomorphism of
Lemma III.10.4. -/
def smithGysinBoundary (i : ℕ) :
    cohomology PUnit.{1} X A M (i + 1) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  (ψ i).hom.hom ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
      orbitCylFixed_union_subset_orbitCylAug_union) M (i + 1)).hom ∘ₗ
    (smithGysinAugEquiv M hA hAc (i + 1)).symm.toLinearMap

/-- **The map `μ^* : Ȟⁱ(X*, A* ∪ X^T) → Ȟⁱ⁺²(X*, A* ∪ X^T)`** of the Smith–Gysin sequence
(Bredon, pp. 161–162): the inverse of the isomorphism of Lemma III.10.4, the restriction
`Ȟⁱ⁺²(M_π, X' ∪ M_A) → Ȟⁱ⁺²(M_π, F ∪ M_A)` and `Ȟⁱ⁺²(M_π, F ∪ M_A) ≅ Ȟⁱ⁺²(X*, A* ∪ X^T)`. -/
def smithGysinEuler (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M (i + 2) :=
  (smithGysinBaseEquiv M hA (i + 2)).symm.toLinearMap ∘ₗ
    (restrictMap M (i + 2) (orbitCylFixed_union_subset_orbitCylAug_union (A := A))).hom ∘ₗ
    (ψ i).inv.hom

/-- **The map `δ : Ȟⁿ(X^T, A^T) → Ȟⁿ⁺¹(X*, A* ∪ X^T)`** of the Smith–Gysin sequence (Bredon,
p. 161): the connecting map of the triple `(M_π, F ∪ M_A, M_A)` after the replacements. -/
def smithGysinFixedConnecting (n : ℕ) :
    cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M n →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M (n + 1) :=
  (smithGysinBaseEquiv M hA (n + 1)).symm.toLinearMap ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel (orbitCylOver_subset_orbitCylFixed_union (A := A)) M
      n).hom ∘ₗ
    (smithGysinFixedEquiv M hA hAc n).symm.toLinearMap

/-- **The second map of the Smith–Gysin sequence**,
`Ȟⁱ⁺¹(X, A) → Ȟⁱ(X*, A* ∪ X^T) × Ȟⁱ⁺¹(X^T, A^T)`. -/
def smithGysinMap₂ (i : ℕ) :
    cohomology PUnit.{1} X A M (i + 1) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
          (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i ×
        cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M (i + 1) :=
  (smithGysinBoundary M hA hAc ψ i).prod (smithGysinRestrict M (A := A) (i + 1))

/-- **The third map of the Smith–Gysin sequence**,
`Ȟⁱ(X*, A* ∪ X^T) × Ȟⁱ⁺¹(X^T, A^T) → Ȟⁱ⁺²(X*, A* ∪ X^T)`, `(a, h) ↦ μ^* a − δ h`. -/
def smithGysinMap₃ (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X)
          (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i ×
        cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M (i + 1) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M (i + 2) :=
  (smithGysinEuler M hA ψ i).coprod (-smithGysinFixedConnecting M hA hAc (i + 1))

/-- **`π^*` in the braid** (Bredon, p. 162, `q^* = j^* π₁^*`): under the replacements, the first
map of the braid of `(M_π, X' ∪ M_A, F ∪ M_A)` relative to `M_A` is `π^*`. -/
theorem smithGysinPullback_baseEquiv_symm (n : ℕ)
    (b : cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylFixed Circle X ∪ orbitCylOver Circle X A) M n) :
    smithGysinPullback M (A := A) n ((smithGysinBaseEquiv M hA n).symm b) =
      smithGysinAugEquiv M hA hAc n ((tripleBraidMap₁
        (orbitCylOver_subset_orbitCylFixed_union (A := A))
        orbitCylFixed_union_subset_orbitCylAug_union M n).hom b) := by
  obtain ⟨a, rfl⟩ := (smithGysinBaseEquiv M hA n).surjective b
  rw [LinearEquiv.symm_apply_apply]
  apply (bijective_cohomologyToIn_univ M n A).1
  rw [cohomologyToIn_smithGysinAugEquiv, ModuleCat.hom_comp, LinearMap.comp_apply]
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
      (incl (orbitMk Circle X)).continuous (fun _ _ => rfl) (hBA := subset_univ A)
      (hBA' := (orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union)
      univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)))
    ((cohomologyMapOfSubset PUnit.{1} .rel (orbitCylOver_subset_orbitCylFixed_union (A := A)) M
      n).hom (smithGysinBaseEquiv M hA n a))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [← e, smithGysinBaseEquiv_apply]
  congr 1
  exact ((cohomologyMap_restrictMap_apply M n (incl (orbitMk Circle X)).continuous
      (orbitCylOver_subset_orbitCylFixed_union (A := A)) (subset_incl_preimage_orbitCylOver hA)
      (show A ⊆ incl (orbitMk Circle X) ⁻¹' (orbitCylFixed Circle X ∪ orbitCylOver Circle X A) from
        fun x hx => Or.inr ((incl_mem_orbitCylOver hA).2 hx)) _).trans
    (cohomologyMap_cohomologyMap_apply M n (incl (orbitMk Circle X)).continuous
      (proj (orbitMk Circle X)).continuous (orbitMk Circle X).continuous
      (fun x => congrFun proj_comp_incl_orbitMk x) _ _ subset_orbitMk_preimage_union a)).symm

/-- **The restriction to the fixed set in the braid**: under the replacements, the restriction
`Ȟⁿ_{M_π}(X' ∪ M_A, M_A) → Ȟⁿ_{M_π}(F ∪ M_A, M_A)` is the restriction `Ȟⁿ(X, A) → Ȟⁿ(X^T, A^T)`. -/
theorem smithGysinRestrict_augEquiv (n : ℕ)
    (y : cohomologyIn PUnit.{1} (OrbitCyl Circle X)
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M n) :
    smithGysinRestrict M (A := A) n (smithGysinAugEquiv M hA hAc n y) =
      smithGysinFixedEquiv M hA hAc n ((tripleBraidRestrict
        (orbitCylOver_subset_orbitCylFixed_union (A := A))
        orbitCylFixed_union_subset_orbitCylAug_union M n).hom y) := by
  apply (bijective_cohomologyToIn_univ M n _).1
  rw [cohomologyToIn_smithGysinFixedEquiv]
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
      continuous_subtype_val (fun _ _ => rfl) (hBA := subset_univ (Subtype.val ⁻¹' A))
      (hBA' := subset_univ A) (fun _ _ => mem_univ _) (subset_rfl :
        (Subtype.val ⁻¹' A : Set (fixedPoints Circle X)) ⊆ _)))
    (smithGysinAugEquiv M hA hAc n y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_orbitCylAug_restrict M n
      (orbitCylOver_subset_orbitCylFixed_union.trans orbitCylFixed_union_subset_orbitCylAug_union)
      orbitCylOver_subset_orbitCylFixed_union orbitCylFixed_union_subset_orbitCylAug_union
      univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)
      continuous_incl_fixedPoints univ_subset_incl_preimage_orbitCylFixed_union
      (subset_incl_preimage_orbitCylOver' hA))) y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₂
  rw [smithGysinRestrict, e₁, cohomologyToIn_smithGysinAugEquiv]
  exact e₂.symm

theorem smithGysinMap₂_augEquiv (i : ℕ)
    (y : cohomologyIn PUnit.{1} (OrbitCyl Circle X)
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M (i + 1)) :
    smithGysinMap₂ M hA hAc ψ i (smithGysinAugEquiv M hA hAc (i + 1) y) =
      ((ψ i).toLinearEquiv.prodCongr
        (smithGysinFixedEquiv M hA hAc (i + 1)))
        (tripleBraidMap₂ (orbitCylOver_subset_orbitCylFixed_union (A := A))
          orbitCylFixed_union_subset_orbitCylAug_union M (i + 1) y) := by
  refine Prod.ext ?_ (smithGysinRestrict_augEquiv M hA hAc (i + 1) y)
  change (ψ i).hom.hom
      ((cohomologyInConnecting PUnit.{1} .rel _ M (i + 1)).hom
        ((smithGysinAugEquiv M hA hAc (i + 1)).symm (smithGysinAugEquiv M hA hAc (i + 1) y))) =
    (ψ i).hom.hom
      ((cohomologyInConnecting PUnit.{1} .rel _ M (i + 1)).hom y)
  rw [LinearEquiv.symm_apply_apply]

theorem smithGysinMap₃_prodCongr (i : ℕ)
    (p : cohomology PUnit.{1} (OrbitCyl Circle X)
        (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M (i + 2) ×
      cohomologyIn PUnit.{1} (OrbitCyl Circle X)
        (orbitCylOver_subset_orbitCylFixed_union (A := A)) M (i + 1)) :
    smithGysinMap₃ M hA hAc ψ i
        (((ψ i).toLinearEquiv.prodCongr
          (smithGysinFixedEquiv M hA hAc (i + 1))) p) =
      (smithGysinBaseEquiv M hA (i + 2)).symm
        (tripleBraidMap₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
          orbitCylFixed_union_subset_orbitCylAug_union M (i + 1) p) := by
  obtain ⟨p, h⟩ := p
  change (smithGysinBaseEquiv M hA (i + 2)).symm
      ((restrictMap M (i + 2) orbitCylFixed_union_subset_orbitCylAug_union).hom
        ((ψ i).inv.hom
          ((ψ i).hom.hom p))) +
      -(smithGysinBaseEquiv M hA (i + 2)).symm
        ((cohomologyInConnecting PUnit.{1} .rel _ M (i + 1)).hom
          ((smithGysinFixedEquiv M hA hAc (i + 1)).symm
            (smithGysinFixedEquiv M hA hAc (i + 1) h))) =
    (smithGysinBaseEquiv M hA (i + 2)).symm
      ((cohomologyMapOfSubset PUnit.{1} .rel orbitCylFixed_union_subset_orbitCylAug_union M
        (i + 2)).hom p + -(cohomologyInConnecting PUnit.{1} .rel _ M (i + 1)).hom h)
  rw [LinearEquiv.symm_apply_apply, map_add, map_neg]
  congr 2
  exact congrArg (fun z => (restrictMap M (i + 2) _).hom z)
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ψ i).hom_inv_id) p)

/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ⁺¹(X, A)`** (Bredon, (10.6), p. 162):
`Ȟⁱ⁺¹(X*, A* ∪ X^T) → Ȟⁱ⁺¹(X, A) → Ȟⁱ(X*, A* ∪ X^T) × Ȟⁱ⁺¹(X^T, A^T)` is exact. -/
theorem exact_smithGysin₁ (i : ℕ) :
    Function.Exact (smithGysinPullback M (A := A) (i + 1)) (smithGysinMap₂ M hA hAc ψ i) :=
  exact_of_linearEquiv (smithGysinBaseEquiv M hA (i + 1)).symm (smithGysinAugEquiv M hA hAc (i + 1))
    ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + 1)))
    (smithGysinPullback_baseEquiv_symm M hA hAc (i + 1))
    (smithGysinMap₂_augEquiv M hA hAc ψ i)
    (exact_tripleBraid₁ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + 1))

/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ(X*, A* ∪ X^T) × Ȟⁱ⁺¹(X^T, A^T)`** (Bredon,
(10.6), p. 162). -/
theorem exact_smithGysin₂ (i : ℕ) :
    Function.Exact (smithGysinMap₂ M hA hAc ψ i) (smithGysinMap₃ M hA hAc ψ i) :=
  exact_of_linearEquiv (smithGysinAugEquiv M hA hAc (i + 1))
    ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + 1))) (smithGysinBaseEquiv M hA (i + 2)).symm
    (smithGysinMap₂_augEquiv M hA hAc ψ i)
    (smithGysinMap₃_prodCongr M hA hAc ψ i)
    (exact_tripleBraid₂ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + 1))

/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ⁺²(X*, A* ∪ X^T)`** (Bredon, (10.6), p. 162):
`Ȟⁱ(X*, A* ∪ X^T) × Ȟⁱ⁺¹(X^T, A^T) → Ȟⁱ⁺²(X*, A* ∪ X^T) → Ȟⁱ⁺²(X, A)` is exact. -/
theorem exact_smithGysin₃ (i : ℕ) :
    Function.Exact (smithGysinMap₃ M hA hAc ψ i) (smithGysinPullback M (A := A) (i + 2)) :=
  exact_of_linearEquiv ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + 1))) (smithGysinBaseEquiv M hA (i + 2)).symm
    (smithGysinAugEquiv M hA hAc (i + 2))
    (smithGysinMap₃_prodCongr M hA hAc ψ i)
    (smithGysinPullback_baseEquiv_symm M hA hAc (i + 2))
    (exact_tripleBraid₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + 1))

end Sequence

section Euler

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

theorem smithGysinBaseEquiv_smithGysinEuler (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) :
    smithGysinBaseEquiv M hA (i + 2)
        (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) i a) =
      (restrictMap M (i + 2) (orbitCylFixed_union_subset_orbitCylAug_union (A := A))).hom
        ((semifreeThomIso M hfree hB hA hAc i).inv.hom a) :=
  LinearEquiv.apply_symm_apply _ _

/-- **`μ^*` is the cup product with the Euler class** (Bredon, p. 162, "the homomorphism `μ^*` is
the cup product with an element, the euler class"): for a closed neighbourhood `N*` of `X^T` and
`x ∈ Ȟⁱ(X*, A* ∪ N*)`, let `y ∈ Ȟⁱ⁺²(X*, A* ∪ N*)` correspond under excision to `e ∪ x`, `e` the
Euler class of the free part `π⁻¹(B_N)` over `B_N = X* ∖ int N*`. Then `μ^*` sends the restriction
of `x` to `Ȟⁱ(X*, A* ∪ X^T)` to the restriction of `y`. The excision map
`Ȟⁱ⁺²(X*, A* ∪ N*) → Ȟⁱ⁺²(B_N, B_N ∩ (A* ∪ N*))` is bijective
(`TopComb.Cech.bijective_outsideBase`), so `y` exists and is unique. -/
theorem smithGysinEuler_restrictMap {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i)
    (y : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M (i + 2))
    (hy : (cohomologyMap .rel M (i + 2) (outsideBase N).continuous (punit_equivariant _)
        (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y =
      gysinCup (eulerClass (thomClass R (outsidePart_free hfree hFN)
        (finitistic_outsidePart hB N))) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x)) :
    smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) i
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (i + 2) (union_subset_union_right _ (hFN.trans interior_subset))).hom y := by
  have hFN₁ := hFN.trans interior_subset
  have hT : outsideCyl N ⁻¹' (proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N)) =
      cylOver _ (outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N)) := by
    ext m
    change proj (orbitMk Circle X) (outsideCyl N m) ∈ orbitMk Circle X '' A ∪ N ↔
      outsideBase N (circleCylProj _ m) ∈ orbitMk Circle X '' A ∪ N
    rw [proj_outsideCyl]
  have hSN : proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N := by
    rw [orbitCylAug_union_eq hA hFN₁]
    exact subset_union_right
  have hTS : cylOver _ (outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N)) ⊆ outsideCyl N ⁻¹'
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N) :=
    hT.ge.trans (preimage_mono hSN)
  have key : (cohomologyMap .rel M (i + 2) (proj (orbitMk Circle X)).continuous
      (punit_equivariant _)
      (subset_rfl : proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y =
      (restrictMap M (i + 2) hSN).hom (semifreeEquiv M hfree hB hA hAc hN hFN i x) := by
    apply (bijective_outsideCyl M (i + 2) hN
      ((isClosed_orbitMk_image_union hA hAc hN).preimage (proj _).continuous)
      (preimage_mono subset_union_right) hT).1
    rw [cohomologyMap_cohomologyMap_apply M (i + 2) (outsideCyl N).continuous (proj _).continuous
      ((outsideBase N).continuous.comp (circleCylProj _).continuous) (proj_outsideCyl N) hT.ge
      subset_rfl (fun _ h => h),
      ← cohomologyMap_cohomologyMap_apply M (i + 2) (circleCylProj _).continuous
        (outsideBase N).continuous ((outsideBase N).continuous.comp (circleCylProj _).continuous)
        (fun _ => rfl) subset_rfl subset_rfl (fun _ h => h), hy]
    refine (cylPullback_gysinCup M _ i _).trans ?_
    rw [cohomologyMap_restrictMap_apply M (i + 2) (outsideCyl N).continuous hSN hT.ge hTS,
      ← restrictMap_cohomologyMap_apply M (i + 2) (outsideCyl N).continuous subset_union_right
        (preimage_outsideCyl_orbitCylAug hA hFN₁).ge hTS, semifreeEquiv_spec]
  apply (smithGysinBaseEquiv M hA (i + 2)).injective
  have hBN : orbitCylFixed Circle X ∪ orbitCylOver Circle X A ⊆
      proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) := by
    rw [← orbitCylFixed_union_eq_preimage hA]
    exact preimage_mono (union_subset_union_right _ hFN₁)
  rw [smithGysinBaseEquiv_smithGysinEuler, semifreeThomIso_inv_restrictMap M hfree hB hA hAc hN hFN,
    smithGysinBaseEquiv_apply]
  have e₁ := cohomologyMap_restrictMap_apply M (i + 2) (proj (orbitMk Circle X)).continuous
    (union_subset_union_right _ hFN₁) (orbitCylFixed_union_eq_preimage hA).ge hBN y
  have e₂ := restrictMap_cohomologyMap_apply M (i + 2) (proj (orbitMk Circle X)).continuous hBN
    subset_rfl hBN y
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M (i + 2)
    (orbitCylFixed_union_subset_orbitCylAug_union (A := A)) subset_union_left
    (hBN.trans hSN))) (semifreeEquiv M hfree hB hA hAc hN hFN i x)
  have e₄ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M (i + 2)
    hBN hSN (hBN.trans hSN))) (semifreeEquiv M hfree hB hA hAc hN hFN i x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₃ e₄
  exact e₃.trans (e₄.symm.trans ((congrArg (restrictMap M (i + 2) hBN).hom key.symm).trans
    (e₂.trans e₁.symm)))

end Euler

section LowAlgebra

variable {R : Type*} [CommRing R] {A B P H Q E : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup P] [AddCommGroup H] [AddCommGroup Q] [AddCommGroup E] [Module R A] [Module R B]
  [Module R P] [Module R H] [Module R Q] [Module R E] [Subsingleton P]

/-- In `A → B → P × H` with `P = 0`, exactness passes to `A → B → H`. -/
theorem exact_of_exact_prod {f : A →ₗ[R] B} {g : B →ₗ[R] P} {r : B →ₗ[R] H}
    (h : Function.Exact f (g.prod r)) : Function.Exact f r := by
  intro y
  rw [← h y]
  refine ⟨fun hy => Prod.ext (Subsingleton.elim _ _) hy, fun hy => congrArg Prod.snd hy⟩

/-- In `B → P × H → Q` with `P = 0` and second map `(p, h) ↦ j p − c h`, exactness passes to
`B → H → Q` with `c`. -/
theorem exact_of_exact_prod_coprod {g : B →ₗ[R] P} {r : B →ₗ[R] H} {j : P →ₗ[R] Q}
    {c : H →ₗ[R] Q} (h : Function.Exact (g.prod r) (j.coprod (-c))) : Function.Exact r c := by
  intro x
  have hx := h (0, x)
  simp only [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.neg_apply, neg_eq_zero] at hx
  rw [hx]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Prod.snd hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Prod.ext (Subsingleton.elim _ _) rfl⟩

/-- In `P × H → Q → E` with `P = 0` and first map `(p, h) ↦ j p − c h`, exactness passes to
`H → Q → E` with `c`. -/
theorem exact_of_exact_coprod {j : P →ₗ[R] Q} {c : H →ₗ[R] Q} {k : Q →ₗ[R] E}
    (h : Function.Exact (j.coprod (-c)) k) : Function.Exact c k := by
  intro q
  rw [h q]
  constructor
  · rintro ⟨⟨p, x⟩, rfl⟩
    refine ⟨-x, ?_⟩
    simp [Subsingleton.elim p 0]
  · rintro ⟨x, rfl⟩
    exact ⟨(0, -x), by simp⟩

end LowAlgebra

section LowDegree

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

include hfree hB hA hAc in
/-- **Lemma III.10.4 in degrees `0` and `1`** (Bredon, p. 160): `Ȟᵏ(M_π, X' ∪ M_A; M) = 0` for
`k < 2`, for a semifree action with finitistic orbit space: at every closed neighbourhood `N*` of
`X^T`, `Ȟᵏ(M_π, X' ∪ M_A ∪ M_π|N*)` is the group of the Thom pair over `B_N` in degree `k < 2`,
which vanishes, and `Ȟᵏ(M_π, X' ∪ M_A)` is their direct limit. -/
theorem subsingleton_cohomology_orbitCylAug_union {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M k) := by
  have hobj : ∀ N, IsZero ((comapTautDiagram M k
      (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A)))).obj N) := by
    intro N
    have hN := (OrderDual.ofDual N).2.1
    have hFN := subset_interior_closedNbhd N
    have hinj := (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN k).1
    have hK : IsClosed (outsideBase (OrderDual.ofDual N).1 ⁻¹'
        (orbitMk Circle X '' A ∪ (OrderDual.ofDual N).1)) :=
      (isClosed_orbitMk_image_union hA hAc hN).preimage (outsideBase _).continuous
    have hsub : Subsingleton (cohomology PUnit.{1} (CircleCyl (outsidePart (OrderDual.ofDual N).1))
        (circleFace _ ∪ cylOver _ (outsideBase (OrderDual.ofDual N).1 ⁻¹'
          (orbitMk Circle X '' A ∪ (OrderDual.ofDual N).1))) M k) := by
      rcases k with _ | _ | k
      · exact subsingleton_cohomology_cylOver_zero R (outsidePart_free hfree hFN)
          (finitistic_outsidePart hB _) hK M
      · exact subsingleton_cohomology_cylOver_one R (outsidePart_free hfree hFN)
          (finitistic_outsidePart hB _) hK M
      · omega
    change IsZero (cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪
      orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' (OrderDual.ofDual N).1) M k)
    have := hinj.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  have hcol : IsZero (colimit (comapTautDiagram M k
      (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A))))) :=
    (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun N => (hobj N).eq_of_src _ _)
  exact ModuleCat.isZero_iff_subsingleton.1
    (hcol.of_iso (orbitCylTautIso M k isClosedMap_orbitMk_circle
      (orbitCylFixed_subset_orbitCylAug_union (A := A))).symm)

include hA hAc in
/-- **The Smith–Gysin sequence starts with `0`** (Bredon, (10.6), p. 162):
`π^* : Ȟ⁰(X*, A* ∪ X^T) → Ȟ⁰(X, A)` is injective. -/
theorem injective_smithGysinPullback_zero
    (hS₀ : Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M 0)) :
    Function.Injective (smithGysinPullback M (A := A) 0) := by
  have hbraid : Function.Injective (tripleBraidMap₁ (orbitCylOver_subset_orbitCylFixed_union
      (G := Circle) (A := A)) orbitCylFixed_union_subset_orbitCylAug_union M 0).hom := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p, hp⟩ := ((exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M 0) _).1 hb
    rw [Subsingleton.elim p 0, map_zero] at hp
    exact injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel
      (orbitCylOver_subset_orbitCylFixed_union (A := A)) M (hp.symm.trans (map_zero _).symm)
  intro a a' h
  obtain ⟨b, rfl⟩ := (smithGysinBaseEquiv M hA 0).symm.surjective a
  obtain ⟨b', rfl⟩ := (smithGysinBaseEquiv M hA 0).symm.surjective a'
  rw [smithGysinPullback_baseEquiv_symm M hA hAc, smithGysinPullback_baseEquiv_symm M hA hAc] at h
  exact congrArg _ (hbraid ((smithGysinAugEquiv M hA hAc 0).injective h))

include hA hAc in
/-- **The Smith–Gysin sequence, exactness at `Ȟ⁰(X, A)`** (Bredon, (10.6), p. 162):
`Ȟ⁰(X*, A* ∪ X^T) → Ȟ⁰(X, A) → Ȟ⁰(X^T, A^T)` is exact. -/
theorem exact_smithGysinPullback_restrict_zero
    (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M 1)) :
    Function.Exact (smithGysinPullback M (A := A) 0) (smithGysinRestrict M (A := A) 0) := by
  exact exact_of_linearEquiv (smithGysinBaseEquiv M hA 0).symm (smithGysinAugEquiv M hA hAc 0)
    (smithGysinFixedEquiv M hA hAc 0) (smithGysinPullback_baseEquiv_symm M hA hAc 0)
    (smithGysinRestrict_augEquiv M hA hAc 0)
    (exact_of_exact_prod (exact_tripleBraid₁ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M 0))

include hA hAc in
/-- **The Smith–Gysin sequence, exactness at `Ȟ⁰(X^T, A^T)`** (Bredon, (10.6), p. 162):
`Ȟ⁰(X, A) → Ȟ⁰(X^T, A^T) → Ȟ¹(X*, A* ∪ X^T)` is exact. -/
theorem exact_smithGysinRestrict_fixedConnecting_zero
    (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M 1)) :
    Function.Exact (smithGysinRestrict M (A := A) 0) (smithGysinFixedConnecting M hA hAc 0) := by
  exact exact_of_linearEquiv (smithGysinAugEquiv M hA hAc 0) (smithGysinFixedEquiv M hA hAc 0)
    (smithGysinBaseEquiv M hA 1).symm (smithGysinRestrict_augEquiv M hA hAc 0)
    (fun h => congrArg (fun z => (smithGysinBaseEquiv M hA 1).symm
      ((cohomologyInConnecting PUnit.{1} .rel _ M 0).hom z))
      ((smithGysinFixedEquiv M hA hAc 0).symm_apply_apply h))
    (exact_of_exact_prod_coprod (exact_tripleBraid₂
      (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M 0))

include hA hAc in
/-- **The Smith–Gysin sequence, exactness at `Ȟ¹(X*, A* ∪ X^T)`** (Bredon, (10.6), p. 162):
`Ȟ⁰(X^T, A^T) → Ȟ¹(X*, A* ∪ X^T) → Ȟ¹(X, A)` is exact. -/
theorem exact_smithGysinFixedConnecting_pullback_zero
    (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M 1)) :
    Function.Exact (smithGysinFixedConnecting M hA hAc 0) (smithGysinPullback M (A := A) 1) := by
  exact exact_of_linearEquiv (smithGysinFixedEquiv M hA hAc 0) (smithGysinBaseEquiv M hA 1).symm
    (smithGysinAugEquiv M hA hAc 1)
    (fun h => congrArg (fun z => (smithGysinBaseEquiv M hA 1).symm
      ((cohomologyInConnecting PUnit.{1} .rel _ M 0).hom z))
      ((smithGysinFixedEquiv M hA hAc 0).symm_apply_apply h))
    (smithGysinPullback_baseEquiv_symm M hA hAc 1)
    (exact_of_exact_coprod (exact_tripleBraid₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M 0))

end LowDegree

end TopComb.Cech
