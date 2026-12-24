module

public import TopComb.Cech.QuaternionThomSemifree
public import TopComb.Cech.SmithGysin

/-!
# The Smith–Gysin sequence with a Thom class of even degree

Let `G` be a compact group acting on a paracompact Hausdorff space `X`, `A ⊆ X` closed and
invariant, and `m ≥ 0`. The braid of the triple `(M_π, X' ∪ M_A, F ∪ M_A)` relative to `M_A`, with
`M_π` the mapping cylinder of the orbit map and `X' = X ∪ F`, gives for every family of isomorphisms
`Ȟⁱ⁺ᵐ⁺¹(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^G)` the exact sequence

`⋯ → Ȟⁱ⁺ᵐ(X*, A* ∪ X^G) → Ȟⁱ⁺ᵐ(X, A) → Ȟⁱ(X*, A* ∪ X^G) ⊕ Ȟⁱ⁺ᵐ(X^G, A^G) →`
`Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G) → ⋯`

with the maps `π^*`, `(∂, restriction)` and `(a, h) ↦ μ^* a − δ h`. In the degrees `n` with
`Ȟⁿ⁺¹(M_π, X' ∪ M_A) = 0` the first summand is absent. For `m = 1` this is the Smith–Gysin sequence
(10.6) of Bredon, *Introduction to Compact Transformation Groups* (p. 162), proved in
`Cech/SmithGysin.lean`; `m = 3` is the sequence of Exercise III.12 (p. 169). The isomorphisms and
the vanishing are supplied by `Cech.EvenThom.semifreeThomIso` and
`Cech.EvenThom.subsingleton_cohomology_semifree`.

* `Cech.EvenThom.smithGysinPullback`, `Cech.EvenThom.smithGysinRestrict`,
  `Cech.EvenThom.smithGysinBoundary`, `Cech.EvenThom.smithGysinEuler`,
  `Cech.EvenThom.smithGysinFixedConnecting`: the maps of the sequence.
* `Cech.EvenThom.exact_smithGysin₁`, `₂`, `₃`: its exactness;
  `Cech.EvenThom.injective_smithGysinPullback_zero`,
  `Cech.EvenThom.exact_smithGysinPullback_restrict`,
  `Cech.EvenThom.exact_smithGysinRestrict_fixedConnecting` and
  `Cech.EvenThom.exact_smithGysinFixedConnecting_pullback`: the degrees `< m`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech.EvenThom

section Replacements

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)
  (n : ℕ)

omit [ContinuousSMul G X] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem bijective_cohomologyMap_proj_of_eq {K : Set (orbitRel.Quotient G X)}
    {T : Set (OrbitCyl G X)} (hT : proj (orbitMk G X) ⁻¹' K = T) :
    Function.Bijective (cohomologyMap .rel M n (proj (orbitMk G X)).continuous
      (punit_equivariant _) hT.ge).hom := by
  subst hT
  exact bijective_cohomologyMap_proj (orbitMk G X) M n K

/-- **`Ȟⁿ(X*, A* ∪ X^G) ≅ Ȟⁿ(M_π, F ∪ M_A)`** (Bredon, p. 160, "we may replace the pair `(M_π, F)`
by `(X*, X^G)`"), by the projection `M_π → X*`. -/
def smithGysinBaseEquiv :
    cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M n ≃ₗ[R]
      cohomology PUnit.{1} (OrbitCyl G X)
        (orbitCylFixed G X ∪ orbitCylOver G X A) M n :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_proj_of_eq M n
    (orbitCylFixed_union_eq_preimage hA))

omit [ContinuousSMul G X] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem smithGysinBaseEquiv_apply
    (a : cohomology PUnit.{1} (orbitRel.Quotient G X)
      (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M n) :
    smithGysinBaseEquiv M hA n a = (cohomologyMap .rel M n (proj (orbitMk G X)).continuous
      (punit_equivariant _) (orbitCylFixed_union_eq_preimage hA).ge).hom a :=
  rfl

include hA hAc in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem bijective_smithGysinAug :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n
      (incl (orbitMk G X)).continuous (fun _ _ => rfl) (subset_univ A)
      (orbitCylOver_subset_orbitCylFixed_union.trans orbitCylFixed_union_subset_orbitCylAug_union)
      univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyInMap_orbitCylAug M n hA hAc rfl rfl _ _ _)

/-- **`Ȟⁿ_{M_π}(X' ∪ M_A, M_A) ≅ Ȟⁿ(X, A)`** (Bredon, p. 160, "we may replace the pair
`(X', F)` by `(X, X^G)`", relative to `A`), by the inclusion of the face `X`. -/
def smithGysinAugEquiv :
    cohomologyIn PUnit.{1} (OrbitCyl G X)
        ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
          orbitCylFixed_union_subset_orbitCylAug_union) M n ≃ₗ[R]
      cohomology PUnit.{1} X A M n :=
  (LinearEquiv.ofBijective _ (bijective_smithGysinAug M hA hAc n)).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n A)).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem cohomologyToIn_smithGysinAugEquiv
    (y : cohomologyIn PUnit.{1} (OrbitCyl G X)
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ A) M n).hom (smithGysinAugEquiv M hA hAc n y) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n
        (incl (orbitMk G X)).continuous (fun _ _ => rfl) (subset_univ A)
        (orbitCylOver_subset_orbitCylFixed_union.trans
          orbitCylFixed_union_subset_orbitCylAug_union)
        univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)).hom
        y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n A)) _

include hA hAc in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem bijective_smithGysinFixed :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_incl_fixedPoints
      (fun _ _ => rfl) (subset_univ _) orbitCylOver_subset_orbitCylFixed_union
      univ_subset_incl_preimage_orbitCylFixed_union (subset_incl_preimage_orbitCylOver' hA)).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyInMap_orbitCylFixed M n hA hAc rfl rfl _ _ _ _)

/-- **`Ȟⁿ_{M_π}(F ∪ M_A, M_A) ≅ Ȟⁿ(X^G, A^G)`** (Bredon, p. 160, "we may replace … the absolute
groups of … `F` by those of … `X^G`", relative to `A`), by the inclusion `X^G → M_π`. -/
def smithGysinFixedEquiv :
    cohomologyIn PUnit.{1} (OrbitCyl G X) (orbitCylOver_subset_orbitCylFixed_union (A := A))
        M n ≃ₗ[R]
      cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M n :=
  (LinearEquiv.ofBijective _ (bijective_smithGysinFixed M hA hAc n)).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem cohomologyToIn_smithGysinFixedEquiv
    (y : cohomologyIn PUnit.{1} (OrbitCyl G X)
      (orbitCylOver_subset_orbitCylFixed_union (A := A)) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom (smithGysinFixedEquiv M hA hAc n y) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_incl_fixedPoints
        (fun _ _ => rfl) (subset_univ _) orbitCylOver_subset_orbitCylFixed_union
        univ_subset_incl_preimage_orbitCylFixed_union (subset_incl_preimage_orbitCylOver' hA)).hom
        y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)) _

end Replacements

section Sequence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)
  {m : ℕ} (ψ : ∀ i : ℕ, cohomology PUnit.{1} (OrbitCyl G X)
    (orbitCylAug G X ∪ orbitCylOver G X A) M (i + m + 1) ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i)

/-- **The map `π^* : Ȟⁿ(X*, A* ∪ X^G) → Ȟⁿ(X, A)`** of the Smith–Gysin sequence (the map `q^*` of
Bredon, p. 162). -/
def smithGysinPullback (n : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M n →ₗ[R]
      cohomology PUnit.{1} X A M n :=
  (cohomologyMap .rel M n (orbitMk G X).continuous (punit_equivariant _)
    subset_orbitMk_preimage_union).hom

/-- **The restriction `Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G)`** of the Smith–Gysin sequence. -/
def smithGysinRestrict (n : ℕ) :
    cohomology PUnit.{1} X A M n →ₗ[R]
      cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M n :=
  (cohomologyMap .rel M n continuous_subtype_val (punit_equivariant _)
    (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _)).hom

/-- **The map `Ȟⁱ⁺ᵐ(X, A) → Ȟⁱ(X*, A* ∪ X^G)`** of the Smith–Gysin sequence (Bredon, p. 161): the
connecting map of the triple `(M_π, X' ∪ M_A, M_A)` followed by the isomorphism of
Lemma III.10.4. -/
def smithGysinBoundary (i : ℕ) :
    cohomology PUnit.{1} X A M (i + m) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i :=
  (ψ i).hom.hom ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
      orbitCylFixed_union_subset_orbitCylAug_union) M (i + m)).hom ∘ₗ
    (smithGysinAugEquiv M hA hAc (i + m)).symm.toLinearMap

/-- **The map `μ^* : Ȟⁱ(X*, A* ∪ X^G) → Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G)`** of the Smith–Gysin sequence
(Bredon, pp. 161–162): the inverse of the isomorphism of Lemma III.10.4, the restriction
`Ȟⁱ⁺ᵐ⁺¹(M_π, X' ∪ M_A) → Ȟⁱ⁺ᵐ⁺¹(M_π, F ∪ M_A)` and `Ȟⁱ⁺ᵐ⁺¹(M_π, F ∪ M_A) ≅ Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G)`. -/
def smithGysinEuler (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M (i + m + 1) :=
  (smithGysinBaseEquiv M hA (i + m + 1)).symm.toLinearMap ∘ₗ
    (restrictMap M (i + m + 1) (orbitCylFixed_union_subset_orbitCylAug_union (A := A))).hom ∘ₗ
    (ψ i).inv.hom

/-- **The map `δ : Ȟⁿ(X^G, A^G) → Ȟⁿ⁺¹(X*, A* ∪ X^G)`** of the Smith–Gysin sequence (Bredon,
p. 161): the connecting map of the triple `(M_π, F ∪ M_A, M_A)` after the replacements. -/
def smithGysinFixedConnecting (n : ℕ) :
    cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M n →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M (n + 1) :=
  (smithGysinBaseEquiv M hA (n + 1)).symm.toLinearMap ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel (orbitCylOver_subset_orbitCylFixed_union (A := A)) M
      n).hom ∘ₗ
    (smithGysinFixedEquiv M hA hAc n).symm.toLinearMap

/-- **The second map of the Smith–Gysin sequence**,
`Ȟⁱ⁺ᵐ(X, A) → Ȟⁱ(X*, A* ∪ X^G) × Ȟⁱ⁺ᵐ(X^G, A^G)`. -/
def smithGysinMap₂ (i : ℕ) :
    cohomology PUnit.{1} X A M (i + m) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient G X)
          (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i ×
        cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M (i + m) :=
  (smithGysinBoundary M hA hAc ψ i).prod (smithGysinRestrict M (A := A) (i + m))

/-- **The third map of the Smith–Gysin sequence**,
`Ȟⁱ(X*, A* ∪ X^G) × Ȟⁱ⁺ᵐ(X^G, A^G) → Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G)`, `(a, h) ↦ μ^* a − δ h`. -/
def smithGysinMap₃ (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient G X)
          (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i ×
        cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M (i + m) →ₗ[R]
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M (i + m + 1) :=
  (smithGysinEuler M hA ψ i).coprod (-smithGysinFixedConnecting M hA hAc (i + m))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`π^*` in the braid** (Bredon, p. 162, `q^* = j^* π₁^*`): under the replacements, the first
map of the braid of `(M_π, X' ∪ M_A, F ∪ M_A)` relative to `M_A` is `π^*`. -/
theorem smithGysinPullback_baseEquiv_symm (n : ℕ)
    (b : cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylFixed G X ∪ orbitCylOver G X A) M n) :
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
      (incl (orbitMk G X)).continuous (fun _ _ => rfl) (hBA := subset_univ A)
      (hBA' := (orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union)
      univ_subset_incl_preimage_orbitCylAug_union (subset_incl_preimage_orbitCylOver hA)))
    ((cohomologyMapOfSubset PUnit.{1} .rel (orbitCylOver_subset_orbitCylFixed_union (A := A)) M
      n).hom (smithGysinBaseEquiv M hA n a))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [← e, smithGysinBaseEquiv_apply]
  congr 1
  exact ((cohomologyMap_restrictMap_apply M n (incl (orbitMk G X)).continuous
      (orbitCylOver_subset_orbitCylFixed_union (A := A)) (subset_incl_preimage_orbitCylOver hA)
      (show A ⊆ incl (orbitMk G X) ⁻¹' (orbitCylFixed G X ∪ orbitCylOver G X A) from
        fun x hx => Or.inr ((incl_mem_orbitCylOver hA).2 hx)) _).trans
    (cohomologyMap_cohomologyMap_apply M n (incl (orbitMk G X)).continuous
      (proj (orbitMk G X)).continuous (orbitMk G X).continuous
      (fun x => congrFun proj_comp_incl_orbitMk x) _ _ subset_orbitMk_preimage_union a)).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The restriction to the fixed set in the braid**: under the replacements, the restriction
`Ȟⁿ_{M_π}(X' ∪ M_A, M_A) → Ȟⁿ_{M_π}(F ∪ M_A, M_A)` is the restriction `Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G)`. -/
theorem smithGysinRestrict_augEquiv (n : ℕ)
    (y : cohomologyIn PUnit.{1} (OrbitCyl G X)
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
        (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _)))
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

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem smithGysinMap₂_augEquiv (i : ℕ)
    (y : cohomologyIn PUnit.{1} (OrbitCyl G X)
      ((orbitCylOver_subset_orbitCylFixed_union (A := A)).trans
        orbitCylFixed_union_subset_orbitCylAug_union) M (i + m)) :
    smithGysinMap₂ M hA hAc ψ i (smithGysinAugEquiv M hA hAc (i + m) y) =
      ((ψ i).toLinearEquiv.prodCongr
        (smithGysinFixedEquiv M hA hAc (i + m)))
        (tripleBraidMap₂ (orbitCylOver_subset_orbitCylFixed_union (A := A))
          orbitCylFixed_union_subset_orbitCylAug_union M (i + m) y) := by
  refine Prod.ext ?_ (smithGysinRestrict_augEquiv M hA hAc (i + m) y)
  change (ψ i).hom.hom
      ((cohomologyInConnecting PUnit.{1} .rel _ M (i + m)).hom
        ((smithGysinAugEquiv M hA hAc (i + m)).symm (smithGysinAugEquiv M hA hAc (i + m) y))) =
    (ψ i).hom.hom
      ((cohomologyInConnecting PUnit.{1} .rel _ M (i + m)).hom y)
  rw [LinearEquiv.symm_apply_apply]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem smithGysinMap₃_prodCongr (i : ℕ)
    (p : cohomology PUnit.{1} (OrbitCyl G X)
        (orbitCylAug G X ∪ orbitCylOver G X A) M (i + m + 1) ×
      cohomologyIn PUnit.{1} (OrbitCyl G X)
        (orbitCylOver_subset_orbitCylFixed_union (A := A)) M (i + m)) :
    smithGysinMap₃ M hA hAc ψ i
        (((ψ i).toLinearEquiv.prodCongr
          (smithGysinFixedEquiv M hA hAc (i + m))) p) =
      (smithGysinBaseEquiv M hA (i + m + 1)).symm
        (tripleBraidMap₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
          orbitCylFixed_union_subset_orbitCylAug_union M (i + m) p) := by
  obtain ⟨p, h⟩ := p
  change (smithGysinBaseEquiv M hA (i + m + 1)).symm
      ((restrictMap M (i + m + 1) orbitCylFixed_union_subset_orbitCylAug_union).hom
        ((ψ i).inv.hom
          ((ψ i).hom.hom p))) +
      -(smithGysinBaseEquiv M hA (i + m + 1)).symm
        ((cohomologyInConnecting PUnit.{1} .rel _ M (i + m)).hom
          ((smithGysinFixedEquiv M hA hAc (i + m)).symm
            (smithGysinFixedEquiv M hA hAc (i + m) h))) =
    (smithGysinBaseEquiv M hA (i + m + 1)).symm
      ((cohomologyMapOfSubset PUnit.{1} .rel orbitCylFixed_union_subset_orbitCylAug_union M
        (i + m + 1)).hom p + -(cohomologyInConnecting PUnit.{1} .rel _ M (i + m)).hom h)
  rw [LinearEquiv.symm_apply_apply, map_add, map_neg]
  congr 2
  exact congrArg (fun z => (restrictMap M (i + m + 1) _).hom z)
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ψ i).hom_inv_id) p)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ⁺ᵐ(X, A)`** (Bredon, (10.6), p. 162):
`Ȟⁱ⁺ᵐ(X*, A* ∪ X^G) → Ȟⁱ⁺ᵐ(X, A) → Ȟⁱ(X*, A* ∪ X^G) × Ȟⁱ⁺ᵐ(X^G, A^G)` is exact. -/
theorem exact_smithGysin₁ (i : ℕ) :
    Function.Exact (smithGysinPullback M (G := G) (A := A) (i + m)) (smithGysinMap₂ M hA hAc ψ i) :=
  exact_of_linearEquiv (smithGysinBaseEquiv M hA (i + m)).symm (smithGysinAugEquiv M hA hAc (i + m))
    ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + m)))
    (smithGysinPullback_baseEquiv_symm M hA hAc (i + m))
    (smithGysinMap₂_augEquiv M hA hAc ψ i)
    (exact_tripleBraid₁ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + m))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ(X*, A* ∪ X^G) × Ȟⁱ⁺ᵐ(X^G, A^G)`** (Bredon,
(10.6), p. 162). -/
theorem exact_smithGysin₂ (i : ℕ) :
    Function.Exact (smithGysinMap₂ M hA hAc ψ i) (smithGysinMap₃ M hA hAc ψ i) :=
  exact_of_linearEquiv (smithGysinAugEquiv M hA hAc (i + m))
    ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + m))) (smithGysinBaseEquiv M hA (i + m + 1)).symm
    (smithGysinMap₂_augEquiv M hA hAc ψ i)
    (smithGysinMap₃_prodCongr M hA hAc ψ i)
    (exact_tripleBraid₂ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + m))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The Smith–Gysin sequence, exactness at `Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G)`** (Bredon, (10.6), p. 162):
`Ȟⁱ(X*, A* ∪ X^G) × Ȟⁱ⁺ᵐ(X^G, A^G) → Ȟⁱ⁺ᵐ⁺¹(X*, A* ∪ X^G) → Ȟⁱ⁺ᵐ⁺¹(X, A)` is exact. -/
theorem exact_smithGysin₃ (i : ℕ) :
    Function.Exact (smithGysinMap₃ M hA hAc ψ i)
      (smithGysinPullback M (G := G) (A := A) (i + m + 1)) :=
  exact_of_linearEquiv ((ψ i).toLinearEquiv.prodCongr
      (smithGysinFixedEquiv M hA hAc (i + m))) (smithGysinBaseEquiv M hA (i + m + 1)).symm
    (smithGysinAugEquiv M hA hAc (i + m + 1))
    (smithGysinMap₃_prodCongr M hA hAc ψ i)
    (smithGysinPullback_baseEquiv_symm M hA hAc (i + m + 1))
    (exact_tripleBraid₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M (i + m))

end Sequence

section LowDegree

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)

include hA hAc in
/-- **The Smith–Gysin sequence starts with `0`** (Bredon, (10.6), p. 162):
`π^* : Ȟ⁰(X*, A* ∪ X^G) → Ȟ⁰(X, A)` is injective. -/
theorem injective_smithGysinPullback_zero
    (hS₀ : Subsingleton (cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M 0)) :
    Function.Injective (smithGysinPullback M (G := G) (A := A) 0) := by
  have hbraid : Function.Injective (tripleBraidMap₁ (orbitCylOver_subset_orbitCylFixed_union
      (G := G) (A := A)) orbitCylFixed_union_subset_orbitCylAug_union M 0).hom := by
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
/-- **The Smith–Gysin sequence, exactness at `Ȟⁿ(X, A)`** (Bredon, (10.6), p. 162):
`Ȟⁿ(X*, A* ∪ X^G) → Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G)` is exact. -/
theorem exact_smithGysinPullback_restrict
    (n : ℕ) (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M (n + 1))) :
    Function.Exact (smithGysinPullback M (G := G) (A := A) n)
      (smithGysinRestrict M (G := G) (A := A) n) := by
  exact exact_of_linearEquiv (smithGysinBaseEquiv M hA n).symm (smithGysinAugEquiv M hA hAc n)
    (smithGysinFixedEquiv M hA hAc n) (smithGysinPullback_baseEquiv_symm M hA hAc n)
    (smithGysinRestrict_augEquiv M hA hAc n)
    (exact_of_exact_prod (exact_tripleBraid₁ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M n))

include hA hAc in
/-- **The Smith–Gysin sequence, exactness at `Ȟⁿ(X^G, A^G)`** (Bredon, (10.6), p. 162):
`Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G) → Ȟⁿ⁺¹(X*, A* ∪ X^G)` is exact. -/
theorem exact_smithGysinRestrict_fixedConnecting
    (n : ℕ) (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M (n + 1))) :
    Function.Exact (smithGysinRestrict M (A := A) n) (smithGysinFixedConnecting M hA hAc n) := by
  exact exact_of_linearEquiv (smithGysinAugEquiv M hA hAc n) (smithGysinFixedEquiv M hA hAc n)
    (smithGysinBaseEquiv M hA (n + 1)).symm (smithGysinRestrict_augEquiv M hA hAc n)
    (fun h => congrArg (fun z => (smithGysinBaseEquiv M hA (n + 1)).symm
      ((cohomologyInConnecting PUnit.{1} .rel _ M n).hom z))
      ((smithGysinFixedEquiv M hA hAc n).symm_apply_apply h))
    (exact_of_exact_prod_coprod (exact_tripleBraid₂
      (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M n))

include hA hAc in
/-- **The Smith–Gysin sequence, exactness at `Ȟⁿ⁺¹(X*, A* ∪ X^G)`** (Bredon, (10.6), p. 162):
`Ȟⁿ(X^G, A^G) → Ȟⁿ⁺¹(X*, A* ∪ X^G) → Ȟⁿ⁺¹(X, A)` is exact. -/
theorem exact_smithGysinFixedConnecting_pullback
    (n : ℕ) (hS₁ : Subsingleton (cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M (n + 1))) :
    Function.Exact (smithGysinFixedConnecting M hA hAc n)
      (smithGysinPullback M (G := G) (A := A) (n + 1)) := by
  exact exact_of_linearEquiv (smithGysinFixedEquiv M hA hAc n)
    (smithGysinBaseEquiv M hA (n + 1)).symm (smithGysinAugEquiv M hA hAc (n + 1))
    (fun h => congrArg (fun z => (smithGysinBaseEquiv M hA (n + 1)).symm
      ((cohomologyInConnecting PUnit.{1} .rel _ M n).hom z))
      ((smithGysinFixedEquiv M hA hAc n).symm_apply_apply h))
    (smithGysinPullback_baseEquiv_symm M hA hAc (n + 1))
    (exact_of_exact_coprod (exact_tripleBraid₃ (orbitCylOver_subset_orbitCylFixed_union (A := A))
      orbitCylFixed_union_subset_orbitCylAug_union M n))

end LowDegree

end TopComb.Cech.EvenThom
