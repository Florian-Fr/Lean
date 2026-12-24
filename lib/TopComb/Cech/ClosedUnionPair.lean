module

public import TopComb.Cech.CupUnion
public import TopComb.Cech.DiskRotation

/-!
# The sequence of a closed subspace added to a pair

Let `T` be a paracompact Hausdorff space, `A ⊆ T` closed, `i : Z → T` a closed embedding,
`B = A ∪ i(Z)` and `D = i⁻¹(A)`. By excision `Ȟⁿ_T(B, A; M) ≅ Ȟⁿ(Z, D; M)`, so the exact sequence of
the triple `(T, B, A)` takes the form

`⋯ → Ȟⁿ(T, B; M) → Ȟⁿ(T, A; M) --i^*--> Ȟⁿ(Z, D; M) --δ--> Ȟⁿ⁺¹(T, B; M) → ⋯`,

and `δ` is linear over the cohomology of `T` up to sign (Bredon, *Introduction to Compact
Transformation Groups*, p. 162 and p. 371).

* `Cech.closedUnionConnecting`: the connecting map `δ`.
* `Cech.exact_closedUnion₁`, `Cech.exact_closedUnion₂`, `Cech.exact_closedUnion₃`: exactness.
* `Cech.closedUnionConnecting_cup`: `δ(i^*u ∪ y) = (−1)ᵖ u ∪ δy` for `u` of degree `p`.
* `Cech.closedUnionConnecting_cup'`: `δ(y ∪ i^*u) = δy ∪ u`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

variable {T Z : Type u} [TopologicalSpace T] [TopologicalSpace Z] [ParacompactSpace T] [T2Space T]
  {i : Z → T} (hi : IsClosedEmbedding i) {A B : Set T} {D : Set Z} (hA : IsClosed A)
  (hB : A ∪ range i = B) (hD : i ⁻¹' A = D) {R : Type v} [CommRing R]

include hB in
omit [TopologicalSpace T] [TopologicalSpace Z] [ParacompactSpace T] [T2Space T] in
theorem subset_of_union_eq : A ⊆ B := hB ▸ subset_union_left

include hB in
omit [TopologicalSpace T] [TopologicalSpace Z] [ParacompactSpace T] [T2Space T] in
theorem mapsTo_of_union_eq : (univ : Set Z) ⊆ i ⁻¹' B :=
  fun z _ => hB ▸ Or.inr (mem_range_self z)

variable (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Excision**: `Ȟⁿ_T(A ∪ i(Z), A; M) ≅ Ȟⁿ(Z, i⁻¹(A); M)`. -/
def closedUnionEquiv : cohomologyIn PUnit.{1} T (subset_of_union_eq hB) M n ≃ₗ[R]
    cohomology PUnit.{1} Z D M n :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n hi hA
    (subset_of_union_eq hB) (hB ▸ subset_union_right) (by rw [← hB, union_comm]) hD)).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n D)).symm

theorem cohomologyToIn_closedUnionEquiv (z : cohomologyIn PUnit.{1} T (subset_of_union_eq hB) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ D) M n).hom (closedUnionEquiv hi hA hB hD M n z) =
      (cohomologyInMap .rel M n hi.continuous (punit_equivariant _) (subset_univ D)
        (subset_of_union_eq hB) (mapsTo_of_union_eq hB) hD.ge).hom z :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n D)) _

/-- The excision isomorphism on the classes of `Ȟⁿ(T, A; M)` is the restriction to `Z`. -/
theorem closedUnionEquiv_cohomologyToIn (x : cohomology PUnit.{1} T A M n) :
    closedUnionEquiv hi hA hB hD M n
        ((cohomologyToIn PUnit.{1} .rel (subset_of_union_eq hB) M n).hom x) =
      (cohomologyMap .rel M n hi.continuous (punit_equivariant _) hD.ge).hom x := by
  apply (bijective_cohomologyToIn_univ M n D).1
  rw [cohomologyToIn_closedUnionEquiv]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn
    (k := .rel) (M := M) (n := n) hi.continuous (punit_equivariant _) (hBA := subset_univ D)
    (hBA' := subset_of_union_eq hB) (mapsTo_of_union_eq hB) hD.ge)) x).symm

/-- **The connecting map** `δ : Ȟⁿ(Z, D; M) → Ȟⁿ⁺¹(T, B; M)`, `B = A ∪ i(Z)`, `D = i⁻¹(A)`: that of
the triple `(T, B, A)`, up to excision. -/
def closedUnionConnecting : cohomology PUnit.{1} Z D M n →ₗ[R] cohomology PUnit.{1} T B M (n + 1) :=
  (cohomologyInConnecting PUnit.{1} .rel (subset_of_union_eq hB) M n).hom ∘ₗ
    (closedUnionEquiv hi hA hB hD M n).symm.toLinearMap

theorem closedUnionConnecting_closedUnionEquiv
    (z : cohomologyIn PUnit.{1} T (subset_of_union_eq hB) M n) :
    closedUnionConnecting hi hA hB hD M n (closedUnionEquiv hi hA hB hD M n z) =
      (cohomologyInConnecting PUnit.{1} .rel (subset_of_union_eq hB) M n).hom z :=
  congrArg _ (LinearEquiv.symm_apply_apply _ z)

include hi hA in
/-- **Exactness at** `Ȟⁿ(T, A; M)`. -/
theorem exact_closedUnion₁ : Function.Exact (cohomologyMapOfSubset PUnit.{1} .rel
      (subset_of_union_eq hB) M n).hom
    (cohomologyMap .rel M n hi.continuous (punit_equivariant _) hD.ge).hom := by
  have h := exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel (subset_of_union_eq hB) M n
  intro x
  rw [← closedUnionEquiv_cohomologyToIn hi hA hB hD, LinearEquiv.map_eq_zero_iff]
  exact h x

/-- **Exactness at** `Ȟⁿ(Z, D; M)`. -/
theorem exact_closedUnion₂ : Function.Exact
    (cohomologyMap .rel M n hi.continuous (punit_equivariant _) hD.ge).hom
    (closedUnionConnecting hi hA hB hD M n) := by
  have h := exact_cohomologyToIn_connecting PUnit.{1} .rel (subset_of_union_eq hB) M n
  intro y
  obtain ⟨z, rfl⟩ := (closedUnionEquiv hi hA hB hD M n).surjective y
  rw [closedUnionConnecting_closedUnionEquiv, h z]
  exact exists_congr fun x => by
    rw [← closedUnionEquiv_cohomologyToIn hi hA hB hD, (closedUnionEquiv hi hA hB hD M
        n).injective.eq_iff]

/-- **Exactness at** `Ȟⁿ⁺¹(T, B; M)`. -/
theorem exact_closedUnion₃ : Function.Exact (closedUnionConnecting hi hA hB hD M n)
    (cohomologyMapOfSubset PUnit.{1} .rel (subset_of_union_eq hB) M (n + 1)).hom := by
  have h := exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (subset_of_union_eq hB) M n
  intro y
  rw [h y]
  refine ⟨fun ⟨z, hz⟩ => ⟨closedUnionEquiv hi hA hB hD M n z, ?_⟩,
    fun ⟨z, hz⟩ => ⟨(closedUnionEquiv hi hA hB hD M n).symm z, hz⟩⟩
  rw [closedUnionConnecting_closedUnionEquiv, hz]

section Cup

variable {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {S : Set T} {S' : Set Z}
  (hS : S' ⊆ i ⁻¹' S) {p q n : ℕ}

/-- **The connecting map is linear up to sign**: `δ(i^*u ∪ y) = (−1)ᵖ u ∪ δy` for `u ∈ Ȟᵖ(T, S; M₁)`
and `y ∈ Ȟ^q(Z, D; M₂)`; `S = ∅` is the case of interest (Bredon, *Introduction to Compact
Transformation Groups*, p. 162). -/
theorem closedUnionConnecting_cup (hD' : D ⊆ S' ∪ D) (hB' : B ⊆ S ∪ B) (h : p + q = n)
    (h' : p + (q + 1) = n + 1) (u : cohomology PUnit.{1} T S M₁ p)
    (y : cohomology PUnit.{1} Z D M₂ q) :
    closedUnionConnecting hi hA hB hD M₃ n (cup μ hD' h
        ((cohomologyMap .rel M₁ p hi.continuous (punit_equivariant _) hS).hom u) y) =
      (-1 : R) ^ p • cup μ hB' h' u (closedUnionConnecting hi hA hB hD M₂ q y) := by
  obtain ⟨z, rfl⟩ := (closedUnionEquiv hi hA hB hD M₂ q).surjective y
  have hAB := subset_of_union_eq hB
  have key : cup μ hD' h ((cohomologyMap .rel M₁ p hi.continuous (punit_equivariant _) hS).hom u)
      (closedUnionEquiv hi hA hB hD M₂ q z) = closedUnionEquiv hi hA hB hD M₃ n
        (cupInLeft μ (subset_union_right : A ⊆ S ∪ A) hAB hAB subset_rfl h u z) := by
    apply (bijective_cohomologyToIn_univ M₃ n D).1
    rw [cohomologyToIn_closedUnionEquiv, cohomologyInMap_cupInLeft μ hi.continuous
        (punit_equivariant _)
      _ hD' hAB hAB subset_rfl (subset_univ D) (subset_univ D) subset_rfl hS
      (mapsTo_of_union_eq hB) hD.ge (mapsTo_of_union_eq hB) hD.ge h,
      cohomologyToIn_cup' μ hD' (subset_univ D) (subset_univ D) subset_rfl h,
      cohomologyToIn_closedUnionEquiv]
  rw [key, closedUnionConnecting_closedUnionEquiv, closedUnionConnecting_closedUnionEquiv,
    cohomologyInConnecting_cupInLeft μ _ hAB hAB subset_rfl h h']
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- **The connecting map is linear**: `δ(y ∪ i^*u) = δy ∪ u` for `y ∈ Ȟᵖ(Z, D; M₁)` and
`u ∈ Ȟ^q(T, S; M₂)`; `S = ∅` is the case of interest. -/
theorem closedUnionConnecting_cup' (hD' : D ⊆ D ∪ S') (hB' : B ⊆ B ∪ S) (h : p + q = n)
    (h' : p + 1 + q = n + 1) (y : cohomology PUnit.{1} Z D M₁ p)
    (u : cohomology PUnit.{1} T S M₂ q) :
    closedUnionConnecting hi hA hB hD M₃ n (cup μ hD' h y
        ((cohomologyMap .rel M₂ q hi.continuous (punit_equivariant _) hS).hom u)) =
      cup μ hB' h' (closedUnionConnecting hi hA hB hD M₁ p y) u := by
  obtain ⟨z, rfl⟩ := (closedUnionEquiv hi hA hB hD M₁ p).surjective y
  have hAB := subset_of_union_eq hB
  have key : cup μ hD' h (closedUnionEquiv hi hA hB hD M₁ p z)
      ((cohomologyMap .rel M₂ q hi.continuous (punit_equivariant _) hS).hom u) =
        closedUnionEquiv hi hA hB hD M₃ n
          (cupIn μ (subset_union_left : A ⊆ A ∪ S) hAB hAB subset_rfl h z u) := by
    apply (bijective_cohomologyToIn_univ M₃ n D).1
    rw [cohomologyToIn_closedUnionEquiv, cohomologyInMap_cupIn μ hi.continuous (punit_equivariant _)
      _ hD' hAB hAB subset_rfl (subset_univ D) (subset_univ D) subset_rfl
      (mapsTo_of_union_eq hB) hD.ge hS (mapsTo_of_union_eq hB) hD.ge h,
      cohomologyToIn_cup μ hD' (subset_univ D) (subset_univ D) subset_rfl h,
      cohomologyToIn_closedUnionEquiv]
  rw [key, closedUnionConnecting_closedUnionEquiv, closedUnionConnecting_closedUnionEquiv,
    cohomologyInConnecting_cupIn μ _ hAB hAB subset_rfl h h']

end Cup

end TopComb.Cech
