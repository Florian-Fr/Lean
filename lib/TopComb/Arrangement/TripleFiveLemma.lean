module

public import TopComb.Cech.FixedSetHomologous
public import TopComb.Cech.OrientationCovering
public import TopComb.Cech.TripleExcision
public import TopComb.Cech.OrientationSubspace
public import Mathlib.Algebra.FiveLemma

/-!
# The five lemma for the Čech cohomology of triples

For a map `f : X → Y` with `f(A) ⊆ A'` and `f(B) ⊆ B'`, where `B ⊆ A ⊆ X` and `B' ⊆ A' ⊆ Y`, the
exact sequences of `X, A, B` and of `Y, A', B'` give:

* `TopComb.Cech.bijective_cohomologyInMap_of_bijective`: if `f` induces bijections
  `Ȟⁿ(Y, A') → Ȟⁿ(X, A)` and `Ȟⁿ(Y, B') → Ȟⁿ(X, B)` in all degrees, it induces bijections
  `Ȟⁿ_Y(A', B') → Ȟⁿ_X(A, B)`;
* `TopComb.Cech.bijective_cohomologyMap_of_bijective_in`: bijections for the groups of `B`, `B'`
  and of `(A, B)`, `(A', B')` give bijections for the groups of `A`, `A'`.

Further, for an open embedding `j` of a space `W` into a compact Hausdorff space `Z`, the group
`Ȟⁿ(Z, Z ∖ j(W))` is the cohomology with compact supports of `W`
(`TopComb.Cech.openEmbeddingEquiv`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint unitInterval

namespace TopComb.Cech

universe u v

section FiveLemma

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {f : X → Y} (hf : Continuous f) {A B : Set X} {A' B' : Set Y}
  (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')

/-- **The five lemma for the relative groups of a triple**: a map that induces bijections of the
groups of `(Y, A')`, `(X, A)` and of `(Y, B')`, `(X, B)` in all degrees induces bijections
`Ȟⁿ_Y(A', B') → Ȟⁿ_X(A, B)`. -/
theorem bijective_cohomologyInMap_of_bijective
    (h₁ : ∀ n, Function.Bijective
      (cohomologyMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _) hA).hom)
    (h₂ : ∀ n, Function.Bijective
      (cohomologyMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _) hB).hom) (n : ℕ) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _)
      hBA hBA' hA hB).hom := by
  have sq₁ := fun n => congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyMapOfSubset
    (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hf (punit_equivariant _) (hBA := hBA)
    (hBA' := hBA') hA hB)
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (cohomologyMapOfSubset PUnit.{1} .rel hBA' M n).hom
    (cohomologyToIn PUnit.{1} .rel hBA' M n).hom
    (cohomologyInConnecting PUnit.{1} .rel hBA' M n).hom
    (cohomologyMapOfSubset PUnit.{1} .rel hBA' M (n + 1)).hom
    (cohomologyMapOfSubset PUnit.{1} .rel hBA M n).hom
    (cohomologyToIn PUnit.{1} .rel hBA M n).hom
    (cohomologyInConnecting PUnit.{1} .rel hBA M n).hom
    (cohomologyMapOfSubset PUnit.{1} .rel hBA M (n + 1)).hom _ _ _ _ _ (sq₁ n)
    (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn hf (punit_equivariant _) hA hB))
    (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp_cohomologyInConnecting hf
      (punit_equivariant _) hA hB)) (sq₁ (n + 1))
    (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _)
    (exact_cohomologyToIn_connecting _ _ _ _ _)
    (exact_connecting_cohomologyMapOfSubset _ _ _ _ _)
    (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _)
    (exact_cohomologyToIn_connecting _ _ _ _ _)
    (exact_connecting_cohomologyMapOfSubset _ _ _ _ _) (h₁ n).2 (h₂ n) (h₁ (n + 1)) (h₂ (n + 1)).1

/-- **The five lemma for the larger pair of a triple**: a map that induces bijections of the groups
of `(Y, B')`, `(X, B)` and of the relative groups `Ȟⁿ_Y(A', B')`, `Ȟⁿ_X(A, B)` in all degrees
induces bijections `Ȟⁿ(Y, A') → Ȟⁿ(X, A)`. -/
theorem bijective_cohomologyMap_of_bijective_in
    (h₂ : ∀ n, Function.Bijective
      (cohomologyMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _) hB).hom)
    (h₃ : ∀ n, Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n hf
      (punit_equivariant _) hBA hBA' hA hB).hom) (n : ℕ) :
    Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _)
      hA).hom := by
  have sq₁ := fun n => congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyMapOfSubset
    (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hf (punit_equivariant _) (hBA := hBA)
    (hBA' := hBA') hA hB)
  have sq₂ := fun n => congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn
    (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hf (punit_equivariant _) (hBA := hBA)
    (hBA' := hBA') hA hB)
  cases n with
  | zero =>
    refine ⟨?_, fun y => ?_⟩
    · have := (h₂ 0).1.comp (injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel hBA' M)
      rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, ← sq₁ 0, ModuleCat.hom_comp,
        LinearMap.coe_comp] at this
      exact this.of_comp
    · obtain ⟨z, hz⟩ := (h₂ 0).2 ((cohomologyMapOfSubset PUnit.{1} .rel hBA M 0).hom y)
      have hz' : (cohomologyToIn PUnit.{1} .rel hBA' M 0).hom z = 0 := by
        refine (h₃ 0).1 ((LinearMap.congr_fun (sq₂ 0) z).symm.trans ?_)
        rw [map_zero]
        change (cohomologyToIn PUnit.{1} .rel hBA M 0).hom ((cohomologyMap .rel M 0 hf _ hB).hom z)
          = 0
        rw [hz]
        exact (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _).apply_apply_eq_zero y
      obtain ⟨x, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _ z).1 hz'
      exact ⟨x, injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel hBA M
        ((LinearMap.congr_fun (sq₁ 0) x).trans hz)⟩
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (cohomologyToIn PUnit.{1} .rel hBA' M n).hom
      (cohomologyInConnecting PUnit.{1} .rel hBA' M n).hom
      (cohomologyMapOfSubset PUnit.{1} .rel hBA' M (n + 1)).hom
      (cohomologyToIn PUnit.{1} .rel hBA' M (n + 1)).hom
      (cohomologyToIn PUnit.{1} .rel hBA M n).hom
      (cohomologyInConnecting PUnit.{1} .rel hBA M n).hom
      (cohomologyMapOfSubset PUnit.{1} .rel hBA M (n + 1)).hom
      (cohomologyToIn PUnit.{1} .rel hBA M (n + 1)).hom _ _ _ _ _ (sq₂ n)
      (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp_cohomologyInConnecting hf
        (punit_equivariant _) hA hB)) (sq₁ (n + 1)) (sq₂ (n + 1))
      (exact_cohomologyToIn_connecting _ _ _ _ _) (exact_connecting_cohomologyMapOfSubset _ _ _ _ _)
      (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _)
      (exact_cohomologyToIn_connecting _ _ _ _ _) (exact_connecting_cohomologyMapOfSubset _ _ _ _ _)
      (exact_cohomologyMapOfSubset_cohomologyToIn _ _ _ _ _) (h₂ n).2 (h₃ n) (h₂ (n + 1))
      (h₃ (n + 1)).1

/-- The groups of `(Y, B')`, `(X, B)` and the relative groups `Ȟⁿ_Y(Y, B')`, `Ȟⁿ_X(X, B)`: a map
induces a bijection of the former if and only if it does for the latter. -/
theorem bijective_cohomologyInMap_univ_iff (n : ℕ) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _)
      (subset_univ B) (subset_univ B') (fun _ _ => trivial) hB).hom ↔ Function.Bijective
        (cohomologyMap (G := PUnit.{1}) .rel M n hf (punit_equivariant _) hB).hom := by
  have h := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n) hf
    (punit_equivariant _) (hBA := subset_univ B) (hBA' := subset_univ B') (fun _ _ => trivial) hB
  have h₁ := isIso_cohomologyToIn_univ PUnit.{1} .rel M n B
  have h₂ := isIso_cohomologyToIn_univ PUnit.{1} .rel M n B'
  have h₁' := (ConcreteCategory.isIso_iff_bijective _).1 h₁
  have h₂' := (ConcreteCategory.isIso_iff_bijective _).1 h₂
  have h' := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) h
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h'
  exact ⟨fun hb => (h₁'.of_comp_iff' _).1 (h' ▸ hb.comp h₂'),
    fun hb => (Function.Bijective.of_comp_iff _ h₂').1 (h' ▸ h₁'.comp hb)⟩

/-- If the relative groups `Ȟⁿ_X(A, B)` vanish, then the restrictions `Ȟⁿ(X, A) → Ȟⁿ(X, B)` are
bijective. -/
theorem bijective_cohomologyMap_of_subsingleton_in
    (h : ∀ n, Subsingleton (cohomologyIn PUnit.{1} X hBA M n)) (n : ℕ) :
    Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M n continuous_id
      (punit_equivariant _) (show B ⊆ id ⁻¹' A from hBA)).hom := by
  refine bijective_cohomologyMap_of_bijective_in M continuous_id (subset_refl B) hBA hBA
    (subset_refl B) (fun m => ?_) (fun m => ?_) n
  · rw [cohomologyMap_id]
    exact Function.bijective_id
  · have h₁ := h m
    have h₂ := subsingleton_cohomologyIn_self M B m
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end FiveLemma

section OpenEmbedding

variable {W W' Z : Type u} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable {j : W → Z} (hj : IsOpenEmbedding j) {T : Set Z} (hT : (range j)ᶜ = T)

omit [CompactSpace Z] [T2Space Z] in
include hj in
/-- The preimage of `∞` under the collapse map of an open embedding is the complement of its image.
-/
theorem preimage_openCollapse_infty :
    openCollapse ((↑) ∘ j : W → OnePoint Z) ⁻¹' {∞} = onePointCompl (range j) := by
  have h : ({∞} : Set (OnePoint W)) = onePointCompl univ := by
    rw [onePointCompl, image_univ, OnePoint.compl_range_coe]
  rw [h, preimage_openCollapse_onePointCompl hj.injective,
    image_univ]

variable [T2Space W]

include hj in
/-- The collapse map of an open embedding induces isomorphisms from the cohomology of the one-point
compactification relative to `∞` to the cohomology relative to the complement of the image. -/
theorem bijective_cohomologyMap_openCollapse_infty :
    Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M n
      (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hj)) (punit_equivariant _)
        (preimage_openCollapse_infty hj).ge).hom := by
  have := hj.locallyCompactSpace
  have key : ∀ (S : Set (OnePoint W)) (_ : S = onePointCompl univ)
      (h : onePointCompl (range j) = openCollapse ((↑) ∘ j : W → OnePoint Z) ⁻¹' S),
      Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hj)) (punit_equivariant _)
        h.le).hom := by
    rintro S rfl h
    exact bijective_cohomologyMap_openCollapse M n hj univ h.symm
  exact key {∞} (by rw [onePointCompl, image_univ, OnePoint.compl_range_coe])
    (preimage_openCollapse_infty hj).symm

include hT in
omit [TopologicalSpace W] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [T2Space W] in
/-- The complement of the image of the open embedding is contained in the complement of the image in
the one-point compactification. -/
theorem subset_preimage_coe_onePointCompl : T ⊆ (↑) ⁻¹' onePointCompl (range j) :=
  fun _ hz => coe_mem_onePointCompl.2 (hT.ge hz)

/-- **`Ȟⁿ(Z, Z ∖ j(W); M)` is the cohomology with compact supports of `W`**, for an open embedding
`j` of `W` into a compact Hausdorff space `Z`. -/
def openEmbeddingEquiv :
    cohomology PUnit.{1} (OnePoint W) {∞} M n ≃ₗ[R] cohomology PUnit.{1} Z T M n :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyMap_openCollapse_infty M n hj)).trans
    (LinearEquiv.ofBijective (cohomologyMap .rel M n (OnePoint.continuous_coe (X := Z))
      (punit_equivariant _) (subset_preimage_coe_onePointCompl hT)).hom (by
        subst hT
        exact bijective_cohomologyMap_coe_onePointCompl M n hj.isOpen_range))

/-- A homeomorphism induces an isomorphism of the cohomology with compact supports. -/
def onePointEquiv (e : W ≃ₜ W') :
    cohomology PUnit.{1} (OnePoint W') {∞} M n ≃ₗ[R] cohomology PUnit.{1} (OnePoint W) {∞} M n :=
  LinearEquiv.ofBijective (cohomologyMap (G := PUnit.{1}) .rel M n e.onePointCongr.continuous
    (punit_equivariant _) (preimage_onePointCongr_singleton_infty e).ge).hom
    ((bijective_cohomologyInMap_univ_iff M _ _ n).1
      (bijective_cohomologyInMap_homeomorph M n e.onePointCongr
        (preimage_onePointCongr_singleton_infty e)))

end OpenEmbedding

end TopComb.Cech
