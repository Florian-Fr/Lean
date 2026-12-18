module

public import TopComb.Cech.Gysin
public import TopComb.Cech.TripleExcision
public import TopComb.Cech.Tautness
public import TopComb.Cech.Finitistic

@[expose] public section

/-!
# Čech cohomology above the covering dimension, and sums of restrictions

Tools for the top-degree Čech cohomology of open subsets of `ℝⁿ` (Bredon, *Introduction to
Compact Transformation Groups*, Section III.9, pp. 154–158).

* `Cech.subsingleton_cohomology_of_coveringDimLE`: for a paracompact Hausdorff space `X` of
  covering dimension at most `d`, `Ȟⁱ(X, A; M) = 0` for `i > d` and every `A ⊆ X`: the
  coverings whose nerves have dimension at most `d` are cofinal, and such nerves have no cochains
  above `d`.
* `Cech.surjective_restrictMap_inter_add`: for closed `F₁`, `F₂ ⊆ X` with
  `Ȟⁿ⁺¹(X, F₁ ∪ F₂) = 0`, every class of `Ȟⁿ(X, F₁ ∩ F₂)` is a sum of restrictions of classes of
  `Ȟⁿ(X, F₁)` and `Ȟⁿ(X, F₂)` (the relative Mayer–Vietoris sequence in degree `n`, from the
  sequences of the triples `(X, F₁, F₁ ∩ F₂)`, `(X, F₁ ∪ F₂, F₂)` and closed excision);
  `Cech.range_restrictMap_inter_le` is the form for the images in `Ȟⁿ(X, A)`, `A ⊆ F₁ ∩ F₂`.
* `Cech.surjective_toCohomology_of_refines`: if the cohomology of the nerve of a covering `𝒰`
  maps onto `Ȟⁿ(X, A)`, so does that of every refinement of `𝒰`.
-/

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u v

open GCovering

section Vanishing

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R]

/-- The cohomology of a pair of subcomplexes of a nerve of dimension at most `d` vanishes above
`d`. -/
theorem subsingleton_relCohomology_of_dimLE {𝒰 : Covering X} {d : ℕ} (h𝒰 : 𝒰.DimLE d)
    (L : PreAbstractSimplicialComplex 𝒰.Vertex) (M : ModuleCat.{max u v} R) {i : ℕ}
    (hi : d < i) : Subsingleton (Smith.relCohomology 𝒰.nerve L R M i) :=
  Smith.subsingleton_cohomology_of_subsingleton _ i
    (Smith.subsingleton_linearYonedaObj _ M i (Smith.subsingleton_relChain (K := 𝒰.nerve)
      (L := L) R (N := d + 1) h𝒰 hi))

/-- **Čech cohomology vanishes above the covering dimension**: for a paracompact Hausdorff space
`X` of covering dimension at most `d`, `Ȟⁱ(X, A; M) = 0` for `i > d`, every `A ⊆ X` and every
coefficient module `M`. -/
theorem subsingleton_cohomology_of_coveringDimLE [ParacompactSpace X] [T2Space X] {d : ℕ}
    (hdim : CoveringDimLE X d) (A : Set X) (M : ModuleCat.{max u v} R) {i : ℕ} (hi : d < i) :
    Subsingleton (cohomology PUnit.{1} X A M i) := by
  suffices h : ∀ x : cohomology PUnit.{1} X A M i, x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  obtain ⟨𝒰, a, rfl⟩ := exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} X .rel A M i) x
  obtain ⟨𝒱, h𝒱, hdim𝒱⟩ := exists_refines_dimLE_of_coveringDimLE hdim 𝒰
  have hp := h𝒱.isProjection_projection
  have := subsingleton_relCohomology_of_dimLE hdim𝒱 (𝒱.subnerve .rel A) M hi
  change (toCohomology .rel A M i 𝒰).hom a = 0
  rw [← hp.cohomologyMap_comp_toCohomology h𝒱]
  change (toCohomology .rel A M i 𝒱).hom ((hp.cohomologyMap .rel A M i).hom a) = 0
  rw [Subsingleton.elim ((hp.cohomologyMap .rel A M i).hom a) 0, map_zero]

end Vanishing

section Sums

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The relative Mayer–Vietoris sequence in degree `n`, surjectivity**: for closed sets `F₁`,
`F₂` of a paracompact Hausdorff space `X` with `Ȟⁿ⁺¹(X, F₁ ∪ F₂; M) = 0`, every class of
`Ȟⁿ(X, F₁ ∩ F₂; M)` is the sum of the restrictions of a class of `Ȟⁿ(X, F₁; M)` and a class of
`Ȟⁿ(X, F₂; M)`. -/
theorem surjective_restrictMap_inter_add {F₁ F₂ : Set X} (hF₁ : IsClosed F₁)
    (hF₂ : IsClosed F₂) (n : ℕ)
    (hvan : Subsingleton (cohomology PUnit.{1} X (F₁ ∪ F₂) M (n + 1)))
    (x : cohomology PUnit.{1} X (F₁ ∩ F₂) M n) :
    ∃ (y₁ : cohomology PUnit.{1} X F₁ M n) (y₂ : cohomology PUnit.{1} X F₂ M n),
      (restrictMap M n inter_subset_left).hom y₁ +
        (restrictMap M n inter_subset_right).hom y₂ = x := by
  have hI₁ : F₁ ∩ F₂ ⊆ F₁ := inter_subset_left
  have hI₂ : F₁ ∩ F₂ ⊆ F₂ := inter_subset_right
  have h₂U : F₂ ⊆ F₁ ∪ F₂ := subset_union_right
  -- the excision map `Ȟⁿ_X(F₁ ∪ F₂, F₂) → Ȟⁿ_X(F₁, F₁ ∩ F₂)`
  have hexc := bijective_cohomologyInMap_excision M n hF₁ hF₂ h₂U hI₁
    (subset_union_left : F₁ ⊆ F₁ ∪ F₂) hI₂ subset_rfl subset_rfl
  set e := cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (punit_equivariant _) hI₁ h₂U
    (subset_union_left : F₁ ⊆ id ⁻¹' (F₁ ∪ F₂)) (hI₂ : F₁ ∩ F₂ ⊆ id ⁻¹' F₂) with he
  obtain ⟨z, hz⟩ := hexc.2 ((cohomologyToIn PUnit.{1} .rel hI₁ M n).hom x)
  -- `z` comes from `Ȟⁿ(X, F₂)` since `Ȟⁿ⁺¹(X, F₁ ∪ F₂) = 0`
  obtain ⟨y₂, hy₂⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel h₂U M n z).1
    (Subsingleton.elim _ _)
  -- naturality: `i^* j^* = e i^*` on `Ȟⁿ(X, F₂)`
  have hnat := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := id) continuous_id (punit_equivariant _) (hBA := hI₁) (hBA' := h₂U)
    (subset_union_left : F₁ ⊆ id ⁻¹' (F₁ ∪ F₂)) (hI₂ : F₁ ∩ F₂ ⊆ id ⁻¹' F₂)
  rw [cohomologyMap_id_eq_cohomologyMapOfSubset M n hI₂] at hnat
  have hy₂' : (cohomologyToIn PUnit.{1} .rel hI₁ M n).hom
      ((restrictMap M n hI₂).hom y₂) = (cohomologyToIn PUnit.{1} .rel hI₁ M n).hom x := by
    rw [← hz, ← hy₂]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) y₂
  have hker : (cohomologyToIn PUnit.{1} .rel hI₁ M n).hom
      (x - (restrictMap M n hI₂).hom y₂) = 0 := by
    rw [map_sub, hy₂', sub_self]
  obtain ⟨y₁, hy₁⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hI₁ M n _).1 hker
  exact ⟨y₁, y₂, by rw [hy₁, sub_add_cancel]⟩

/-- **Images of restrictions, relative Mayer–Vietoris form**: for closed sets `F₁`, `F₂` of a
paracompact Hausdorff space `X` with `Ȟⁿ⁺¹(X, F₁ ∪ F₂; M) = 0` and `A ⊆ F₁ ∩ F₂`, the image of
`Ȟⁿ(X, F₁ ∩ F₂; M) → Ȟⁿ(X, A; M)` lies in the sum of the images of `Ȟⁿ(X, F₁; M)` and
`Ȟⁿ(X, F₂; M)`. -/
theorem range_restrictMap_inter_le {F₁ F₂ A : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (h₁ : A ⊆ F₁) (h₂ : A ⊆ F₂) (n : ℕ)
    (hvan : Subsingleton (cohomology PUnit.{1} X (F₁ ∪ F₂) M (n + 1))) :
    LinearMap.range (restrictMap M n (subset_inter h₁ h₂)).hom ≤
      LinearMap.range (restrictMap M n h₁).hom ⊔ LinearMap.range (restrictMap M n h₂).hom := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y₁, y₂, rfl⟩ := surjective_restrictMap_inter_add M hF₁ hF₂ n hvan x
  rw [map_add]
  refine Submodule.add_mem_sup ⟨y₁, ?_⟩ ⟨y₂, ?_⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp M n (subset_inter h₁ h₂) inter_subset_left h₁)) y₁).symm
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp M n (subset_inter h₁ h₂) inter_subset_right h₂)) y₂).symm

end Sums

section Refinement

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {A : Set X} {n : ℕ}

/-- **Surjectivity passes to refinements**: if `Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` is onto and
`𝒱` refines `𝒰`, then `Hⁿ(K(𝒱), K(𝒱|A); M) → Ȟⁿ(X, A; M)` is onto: the map of `𝒰` factors
through that of `𝒱`. -/
theorem surjective_toCohomology_of_refines {𝒰 𝒱 : Covering X} (h𝒱 : 𝒱.Refines 𝒰)
    (h𝒰 : Function.Surjective (toCohomology .rel A M n 𝒰).hom) :
    Function.Surjective (toCohomology .rel A M n 𝒱).hom := by
  intro x
  obtain ⟨a, rfl⟩ := h𝒰 x
  have hp := h𝒱.isProjection_projection
  exact ⟨(hp.cohomologyMap .rel A M n).hom a, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (hp.cohomologyMap_comp_toCohomology h𝒱)) a⟩

end Refinement

end TopComb.Cech
