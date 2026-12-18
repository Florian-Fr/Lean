module

public import TopComb.Cech.MayerVietoris

@[expose] public section

/-!
# Closed excision in Čech cohomology

Let `X` be a paracompact Hausdorff space and `C₁`, `C₂` closed subsets with `C₁ ∪ C₂ = X`. For a
closed set `A ⊇ C₂` the restriction

`Ȟⁿ(X, A; M) → Ȟⁿ(C₁, A ∩ C₁; M)`

is an isomorphism for every `n` and every coefficient module `M` (`Cech.excisionEquiv`,
`Cech.isIso_cohomologyMap_excision`); for `A = C₂` this is `Ȟⁿ(X, C₂) ≅ Ȟⁿ(C₁, C₁ ∩ C₂)`.

The proof runs through the Mayer–Vietoris sequence of the triad `(X; C₁, C₂)` relative to `A`:
the groups `Ȟⁿ(C₂, A ∩ C₂)` and `Ȟⁿ(C₁ ∩ C₂, A ∩ C₁ ∩ C₂)` are relative groups of spaces modulo
themselves and vanish (`Cech.isZero_cohomology_univ`). In degree `0` the first map of the
Mayer–Vietoris sequence is injective, already on the nerves
(`Smith.MVQuad.injective_toProd_zero`, `Cech.injective_mvToProd_zero`).
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

universe u v

namespace Smith.MVQuad

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (Q : MVQuad K)
  {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)

/-- **The Mayer–Vietoris sequence of a quadruple starts with an injection**: the map
`H⁰(L₀', L₀) → H⁰(L₁', L₁) × H⁰(L₂', L₂)` is injective, since the first map of the short exact
sequence of cochains is injective and `H⁰` is the module of `0`-cocycles. -/
theorem injective_toProd_zero : Function.Injective (Q.toProd A 0) := by
  have : Mono (cochainMap (Q.mvG R) A) := (Q.cochainShortExact A).mono_f
  have : Mono (cohomologyMap (Q.mvG R) A 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 fun i h => by
      simp at h
  rw [← Q.prodEquiv_comp_mvG]
  exact (Q.prodEquiv A 0).injective.comp ((ModuleCat.mono_iff_injective _).1 this)

end Smith.MVQuad

namespace Cech

open GCovering

/-- **The relative Čech cohomology of a space modulo itself vanishes**: `Ȟⁿ(X, X; M) = 0`, since
`K(𝒰|X)` is the whole nerve and the relative chains vanish. -/
theorem isZero_cohomology_univ {G : Type*} [Group G] {X : Type u} [MulAction G X]
    [TopologicalSpace X] {R : Type v} [CommRing R] (k : NerveKind) (M : ModuleCat.{max u v} R)
    (n : ℕ) : IsZero (cohomology G X univ M n k) := by
  refine (IsZero.iff_id_eq_zero _).mpr (cohomology_hom_ext fun 𝒰 => ?_)
  have : IsEmpty (Smith.RelCell 𝒰.nerve (𝒰.subnerve k univ) n) :=
    ⟨fun c => c.notMem (𝒰.mem_subnerve_univ k c.cell.1.2)⟩
  have hz : IsZero ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k univ) R).X n) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton
      (Smith.RelCell 𝒰.nerve (𝒰.subnerve k univ) n →₀ R)))
  have hz' : IsZero (Smith.relCohomology 𝒰.nerve (𝒰.subnerve k univ) R M n) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _
      (@ModuleCat.isZero_of_subsingleton _ _ _ (⟨fun f g => hz.eq_of_src f g⟩ :
        Subsingleton ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k univ) R).X n ⟶ M)))
  exact hz'.eq_of_src _ _

/-- `Ȟⁿ(X, A; M) = 0` for `A = X`. -/
theorem subsingleton_cohomology_of_eq_univ {G : Type*} [Group G] {X : Type u} [MulAction G X]
    [TopologicalSpace X] {R : Type v} [CommRing R] {A : Set X} (hA : A = univ) (k : NerveKind)
    (M : ModuleCat.{max u v} R) (n : ℕ) : Subsingleton (cohomology G X A M n k) := by
  subst hA
  exact ModuleCat.subsingleton_of_isZero (isZero_cohomology_univ k M n)

/-- `Ȟⁿ(X, A; M) = 0` for an empty space `X`. -/
theorem subsingleton_cohomology_of_isEmpty {G : Type*} [Group G] {X : Type u} [MulAction G X]
    [TopologicalSpace X] [IsEmpty X] {R : Type v} [CommRing R] (A : Set X) (k : NerveKind)
    (M : ModuleCat.{max u v} R) (n : ℕ) : Subsingleton (cohomology G X A M n k) :=
  subsingleton_cohomology_of_eq_univ (eq_univ_of_forall isEmptyElim) k M n

section Injective

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

include hA hC₁ hC₂ hcov in
/-- **The Mayer–Vietoris sequence of a closed triad starts with an injection**: the map
`Ȟ⁰(X, A) → Ȟ⁰(C₁, A ∩ C₁) × Ȟ⁰(C₂, A ∩ C₂)` is injective. -/
theorem injective_mvToProd_zero : Function.Injective (mvToProd A C₁ C₂ M 0) := by
  have := isFiltered_of_isCofinal (isCofinal_mvIndex hA hC₁ hC₂)
  have hc : colimMap (0 : mvDiagram A C₁ C₂ M 0 (subset_univ A) ⟶
      mvDiagram A C₁ C₂ M 0 (subset_univ A)) = 0 := colimit.hom_ext fun j => by simp
  have hex := exact_colimMap_lift (0 : mvDiagram A C₁ C₂ M 0 (subset_univ A) ⟶
      mvDiagram A C₁ C₂ M 0 (subset_univ A))
    (mvI₁ A C₁ C₂ M 0) (mvI₂ A C₁ C₂ M 0) fun 𝒰 y => by
      refine ⟨fun hy => ⟨0, ?_⟩, ?_⟩
      · exact ((𝒰.1.mvQuad hcov 𝒰.2).injective_toProd_zero M
          (hy.trans (map_zero _).symm)).symm
      · rintro ⟨x, rfl⟩
        exact map_zero _
  intro x y hxy
  obtain ⟨x, rfl⟩ := (mvTotalIso hA hC₁ hC₂ M 0).toLinearEquiv.surjective x
  obtain ⟨y, rfl⟩ := (mvTotalIso hA hC₁ hC₂ M 0).toLinearEquiv.surjective y
  change mvToProd A C₁ C₂ M 0 ((mvTotalIso hA hC₁ hC₂ M 0).hom.hom x) =
    mvToProd A C₁ C₂ M 0 ((mvTotalIso hA hC₁ hC₂ M 0).hom.hom y) at hxy
  rw [mvToProd_mvTotalIso, mvToProd_mvTotalIso] at hxy
  have h₁ := (mvPieceIso hA hC₁ hC₂ M 0 hC₁).toLinearEquiv.injective (congrArg Prod.fst hxy)
  have h₂ := (mvPieceIso hA hC₁ hC₂ M 0 hC₂).toLinearEquiv.injective (congrArg Prod.snd hxy)
  have hd : ((colimMap (mvI₁ A C₁ C₂ M 0)).hom.prod (colimMap (mvI₂ A C₁ C₂ M 0)).hom)
      (x - y) = 0 := by
    rw [map_sub]
    exact Prod.ext (sub_eq_zero.2 h₁) (sub_eq_zero.2 h₂)
  obtain ⟨z, hz⟩ := (hex (x - y)).1 hd
  rw [hc] at hz
  exact congrArg _ (sub_eq_zero.1 hz.symm)

end Injective

section Excision

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
  (hCA : C₂ ⊆ A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

include hA hC₁ hC₂ hcov hCA in
/-- **Closed excision, injectivity**: the restriction `Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁)` is injective
for `C₂ ⊆ A`. -/
theorem injective_cohomologyMap_excision :
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n continuous_subtype_val
      (fun _ _ => rfl) (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₁ → X) ⁻¹' A)).hom := by
  have h₂ := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (eq_univ_of_forall fun x : C₂ => hCA x.2 : (Subtype.val ⁻¹' A : Set C₂) = univ) .rel M n
  cases n with
  | zero =>
    exact fun x y hxy => injective_mvToProd_zero hA hC₁ hC₂ hcov M
      (Prod.ext hxy (Subsingleton.elim _ _))
  | succ m =>
    have h₁₂ := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
      (eq_univ_of_forall fun x : ↥(C₁ ∩ C₂) => hCA x.2.2 :
      (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂)) = univ) .rel M m
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (exact_mvConnecting_mvToProd hA hC₁ hC₂ hcov M m x).1
      (Prod.ext hx (Subsingleton.elim _ _))
    rw [Subsingleton.elim z 0, map_zero]

include hA hC₁ hC₂ hcov hCA in
/-- **Closed excision, surjectivity**: the restriction `Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁)` is surjective
for `C₂ ⊆ A`. -/
theorem surjective_cohomologyMap_excision :
    Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M n continuous_subtype_val
      (fun _ _ => rfl) (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₁ → X) ⁻¹' A)).hom := by
  have h₁₂ := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (eq_univ_of_forall fun x : ↥(C₁ ∩ C₂) => hCA x.2.2 :
      (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂)) = univ) .rel M n
  intro a
  obtain ⟨x, hx⟩ := (exact_mvToProd_mvFromProd hA hC₁ hC₂ hcov M n (a, 0)).1
    (Subsingleton.elim _ _)
  exact ⟨x, congrArg Prod.fst hx⟩

/-- **Closed excision**: for a paracompact Hausdorff space `X`, closed sets `C₁`, `C₂` with
`C₁ ∪ C₂ = X` and a closed set `A ⊇ C₂`, the restriction `Ȟⁿ(X, A; M) → Ȟⁿ(C₁, A ∩ C₁; M)`
is an isomorphism. -/
def excisionEquiv :
    cohomology PUnit.{1} X A M n ≃ₗ[R] cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M n :=
  LinearEquiv.ofBijective _ ⟨injective_cohomologyMap_excision hA hC₁ hC₂ hcov hCA M n,
    surjective_cohomologyMap_excision hA hC₁ hC₂ hcov hCA M n⟩

theorem excisionEquiv_apply (x : cohomology PUnit.{1} X A M n) :
    excisionEquiv hA hC₁ hC₂ hcov hCA M n x =
      (cohomologyMap (G := PUnit.{1}) .rel M n continuous_subtype_val
        (fun _ _ => rfl) (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₁ → X) ⁻¹' A)).hom x :=
  rfl

include hA hC₁ hC₂ hcov hCA in
/-- **Closed excision**: the restriction `Ȟⁿ(X, A; M) → Ȟⁿ(C₁, A ∩ C₁; M)` is an isomorphism
for closed `C₁`, `C₂`, `A` with `C₁ ∪ C₂ = X` and `C₂ ⊆ A`. -/
theorem isIso_cohomologyMap_excision :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n continuous_subtype_val
      (fun _ _ => rfl) (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₁ → X) ⁻¹' A)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨injective_cohomologyMap_excision hA hC₁ hC₂ hcov hCA M n,
      surjective_cohomologyMap_excision hA hC₁ hC₂ hcov hCA M n⟩

end Excision

section Vanishing

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

include hA hC₁ hC₂ hcov in
/-- **Mayer–Vietoris with vanishing pieces, degree `0`**: if `Ȟ⁰(C₁, A ∩ C₁)` and
`Ȟ⁰(C₂, A ∩ C₂)` vanish, so does `Ȟ⁰(X, A)`. -/
theorem subsingleton_cohomology_zero_of_pieces
    (h₁ : Subsingleton (cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M 0))
    (h₂ : Subsingleton (cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M 0)) :
    Subsingleton (cohomology PUnit.{1} X A M 0) :=
  ⟨fun _ _ => injective_mvToProd_zero hA hC₁ hC₂ hcov M (Subsingleton.elim _ _)⟩

include hA hC₁ hC₂ hcov in
/-- **Mayer–Vietoris with vanishing pieces**: if `Ȟⁿ(Cᵢ, A ∩ Cᵢ)` and `Ȟⁿ⁺¹(Cᵢ, A ∩ Cᵢ)` vanish
for `i = 1, 2`, the connecting map `Ȟⁿ(C₁ ∩ C₂, A ∩ C₁ ∩ C₂) → Ȟⁿ⁺¹(X, A)` is bijective. -/
theorem bijective_mvConnecting_of_pieces (n : ℕ)
    (h₁ : Subsingleton (cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M n))
    (h₂ : Subsingleton (cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M n))
    (h₁' : Subsingleton (cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M (n + 1)))
    (h₂' : Subsingleton (cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M (n + 1))) :
    Function.Bijective (mvConnecting hA hC₁ hC₂ hcov M n).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := (exact_mvFromProd_mvConnecting hA hC₁ hC₂ hcov M n z).1 hz
    rw [Subsingleton.elim y 0, map_zero]
  · exact (exact_mvConnecting_mvToProd hA hC₁ hC₂ hcov M n x).1 (Subsingleton.elim _ _)

include hA hC₁ hC₂ hcov in
/-- **Disjoint closed pieces**: for `C₁ ∩ C₂ = ∅` the restrictions
`Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁) × Ȟⁿ(C₂, A ∩ C₂)` form a bijection. -/
theorem bijective_mvToProd_of_disjoint (hdisj : C₁ ∩ C₂ = ∅) (n : ℕ) :
    Function.Bijective (mvToProd A C₁ C₂ M n) := by
  have : IsEmpty ↥(C₁ ∩ C₂) := by rw [hdisj]; infer_instance
  have h₀ := fun m => subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
    (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂)) .rel M m
  refine ⟨?_, fun y => (exact_mvToProd_mvFromProd hA hC₁ hC₂ hcov M n y).1
    (Subsingleton.elim _ _)⟩
  cases n with
  | zero => exact injective_mvToProd_zero hA hC₁ hC₂ hcov M
  | succ m =>
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (exact_mvConnecting_mvToProd hA hC₁ hC₂ hcov M m x).1 hx
    have := h₀ m
    rw [Subsingleton.elim z 0, map_zero]

/-- **Disjoint closed pieces**: `Ȟⁿ(X, A; M) ≅ Ȟⁿ(C₁, A ∩ C₁; M) × Ȟⁿ(C₂, A ∩ C₂; M)` by the
restrictions, for disjoint closed `C₁`, `C₂` with `C₁ ∪ C₂ = X`. -/
def disjointUnionEquiv (hdisj : C₁ ∩ C₂ = ∅) (n : ℕ) :
    cohomology PUnit.{1} X A M n ≃ₗ[R] cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M n ×
      cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M n :=
  LinearEquiv.ofBijective (mvToProd A C₁ C₂ M n)
    (bijective_mvToProd_of_disjoint hA hC₁ hC₂ hcov M hdisj n)

end Vanishing

end Cech

end TopComb
