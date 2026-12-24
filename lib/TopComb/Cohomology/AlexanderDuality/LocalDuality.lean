module

public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.Cech.TripleExcision

@[expose] public section

/-!
# Localization of Alexander duality

Let `M` be a compact oriented `n`-manifold, `A ⊆ M` closed, `U ⊆ M` open and `p + 1 + q = n`. There
is a homomorphism

`Ȟ^p(A, A ∖ U; F) → H_q(U ∖ A; F)`

(`AlexanderDuality.localDuality`) such that the square with `Ȟ^p(A, A ∖ U; F) → Ȟ^p(A; F)`, the
Alexander duality homomorphism `Ȟ^p(A; F) → H_q(M ∖ A; F)` and the homomorphism of the inclusion
`H_q(U ∖ A; F) → H_q(M ∖ A; F)` commutes
(`AlexanderDuality.alexanderDuality_restrictMap`). It is surjective when `H_q(U; F) = 0`
(`AlexanderDuality.surjective_localDuality`). It is the composite

`Ȟ^p(A, A ∖ U) ≅ Ȟ^p(A ∪ (M ∖ U), M ∖ U) → Ȟ^{p+1}(M, A ∪ (M ∖ U)) ≅ H_q(U ∖ A)`

of an excision, the connecting homomorphism of a triple and duality.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti

namespace TopComb.AlexanderDuality

open Cech

section Cech

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {R : Type} [CommRing R]
  (F : ModuleCat.{0} R) (p : ℕ) {A K : Set X} (hA : IsClosed A) (hK : IsClosed K)

/-- The excision `Ȟ^p_X(A ∪ K, K; F) ≅ Ȟ^p_A(A, A ∩ K; F)` for closed sets `A`, `K`. -/
def unionExcisionMap : cohomologyIn PUnit.{1} X (subset_union_right : K ⊆ A ∪ K) F p ⟶
    cohomologyIn PUnit.{1} A (subset_univ (Subtype.val ⁻¹' K : Set A)) F p :=
  cohomologyInMap (G := PUnit.{1}) .rel F p continuous_subtype_val (fun _ _ => rfl)
    (subset_univ (Subtype.val ⁻¹' K : Set A)) subset_union_right
    (fun x _ => Or.inl x.2) (fun _ hx => hx)

include hA hK in
theorem bijective_unionExcisionMap : Function.Bijective (unionExcisionMap F p (A := A) (K := K)) :=
  bijective_cohomologyInMap_of_isClosedEmbedding_of_subset F p hA.isClosedEmbedding_subtypeVal hK
    subset_union_right (by rw [Subtype.range_coe]; exact subset_union_left)
    (by rw [Subtype.range_coe]) rfl

/-- The composite `Ȟ^p(A, A ∩ K; F) ≅ Ȟ^p_X(A ∪ K, K; F) → Ȟ^{p+1}(X, A ∪ K; F)`, for closed sets
`A`, `K`. -/
def unionConnecting : cohomology PUnit.{1} A (Subtype.val ⁻¹' K : Set A) F p ⟶
    cohomology PUnit.{1} X (A ∪ K) F (p + 1) :=
  cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' K : Set A)) F p ≫
    ModuleCat.ofHom (LinearEquiv.ofBijective (unionExcisionMap F p (A := A) (K := K)).hom
      (bijective_unionExcisionMap F p hA hK)).symm.toLinearMap ≫
    cohomologyInConnecting PUnit.{1} .rel (subset_union_right : K ⊆ A ∪ K) F p

theorem unionConnecting_apply (x : cohomology PUnit.{1} A (Subtype.val ⁻¹' K : Set A) F p)
    (w : cohomologyIn PUnit.{1} X (subset_union_right : K ⊆ A ∪ K) F p)
    (hw : unionExcisionMap F p w =
      cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' K : Set A)) F p x) :
    unionConnecting F p hA hK x =
      cohomologyInConnecting PUnit.{1} .rel (subset_union_right : K ⊆ A ∪ K) F p w := by
  have e : (LinearEquiv.ofBijective (unionExcisionMap F p (A := A) (K := K)).hom
      (bijective_unionExcisionMap F p hA hK)).symm
        (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' K : Set A)) F p x) = w :=
    (LinearEquiv.symm_apply_eq _).2 hw.symm
  exact (apply_eq_of_eq_comp rfl x).symm.trans ((apply_eq_of_eq_comp rfl _).symm.trans
    (congrArg _ e))

/-- **The connecting homomorphisms of the pair `(X, A)` and of the triple `(X, A ∪ K, K)`**: the
composite `Ȟ^p(A, A ∩ K) → Ȟ^p(A) → Ȟ^{p+1}(X, A)` factors through `Ȟ^{p+1}(X, A ∪ K)`. -/
theorem closedConnecting_restrictMap
    (x : cohomology PUnit.{1} A (Subtype.val ⁻¹' K : Set A) F p) :
    closedConnecting A F p hA (restrictMap F p (empty_subset _) x) =
      restrictMap F (p + 1) (subset_union_left : A ⊆ A ∪ K) (unionConnecting F p hA hK x) := by
  obtain ⟨w, hw⟩ := (bijective_unionExcisionMap F p hA hK).2
    (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' K : Set A)) F p x)
  -- the map of the identity `(A, ∅) → (A ∪ K, K)`
  let s := cohomologyInMap (G := PUnit.{1}) .rel F p (continuous_id (X := X)) (fun _ _ => rfl)
    (empty_subset A) (subset_union_right : K ⊆ A ∪ K) subset_union_left (empty_subset _)
  have h₁ := apply_apply_of_comp_eq (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1})
    (k := .rel) (M := F) (n := p) (continuous_id (X := X)) (fun _ _ => rfl)
    (hBA := empty_subset A) (hBA' := (subset_union_right : K ⊆ A ∪ K)) subset_union_left
      (empty_subset _)) w
  have h₂ : (cohomologyInIsoOfClosed A F p hA).inv (restrictMap F p (empty_subset _) x) = s w := by
    have hi := isIso_cohomologyToIn_univ PUnit.{1} .rel F p (∅ : Set A)
    let r := cohomologyInMap (G := PUnit.{1}) .rel F p (continuous_id (X := A)) (fun _ _ => rfl)
      (empty_subset (univ : Set A)) (subset_univ (Subtype.val ⁻¹' K : Set A))
      (subset_univ _) (empty_subset _)
    let b := cohomologyInMap (G := PUnit.{1}) .rel F p (continuous_subtype_val (p := (· ∈ A)))
      (fun _ _ => rfl) (empty_subset (univ : Set A)) (empty_subset A) (fun x _ => x.2)
      (empty_subset _)
    -- the square of the restrictions to `(A, ∅)`
    have e₁ : cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set A)) F p
        (restrictMap F p (empty_subset _) x) =
        r (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' K : Set A)) F p x) := by
      refine apply_apply_of_comp_eq ?_ x
      refine (congrArg (· ≫ _) (cohomologyMap_id_eq_restrict F p
        (empty_subset (Subtype.val ⁻¹' K : Set A))).symm).trans ?_
      exact cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := F) (n := p)
        continuous_id (fun _ _ => rfl) (hBA := subset_univ (∅ : Set A))
        (hBA' := subset_univ (Subtype.val ⁻¹' K : Set A)) (subset_univ _) (empty_subset _)
    have hAK : (univ : Set A) ⊆ Subtype.val ⁻¹' (A ∪ K) := fun x _ => Or.inl x.2
    have e₂ : r (unionExcisionMap F p w) = b (s w) := by
      refine apply_apply_of_comp_eq ?_ w
      exact (cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := F) (n := p)
        (h := (Subtype.val : A → X)) continuous_id (fun _ _ => rfl) continuous_subtype_val
        (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun _ => rfl)
        (empty_subset (univ : Set A)) (subset_univ (Subtype.val ⁻¹' K : Set A))
        (subset_union_right : K ⊆ A ∪ K) (subset_univ _) (empty_subset _) hAK
        (fun _ hx => hx) hAK (empty_subset _)).symm.trans
        (cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := F) (n := p)
          (h := (Subtype.val : A → X)) continuous_subtype_val (fun _ _ => rfl) continuous_id
          (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun _ => rfl)
          (empty_subset (univ : Set A)) (empty_subset A) (subset_union_right : K ⊆ A ∪ K)
          (fun x _ => x.2) (empty_subset _) subset_union_left (empty_subset _)
          hAK (empty_subset _))
    have e₃ : (cohomologyInIsoOfClosed A F p hA).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set A)) F p = b := by
      rw [cohomologyInIsoOfClosed, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have e₄ : restrictMap F p (empty_subset _) x =
        (cohomologyInIsoOfClosed A F p hA).hom (s w) := by
      refine (ConcreteCategory.bijective_of_isIso
        (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set A)) F p)).1 ?_
      rw [e₁, ← hw, e₂]
      exact (apply_eq_of_eq_comp e₃ (s w)).symm
    rw [e₄, Iso.hom_inv_id_apply]
  rw [unionConnecting_apply F p hA hK x w hw]
  refine (apply_eq_of_eq_comp rfl _).symm.trans ((congrArg _ h₂).trans (h₁.trans ?_))
  exact congrArg (fun f : cohomology PUnit.{1} X (A ∪ K) F (p + 1) ⟶ _ => f _)
    (cohomologyMap_id_eq_restrict F (p + 1) (subset_union_left : A ⊆ A ∪ K))

include hA hK in
/-- The homomorphism `Ȟ^p(A, A ∩ K; F) → Ȟ^{p+1}(X, A ∪ K; F)` is surjective when
`Ȟ^{p+1}(X, K; F) = 0`. -/
theorem surjective_unionConnecting
    (h : Subsingleton (cohomology PUnit.{1} X K F (p + 1))) :
    Function.Surjective (unionConnecting F p hA hK) := fun y => by
  obtain ⟨w, hw⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
    (subset_union_right : K ⊆ A ∪ K) F p y).1 (Subsingleton.elim _ _)
  have hi := isIso_cohomologyToIn_univ PUnit.{1} .rel F p (Subtype.val ⁻¹' K : Set A)
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (cohomologyToIn PUnit.{1} .rel
    (subset_univ (Subtype.val ⁻¹' K : Set A)) F p)).2 (unionExcisionMap F p w)
  exact ⟨x, (unionConnecting_apply F p hA hK x w hx.symm).trans hw⟩

end Cech

variable {M E : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
  {A K : Set M} (hA : IsClosed A) (hK : IsClosed K) (p q : ℕ)

/-- **The localized duality homomorphism** `Ȟ^p(A, A ∩ K; F) → H_q(M ∖ (A ∪ K); F)`,
`p + 1 + q = n`, for closed subsets `A`, `K` of a compact oriented `n`-manifold `M`. With
`U = M ∖ K` it is a homomorphism `Ȟ^p(A, A ∖ U; F) → H_q(U ∖ A; F)`. -/
def localDuality (h : p + 1 + q = n) :
    cohomology PUnit.{1} A (Subtype.val ⁻¹' K : Set A) F p ⟶
      singularHomology F q (TopCat.of (complOpens (hA.union hK))) :=
  unionConnecting F p hA hK ≫ complDuality o hn F (hA.union hK) (p + 1) q h

omit [SecondCountableTopology M] in
/-- **Alexander duality is local**: the composite `Ȟ^p(A, A ∩ K; F) → Ȟ^p(A; F) → H_q(M ∖ A; F)`
is the composite `Ȟ^p(A, A ∩ K; F) → H_q(M ∖ (A ∪ K); F) → H_q(M ∖ A; F)`. -/
theorem alexanderDuality_restrictMap (h : p + 1 + q = n)
    (x : cohomology PUnit.{1} A (Subtype.val ⁻¹' K : Set A) F p) :
    alexanderDuality o hn F hA p q h (restrictMap F p (empty_subset _) x) =
      singularHomologyMap F q (TopCat.ofHom (complInclusion hA (hA.union hK) subset_union_left))
        (localDuality o hn F hA hK p q h x) := by
  have e₁ := apply_apply_of_comp_eq (complDuality_naturality o hn F hA (p + 1) q (hA.union hK)
    subset_union_left h) (unionConnecting F p hA hK x)
  refine (apply_eq_of_eq_comp rfl _).symm.trans ((congrArg _
    (closedConnecting_restrictMap F p hA hK x)).trans (e₁.trans ?_))
  exact congrArg _ (apply_eq_of_eq_comp rfl x)

/-- **The localized duality homomorphism is surjective** when `H_q(M ∖ K; F) = 0`, for instance for
the complement `K` of an open ball `U` and `q > 0`. -/
theorem surjective_localDuality (h : p + 1 + q = n)
    (h₀ : Subsingleton (singularHomology F q (TopCat.of (complOpens hK)))) :
    Function.Surjective (localDuality o hn F hA hK p q h) := fun y => by
  obtain ⟨z, rfl⟩ := (bijective_complDuality o hn F (hA.union hK) (p + 1) q h).2 y
  obtain ⟨x, rfl⟩ := surjective_unionConnecting F p hA hK
    (bijective_complDuality o hn F hK (p + 1) q h).1.subsingleton z
  exact ⟨x, (apply_eq_of_eq_comp rfl x).symm⟩

end TopComb.AlexanderDuality
