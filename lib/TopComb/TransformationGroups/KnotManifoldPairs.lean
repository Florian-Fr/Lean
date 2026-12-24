module

public import TopComb.Cech.StrongExcision
public import TopComb.Cech.ProductFiberVanishing
public import TopComb.Cech.TripleExcision
public import TopComb.Cech.FixedSetHomologous

/-!
# Pairs with vanishing Čech cohomology

Tools for the cohomology of the `O(n)`-spaces of Section V.11 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972). A pair `(Y, B)` is *acyclic* for the
coefficient module `M` (`TopComb.Cech.IsAcyclicPair`) if `Ȟⁱ(Y, B; M) = 0` for every `i`.

* `Cech.IsAcyclicPair.trans`, `Cech.isAcyclicPair_of_bijective`, `Cech.bijective_restrictMap`,
  `Cech.isAcyclicPair_of_subset`: acyclic pairs in the exact sequence of a triple `(Y, A, B)`.
* `Cech.IsAcyclicPair.of_relHomeomorph`, `Cech.IsAcyclicPair.comp_relHomeomorph`: acyclic pairs
  along relative homeomorphisms of compact pairs.
* `Cech.IsAcyclicPair.prod`: `(F × C, F × C')` is acyclic with `(C, C')`, for compact `F` and `C`.
* `Cech.IsAcyclicPair.prodPair`: `(F × C, F' × C ∪ F × C')` is acyclic with `(C, C')`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology

namespace TopComb.Cech

universe u v

/-- **Acyclic pairs**: `Ȟⁱ(Y, B; M) = 0` in every degree `i`. -/
def IsAcyclicPair {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (Y : Type u)
    [TopologicalSpace Y] (B : Set Y) : Prop :=
  ∀ i, Subsingleton (cohomology PUnit.{1} Y B M i)

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-! ### Triples -/

section Triple

variable {Y : Type u} [TopologicalSpace Y] {A B : Set Y}

theorem isAcyclicPair_univ : IsAcyclicPair M Y univ := fun i =>
  subsingleton_cohomology_of_eq_univ rfl .rel M i

variable [T2Space Y] (hBA : B ⊆ A) (hA : IsClosed A)

include hBA hA in
/-- The groups `Ȟⁱ_Y(A, B)` of an acyclic pair `(A, B)` vanish. -/
theorem IsAcyclicPair.subsingleton_cohomologyIn
    (h : IsAcyclicPair M A (Subtype.val ⁻¹' B)) (i : ℕ) :
    Subsingleton (cohomologyIn PUnit.{1} Y hBA M i) :=
  have := h i
  (cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv.toEquiv.subsingleton

include hBA hA in
/-- **Triples of acyclic pairs**: if `(Y, A)` and `(A, B)` are acyclic, so is `(Y, B)`. -/
theorem IsAcyclicPair.trans (h₁ : IsAcyclicPair M Y A)
    (h₂ : IsAcyclicPair M A (Subtype.val ⁻¹' B)) : IsAcyclicPair M Y B := fun i => by
  have := h₁ i
  have := h₂.subsingleton_cohomologyIn hBA hA i
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i x).1
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

include hA in
/-- **The restriction `Ȟⁱ(Y, A) → Ȟⁱ(Y, B)` is bijective** if `(A, B)` is acyclic. -/
theorem bijective_restrictMap (h : IsAcyclicPair M A (Subtype.val ⁻¹' B)) (i : ℕ) :
    Function.Bijective (restrictMap M i hBA).hom := by
  have hin := h.subsingleton_cohomologyIn hBA hA
  refine ⟨?_, fun x => ?_⟩
  · rcases i with _ | i
    · exact injective_cohomologyMapOfSubset_zero .rel hBA M
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M i x).1 hx
      have := hin i
      rw [Subsingleton.elim y 0, map_zero]
  · have := hin i
    exact (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i x).1
      (Subsingleton.elim _ _)

include hA in
/-- **`(A, B)` is acyclic** if the restrictions `Ȟⁱ(Y, A) → Ȟⁱ(Y, B)` are bijective. -/
theorem isAcyclicPair_of_bijective
    (h : ∀ i, Function.Bijective (restrictMap M i hBA).hom) :
    IsAcyclicPair M A (Subtype.val ⁻¹' B) := fun i => by
  suffices Subsingleton (cohomologyIn PUnit.{1} Y hBA M i) from
    (cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv.toEquiv.symm.subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h₁ : (cohomologyInConnecting PUnit.{1} .rel hBA M i).hom x = 0 :=
    (h (i + 1)).1 (((exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M i _).2
      ⟨x, rfl⟩).trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M i x).1 h₁
  obtain ⟨z, rfl⟩ := (h i).2 y
  exact (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i _).2 ⟨z, rfl⟩

include hBA hA in
/-- **`(A, B)` is acyclic** if `(Y, A)` and `(Y, B)` are. -/
theorem isAcyclicPair_of_subset (h₁ : IsAcyclicPair M Y A) (h₂ : IsAcyclicPair M Y B) :
    IsAcyclicPair M A (Subtype.val ⁻¹' B) :=
  isAcyclicPair_of_bijective hBA hA fun i =>
    have := h₁ i
    have := h₂ i
    ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- **`Ȟⁱ(Y, B) ≅ Ȟⁱ(A, B)`** if `Ȟⁱ(Y, A)` and `Ȟⁱ⁺¹(Y, A)` vanish. -/
def restrictEquivOfSubsingleton (i : ℕ) (h₀ : Subsingleton (cohomology PUnit.{1} Y A M i))
    (h₁ : Subsingleton (cohomology PUnit.{1} Y A M (i + 1))) :
    cohomology PUnit.{1} Y B M i ≃ₗ[R] cohomology PUnit.{1} A (Subtype.val ⁻¹' B) M i :=
  (LinearEquiv.ofBijective (cohomologyToIn PUnit.{1} .rel hBA M i).hom (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    · exact (exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M i x).1
        (Subsingleton.elim _ _))).trans
    (cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv

end Triple

/-! ### Relative homeomorphisms -/

section RelHomeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] {q : X → Y} {A : Set X} {B : Set Y}

/-- **Acyclic pairs along a relative homeomorphism** `(X, A) → (Y, B)`, from `X` to `Y`. -/
theorem IsAcyclicPair.of_relHomeomorph (h : IsAcyclicPair M X A) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hAB : q ⁻¹' B = A) (hinj : InjOn q Aᶜ) :
    IsAcyclicPair M Y B := fun i =>
  have := h i
  (bijective_cohomologyMap_of_relHomeomorph M i hq hsurj hAB hinj).1.subsingleton

/-- **Acyclic pairs along a relative homeomorphism** `(X, A) → (Y, B)`, from `Y` to `X`. -/
theorem IsAcyclicPair.comp_relHomeomorph (h : IsAcyclicPair M Y B) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hAB : q ⁻¹' B = A) (hinj : InjOn q Aᶜ) :
    IsAcyclicPair M X A := fun i =>
  have := h i
  (bijective_cohomologyMap_of_relHomeomorph M i hq hsurj hAB hinj).2.subsingleton

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
/-- **Acyclic pairs along homeomorphisms.** -/
theorem IsAcyclicPair.of_homeomorph (h : IsAcyclicPair M X A) (e : X ≃ₜ Y) (hAB : e ⁻¹' B = A) :
    IsAcyclicPair M Y B := fun i =>
  have := h i
  (cohomologyIsoOfHomeomorph .rel M i e hAB).toLinearEquiv.toEquiv.subsingleton

end RelHomeomorph

/-! ### Products -/

section Prod

variable {F C : Type u} [TopologicalSpace F] [TopologicalSpace C] [CompactSpace F]
  [CompactSpace C] {F' : Set F} {C' : Set C}

/-- **Products of an acyclic pair with a compact space.** -/
theorem IsAcyclicPair.prod (h : IsAcyclicPair M C C') : IsAcyclicPair M (F × C) (univ ×ˢ C') :=
  fun i => subsingleton_cohomology_prod C' M (n := i + 1) (fun j _ => h j) (Nat.lt_succ_self i)

/-- **Products of pairs**: if `(C, C')` is acyclic, so is `(F × C, F' × C ∪ F × C')`. -/
theorem IsAcyclicPair.prodPair [T2Space F] [T2Space C] (h : IsAcyclicPair M C C')
    (hF : IsClosed F') (hC : IsClosed C') :
    IsAcyclicPair M (F × C) (F' ×ˢ univ ∪ univ ×ˢ C') := by
  have : CompactSpace F' := isCompact_iff_compactSpace.1 hF.isCompact
  have h₁ : IsAcyclicPair M (F × C) (univ ×ˢ C') := h.prod
  have h₂ : IsAcyclicPair M (F' × C) (univ ×ˢ C') := h.prod
  have hC₁ : IsClosed (univ ×ˢ C' : Set (F × C)) := isClosed_univ.prod hC
  have hA : IsClosed (F' ×ˢ univ ∪ univ ×ˢ C' : Set (F × C)) := (hF.prod isClosed_univ).union hC₁
  have hBA : (univ ×ˢ C' : Set (F × C)) ⊆ F' ×ˢ univ ∪ univ ×ˢ C' := subset_union_right
  let g : F' × C → F × C := Prod.map Subtype.val id
  have hg : IsClosedEmbedding g := hF.isClosedEmbedding_subtypeVal.prodMap .id
  have hrange : range g = F' ×ˢ univ := by
    rw [range_prodMap, Subtype.range_coe, range_id]
  have hin (i : ℕ) : Subsingleton (cohomologyIn PUnit.{1} (F × C) hBA M i) := by
    have h₃ := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i hg hC₁ hBA
      (hrange ▸ subset_union_left) (hrange ▸ subset_rfl) (B' := univ ×ˢ C') rfl
    have := h₂ i
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M i (univ ×ˢ C' : Set (F' × C))
    have : Subsingleton (cohomologyIn PUnit.{1} (F' × C)
        (subset_univ (univ ×ˢ C' : Set (F' × C))) M i) :=
      ((ConcreteCategory.isIso_iff_bijective _).1 this).2.subsingleton
    exact h₃.1.subsingleton
  intro i
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have := h₁ i
  rcases i with _ | i
  · exact injective_cohomologyMapOfSubset_zero .rel hBA M (Subsingleton.elim _ _)
  · obtain ⟨y, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M i x).1
      (Subsingleton.elim _ _)
    have := hin i
    rw [Subsingleton.elim y 0, map_zero]

end Prod

end TopComb.Cech
