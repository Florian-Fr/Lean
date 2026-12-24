module

public import TopComb.EulerCharacteristic.Basic
public import TopComb.Cech.ConvexUnions
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.TripleExcision

@[expose] public section

/-!
# Additivity of the Euler characteristic of pairs

Pairs `(X, A)` with `A` closed in a Hausdorff space `X`; *finite type* means that the integral Čech
cohomology is finitely generated in every degree and zero in large degrees.

* `Cech.eulerChar_triple`: `χ(X, B) = χ(X, A) + χ(A, B)` for `B ⊆ A ⊆ X`, with the statements
  `Cech.cohomologyFG_triple_middle`, `Cech.cohomologyFG_triple_subspace`,
  `Cech.cohomologyFG_triple_quotient` on finite type.
* `Cech.relHomeomorphEquiv`: for a map `g : Y → X` of compact Hausdorff spaces and closed `A ⊆ X`
  with `X = g(Y) ∪ A`, injective off `g⁻¹(A)`, an isomorphism `Ȟⁱ(X, A; M) ≅ Ȟⁱ(Y, g⁻¹(A); M)`;
  hence `Cech.eulerChar_eq_of_relHomeomorph` and `Cech.cohomologyFG_iff_of_relHomeomorph`.
* `Cech.eulerChar_filtration`: for closed sets `∅ = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_n = X` the Euler
  characteristic of `X` is the sum of those of the pairs `(Fᵢ₊₁, Fᵢ)`.
* `Cech.eulerChar_of_contractibleSpace`, `Cech.eulerChar_of_finite`: the value `1` for
  contractible spaces and the number of points for finite discrete spaces.
-/

noncomputable section

open Set Topology CategoryTheory

universe u v

namespace TopComb.Cech

section Triple

variable {X : Type u} [TopologicalSpace X] [T2Space X] {A B : Set X}

/-- **Finite type of a pair in a closed subspace**: the groups `Ȟ*_X(A, B; M)` are finitely
generated and zero in large degrees exactly when those of the pair `(A, B)` are. -/
theorem gradedFG_cohomologyIn_iff {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (hA : IsClosed A) (hBA : B ⊆ A) :
    GradedFG R (fun i => cohomologyIn PUnit.{1} X hBA M i) ↔
      CohomologyFG ↥A (Subtype.val ⁻¹' B) M :=
  ⟨fun h => h.of_linearEquiv fun i => (cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv,
    fun h => GradedFG.of_linearEquiv h fun i =>
      (cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv.symm⟩

/-- **Finite type in a triple, the middle pair**: if `(X, A)` and `(A, B)` are of finite type, so
is `(X, B)`. -/
theorem cohomologyFG_triple_middle (hA : IsClosed A) (hBA : B ⊆ A)
    (h₁ : CohomologyFG X A intCoeff.{u}) (h₂ : CohomologyFG ↥A (Subtype.val ⁻¹' B) intCoeff.{u}) :
    CohomologyFG X B intCoeff.{u} :=
  h₁.of_triple_middle hBA ((gradedFG_cohomologyIn_iff _ hA hBA).2 h₂)

/-- **Finite type in a triple, the subspace**: if `(X, A)` and `(X, B)` are of finite type, so is
`(A, B)`. -/
theorem cohomologyFG_triple_subspace (hA : IsClosed A) (hBA : B ⊆ A)
    (h₁ : CohomologyFG X A intCoeff.{u}) (h₂ : CohomologyFG X B intCoeff.{u}) :
    CohomologyFG ↥A (Subtype.val ⁻¹' B) intCoeff.{u} :=
  (gradedFG_cohomologyIn_iff _ hA hBA).1 (h₁.of_triple_right hBA h₂)

/-- **Finite type in a triple, the quotient**: if `(X, B)` and `(A, B)` are of finite type, so is
`(X, A)`. -/
theorem cohomologyFG_triple_quotient (hA : IsClosed A) (hBA : B ⊆ A)
    (h₁ : CohomologyFG X B intCoeff.{u}) (h₂ : CohomologyFG ↥A (Subtype.val ⁻¹' B) intCoeff.{u}) :
    CohomologyFG X A intCoeff.{u} :=
  GradedFG.of_longExact_left
    (fun i => (cohomologyMapOfSubset PUnit.{1} .rel hBA intCoeff.{u} i).hom)
    (fun i => (cohomologyInConnecting PUnit.{1} .rel hBA intCoeff.{u} i).hom)
    (injective_cohomologyMapOfSubset_zero .rel hBA intCoeff.{u})
    (fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA intCoeff.{u} i) h₁
    ((gradedFG_cohomologyIn_iff _ hA hBA).2 h₂)

/-- **Additivity of the Euler characteristic**: `χ(X, B) = χ(X, A) + χ(A, B)` for `B ⊆ A ⊆ X`
with `A` closed, when `(X, A)` and `(A, B)` are of finite type. -/
theorem eulerChar_triple (hA : IsClosed A) (hBA : B ⊆ A)
    (h₁ : CohomologyFG X A intCoeff.{u}) (h₂ : CohomologyFG ↥A (Subtype.val ⁻¹' B) intCoeff.{u}) :
    eulerChar X B = eulerChar X A + eulerChar ↥A (Subtype.val ⁻¹' B) := by
  have h₃ := cohomologyFG_triple_middle hA hBA h₁ h₂
  rw [eulerChar_eq_mod 2 h₁, eulerChar_eq_mod 2 h₂, eulerChar_eq_mod 2 h₃]
  set M := Smith.fieldCoeff.{0, u} (ZMod 2)
  have hin := (gradedFG_cohomologyIn_iff M hA hBA).2 (gradedFG_cohomology_mod 2 h₂)
  have hsub : gradedEulerChar (ZMod 2)
      (fun j => (cohomology PUnit.{1} ↥A (Subtype.val ⁻¹' B) M j : Type u)) =
      gradedEulerChar (ZMod 2) (fun j => (cohomologyIn PUnit.{1} X hBA M j : Type u)) :=
    finsum_congr fun i => by
      rw [(cohomologyInIsoOfClosedPair hBA M i hA).toLinearEquiv.finrank_eq]
  rw [hsub]
  obtain ⟨n₁, hn₁⟩ := (gradedFG_cohomology_mod 2 h₁).2
  obtain ⟨n₂, hn₂⟩ := hin.2
  obtain ⟨n₃, hn₃⟩ := (gradedFG_cohomology_mod 2 h₃).2
  have := (gradedFG_cohomology_mod 2 h₁).1
  have := (gradedFG_cohomology_mod 2 h₃).1
  have := hin.1
  exact gradedEulerChar_of_exact_up (k := ZMod 2)
    (A := fun i => (cohomology PUnit.{1} X A M i : Type u))
    (B := fun i => (cohomology PUnit.{1} X B M i : Type u))
    (C := fun i => (cohomologyIn PUnit.{1} X hBA M i : Type u))
    (fun i => (cohomologyMapOfSubset PUnit.{1} .rel hBA M i).hom)
    (fun i => (cohomologyToIn PUnit.{1} .rel hBA M i).hom)
    (fun i => (cohomologyInConnecting PUnit.{1} .rel hBA M i).hom)
    (fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i)
    (fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M i)
    (fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M i)
    (injective_cohomologyMapOfSubset_zero .rel hBA M) (n₁ + n₂ + n₃ + 1)
    (fun i hi => hn₁ i (by omega)) (fun i hi => hn₃ i (by omega)) (fun i hi => hn₂ i (by omega))

end Triple

section RelHomeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The Euler characteristic depends only on the groups `Ȟⁱ(X, A; ℤ)`.** -/
theorem eulerChar_congr {A : Set X} {B : Set Y}
    (e : ∀ i, cohomology PUnit.{1} X A intCoeff.{u} i ≃ₗ[ℤ] cohomology PUnit.{1} Y B
      intCoeff.{u} i) : eulerChar X A = eulerChar Y B :=
  finsum_congr fun i => by rw [(e i).finrank_eq]

/-- **Homeomorphic pairs have the same Euler characteristic.** -/
theorem eulerChar_eq_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : e ⁻¹' B = A) :
    eulerChar X A = eulerChar Y B :=
  (eulerChar_congr fun i => (cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e h).toLinearEquiv).symm

/-- **Finite type is invariant under homeomorphisms of pairs.** -/
theorem cohomologyFG_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : e ⁻¹' B = A)
    (hY : CohomologyFG Y B intCoeff.{u}) : CohomologyFG X A intCoeff.{u} :=
  GradedFG.of_linearEquiv hY fun i =>
    (cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e h).toLinearEquiv

/-- **Homeomorphic pairs are of finite type together.** -/
theorem cohomologyFG_iff_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : e ⁻¹' B = A) :
    CohomologyFG X A intCoeff.{u} ↔ CohomologyFG Y B intCoeff.{u} :=
  ⟨fun hX => GradedFG.of_linearEquiv hX fun i =>
      (cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e h).toLinearEquiv.symm,
    cohomologyFG_of_homeomorph e h⟩

/-- **Homotopy equivalent paracompact Hausdorff spaces have the same Euler characteristic.** -/
theorem eulerChar_eq_of_homotopyEquiv [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : eulerChar X ∅ = eulerChar Y ∅ :=
  (eulerChar_congr fun i =>
    (cohomologyIsoOfHomotopyEquiv .rel intCoeff.{u} i e).toLinearEquiv).symm

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- **Relative homeomorphisms onto a complement**: for a map `g : Y → X` of compact Hausdorff
spaces, a closed set `A ⊆ X` with `X = g(Y) ∪ A` and `B = g⁻¹(A)`, if `g` is injective off `B`,
then `Ȟⁱ(X, A; M) ≅ Ȟⁱ(Y, B; M)`. -/
def relHomeomorphEquiv {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ) {g : Y → X}
    (hg : Continuous g) {A : Set X} (hA : IsClosed A) (hcov : range g ∪ A = univ)
    (hinj : InjOn g (g ⁻¹' A)ᶜ) :
    cohomology PUnit.{1} X A M i ≃ₗ[R] cohomology PUnit.{1} Y (g ⁻¹' A) M i :=
  have hR : IsClosed (range g) := (isCompact_range hg).isClosed
  have : CompactSpace ↥(range g) := isCompact_iff_compactSpace.1 hR.isCompact
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M i A
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M i (Subtype.val ⁻¹' A : Set ↥(range g))
  (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ A) M i)).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofBijective (cohomologyInMap (G := PUnit.{1}) .rel M i continuous_subtype_val
      (punit_equivariant _) (subset_univ (Subtype.val ⁻¹' A : Set ↥(range g))) (subset_univ A)
      (fun _ _ => mem_univ _) subset_rfl).hom
      (bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i
        hR.isClosedEmbedding_subtypeVal hA (subset_univ A) (subset_univ _)
        (by rw [Subtype.range_coe, hcov]) rfl) ≪≫ₗ
    (asIso (cohomologyToIn PUnit.{1} .rel
      (subset_univ (Subtype.val ⁻¹' A : Set ↥(range g))) M i)).toLinearEquiv.symm ≪≫ₗ
    LinearEquiv.ofBijective (cohomologyMap .rel M i (hg.subtype_mk fun y => mem_range_self y)
      (fun _ _ => rfl) (A := g ⁻¹' A) (B := Subtype.val ⁻¹' A) subset_rfl).hom
      (bijective_cohomologyMap_of_relHomeomorph M i (hg.subtype_mk fun y => mem_range_self y)
        (fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩) rfl
        fun _ ha _ hb h => hinj ha hb (Subtype.ext_iff.1 h))

/-- **Relative homeomorphisms preserve the Euler characteristic**: for a map `g : Y → X` of compact
Hausdorff spaces and a closed set `A ⊆ X` with `X = g(Y) ∪ A`, injective off `g⁻¹(A)`,
`χ(Y, g⁻¹(A)) = χ(X, A)`. -/
theorem eulerChar_eq_of_relHomeomorph {g : Y → X} (hg : Continuous g) {A : Set X}
    (hA : IsClosed A) (hcov : range g ∪ A = univ) (hinj : InjOn g (g ⁻¹' A)ᶜ) :
    eulerChar Y (g ⁻¹' A) = eulerChar X A :=
  (eulerChar_congr fun i => relHomeomorphEquiv intCoeff.{u} i hg hA hcov hinj).symm

/-- **Relative homeomorphisms preserve finite type.** -/
theorem cohomologyFG_iff_of_relHomeomorph {g : Y → X} (hg : Continuous g) {A : Set X}
    (hA : IsClosed A) (hcov : range g ∪ A = univ) (hinj : InjOn g (g ⁻¹' A)ᶜ) :
    CohomologyFG Y (g ⁻¹' A) intCoeff.{u} ↔ CohomologyFG X A intCoeff.{u} :=
  ⟨fun h => GradedFG.of_linearEquiv h fun i =>
      (relHomeomorphEquiv intCoeff.{u} i hg hA hcov hinj).symm,
    fun h => GradedFG.of_linearEquiv h fun i => relHomeomorphEquiv intCoeff.{u} i hg hA hcov hinj⟩

end RelHomeomorph

section Values

/-- **The pair `(X, X)` is of finite type**, all its groups being zero. -/
theorem cohomologyFG_univ (X : Type u) [TopologicalSpace X] :
    CohomologyFG X univ intCoeff.{u} :=
  have h := fun i => subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (rfl : (univ : Set X) =
    univ) .rel intCoeff.{u} i
  GradedFG.mk (fun i => have := h i; inferInstance) (n := 0) fun i _ => h i

/-- **The Euler characteristic of the pair `(X, X)` is `0`.** -/
@[simp]
theorem eulerChar_univ (X : Type u) [TopologicalSpace X] : eulerChar X univ = 0 := by
  rw [eulerChar_eq_sum 0 fun i _ => subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (rfl : (univ : Set X) = univ) .rel intCoeff.{u} i, Finset.range_zero, Finset.sum_empty]

/-- **Pairs of an empty space are of finite type.** -/
theorem cohomologyFG_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] (A : Set X) :
    CohomologyFG X A intCoeff.{u} := by
  rw [show A = univ from eq_univ_of_forall isEmptyElim]
  exact cohomologyFG_univ X

/-- **The Euler characteristic of the empty space is `0`.** -/
theorem eulerChar_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] (A : Set X) :
    eulerChar X A = 0 := by
  rw [show A = univ from eq_univ_of_forall isEmptyElim, eulerChar_univ]

/-- **Contractible spaces are of finite type.** -/
theorem cohomologyFG_of_contractibleSpace (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [ContractibleSpace X] : CohomologyFG X ∅ intCoeff.{u} := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := X)
  let e' : ContinuousMap.HomotopyEquiv X PUnit.{u + 1} :=
    e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv
  refine GradedFG.of_linearEquiv (V := fun i => cohomology PUnit.{1} PUnit.{u + 1} ∅ intCoeff.{u} i)
    ?_ fun i => (cohomologyIsoOfHomotopyEquiv .rel intCoeff.{u} i e').toLinearEquiv
  refine GradedFG.mk (fun i => module_finite_cohomology_point _ i) (n := 0) fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{u} j)

/-- **The Euler characteristic of a contractible space is `1`.** -/
theorem eulerChar_of_contractibleSpace (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [ContractibleSpace X] : eulerChar X ∅ = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := X)
  let e' : ContinuousMap.HomotopyEquiv X PUnit.{u + 1} :=
    e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv
  rw [eulerChar_eq_of_homotopyEquiv e', eulerChar_eq_mod 2 (cohomologyFG_of_contractibleSpace _),
    gradedEulerChar_eq_sum 1 fun i hi => ?_]
  · have h₁ := one_le_rankENat_cohomology_point.{u} (p := 2)
    have h₂ := rankENat_cohomology_point_le.{u} 2
    have h : rankENat (ZMod 2) (cohomology PUnit.{1} PUnit.{u + 1} ∅
        (Smith.fieldCoeff.{0, u} (ZMod 2)) 0) = 1 := h₂.antisymm h₁
    have h' : Module.finrank (ZMod 2) (cohomology PUnit.{1} PUnit.{u + 1} ∅
        (Smith.fieldCoeff.{0, u} (ZMod 2)) 0) = 1 := by
      rw [Module.finrank, Cardinal.toENat_eq_one.1 h, Cardinal.one_toNat]
    simp [h']
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hi)
    exact ModuleCat.subsingleton_of_isZero (isZero_cohomology_point _ j)

end Values

section Filtration

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **Additivity along a filtration**: for closed sets `F₀ ⊆ F₁ ⊆ ⋯` of a Hausdorff space such that
the pairs `(Fᵢ₊₁, Fᵢ)`, `i < n`, are of finite type, `(F_n, F₀)` is of finite type and its Euler
characteristic is the sum of those of the pairs `(Fᵢ₊₁, Fᵢ)`. -/
theorem eulerChar_filtration (F : ℕ → Set X) (hF : ∀ i, IsClosed (F i)) (hmono : Monotone F)
    (n : ℕ) (hfg : ∀ i < n, CohomologyFG ↥(F (i + 1)) (Subtype.val ⁻¹' F i) intCoeff.{u}) :
    CohomologyFG ↥(F n) (Subtype.val ⁻¹' F 0) intCoeff.{u} ∧
      eulerChar ↥(F n) (Subtype.val ⁻¹' F 0) =
        ∑ i ∈ Finset.range n, eulerChar ↥(F (i + 1)) (Subtype.val ⁻¹' F i) := by
  induction n with
  | zero =>
    rw [show (Subtype.val ⁻¹' F 0 : Set ↥(F 0)) = univ from eq_univ_of_forall fun x => x.2,
      eulerChar_univ]
    exact ⟨cohomologyFG_univ _, by simp⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi => hfg i (by omega)
    have h := hfg n (by omega)
    have hsub : F n ⊆ F (n + 1) := hmono n.le_succ
    let e : ↥(Subtype.val ⁻¹' F n : Set ↥(F (n + 1))) ≃ₜ ↥(F n) :=
      preimageValHomeomorphOfSubset hsub
    have hA : IsClosed (Subtype.val ⁻¹' F n : Set ↥(F (n + 1))) :=
      (hF n).preimage continuous_subtype_val
    have hBA : (Subtype.val ⁻¹' F 0 : Set ↥(F (n + 1))) ⊆ Subtype.val ⁻¹' F n :=
      preimage_mono (hmono n.zero_le)
    have he : e ⁻¹' (Subtype.val ⁻¹' F 0) =
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' F 0 : Set ↥(F (n + 1))) :
          Set ↥(Subtype.val ⁻¹' F n : Set ↥(F (n + 1)))) := by
      ext x; exact Iff.rfl
    have h₁' := cohomologyFG_of_homeomorph e he h₁
    refine ⟨cohomologyFG_triple_middle hA hBA h h₁', ?_⟩
    rw [eulerChar_triple hA hBA h h₁', eulerChar_eq_of_homeomorph e he, h₂,
      Finset.sum_range_succ, add_comm]

end Filtration

section Disjoint

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P Q : Set X}

/-- **Finite type of a disjoint union of two closed sets.** -/
theorem cohomologyFG_of_disjoint_union (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hcov : P ∪ Q = univ) (h₁ : CohomologyFG ↥P ∅ intCoeff.{u})
    (h₂ : CohomologyFG ↥Q ∅ intCoeff.{u}) :
    CohomologyFG X P intCoeff.{u} ∧ CohomologyFG X ∅ intCoeff.{u} ∧
      eulerChar X P = eulerChar ↥Q ∅ := by
  have : CompactSpace ↥Q := isCompact_iff_compactSpace.1 hQ.isCompact
  have hempty : (Subtype.val ⁻¹' P : Set ↥Q) = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hPQ.notMem_of_mem_left hx x.2
  have hc : range (Subtype.val : ↥Q → X) ∪ P = univ := by rw [Subtype.range_coe, union_comm, hcov]
  have h := (cohomologyFG_iff_of_relHomeomorph continuous_subtype_val hP hc
    Subtype.val_injective.injOn).1 (hempty ▸ h₂)
  refine ⟨h, cohomologyFG_triple_middle hP (empty_subset P) h h₁, ?_⟩
  rw [← eulerChar_eq_of_relHomeomorph continuous_subtype_val hP hc Subtype.val_injective.injOn,
    hempty]

/-- **The Euler characteristic of a disjoint union of two closed sets** is the sum of their Euler
characteristics. -/
theorem eulerChar_of_disjoint_union (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hcov : P ∪ Q = univ) (h₁ : CohomologyFG ↥P ∅ intCoeff.{u})
    (h₂ : CohomologyFG ↥Q ∅ intCoeff.{u}) :
    eulerChar X ∅ = eulerChar ↥P ∅ + eulerChar ↥Q ∅ := by
  obtain ⟨h, -, h'⟩ := cohomologyFG_of_disjoint_union hP hQ hPQ hcov h₁ h₂
  rw [eulerChar_triple hP (empty_subset P) h h₁, h', add_comm]
  rfl

/-- **The Euler characteristic of a finite discrete space** is its number of points. -/
theorem eulerChar_of_finite (T : Type u) [TopologicalSpace T] [T2Space T] [Finite T] :
    CohomologyFG T ∅ intCoeff.{u} ∧ eulerChar T ∅ = Nat.card T := by
  induction h : Nat.card T generalizing T with
  | zero =>
    have : IsEmpty T := (Nat.card_eq_zero.1 h).resolve_right (not_infinite_iff_finite.2 ‹_›)
    exact ⟨cohomologyFG_of_isEmpty T ∅, by rw [eulerChar_of_isEmpty]; rfl⟩
  | succ n ih =>
    have : Nonempty T := (Nat.card_pos_iff.1 (by omega)).1
    obtain ⟨t⟩ := this
    have hcard : Nat.card ↥({t}ᶜ : Set T) = n := by
      have := Set.ncard_add_ncard_compl ({t} : Set T)
      rw [Set.ncard_singleton, h] at this
      change Set.ncard _ = n
      omega
    obtain ⟨h₁, h₂⟩ := ih ↥({t}ᶜ : Set T) hcard
    have hc : IsClosed ({t}ᶜ : Set T) := (Set.toFinite _).isClosed
    have h₀ := cohomologyFG_of_contractibleSpace ↥({t} : Set T)
    refine ⟨(cohomologyFG_of_disjoint_union isClosed_singleton hc disjoint_compl_right
      (union_compl_self _) h₀ h₁).2.1, ?_⟩
    rw [eulerChar_of_disjoint_union isClosed_singleton hc disjoint_compl_right
      (union_compl_self _) h₀ h₁, h₂, eulerChar_of_contractibleSpace]
    push_cast
    ring

end Disjoint

end TopComb.Cech
