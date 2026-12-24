module

public import TopComb.Cech.ThomMaps
public import TopComb.Cech.StrongExcision
public import TopComb.CechBorel.DualityTotal

/-!
# The Leray–Hirsch map in Čech cohomology

Let `p : E → Z` be continuous, `S ⊆ E` closed, `H = ⨁ H j` a graded module over a commutative ring
`R` and `θ : H j → Ȟʲ(E, S; R)` a homomorphism of degree zero. For `K ⊆ Z` the
**Leray–Hirsch map** is

`Φ_K : Ȟ^*(Z, K; R) ⊗ H → Ȟ^*(E, S ∪ p⁻¹K; R)`, `x ⊗ h ↦ p^*x ∪ θ(h)`

(`TopComb.Cech.lhMap`), where `p^*x ∪ θ(h) = (-1)^{|x||h|} θ(h) ∪ p^*x`. For closed sets
`K₂ ⊆ K₁ ⊆ Z` there is the analogous map `Φ_{K₁,K₂}` of the groups of the pairs `(K₁, K₂)` in `Z`
and `(S ∪ p⁻¹K₁, S ∪ p⁻¹K₂)` in `E` (`TopComb.Cech.lhMapIn`). These maps commute with the maps of
the exact sequences of the triples `(Z, K₁, K₂)` and `(E, S ∪ p⁻¹K₁, S ∪ p⁻¹K₂)`. If `H` is flat,
the five lemma shows: if `Φ_{K₁,K₂}` is bijective, then `Φ_{K₁}` is bijective if and only if
`Φ_{K₂}` is (`TopComb.Cech.IsLerayHirsch.of_in_left`, `TopComb.Cech.IsLerayHirsch.of_in_right`).
This is the induction step of the Leray–Hirsch theorem, Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.1.4 (p. 372).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct

universe u v w

namespace TopComb.Cech

variable (R : Type v) [CommRing R]

/-- The Čech cohomology group `Ȟⁿ(X, A; R)` with coefficients in a commutative ring. -/
abbrev RelCohomology (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type (max u v) :=
  cohomology PUnit.{1} X A (Smith.fieldCoeff.{v, u} R) n

/-- The Čech cohomology group `Ȟⁿ_X(A, B; R)` of a pair `B ⊆ A` in `X`. -/
abbrev RelCohomologyIn (X : Type u) [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) (n : ℕ) :
    Type (max u v) :=
  cohomologyIn PUnit.{1} X hBA (Smith.fieldCoeff.{v, u} R) n

variable {R} {E Z : Type u} [TopologicalSpace E] [TopologicalSpace Z] {p : E → Z}
  (hp : Continuous p) {S : Set E} (hS : IsClosed S) {H : ℕ → Type w} [∀ j, AddCommGroup (H j)]
  [∀ j, Module R (H j)] (θ : ∀ j, H j →ₗ[R] RelCohomology R E S j)

section Maps

/-- **The product** `Ȟⁱ(Z, K; R) × H j → Ȟⁱ⁺ʲ(E, S ∪ p⁻¹K; R)`, `(x, h) ↦ p^*x ∪ θ(h)`, written as
`(-1)^{ij} θ(h) ∪ p^*x`. -/
def lhCup (K : Set Z) (i j : ℕ) :
    RelCohomology R Z K i →ₗ[R] H j →ₗ[R] RelCohomology R E (S ∪ p ⁻¹' K) (i + j) :=
  (-1 : R) ^ (i * j) • (((cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
    (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) (Nat.add_comm j i)).flip ∘ₗ
      (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
        (subset_rfl : p ⁻¹' K ⊆ _)).hom).compl₂ (θ j))

theorem lhCup_apply (K : Set Z) (i j : ℕ) (x : RelCohomology R Z K i) (h : H j) :
    lhCup hp θ K i j x h = (-1 : R) ^ (i * j) •
      cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
        (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) (Nat.add_comm j i) (θ j h)
        ((cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
          (subset_rfl : p ⁻¹' K ⊆ _)).hom x) :=
  rfl

/-- **The Leray–Hirsch map** `Φ_K : Ȟ^*(Z, K; R) ⊗ H → Ȟ^*(E, S ∪ p⁻¹K; R)`,
`x ⊗ h ↦ p^*x ∪ θ(h)`. -/
def lhMap (K : Set Z) : (⨁ i, RelCohomology R Z K i) ⊗[R] (⨁ j, H j) →ₗ[R]
    ⨁ n, RelCohomology R E (S ∪ p ⁻¹' K) n :=
  totalPairing (lhCup hp θ K)

/-- The Leray–Hirsch map `Φ_K` is bijective. -/
def IsLerayHirsch (K : Set Z) : Prop :=
  Function.Bijective (lhMap hp θ K)

variable [ParacompactSpace E] [T2Space E] {K₁ K₂ : Set Z} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
  (hK : K₂ ⊆ K₁)

/-- **The product for a pair in the base**, `(x, h) ↦ p^*x ∪ θ(h)` for `x ∈ Ȟⁱ_Z(K₁, K₂; R)`. -/
def lhCupIn (i j : ℕ) : RelCohomologyIn R Z hK i →ₗ[R] H j →ₗ[R]
    RelCohomologyIn R E (union_subset_union_right S (preimage_mono (f := p) hK)) (i + j) :=
  (-1 : R) ^ (i * j) • (((cupInUnion (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) hS
    (hK₁.preimage hp) (hK₂.preimage hp) (preimage_mono (f := p) hK) (Nat.add_comm j i)).flip ∘ₗ
      (cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
        (preimage_mono (f := p) hK) hK subset_rfl subset_rfl).hom).compl₂ (θ j))

theorem lhCupIn_apply (i j : ℕ) (x : RelCohomologyIn R Z hK i) (h : H j) :
    lhCupIn hp hS θ hK₁ hK₂ hK i j x h = (-1 : R) ^ (i * j) •
      cupInUnion (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) hS (hK₁.preimage hp)
        (hK₂.preimage hp) (preimage_mono (f := p) hK) (Nat.add_comm j i) (θ j h)
        ((cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
          (preimage_mono (f := p) hK) hK subset_rfl subset_rfl).hom x) :=
  rfl

/-- **The Leray–Hirsch map of a pair in the base**
`Φ_{K₁,K₂} : Ȟ_Z^*(K₁, K₂; R) ⊗ H → Ȟ_E^*(S ∪ p⁻¹K₁, S ∪ p⁻¹K₂; R)`. -/
def lhMapIn : (⨁ i, RelCohomologyIn R Z hK i) ⊗[R] (⨁ j, H j) →ₗ[R]
    ⨁ n, RelCohomologyIn R E (union_subset_union_right S (preimage_mono (f := p) hK)) n :=
  totalPairing (lhCupIn hp hS θ hK₁ hK₂ hK)

/-- The Leray–Hirsch map `Φ_{K₁,K₂}` is bijective. -/
def IsLerayHirschIn : Prop :=
  Function.Bijective (lhMapIn hp hS θ hK₁ hK₂ hK)

omit [ParacompactSpace E] [T2Space E] in
/-- **The products commute with the restrictions** `j^* : Ȟ(Z, K₁) → Ȟ(Z, K₂)`. -/
theorem cohomologyMapOfSubset_lhCup (i j : ℕ) (x : RelCohomology R Z K₁ i) (h : H j) :
    (cohomologyMapOfSubset PUnit.{1} .rel (union_subset_union_right S (preimage_mono (f := p) hK))
        (Smith.fieldCoeff.{v, u} R) (i + j)).hom (lhCup hp θ K₁ i j x h) =
      lhCup hp θ K₂ i j ((cohomologyMapOfSubset PUnit.{1} .rel hK _ i).hom x) h := by
  rw [lhCup_apply, lhCup_apply, map_smul, cohomologyMapOfSubset_cup _ _
    (subset_rfl : S ∪ p ⁻¹' K₂ ⊆ _) (subset_refl S) (preimage_mono (f := p) hK),
    cohomologyMapOfSubset_refl]
  congr 2
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyMapOfSubset (k := .rel) (M := Smith.fieldCoeff.{v, u} R) (n := i)
      (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) x

/-- **The products commute with** `i^* : Ȟ(Z, K₂) → Ȟ_Z(K₁, K₂)`. -/
theorem cohomologyToIn_lhCup (i j : ℕ) (x : RelCohomology R Z K₂ i) (h : H j) :
    (cohomologyToIn PUnit.{1} .rel (union_subset_union_right S (preimage_mono (f := p) hK))
        (Smith.fieldCoeff.{v, u} R) (i + j)).hom (lhCup hp θ K₂ i j x h) =
      lhCupIn hp hS θ hK₁ hK₂ hK i j ((cohomologyToIn PUnit.{1} .rel hK _ i).hom x) h := by
  rw [lhCup_apply, lhCupIn_apply, map_smul,
    cohomologyToIn_cupInUnion _ hS (hK₁.preimage hp) (hK₂.preimage hp)]
  congr 2
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyToIn (k := .rel) (M := Smith.fieldCoeff.{v, u} R) (n := i)
      (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) x

/-- **The products commute with the connecting maps** of the triples; the two sides lie in the
groups of the equal degrees `i + j + 1` and `i + 1 + j`. -/
theorem lof_cohomologyInConnecting_lhCupIn (i j : ℕ) (x : RelCohomologyIn R Z hK i) (h : H j) :
    DirectSum.lof R ℕ (RelCohomology R E (S ∪ p ⁻¹' K₁)) (i + j + 1)
        ((cohomologyInConnecting PUnit.{1} .rel
          (union_subset_union_right S (preimage_mono (f := p) hK)) (Smith.fieldCoeff.{v, u} R)
          (i + j)).hom (lhCupIn hp hS θ hK₁ hK₂ hK i j x h)) =
      DirectSum.lof R ℕ (RelCohomology R E (S ∪ p ⁻¹' K₁)) (i + 1 + j)
        (lhCup hp θ K₁ (i + 1) j ((cohomologyInConnecting PUnit.{1} .rel hK _ i).hom x) h) := by
  have key : ∀ (n : ℕ) (e₁ : j + (i + 1) = n) (e₂ : j + (i + 1) = i + 1 + j)
      (y : RelCohomology R E (p ⁻¹' K₁) (i + 1)),
      DirectSum.lof R ℕ (RelCohomology R E (S ∪ p ⁻¹' K₁)) n
        (cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
          (subset_rfl : S ∪ p ⁻¹' K₁ ⊆ S ∪ p ⁻¹' K₁) e₁ (θ j h) y) =
      DirectSum.lof R ℕ (RelCohomology R E (S ∪ p ⁻¹' K₁)) (i + 1 + j)
        (cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
          (subset_rfl : S ∪ p ⁻¹' K₁ ⊆ S ∪ p ⁻¹' K₁) e₂ (θ j h) y) := by
    intro n e₁ e₂ y
    obtain rfl : n = i + 1 + j := e₁.symm.trans e₂
    rfl
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (k := .rel) (M := Smith.fieldCoeff.{v, u} R)
      (n := i) (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [lhCupIn_apply, map_smul, cohomologyInConnecting_cupInUnion _ hS (hK₁.preimage hp)
    (hK₂.preimage hp) _ _ (by omega : j + (i + 1) = i + j + 1), hc, lhCup_apply,
    ← Int.cast_smul_eq_zsmul R, smul_smul, map_smul, map_smul, key _ _ (by omega)]
  congr 1
  push_cast
  rw [← pow_add]
  congr 1
  ring

end Maps

section Steps

variable [ParacompactSpace E] [T2Space E] {K₁ K₂ : Set Z} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
  (hK : K₂ ⊆ K₁)

/-- The total maps of the sequence of a triple `(X, A, B)`. -/
abbrev totalRestrict {X : Type u} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (⨁ i, RelCohomology R X A i) →ₗ[R] ⨁ i, RelCohomology R X B i :=
  DirectSum.lmap fun i => (cohomologyMapOfSubset PUnit.{1} .rel hBA (Smith.fieldCoeff.{v, u} R)
    i).hom

@[inherit_doc totalRestrict]
abbrev totalToIn {X : Type u} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (⨁ i, RelCohomology R X B i) →ₗ[R] ⨁ i, RelCohomologyIn R X hBA i :=
  DirectSum.lmap fun i => (cohomologyToIn PUnit.{1} .rel hBA (Smith.fieldCoeff.{v, u} R) i).hom

@[inherit_doc totalRestrict]
abbrev totalConnecting {X : Type u} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (⨁ i, RelCohomologyIn R X hBA i) →ₗ[R] ⨁ i, RelCohomology R X A i :=
  totalShiftMap fun i =>
    (cohomologyInConnecting PUnit.{1} .rel hBA (Smith.fieldCoeff.{v, u} R) i).hom

theorem exact_totalRestrict_totalToIn {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hBA : B ⊆ A) : Function.Exact (totalRestrict (R := R) hBA) (totalToIn hBA) :=
  exact_lmap fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA _ i

theorem exact_totalToIn_totalConnecting {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hBA : B ⊆ A) : Function.Exact (totalToIn (R := R) hBA) (totalConnecting hBA) :=
  exact_lmap_totalShiftMap fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hBA _ i

theorem exact_totalConnecting_totalRestrict {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hBA : B ⊆ A) : Function.Exact (totalConnecting (R := R) hBA) (totalRestrict hBA) :=
  exact_totalShiftMap_lmap (fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA _ i)
    (injective_cohomologyMapOfSubset_zero .rel hBA _)

omit [ParacompactSpace E] [T2Space E] in
theorem totalRestrict_lhMap : totalRestrict (union_subset_union_right S (preimage_mono hK)) ∘ₗ
    lhMap hp θ K₁ = lhMap hp θ K₂ ∘ₗ (totalRestrict hK).rTensor (⨁ j, H j) := by
  refine tensor_total_ext fun i j x h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, DirectSum.lmap_lof,
    lhMap, totalPairing_lof, lhMap, totalPairing_lof, DirectSum.lmap_lof]
  exact congrArg _ (cohomologyMapOfSubset_lhCup hp θ hK i j x h)

theorem totalToIn_lhMap : totalToIn (union_subset_union_right S (preimage_mono hK)) ∘ₗ
    lhMap hp θ K₂ = lhMapIn hp hS θ hK₁ hK₂ hK ∘ₗ (totalToIn hK).rTensor (⨁ j, H j) := by
  refine tensor_total_ext fun i j x h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, DirectSum.lmap_lof,
    lhMap, totalPairing_lof, lhMapIn, totalPairing_lof, DirectSum.lmap_lof]
  exact congrArg _ (cohomologyToIn_lhCup hp hS θ hK₁ hK₂ hK i j x h)

theorem totalConnecting_lhMapIn :
    totalConnecting (union_subset_union_right S (preimage_mono hK)) ∘ₗ
      lhMapIn hp hS θ hK₁ hK₂ hK = lhMap hp θ K₁ ∘ₗ (totalConnecting hK).rTensor (⨁ j, H j) := by
  refine tensor_total_ext fun i j x h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, totalShiftMap_lof,
    lhMap, totalPairing_lof, lhMapIn, totalPairing_lof, totalShiftMap_lof]
  exact lof_cohomologyInConnecting_lhCupIn hp hS θ hK₁ hK₂ hK i j x h

variable [Module.Flat R (⨁ j, H j)]

variable {hp θ} in
/-- **The Leray–Hirsch property passes from `K₁` to `K₂`** when it holds for `(K₁, K₂)`, by the
five lemma. -/
theorem IsLerayHirsch.of_in_left (h₁ : IsLerayHirsch hp θ K₁)
    (h : IsLerayHirschIn hp hS θ hK₁ hK₂ hK) : IsLerayHirsch hp θ K₂ :=
  bijective_of_triangle (exact_totalRestrict_totalToIn hK) (exact_totalToIn_totalConnecting hK)
    (exact_totalConnecting_totalRestrict hK) (exact_totalRestrict_totalToIn _)
    (exact_totalConnecting_totalRestrict _) (totalRestrict_lhMap hp θ hK)
    (totalToIn_lhMap hp hS θ hK₁ hK₂ hK) (totalConnecting_lhMapIn hp hS θ hK₁ hK₂ hK)
    (exact_totalToIn_totalConnecting _) h₁ h

variable {hp θ} in
/-- **The Leray–Hirsch property passes from `K₂` to `K₁`** when it holds for `(K₁, K₂)`, by the
five lemma. -/
theorem IsLerayHirsch.of_in_right (h₂ : IsLerayHirsch hp θ K₂)
    (h : IsLerayHirschIn hp hS θ hK₁ hK₂ hK) : IsLerayHirsch hp θ K₁ :=
  bijective_of_triangle (exact_totalConnecting_totalRestrict hK)
    (exact_totalRestrict_totalToIn hK) (exact_totalToIn_totalConnecting hK)
    (exact_totalConnecting_totalRestrict _) (exact_totalToIn_totalConnecting _)
    (totalConnecting_lhMapIn hp hS θ hK₁ hK₂ hK) (totalRestrict_lhMap hp θ hK)
    (totalToIn_lhMap hp hS θ hK₁ hK₂ hK) (exact_totalRestrict_totalToIn _) h h₂

end Steps

theorem subsingleton_total (h : ∀ n, Subsingleton (RelCohomology R E S n)) :
    Subsingleton (⨁ n, RelCohomology R E S n) :=
  ⟨fun _ _ => DFinsupp.ext fun n => (h n).elim _ _⟩

theorem subsingleton_tensorProduct {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] [Subsingleton M] : Subsingleton (M ⊗[R] N) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z with
  | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- **The Leray–Hirsch map is bijective for `K = Z`**: both sides vanish. -/
theorem isLerayHirsch_of_eq_univ {K : Set Z} (hK : K = univ) : IsLerayHirsch hp θ K := by
  have h₁ : Subsingleton (⨁ n, RelCohomology R Z K n) :=
    subsingleton_total fun n => subsingleton_cohomology_of_eq_univ hK _ _ n
  have h₂ : Subsingleton (⨁ n, RelCohomology R E (S ∪ p ⁻¹' K) n) :=
    subsingleton_total fun n => subsingleton_cohomology_of_eq_univ
      (by rw [hK, preimage_univ, union_univ]) _ _ n
  have h₃ : Subsingleton ((⨁ n, RelCohomology R Z K n) ⊗[R] (⨁ j, H j)) :=
    subsingleton_tensorProduct
  exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end TopComb.Cech
