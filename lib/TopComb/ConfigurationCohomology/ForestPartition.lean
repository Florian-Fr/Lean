module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DFinsupp
public import TopComb.ConfigurationCohomology.ForestBasis

/-!
# The partition of a forest and bases in a fixed degree

A forest in the sense of `TopComb.ConfigurationCohomology.Forest` is a function `g` on
`{0, …, n - 1}` with `i ≤ g i`. This module relates the edges of `g` to the partition into connected
components.

## Main definitions and results

* `forestPartition g`: the partition into the components, `i` and `j` are equivalent if they have
  the same root.
* `forestPartition_le_iff`: the components lie in the blocks of `π` if and only if the edges do.
* `card_quotient_forestPartition_add_edgeCount`: the number of components and the number of edges
  have the sum `n`.
* `setoid_eq_of_le_of_card_eq`: a refinement of a partition with the same number of blocks is equal
  to it.
* `exists_basis_degree`: a homogeneous basis of a graded module gives a basis in every degree.
* `bijective_toModule_of_basis`: a map from a direct sum that carries the bases of the summands onto
  a basis is bijective.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.ConfigurationCohomology

/-! ### Components of a forest -/

section Partition

variable {n : ℕ} (g : Fin n → Fin n)

/-- The root of the component of a vertex. -/
def forestRoot (i : Fin n) : Fin n := g^[n] i

variable {g} (hg : ∀ i, i ≤ g i)

include hg in
theorem apply_iterate_eq_or_le (i : Fin n) (k : ℕ) :
    g (g^[k] i) = g^[k] i ∨ k ≤ (g^[k] i : ℕ) := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rw [iterate_succ_apply']
    by_cases h : g (g^[k] i) = g^[k] i
    · exact Or.inl (by rw [h, h])
    · refine Or.inr ?_
      have h₁ := ih.resolve_left h
      have h₂ : g^[k] i < g (g^[k] i) := lt_of_le_of_ne (hg _) (Ne.symm h)
      exact h₁.trans_lt h₂

include hg in
theorem apply_forestRoot (i : Fin n) : g (forestRoot g i) = forestRoot g i :=
  (apply_iterate_eq_or_le hg i n).resolve_right (not_le.2 (forestRoot g i).2)

theorem forestRoot_of_apply_eq {i : Fin n} (h : g i = i) : forestRoot g i = i :=
  iterate_fixed h n

include hg in
theorem forestRoot_apply (i : Fin n) : forestRoot g (g i) = forestRoot g i := by
  rw [forestRoot, ← iterate_succ_apply, iterate_succ_apply']
  exact apply_forestRoot hg i

variable (g) in
/-- The partition of the vertices into the components of a forest. -/
def forestPartition : Setoid (Fin n) := Setoid.ker (forestRoot g)

include hg in
/-- The components of a forest lie in the blocks of `π` if and only if its edges do. -/
theorem forestPartition_le_iff {π : Setoid (Fin n)} :
    forestPartition g ≤ π ↔ ∀ i, π i (g i) := by
  refine ⟨fun h i => h (Setoid.ker_def.2 (forestRoot_apply hg i).symm), fun h => ?_⟩
  have key (i : Fin n) : π i (forestRoot g i) := by
    have : ∀ k, π i (g^[k] i) := fun k => by
      induction k with
      | zero => exact π.refl i
      | succ k ih =>
        rw [iterate_succ_apply']
        exact π.trans ih (h _)
    exact this n
  intro i j hij
  have hij : forestRoot g i = forestRoot g j := hij
  exact π.trans (key i) (hij ▸ π.symm (key j))

include hg in
/-- The number of components of a forest and the number of its edges have the sum `n`. -/
theorem card_quotient_forestPartition_add_edgeCount :
    Nat.card (Quotient (forestPartition g)) + edgeCount g = n := by
  have h₁ : Set.range (forestRoot g) = {i | g i = i} := by
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      exact apply_forestRoot hg j
    · exact fun h => ⟨i, forestRoot_of_apply_eq h⟩
  have h₂ : Nat.card (Quotient (forestPartition g)) =
      (Finset.univ.filter fun i => g i = i).card := by
    rw [forestPartition, Nat.card_congr (Setoid.quotientKerEquivRange (forestRoot g)), h₁]
    exact Nat.subtype_card _ (by simp)
  rw [h₂, edgeCount, Finset.card_filter_add_card_filter_not]
  simp

end Partition

/-- A refinement of a partition with the same number of blocks is equal to it. -/
theorem setoid_eq_of_le_of_card_eq {α : Type*} [Finite α] {π π' : Setoid α} (h : π' ≤ π)
    (hc : Nat.card (Quotient π') = Nat.card (Quotient π)) : π' = π := by
  have hs : Surjective (Quotient.map' (s₁ := π') (s₂ := π) id fun _ _ hij => h hij) :=
    fun q => q.inductionOn fun a => ⟨Quotient.mk π' a, rfl⟩
  have hb := hs.bijective_of_nat_card_le hc.le
  refine le_antisymm h fun i j hij => ?_
  exact Quotient.exact (hb.1 (Quotient.sound hij : Quotient.mk π i = Quotient.mk π j))

/-! ### Linear algebra -/

section LinearAlgebra

variable {R : Type*} [CommRing R]

/-- A homogeneous basis of a graded module contains a basis of the part of every degree. -/
theorem exists_basis_degree {A : ℕ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {κ : Type*} (b : Module.Basis κ R (DirectSum ℕ A)) (deg : κ → ℕ)
    (hb : ∀ k, ∃ c, b k = DirectSum.lof R ℕ A (deg k) c) (i : ℕ) :
    ∃ b' : Module.Basis {k // deg k = i} R (A i), ∀ k, DirectSum.lof R ℕ A i (b' k) = b k.1 := by
  let v : {k // deg k = i} → A i := fun k => b k.1 i
  have hv (k : {k // deg k = i}) : DirectSum.lof R ℕ A i (v k) = b k.1 := by
    obtain ⟨k, rfl⟩ := k
    obtain ⟨c, hc⟩ := hb k
    change DirectSum.lof R ℕ A (deg k) (b k (deg k)) = b k
    rw [hc]
    exact congrArg _ (DirectSum.of_eq_same _ _)
  have h₁ : LinearIndependent R v := by
    refine LinearIndependent.of_comp (DirectSum.lof R ℕ A i) ?_
    have : DirectSum.lof R ℕ A i ∘ v = b ∘ Subtype.val := funext hv
    rw [this]
    exact b.linearIndependent.comp _ Subtype.val_injective
  have h₂ (y : DirectSum ℕ A) : y i ∈ Submodule.span R (Set.range v) := by
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      by_cases hk : deg k = i
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · obtain ⟨c, hc⟩ := hb k
        rw [hc]
        have : DirectSum.lof R ℕ A (deg k) c i = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)
        rw [this]
        exact zero_mem _
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy => exact Submodule.smul_mem _ r hy
  refine ⟨Module.Basis.mk h₁ fun x _ => ?_, fun k => ?_⟩
  · have := h₂ (DirectSum.lof R ℕ A i x)
    rwa [show DirectSum.lof R ℕ A i x i = x from DirectSum.of_eq_same _ _] at this
  · rw [Module.Basis.mk_apply, hv]

/-- A linear map that carries a basis bijectively onto a basis is bijective. -/
theorem bijective_of_basis {M N κ κ' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (b : Module.Basis κ R M) (b' : Module.Basis κ' R N) {t : κ → κ'}
    (ht : Bijective t) (h : ∀ k, f (b k) = b' (t k)) : Bijective f := by
  have : f = (b.equiv b' (Equiv.ofBijective t ht)).toLinearMap :=
    b.ext fun k => by simp [h]
  rw [this]
  exact LinearEquiv.bijective _

/-- A linear map that carries a basis injectively into a basis is injective. -/
theorem injective_of_basis {M N κ κ' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (b : Module.Basis κ R M) (b' : Module.Basis κ' R N) {t : κ → κ'}
    (ht : Injective t) (h : ∀ k, f (b k) = b' (t k)) : Injective f := by
  have h₁ : f = Finsupp.linearCombination R (b' ∘ t) ∘ₗ b.repr.toLinearMap :=
    b.ext fun k => by simp [h]
  rw [h₁, LinearMap.coe_comp]
  exact Injective.comp (b'.linearIndependent.comp t ht) b.repr.injective

/-- A linear map from a direct sum that carries the bases of the summands bijectively onto a basis
is bijective. -/
theorem bijective_toModule_of_basis {I : Type*} [DecidableEq I] {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommGroup N] [Module R N]
    {η : I → Type*} {κ : Type*} (b : ∀ i, Module.Basis (η i) R (M i)) (b' : Module.Basis κ R N)
    (f : ∀ i, M i →ₗ[R] N) {t : (Σ i, η i) → κ} (ht : Bijective t)
    (h : ∀ i k, f i (b i k) = b' (t ⟨i, k⟩)) : Bijective (DirectSum.toModule R I N f) := by
  refine bijective_of_basis _ (DFinsupp.basis b) b' ht fun ⟨i, k⟩ => ?_
  have h₁ : DFinsupp.basis b ⟨i, k⟩ = DirectSum.lof R I M i (b i k) := by
    refine (DFinsupp.basis b).repr.injective ?_
    rw [Module.Basis.repr_self]
    classical
    refine (sigmaFinsuppLequivDFinsupp R).injective ?_
    refine (sigmaFinsuppEquivDFinsupp_single _ _).trans ?_
    refine Eq.trans ?_ ((sigmaFinsuppLequivDFinsupp R).apply_symm_apply _).symm
    refine Eq.trans ?_ (DFinsupp.mapRange_single (hf := fun i => map_zero _)).symm
    exact congrArg _ ((b i).repr_self k).symm
  rw [← h, h₁]
  exact DirectSum.toModule_lof R i (b i k)

/-- If the map from a direct sum that is given by linear maps `f i` is bijective, then the target is
the internal direct sum of the ranges of the maps `f i`. -/
theorem isInternal_range_of_bijective_toModule {I : Type*} [DecidableEq I] {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommGroup N] [Module R N]
    (f : ∀ i, M i →ₗ[R] N) (h : Bijective (DirectSum.toModule R I N f)) :
    DirectSum.IsInternal fun i => LinearMap.range (f i) := by
  have hf (i : I) : Injective (f i) := by
    have h₁ : f i = DirectSum.toModule R I N f ∘ₗ DirectSum.lof R I M i :=
      LinearMap.ext fun x => (DirectSum.toModule_lof R i x).symm
    rw [h₁, LinearMap.coe_comp]
    exact h.1.comp (DirectSum.of_injective i)
  let E : (DirectSum I M) ≃ₗ[R] DirectSum I fun i => LinearMap.range (f i) :=
    DFinsupp.mapRange.linearEquiv fun i => LinearEquiv.ofInjective (f i) (hf i)
  have h₁ : DirectSum.toModule R I N f =
      DirectSum.coeLinearMap (fun i => LinearMap.range (f i)) ∘ₗ E.toLinearMap := by
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
    have h₂ : E (DirectSum.lof R I M i x) = DirectSum.lof R I (fun i => LinearMap.range (f i)) i
        (LinearEquiv.ofInjective (f i) (hf i) x) :=
      DFinsupp.mapRange_single (hf := fun i => map_zero _)
    refine (DirectSum.toModule_lof R i x).trans ?_
    refine Eq.trans ?_ (congrArg (DirectSum.coeLinearMap fun i => LinearMap.range (f i)) h₂).symm
    exact (DirectSum.coeLinearMap_lof (fun i => LinearMap.range (f i)) i
      (LinearEquiv.ofInjective (f i) (hf i) x)).symm
  rw [h₁, LinearMap.coe_comp] at h
  exact (Bijective.of_comp_iff _ E.bijective).1 h

end LinearAlgebra

end TopComb.ConfigurationCohomology
