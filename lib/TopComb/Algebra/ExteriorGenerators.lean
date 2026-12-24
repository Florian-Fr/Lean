module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Group.Center

/-!
# Exterior generators of an algebra

Let `f₁, …, f_k` be elements of an algebra `A` over a commutative ring `R` with `fᵢ² = 0` and
`fᵢ fⱼ = −fⱼ fᵢ` (`TopComb.IsAnticommuting`). They define a homomorphism of algebras
`TopComb.exteriorMap : Λ(Rᵏ) → A` from the exterior algebra.

* `TopComb.injective_exteriorMap`: over a field it is injective if `f₁ ⋯ f_k ≠ 0`;
* `TopComb.bijective_exteriorMap`: over a field it is bijective if moreover `dim A ≤ 2ᵏ`;
* `TopComb.exists_prod_ne_zero`: if `x₁ ⋯ x_k ≠ 0` and each `xᵢ` is a sum of products of central
  elements with elements of a set `Bᵢ`, then `y₁ ⋯ y_k ≠ 0` for some `yᵢ ∈ Bᵢ`.

This is the algebra in the proof of Theorem VII.10.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 422–423.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb

section Map

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {k : ℕ}

/-- The elements `f₁, …, f_k` have square zero and anticommute. -/
structure IsAnticommuting (f : Fin k → A) : Prop where
  /-- The squares are zero. -/
  sq : ∀ i, f i * f i = 0
  /-- The elements anticommute. -/
  anti : ∀ i j, f i * f j = -(f j * f i)

variable {f : Fin k → A} (hf : IsAnticommuting f)

include hf in
/-- Linear combinations of anticommuting elements of square zero have square zero. -/
theorem IsAnticommuting.linearCombination_mul_self (c : Fin k → R) :
    Fintype.linearCombination R f c * Fintype.linearCombination R f c = 0 := by
  rw [Fintype.linearCombination_apply, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ h => ?_)
    (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, hf.anti p.1 p.2, mul_comm (c p.2), smul_neg,
      neg_add_cancel]
  · intro he
    refine h ?_
    rw [smul_mul_smul_comm, ← congrArg Prod.fst he, hf.sq, smul_zero]

variable (R) in
/-- **The homomorphism `Λ(Rᵏ) → A`** given by anticommuting elements of square zero. -/
def exteriorMap (hf : IsAnticommuting f) : ExteriorAlgebra R (Fin k → R) →ₐ[R] A :=
  ExteriorAlgebra.lift R ⟨Fintype.linearCombination R f, hf.linearCombination_mul_self⟩

theorem exteriorMap_ι (c : Fin k → R) :
    exteriorMap R hf (ExteriorAlgebra.ι R c) = Fintype.linearCombination R f c :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

theorem exteriorMap_single (i : Fin k) :
    exteriorMap R hf (ExteriorAlgebra.ι R (Pi.single i 1)) = f i := by
  rw [exteriorMap_ι, Fintype.linearCombination_apply_single, one_smul]

/-- The images of the generators under a homomorphism from the exterior algebra anticommute and
have square zero. -/
theorem isAnticommuting_of_algHom (E : ExteriorAlgebra R (Fin k → R) →ₐ[R] A)
    (hE : ∀ i, E (ExteriorAlgebra.ι R (Pi.single i 1)) = f i) : IsAnticommuting f where
  sq i := by rw [← hE, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
  anti i j := by
    rw [← hE, ← hE, ← map_mul E, ← map_mul E, ← map_neg,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) _ _)]

/-- A homomorphism from the exterior algebra is determined by the images of the generators. -/
theorem eq_exteriorMap (E : ExteriorAlgebra R (Fin k → R) →ₐ[R] A)
    (hE : ∀ i, E (ExteriorAlgebra.ι R (Pi.single i 1)) = f i) : E = exteriorMap R hf := by
  refine ExteriorAlgebra.hom_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  exact (hE i).trans (exteriorMap_single hf i).symm

variable (R k) in
/-- The basis of the exterior algebra `Λ(Rᵏ)` formed by the ordered products of the unit
vectors. -/
abbrev extBasis : Basis (Finset (Fin k)) R (ExteriorAlgebra R (Fin k → R)) :=
  (Pi.basisFun R (Fin k)).ExteriorAlgebra

/-- The elements of the basis are ordered products of generators. -/
theorem exteriorMap_extBasis (s : Finset (Fin k)) : exteriorMap R hf (extBasis R k s) =
    (List.ofFn fun i : Fin #s => f (s.orderEmbOfFin rfl i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  refine (congrArg _ (ExteriorAlgebra.ιMulti_apply _)).trans ?_
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  refine (congrArg (exteriorMap R hf) (congrArg (ExteriorAlgebra.ι R) ?_)).trans
    (exteriorMap_single hf _)
  exact Pi.basisFun_apply _ _ _

theorem exteriorMap_extBasis_univ :
    exteriorMap R hf (extBasis R k Finset.univ) = (List.ofFn f).prod := by
  rw [exteriorMap_extBasis]
  have h : ∀ (m : ℕ) (h : #(Finset.univ : Finset (Fin k)) = m),
      (List.ofFn fun i : Fin m => f ((Finset.univ : Finset (Fin k)).orderEmbOfFin h i)).prod =
        (List.ofFn fun i : Fin #(Finset.univ : Finset (Fin k)) =>
          f ((Finset.univ : Finset (Fin k)).orderEmbOfFin rfl i)).prod := by
    rintro _ rfl
    rfl
  rw [← h k (Finset.card_fin k)]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => congrArg f ?_))
  exact (congrFun (Finset.orderEmbOfFin_unique (Finset.card_fin k) (f := id)
    (fun _ => Finset.mem_univ _) strictMono_id) i).symm

end Map

section Field

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {k : ℕ} {f : Fin k → A}

/-- **Every nonzero left ideal of the exterior algebra contains the top product**: for `x ≠ 0`
there are `y` and `c ≠ 0` with `x y = c e₁ ⋯ e_k`. -/
theorem exists_mul_eq_smul_top {x : ExteriorAlgebra K (Fin k → K)} (hx : x ≠ 0) :
    ∃ (y : ExteriorAlgebra K (Fin k → K)) (c : K), c ≠ 0 ∧
      x * y = c • extBasis K k Finset.univ := by
  let b := extBasis K k
  have hne : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.2 fun h =>
    hx (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  have hz : ∀ t ∈ (b.repr x).support, t ≠ s → b t * b sᶜ = 0 := by
    intro t ht hts
    refine ExteriorAlgebra.basis_mul_of_not_disjoint _ (Set.powersetCard.ofCard (s := t) rfl)
      (Set.powersetCard.ofCard (s := sᶜ) rfl) fun hd => hts ?_
    have h1 : t ⊆ s := by
      have h2 := Finset.subset_compl_iff_disjoint_right.2 (show Disjoint t sᶜ from hd)
      rwa [compl_compl] at h2
    exact Finset.eq_of_subset_of_card_le h1 (hmin t ht)
  have hd : Disjoint (Set.powersetCard.ofCard (s := s) rfl).val
      (Set.powersetCard.ofCard (s := sᶜ) rfl).val := disjoint_compl_right (a := s)
  have h1 := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun K (Fin k))
    (Set.powersetCard.ofCard (s := s) rfl) (Set.powersetCard.ofCard (s := sᶜ) rfl) hd
  have h2 : ((Set.powersetCard.disjUnion (s := Set.powersetCard.ofCard (s := s) rfl)
      (t := Set.powersetCard.ofCard (s := sᶜ) rfl) hd : _) : Finset (Fin k)) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    simp [Set.powersetCard.disjUnion]
  refine ⟨b sᶜ, b.repr x s * ((Set.powersetCard.permOfDisjoint hd).sign : ℤ), ?_, ?_⟩
  · refine mul_ne_zero (Finsupp.mem_support_iff.1 hs) ?_
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with h | h <;>
      simp [h]
  · conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul,
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by
        rw [smul_mul_assoc, hz t ht hts, smul_zero], smul_mul_assoc]
    refine (congrArg (b.repr x s • ·) h1).trans ?_
    rw [h2, mul_smul, Int.cast_smul_eq_zsmul, Units.smul_def]

variable (hf : IsAnticommuting f)

/-- **Independence of the monomials**: over a field the homomorphism `Λ(Kᵏ) → A` is injective if
the product `f₁ ⋯ f_k` is not zero. -/
theorem injective_exteriorMap (h : (List.ofFn f).prod ≠ 0) :
    Function.Injective (exteriorMap K hf) := by
  refine (injective_iff_map_eq_zero (exteriorMap K hf)).2 fun x hx => by_contra fun h0 => ?_
  obtain ⟨y, c, hc, hy⟩ := exists_mul_eq_smul_top h0
  have h1 := congrArg (exteriorMap K hf) hy
  rw [map_mul, hx, zero_mul, map_smul, exteriorMap_extBasis_univ] at h1
  exact (smul_ne_zero hc h) h1.symm

variable (K k) in
/-- The exterior algebra `Λ(Kᵏ)` has dimension `2ᵏ`. -/
theorem finrank_exteriorAlgebra : finrank K (ExteriorAlgebra K (Fin k → K)) = 2 ^ k := by
  rw [finrank_eq_card_basis (extBasis K k), Fintype.card_finset, Fintype.card_fin]

/-- **Exterior algebras from a nonzero product**: if `f₁ ⋯ f_k ≠ 0` and `dim A ≤ 2ᵏ`, then
`Λ(Kᵏ) → A` is bijective. -/
theorem bijective_exteriorMap [FiniteDimensional K A] (h : (List.ofFn f).prod ≠ 0)
    (hA : finrank K A ≤ 2 ^ k) : Function.Bijective (exteriorMap K hf) := by
  have : FiniteDimensional K (ExteriorAlgebra K (Fin k → K)) := .of_basis (extBasis K k)
  have hi : Function.Injective (exteriorMap K hf) := injective_exteriorMap hf h
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (exteriorMap K hf).toLinearMap) (le_antisymm ?_ ?_)).1 hi⟩
  · exact LinearMap.finrank_le_finrank_of_injective (f := (exteriorMap K hf).toLinearMap) hi
  · rwa [finrank_exteriorAlgebra]

/-- **Exterior algebras from generators**: if `f₁, …, f_k` generate `A` and `dim A = 2ᵏ`, then
`Λ(Kᵏ) → A` is bijective. -/
theorem bijective_exteriorMap_of_surjective [FiniteDimensional K A] (hA : finrank K A = 2 ^ k)
    (hs : Function.Surjective (exteriorMap K hf)) : Function.Bijective (exteriorMap K hf) := by
  have : FiniteDimensional K (ExteriorAlgebra K (Fin k → K)) := .of_basis (extBasis K k)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (exteriorMap K hf).toLinearMap) (by rw [hA, finrank_exteriorAlgebra])).2 hs, hs⟩

end Field

section Choice

variable {S : Type*} [Ring S]

/-- **A nonzero product of sums has a nonzero summand**: let each `xᵢ` be a sum of products `c y`
with `c` central and `y ∈ Bᵢ`. If `s x₁ ⋯ x_k ≠ 0`, then `s y₁ ⋯ y_k ≠ 0` for some `yᵢ ∈ Bᵢ`. -/
theorem exists_mul_prod_ne_zero {k : ℕ} (B : Fin k → Set S) (x : Fin k → S)
    (hx : ∀ i, x i ∈ AddSubmonoid.closure {z | ∃ c y, (∀ a, c * a = a * c) ∧ y ∈ B i ∧ z = c * y})
    (s : S) (h : s * (List.ofFn x).prod ≠ 0) :
    ∃ y : Fin k → S, (∀ i, y i ∈ B i) ∧ s * (List.ofFn y).prod ≠ 0 := by
  induction k generalizing s with
  | zero => exact ⟨x, fun i => i.elim0, h⟩
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons] at h
    obtain ⟨y₀, hy₀, h₀⟩ : ∃ y₀ ∈ B 0, s * y₀ * (List.ofFn fun i : Fin k => x i.succ).prod ≠ 0 := by
      by_contra hne
      push Not at hne
      refine h ?_
      generalize (List.ofFn fun i : Fin k => x i.succ).prod = r at hne
      refine AddSubmonoid.closure_induction (motive := fun z _ => s * (z * r) = 0) ?_ ?_ ?_ (hx 0)
      · rintro _ ⟨c, y, hc, hy, rfl⟩
        rw [← mul_assoc, ← mul_assoc, ← hc s, mul_assoc c, mul_assoc c, hne y hy, mul_zero]
      · rw [zero_mul, mul_zero]
      · intro a b _ _ ha hb
        rw [add_mul, mul_add, ha, hb, add_zero]
    obtain ⟨y, hy, h₁⟩ := ih (fun i => B i.succ) (fun i => x i.succ) (fun i => hx i.succ) _ h₀
    refine ⟨Fin.cons y₀ y, Fin.cases hy₀ hy, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    exact h₁

/-- **A nonzero product of sums has a nonzero summand**: let each `xᵢ` be a sum of products `c y`
with `c` central and `y ∈ Bᵢ`. If `x₁ ⋯ x_k ≠ 0`, then `y₁ ⋯ y_k ≠ 0` for some `yᵢ ∈ Bᵢ`. -/
theorem exists_prod_ne_zero {k : ℕ} (B : Fin k → Set S) (x : Fin k → S)
    (hx : ∀ i, x i ∈ AddSubmonoid.closure {z | ∃ c y, (∀ a, c * a = a * c) ∧ y ∈ B i ∧ z = c * y})
    (h : (List.ofFn x).prod ≠ 0) :
    ∃ y : Fin k → S, (∀ i, y i ∈ B i) ∧ (List.ofFn y).prod ≠ 0 := by
  obtain ⟨y, hy, h₁⟩ := exists_mul_prod_ne_zero B x hx 1 (by rwa [one_mul])
  exact ⟨y, hy, by rwa [one_mul] at h₁⟩

end Choice

end TopComb
