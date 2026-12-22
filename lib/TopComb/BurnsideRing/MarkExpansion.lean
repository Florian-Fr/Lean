module

public import TopComb.BurnsideRing.RationalIdempotents

/-!
# Möbius expansion of the rational Burnside idempotents

For a subgroup `H`, weight each transitive class `[G/K]` with `K ≤ H` by
`|K| μ(K,H)`. Evaluating the mark at `U` and summing first over conjugating
elements leaves exactly the elements that take `U` to `H`. The normalizer
order gives the normalization for the primitive idempotent.
-/

@[expose] public section
noncomputable section

open MulAction Finset
open scoped TensorProduct Classical Pointwise

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G]

/-- Each fixed coset has `|K|` representatives in the group. -/
theorem card_mul_mark_orbitClass [Fintype G] (U K : Subgroup G) :
    (Nat.card K : ℚ) * (mark U (orbitClass (OrbitType.mk K)) : ℚ) =
      ∑ g : G, if MulAut.conj g⁻¹ • U ≤ K then (1 : ℚ) else 0 := by
  let := Fintype.ofFinite (G ⧸ K)
  let := Fintype.ofFinite K
  let f (p : (G ⧸ K) × K) : ℚ := if p.1 ∈ fixedPointsSet U (G ⧸ K) then 1 else 0
  have he (g : G) :
      f (Subgroup.groupEquivQuotientProdSubgroup g) =
        if MulAut.conj g⁻¹ • U ≤ K then 1 else 0 := by
    change (if (g : G ⧸ K) ∈ fixedPointsSet U (G ⧸ K) then (1 : ℚ) else 0) = _
    simp only [mk_mem_fixedPointsSet_quotient_iff]
  rw [← Fintype.sum_congr _ _ he, Equiv.sum_comp, Fintype.sum_prod_type,
    mark_orbitClass, markBasis_mk, Int.cast_natCast]
  have hf (x : G ⧸ K) : (∑ y : K, f (x, y)) =
      (Fintype.card K : ℚ) * (if x ∈ fixedPointsSet U (G ⧸ K) then 1 else 0) := by
    change (∑ _ : K, if x ∈ fixedPointsSet U (G ⧸ K) then (1 : ℚ) else 0) = _
    rw [sum_const, card_univ, nsmul_eq_mul]
  simp_rw [hf]
  rw [← Finset.mul_sum]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Nat.card_eq_card_toFinset, Set.toFinset_ofPred]
  rfl

variable [LocallyFiniteOrder (Subgroup G)]

private theorem sum_mu_mark_conj [Fintype G] (U H : Subgroup G) :
    ∑ K ∈ Iic H, IncidenceAlgebra.mu ℚ K H *
        ((Nat.card K : ℚ) * (mark U (orbitClass (OrbitType.mk K)) : ℚ)) =
      ∑ g : G, if MulAut.conj g⁻¹ • U = H then (1 : ℚ) else 0 := by
  simp_rw [card_mul_mark_orbitClass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have h : (Iic H).filter (fun K => MulAut.conj g⁻¹ • U ≤ K) =
      Icc (MulAut.conj g⁻¹ • U) H := by
    ext K
    simp [and_comm]
  rw [h, IncidenceAlgebra.sum_Icc_mu_left]

private theorem sum_mu_mark_self [Fintype G] (H : Subgroup G) :
    ∑ K ∈ Iic H, IncidenceAlgebra.mu ℚ K H *
        ((Nat.card K : ℚ) * (mark H (orbitClass (OrbitType.mk K)) : ℚ)) =
      Nat.card (Subgroup.normalizer (H : Set G)) := by
  rw [sum_mu_mark_conj, Finset.sum_boole]
  have h (g : G) : MulAut.conj g⁻¹ • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff, Subgroup.ext_iff]
    simp only [mem_conj_smul_iff, inv_inv, iff_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [h]

variable [Finite G]

/-- The primitive idempotent of `H` in the transitive basis. The sum ranges
over all subgroups of `H`, so conjugate subgroups can contribute to the same
basis coefficient. -/
theorem rational_mark_expansion (H : Subgroup G) :
    rationalIdempotent (OrbitType.mk H) =
      (Nat.card (Subgroup.normalizer (H : Set G)) : ℚ)⁻¹ •
        ∑ K ∈ Iic H, (IncidenceAlgebra.mu ℚ K H * (Nat.card K : ℚ)) ⊗ₜ[ℤ]
          orbitClass (OrbitType.mk K) := by
  let := Fintype.ofFinite G
  apply rationalGhostEquiv.injective
  funext o
  induction o using OrbitType.ind with | h U => ?_
  change rationalMark U _ = rationalMark U _
  rw [rationalMark_idempotent, map_smul, map_sum, smul_eq_mul]
  simp only [rationalMark_tmul, mul_assoc]
  split
  next h =>
    rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp h), sum_mu_mark_self]
    exact (inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne')).symm
  next h =>
    rw [sum_mu_mark_conj]
    have hne (g : G) : MulAut.conj g⁻¹ • U ≠ H :=
      fun he => h (OrbitType.mk_eq_mk_iff.mpr ⟨g⁻¹, he⟩)
    simp only [ite_eq_right (hne _), Finset.sum_const_zero, mul_zero]

/-- The coefficient of an individual orbit type sums the Möbius contributions
of every subgroup of that type contained in `H`. -/
theorem rationalIdempotent_coeff (H : Subgroup G) (o : OrbitType G) :
    rationalBasis.repr (rationalIdempotent (OrbitType.mk H)) o =
      (Nat.card (Subgroup.normalizer (H : Set G)) : ℚ)⁻¹ *
        ∑ K ∈ (Iic H).filter (fun K => OrbitType.mk K = o),
          IncidenceAlgebra.mu ℚ K H * (Nat.card K : ℚ) := by
  rw [← Module.Basis.coord_apply, rational_mark_expansion, map_smul, smul_eq_mul, map_sum,
    Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun K _ => ?_
  have ht (a : ℚ) :
      a ⊗ₜ[ℤ] orbitClass (OrbitType.mk K) = a • rationalBasis (OrbitType.mk K) := by
    rw [rationalBasis, Algebra.TensorProduct.basis_apply, basis_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [ht, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

omit [LocallyFiniteOrder (Subgroup G)] in
/-- The idempotent for the trivial subgroup is the free orbit divided by
the group order. In particular its denominator is `p` for a cyclic group of order `p`. -/
theorem rationalIdempotent_bot :
    rationalIdempotent (OrbitType.mk (⊥ : Subgroup G)) =
      (Nat.card G : ℚ)⁻¹ • rationalBasis (OrbitType.mk (⊥ : Subgroup G)) := by
  let := LocallyFiniteOrder.ofFiniteIcc (α := Subgroup G) fun _ _ => Set.toFinite _
  rw [rational_mark_expansion, Iic_bot, sum_singleton, IncidenceAlgebra.mu_self,
    Subgroup.card_bot, Nat.cast_one, mul_one, Subgroup.normalizer_eq_top, Subgroup.card_top,
    rationalBasis, Algebra.TensorProduct.basis_apply, basis_apply]

end TopComb.BurnsideRing
