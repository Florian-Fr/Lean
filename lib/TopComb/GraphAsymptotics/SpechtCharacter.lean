module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Characters of Specht modules over a field of characteristic zero

The Specht module of a partition is defined over every commutative ring as the span of the
polytabloids. Over a field `F` of characteristic zero it is the extension of scalars of the rational
Specht module. Hence its character is the integer character of the rational Specht module, and the
orthogonality relations give the expansion of an `F`-valued class function of the symmetric group.

## Main results

* `TopComb.GraphAsymptotics.nonempty_equiv_baseChange_spechtSubrepresentation`: the Specht module
  over `F` is an extension of scalars.
* `TopComb.GraphAsymptotics.character_spechtModule`: its character has the integer
  values `spechtChar`.
* `TopComb.GraphAsymptotics.finrank_spechtModule_eq`: its dimension does not depend on the field.
* `TopComb.GraphAsymptotics.eq_sum_mul_spechtChar`: the expansion of a class function in the
  characters of the Specht modules.

## References

* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer, 1978, Chapter 4.
-/

@[expose] public section

noncomputable section

open TauCeti Finset Module TensorProduct

namespace TopComb.GraphAsymptotics

variable (F : Type*) [Field F] [CharZero F]

/-! ### Extension of scalars -/

section BaseChange

variable (D : YoungDiagram)

/-- The map from the extension of scalars of the rational Specht module to the permutation module
over `F`. -/
def spechtBaseChangeMap :
    F ⊗[ℚ] (spechtSubrepresentation (R := ℚ) D).toSubmodule →ₗ[F]
      MonoidAlgebra F (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D)) :=
  (baseChangeOfMulActionEquiv ℚ F (Equiv.Perm (Fin D.card))
    (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D))).toLinearEquiv.toLinearMap ∘ₗ
      (spechtSubrepresentation (R := ℚ) D).toSubmodule.subtype.baseChange F

theorem spechtBaseChangeMap_tmul (a : F) (v : (spechtSubrepresentation (R := ℚ) D).toSubmodule) :
    spechtBaseChangeMap F D (a ⊗ₜ v) = baseChangeOfMulActionEquiv ℚ F (Equiv.Perm (Fin D.card))
      (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D)) (a ⊗ₜ v.1) := rfl

theorem spechtBaseChangeMap_injective : Function.Injective (spechtBaseChangeMap F D) :=
  (baseChangeOfMulActionEquiv ℚ F (Equiv.Perm (Fin D.card))
    (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D))).toLinearEquiv.injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)

theorem baseChangeOfMulActionEquiv_polytabloid (t : YoungTableau D) :
    baseChangeOfMulActionEquiv ℚ F (Equiv.Perm (Fin D.card))
      (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D))
        (1 ⊗ₜ YoungTableau.polytabloid (R := ℚ) t) = YoungTableau.polytabloid (R := F) t := by
  rw [YoungTableau.polytabloid_eq_sum, YoungTableau.polytabloid_eq_sum, tmul_sum, map_sum]
  refine sum_congr rfl fun q _ => ?_
  simp [MonoidAlgebra.smul_single]

theorem baseChangeOfMulActionEquiv_mem {v : (permutationModule (R := ℚ) (shapePartition D)).V}
    (hv : v ∈ (spechtSubrepresentation (R := ℚ) D).toSubmodule) :
    baseChangeOfMulActionEquiv ℚ F (Equiv.Perm (Fin D.card))
      (Equiv.Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D)) (1 ⊗ₜ v) ∈
        (spechtSubrepresentation (R := F) D).toSubmodule := by
  rw [spechtSubrepresentation_toSubmodule] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    rw [baseChangeOfMulActionEquiv_polytabloid]
    exact polytabloid_mem_spechtSubrepresentation t
  | zero => rw [tmul_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [tmul_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx =>
    rw [← TensorProduct.smul_tmul, ← algebraMap_smul F q (1 : F), ← TensorProduct.smul_tmul',
      map_smul]
    exact Submodule.smul_mem _ _ hx

theorem range_spechtBaseChangeMap : LinearMap.range (spechtBaseChangeMap F D) =
    (spechtSubrepresentation (R := F) D).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a v =>
      rw [spechtBaseChangeMap_tmul, ← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul',
        map_smul]
      exact Submodule.smul_mem _ _ (baseChangeOfMulActionEquiv_mem F D v.2)
  · rw [spechtSubrepresentation_toSubmodule, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨1 ⊗ₜ ⟨_, polytabloid_mem_spechtSubrepresentation t⟩, by
      rw [spechtBaseChangeMap_tmul, baseChangeOfMulActionEquiv_polytabloid]⟩

/-- **The Specht module over a field of characteristic zero** is the extension of scalars of the
rational Specht module. -/
theorem nonempty_equiv_baseChange_spechtSubrepresentation :
    Nonempty ((Representation.baseChange F
      (spechtSubrepresentation (R := ℚ) D).toRepresentation).Equiv
        (spechtSubrepresentation (R := F) D).toRepresentation) := by
  refine ⟨.mk ((LinearEquiv.ofInjective _ (spechtBaseChangeMap_injective F D)).trans
    (LinearEquiv.ofEq _ _ (range_spechtBaseChangeMap F D))) fun g => ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun a v => Subtype.ext ?_
  have h := Representation.IntertwiningMap.isIntertwining _ _ (baseChangeOfMulActionEquiv ℚ F
    (Equiv.Perm (Fin D.card)) (Equiv.Perm (Fin D.card) ⧸
      youngSubgroup (shapePartition D))).toIntertwiningMap g (a ⊗ₜ v.1)
  rw [Representation.baseChange_apply, LinearMap.baseChange_tmul] at h
  rw [LinearMap.comp_apply, Representation.baseChange_apply, LinearMap.baseChange_tmul]
  exact h

end BaseChange

variable {F} {n : ℕ}

/-- **The character of a Specht module** over a field of characteristic zero has the integer values
`spechtChar`. -/
theorem character_spechtModule (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    Representation.character (spechtModule (R := F) μ).ρ σ = (spechtChar μ σ : F) := by
  obtain ⟨e⟩ := nonempty_equiv_baseChange_spechtSubrepresentation F (YoungDiagram.ofPartition μ)
  have h := congrFun (Representation.char_iso e)
    ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr σ)
  rw [Representation.character_baseChange, ← character_spechtModule_apply, ← spechtChar_cast,
    map_intCast] at h
  exact h.symm

/-- The dimension of a Specht module does not depend on the field of characteristic zero. -/
theorem finrank_spechtModule_eq (μ : n.Partition) :
    finrank F (spechtModule (R := F) μ) = finrank ℚ (spechtModule (R := ℚ) μ) := by
  have h := character_spechtModule (F := F) μ 1
  rw [Representation.char_one, spechtChar_one] at h
  exact_mod_cast h

/-! ### Expansion of class functions -/

theorem spechtChar_inv (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ⁻¹ = spechtChar μ σ :=
  spechtChar_eq_of_isConj μ (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ))

theorem factorial_ne_zero_of_charZero (n : ℕ) : (n.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.factorial_ne_zero

/-- A function on the symmetric group with values in a field of characteristic zero that is constant
on conjugacy classes is a combination of the characters of the Specht modules. -/
theorem eq_sum_mul_spechtChar (φ : Equiv.Perm (Fin n) → F) (hφ : ∀ σ τ, IsConj σ τ → φ σ = φ τ)
    (σ : Equiv.Perm (Fin n)) :
    φ σ = ∑ μ : n.Partition,
      ((n.factorial : F)⁻¹ * ∑ π, φ π * spechtChar μ π) * spechtChar μ σ := by
  have hfac := factorial_ne_zero_of_charZero (F := F) n
  simp_rw [Finset.mul_sum (s := Finset.univ), Finset.sum_mul (s := Finset.univ)]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hcol (π) : ∑ μ : n.Partition, (spechtChar μ π : F) * spechtChar μ σ =
      if IsConj π σ then (zPart σ.partition : F) else 0 := by
    have h := congrArg (Int.cast : ℤ → F) (sum_spechtChar_mul_spechtChar π σ)
    push_cast at h
    rw [h]
    split_ifs with hπ
    · rw [Equiv.Perm.partition_eq_of_isConj.mp hπ]
    · rfl
  simp_rw [hcol, mul_ite, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl fun π hπ => by rw [hφ π σ (Finset.mem_filter.mp hπ).2],
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsConj π σ).card : F) *
      zPart σ.partition = n.factorial := by
    have h := card_isConj_mul_zPart σ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    conv_rhs => rw [← Fintype.card_fin n, ← h, Nat.cast_mul]
    congr 3
    exact Finset.filter_congr fun π _ => isConj_comm
  rw [mul_left_comm _ (φ σ), hcard, mul_comm (φ σ), inv_mul_cancel_left₀ hfac]

end TopComb.GraphAsymptotics
