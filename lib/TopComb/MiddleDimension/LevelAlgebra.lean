module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# Quotients by primitive elements

Let `x` be a primitive element of a finitely generated free abelian group `H`. The quotient of `H`
by `ℤ x` is torsion free of smaller rank, and the same is true for its subgroups
(`TopComb.MiddleDimension.isTorsionFree_and_finrank_lt`).
-/

open Module Function

namespace TopComb.MiddleDimension

/-- If a multiple `m a`, `m ≠ 0`, is a multiple of a primitive element `x`, then `a` is a multiple
of `x`. -/
theorem exists_eq_zsmul_of_primitive {H : Type} [AddCommGroup H] [IsTorsionFree ℤ H] {x a : H}
    (hx : ∀ (m : ℤ) y, x = m • y → IsUnit m) {m n : ℤ} (hm : m ≠ 0) (h : m • a = n • x) :
    ∃ k : ℤ, a = k • x := by
  have hg := Int.gcd_pos_of_ne_zero_left n hm
  obtain ⟨m', n', hco, hm', hn'⟩ := Int.exists_gcd_one hg
  have h1 : m' • a = n' • x := by
    refine sub_eq_zero.1 ((smul_eq_zero (r := (Int.gcd m n : ℤ))).1 ?_ |>.resolve_left
      (Int.natCast_ne_zero.2 hg.ne'))
    rw [smul_sub, smul_smul, smul_smul, mul_comm, ← hm', mul_comm, ← hn', h, sub_self]
  obtain ⟨s, t, hst⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
  have h2 : x = m' • (s • x + t • a) := by
    calc x = (s * m' + t * n') • x := by rw [hst, one_smul]
      _ = _ := by
        rw [add_smul, smul_add, smul_smul, mul_comm s, smul_comm m' t a, h1, smul_smul]
  rcases Int.isUnit_iff.1 (hx _ _ h2) with h3 | h3
  · exact ⟨n', by rw [← h1, h3, one_smul]⟩
  · exact ⟨-n', by rw [neg_smul, ← h1, h3, neg_smul, one_smul, neg_neg]⟩

/-- **Subgroups of quotients by primitive elements.** -/
theorem isTorsionFree_and_finrank_lt {H₁ H₂ H₃ : Type} [AddCommGroup H₁] [AddCommGroup H₂]
    [AddCommGroup H₃] [I₁ : Module ℤ H₁] [I₃ : Module ℤ H₃] [Module.Finite ℤ H₁]
    [IsTorsionFree ℤ H₁] {x : H₁} (hx : ∀ (m : ℤ) y, x = m • y → IsUnit m) (i : H₁ →+ H₂)
    (hi : Surjective i) (hk : ∀ y, i y = 0 ↔ ∃ m : ℤ, y = m • x) (j : H₃ →+ H₂)
    (hj : Injective j) : IsTorsionFree ℤ H₃ ∧ finrank ℤ H₃ < finrank ℤ H₁ := by
  obtain rfl : I₁ = AddCommGroup.toIntModule H₁ := Subsingleton.elim _ _
  obtain rfl : I₃ = AddCommGroup.toIntModule H₃ := Subsingleton.elim _ _
  have h₂ : IsTorsionFree ℤ H₂ := by
    refine .of_smul_eq_zero fun m b hb ↦ or_iff_not_imp_left.2 fun hm ↦ ?_
    obtain ⟨a, rfl⟩ := hi b
    rw [← map_zsmul, hk] at hb
    obtain ⟨n, hn⟩ := hb
    exact (hk a).2 (exists_eq_zsmul_of_primitive hx hm hn)
  have h₃ : IsTorsionFree ℤ H₃ := by
    refine .of_smul_eq_zero fun m b hb ↦ or_iff_not_imp_left.2 fun hm ↦ ?_
    have h1 : m • j b = 0 := by rw [← map_zsmul, hb, map_zero]
    exact hj (((smul_eq_zero.1 h1).resolve_left hm).trans (map_zero j).symm)
  refine ⟨h₃, ?_⟩
  have h₄ : Module.Finite ℤ H₂ := .of_surjective i.toIntLinearMap hi
  have h₅ := i.toIntLinearMap.finrank_range_add_finrank_ker
  have h₆ : LinearMap.range i.toIntLinearMap = ⊤ := LinearMap.range_eq_top.2 hi
  rw [h₆, finrank_top] at h₅
  have h₇ := LinearMap.finrank_le_finrank_of_injective (f := j.toIntLinearMap) hj
  have h₈ : Nontrivial (LinearMap.ker i.toIntLinearMap) := by
    refine ⟨⟨⟨x, (hk x).2 ⟨1, (one_zsmul x).symm⟩⟩, 0, fun h ↦ ?_⟩⟩
    have h9 : x = 0 := congrArg Subtype.val h
    exact not_isUnit_zero (hx 0 0 (h9.trans (zero_zsmul _).symm))
  have h₉ : 0 < finrank ℤ (LinearMap.ker i.toIntLinearMap) := finrank_pos
  omega

/-- A homomorphism from an infinite cyclic group to a torsion free group that is not zero is
injective. -/
theorem eq_zero_of_boundary {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [I₁ : Module ℤ P]
    [I₂ : Module ℤ Q] [IsTorsionFree ℤ Q] (e : P ≃ₗ[ℤ] ℤ) (b : P →+ Q) {w₀ w : P} (h : b w₀ ≠ 0)
    (hw : b w = 0) : w = 0 := by
  obtain rfl : I₁ = AddCommGroup.toIntModule P := Subsingleton.elim _ _
  obtain rfl : I₂ = AddCommGroup.toIntModule Q := Subsingleton.elim _ _
  have h1 : e w₀ • w = e w • w₀ := e.injective (by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm])
  have h2 : e w • b w₀ = 0 := by rw [← map_zsmul, ← h1, map_zsmul, hw, smul_zero]
  exact e.injective (((smul_eq_zero.1 h2).resolve_right h).trans (map_zero e).symm)

end TopComb.MiddleDimension
