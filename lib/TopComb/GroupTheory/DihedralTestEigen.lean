module

public import TopComb.GroupTheory.DimensionTest
public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The real eigenvalue used in the dihedral test

If a is of finite order, the operator representing a plus the operator
representing its inverse has a real eigenvalue. For a rotation in a dihedral
group this operator commutes with the whole group. It therefore acts as a
scalar on each irreducible representation over ℝ or ℂ.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith.Dihedral

open TauCeti CategoryTheory Subgroup Module
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {k : Type*} [Field k] [CharZero k]
  [Algebra ℝ k] [Algebra k ℂ] [IsScalarTower ℝ k ℂ]

theorem complex_rotation_eigenvalue {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (ρ : Representation ℂ G W) (a : G) :
    ∃ r : ℝ, End.HasEigenvalue (ρ a + ρ a⁻¹) (r : ℂ) := by
  obtain ⟨ζ, he⟩ := End.exists_eigenvalue (ρ a)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hz : ζ ^ Nat.card G = 1 := by
    have hp := hv.pow_apply (Nat.card G)
    rw [← map_pow, pow_card_eq_one', map_one, one_apply_eq_self] at hp
    exact smul_left_injective ℂ hv.2 (hp.symm.trans (one_smul ℂ v).symm)
  have hn := Complex.norm_eq_one_of_pow_eq_one hz Nat.card_pos.ne'
  have hi : ρ a⁻¹ v = ζ⁻¹ • v := by
    have he : ρ a⁻¹ (ρ a v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hv.apply_eq_smul, map_smul] at he
    exact (eq_inv_smul_iff₀ (norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero))).mpr he
  refine ⟨2 * ζ.re, ?_⟩
  refine End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr ?_, hv.2⟩
  rw [LinearMap.add_apply, hv.apply_eq_smul, hi, ← add_smul, Complex.inv_eq_conj hn,
    Complex.add_conj]

omit [CharZero k] in
theorem rotation_eigenvalue (V : FDRep k G) [Simple V] (a : G) :
    ∃ c : k, End.HasEigenvalue (V.ρ a + V.ρ a⁻¹) c := by
  have := (FDRep.isIrreducible_of_simple V).nontrivial
  let ρ := Representation.baseChange ℂ V.ρ
  have : Nontrivial (TensorProduct k ℂ V) := by
    rw [← finrank_pos_iff (R := ℂ), finrank_baseChange]
    exact finrank_pos
  obtain ⟨r, hr⟩ := complex_rotation_eigenvalue ρ a
  refine ⟨algebraMap ℝ k r, ?_⟩
  rw [End.hasEigenvalue_iff_isRoot_charpoly]
  apply Polynomial.IsRoot.of_map (f := algebraMap k ℂ) _ (algebraMap k ℂ).injective
  rw [← LinearMap.charpoly_baseChange, ← End.hasEigenvalue_iff_isRoot_charpoly,
    ← IsScalarTower.algebraMap_apply ℝ k ℂ, LinearMap.baseChange_add]
  simp only [ρ, Representation.baseChange_apply] at hr
  exact hr

omit [CharZero k] in
theorem rotation_scalar (V : FDRep k G) [Simple V] (a : G)
    (ha : ∀ g : G, Commute g a ∨ g * a = a⁻¹ * g) :
    ∃ c : k, ∀ v : V, V.ρ a v + V.ρ a⁻¹ v = c • v := by
  have hi := FDRep.isIrreducible_of_simple V
  obtain ⟨c, hc⟩ := rotation_eigenvalue V a
  let T : End k V := V.ρ a + V.ρ a⁻¹
  have he (g : G) : Commute (V.ρ g) T := by
    change V.ρ g * (V.ρ a + V.ρ a⁻¹) = (V.ρ a + V.ρ a⁻¹) * V.ρ g
    rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    rcases ha g with h | h
    · rw [h.eq, h.inv_right.eq]
    · have h' : g * a⁻¹ = a * g := by
        rw [← mul_left_cancel_iff (a := a⁻¹), ← mul_assoc, ← h, mul_inv_cancel_right,
          inv_mul_cancel_left]
      rw [h, h', add_comm]
  let S : Subrepresentation V.ρ := {
    toSubmodule := T.eigenspace c
    apply_mem_toSubmodule := by
      intro g v hv
      rw [End.mem_eigenspace_iff] at hv ⊢
      rw [← mul_apply_eq_comp, ← (he g).eq, mul_apply_eq_comp, hv, map_smul] }
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h =>
    hc (congrArg Subrepresentation.toSubmodule h)
  refine ⟨c, fun v => ?_⟩
  have hv : v ∈ S.toSubmodule := by rw [ht, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
  exact (End.mem_eigenspace_iff.mp hv)

end TopComb.BorelSmith.Dihedral
