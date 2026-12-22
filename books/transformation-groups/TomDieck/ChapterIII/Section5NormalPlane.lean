module

public import TopComb.GroupTheory.NormalPlaneDegree

/-!
# Chapter III, Section 5. Finite p-groups without a normal elementary abelian plane

T. tom Dieck, *Transformation Groups*, pp. 207, 214 and 218.
The classification uses Mathlib's dihedral and quaternion groups and the
semidihedral presentation by a rotation of order 4n and an involution acting
by the exponent 2n − 1. In this notation the group has order 8n.
-/

@[expose] public section

namespace TomDieck

open CategoryTheory TopComb.NormalPlane

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- **Proposition (4.43)** with its converse. -/
theorem proposition_III_4_43_iff (hG : IsPGroup p G) :
    (∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H) ↔
      IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, Nonempty (QuaternionGroup (2 ^ (k + 1)) ≃* G)) :=
  abelian_cyclic_iff hG

/-- **Proposition (5.11)**. A finite p-group without a normal subgroup
isomorphic to ℤ/p × ℤ/p is cyclic, with three exceptional families at two. -/
theorem proposition_III_5_11 (hG : IsPGroup p G)
    (hn : ¬ ∃ H : Subgroup G, H.Normal ∧ Nonempty (H ≃* Multiplicative (ZMod p × ZMod p))) :
    IsCyclic G ∨ p = 2 ∧
      ((∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G)) ∨
      (∃ k : ℕ, Nonempty (QuaternionGroup (2 * 2 ^ k) ≃* G)) ∨ IsSemidihedral G) :=
  classification hG hn

/-- **Exercise (5.17).2**. A semidihedral group contains a generalized
quaternion subgroup of index two. -/
theorem exercise_III_5_17_2 (hG : IsSemidihedral G) :
    ∃ (k : ℕ) (H : Subgroup G), H.index = 2 ∧ Nonempty (QuaternionGroup (2^(k+1)) ≃* H) :=
  quaternion_subgroup_of_semidihedral hG

/-- **Cyclic case in the proof of (5.4)**. A faithful irreducible real
representation of a nontrivial cyclic group of odd prime power order is
two dimensional. -/
theorem finrank_III_5_4_cyclic_odd [Nontrivial G] [IsCyclic G] (hG : IsPGroup p G)
    (hodd : p ≠ 2) (V : FDRep ℝ G) [Simple V] (hV : Function.Injective V.ρ) :
    Module.finrank ℝ V = 2 :=
  finrank_real_of_simple_cyclic hG hodd V hV

omit [Finite G] in
/-- **Complex cyclic case in (5.14)**. Irreducible complex representations
of cyclic groups have dimension one. -/
theorem finrank_III_5_14_cyclic [IsCyclic G] (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V = 1 :=
  finrank_complex_of_simple_cyclic V

variable (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G) (hnc : ¬ IsCyclic G)
    (hnd : ¬ ∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G))

include hG hn hnc hnd in
/-- **Quaternion and semidihedral cases in (5.4) and (5.13)**. The
faithful simple real representations have degree four. -/
theorem finrank_III_5_4_quaternion_cases (V : FDRep ℝ G) [Simple V]
    (hV : Function.Injective V.ρ) : Module.finrank ℝ V = 4 :=
  finrank_real_exceptional hG hn hnc hnd V hV

include hG hn hnc hnd in
/-- **Quaternion and semidihedral cases in (5.14)**. The faithful simple
complex representations have degree two. -/
theorem finrank_III_5_14_quaternion_cases (V : FDRep ℂ G) [Simple V]
    (hV : Function.Injective V.ρ) : Module.finrank ℂ V = 2 :=
  finrank_complex_exceptional hG hn hnc hnd V hV

omit [Finite G] in
include hG hn hnc in
/-- **Dimension consequence of Exercise (5.17).1**. For the three noncyclic
families of (5.11), equality of faithful irreducible degrees suffices for
equality of all fixed dimensions. The proof uses character vanishing. -/
theorem dimension_III_5_17_1 [Fintype G] {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k G) [Simple V] [Simple W] (hV : Function.Injective V.ρ)
    (hW : Function.Injective W.ρ) (hd : Module.finrank k V = Module.finrank k W) :
    TopComb.BorelSmith.table V = TopComb.BorelSmith.table W :=
  table_eq_of_no_plane_two hG hn hnc V W hV hW hd

end TomDieck
