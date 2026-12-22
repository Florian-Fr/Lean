module

public import TopComb.GroupTheory.NormalPlaneExceptional
public import TopComb.GroupTheory.NormalPlaneCyclic
public import TopComb.GroupTheory.DimensionTest

/-!
# Real and complex degrees in the quaternion and semidihedral cases

Restriction to the cyclic subgroup of index two bounds the real degree by
four and the complex degree by two. Quaternion generators give the matching
divisibility by four in the real case, and exclude a faithful complex
character of degree one.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup BorelSmith CategoryTheory Module

variable {G : Type*} [Group G] [Finite G]

/-- A simple constituent of the restriction to A gives the index bound. -/
theorem simple_index_bound {k : Type*} [Field k] (A : Subgroup G)
    (V : FDRep k G) [Simple V] :
    ∃ W : FDRep k A, Simple W ∧ finrank k V ≤ A.index * finrank k W := by
  have hi := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  have : Nontrivial V := Representation.IsIrreducible.nontrivial hi
  obtain ⟨S,hS⟩ := Representation.exists_isAtom (V.ρ.comp A.subtype)
  have hs := Representation.isIrreducible_toRepresentation_of_isAtom hS
  let W := FDRep.of S.toRepresentation
  have : Nontrivial W := Representation.IsIrreducible.nontrivial hs
  refine ⟨W, (FDRep.simple_iff_isIrreducible W).mpr hs,
    finrank_le_index_mul (V := V) (W := W) (i := S.subtype) ?_⟩
  intro he
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  exact hx (S.subtype_injective (by rw [he]; rfl))

variable (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G) (hnc : ¬ IsCyclic G)
    (hnd : ¬ ∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G))

include hG hn hnc hnd

/-- Quaternion generators with their common square the central involution. -/
theorem exceptional_generators :
    ∃ z i j : G, z ∈ center G ∧ orderOf z = 2 ∧ i * i = z ∧ j * j = z ∧ j * i = i * j * z := by
  obtain ⟨k,Q,L,⟨e⟩,hle,hcard,hc,-⟩ := quaternion_line hG hn hnc hnd
  have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ Nat.one_lt_two)
  obtain ⟨z,-,ho⟩ := central_element (hG.to_subgroup L)
  let y : Q := ⟨z.val,hle z.property⟩
  have hz := (orderOf_coe z).trans ho
  obtain ⟨i,j,hi,hj,hji⟩ := quaternion_roots e.symm y ((orderOf_coe y).symm.trans hz)
  exact ⟨z.val, i.val, j.val, hc z.property, hz, congrArg Subtype.val hi,
    congrArg Subtype.val hj, congrArg Subtype.val hji⟩

/-- Faithful irreducible real representations in these two families have
degree four. -/
theorem finrank_real_exceptional (V : FDRep ℝ G) [Simple V] (hV : Function.Injective V.ρ) :
    finrank ℝ V = 4 := by
  obtain ⟨z,i,j,hc,ho,hi,hj,hji⟩ := exceptional_generators hG hn hnc hnd
  obtain ⟨A,_,_,_,hind,-⟩ := cyclic_half hG hn hnc hc ho
  obtain ⟨W,_,hb⟩ := simple_index_bound A V
  rw [hind] at hb
  have hb' := finrank_real_le_two_of_simple_cyclic W
  have hd := four_dvd_range (V.ρ z) (V.ρ i) (V.ρ j)
    (by rw [← map_mul, ← sq, orderOf_dvd_iff_pow_eq_one.mp ho.dvd, map_one])
    (by rw [← map_mul, hi]) (by rw [← map_mul, hj])
    (by rw [← map_mul, hji, map_mul, map_mul])
  have hne : finrank ℝ (LinearMap.range (V.ρ z - 1)) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, sub_eq_zero]
    intro h
    rw [hV (h.trans (map_one V.ρ).symm), orderOf_one] at ho
    contradiction
  have hle := LinearMap.finrank_range_le (V.ρ z - 1)
  omega

/-- Faithful irreducible complex representations in these two families have
degree two. -/
theorem finrank_complex_exceptional (V : FDRep ℂ G) [Simple V] (hV : Function.Injective V.ρ) :
    finrank ℂ V = 2 := by
  obtain ⟨z,i,j,hc,ho,_,_,hji⟩ := exceptional_generators hG hn hnc hnd
  obtain ⟨A,_,_,_,hind,-⟩ := cyclic_half hG hn hnc hc ho
  obtain ⟨W,_,hb⟩ := simple_index_bound A V
  rw [hind,finrank_complex_of_simple_cyclic W] at hb
  have hp := Representation.IsIrreducible.finrank_pos
    ((FDRep.simple_iff_isIrreducible V).mp inferInstance)
  have hne : finrank ℂ V ≠ 1 := by
    intro he
    obtain ⟨c,hc,-⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one he (V.ρ i)
    have hcom : j * i = i * j := hV (by
      rw [map_mul, map_mul, hc]
      ext v
      simp)
    have hz : z = 1 := mul_left_cancel (a := i * j) (hji.symm.trans
      (hcom.trans (mul_one _).symm))
    rw [hz, orderOf_one] at ho
    contradiction
  omega

end TopComb.NormalPlane
