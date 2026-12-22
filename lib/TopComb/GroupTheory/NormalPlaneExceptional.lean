module

public import TopComb.GroupTheory.NormalPlaneClassification

/-!
# The central line in the two quaternion cases

A generalized quaternion group, or a semidihedral group, has a normal
generalized quaternion subgroup of index one or two. For a two-group without
a normal plane, every nontrivial normal subgroup contains the unique central
involution. This identifies a common cyclic test subgroup for both cases.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup

variable {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]

private theorem central_involution_in (hG : IsPGroup 2 G) (hn : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center G ∧ orderOf z = 2 := by
  have := hG.isNilpotent
  have : Nontrivial (N ⊓ center G : Subgroup G) :=
    (nontrivial_iff_ne_bot _).mpr (Group.IsNilpotent.inf_center_ne_bot_of_normal hn)
  obtain ⟨z, -, ho⟩ := central_element (hG.to_subgroup (N ⊓ center G))
  exact ⟨z.val,z.property.1,z.property.2,(orderOf_coe z).trans ho⟩

/-- Every nontrivial normal subgroup contains the central line, when unique. -/
theorem ker_eq_bot_of_line (hG : IsPGroup 2 G) {L : Subgroup G}
    (hcard : Nat.card L = 2) (hall : ∀ z ∈ center G, z ^ 2 = 1 → z ∈ L)
    (hn : ¬ L ≤ N) : N = ⊥ := by
  by_contra h
  obtain ⟨z,hz,hc,ho⟩ := central_involution_in hG h
  have he : zpowers z = L := eq_of_le_of_card_ge
    (zpowers_le.mpr (hall z hc (orderOf_dvd_iff_pow_eq_one.mp ho.dvd)))
    (by rw [Nat.card_zpowers, ho, hcard])
  exact hn (he ▸ zpowers_le.mpr hz)

/-- A normal quaternion subgroup containing the central line. -/
theorem quaternion_line (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (hnd : ¬ ∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G)) :
    ∃ (k : ℕ) (Q L : Subgroup G), Nonempty (QuaternionGroup (2^(k+1)) ≃* Q) ∧
      L ≤ Q ∧ Nat.card L = 2 ∧ L ≤ center G ∧ (∀ z ∈ center G, z ^ 2 = 1 → z ∈ L) := by
  have hex : ∃ (k : ℕ) (Q : Subgroup G), Q.Normal ∧ Nonempty (QuaternionGroup (2^(k+1)) ≃* Q) := by
    rcases ((classification_two hG hn).resolve_left hnc).resolve_left hnd with ⟨k,⟨e⟩⟩ | hs
    · refine ⟨k, ⊤, inferInstance, ?_⟩
      rw [pow_succ']
      exact ⟨e.trans topEquiv.symm⟩
    · obtain ⟨k,Q,hi,he⟩ := quaternion_subgroup_of_semidihedral hs
      exact ⟨k,Q,normal_of_index_eq_two hi,he⟩
  obtain ⟨k,Q,hQ,⟨e⟩⟩ := hex
  have hne : Q ≠ ⊥ := (one_lt_card_iff_ne_bot Q).mp (by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    have : 0 < 2 ^ (k + 1) := by positivity
    omega)
  obtain ⟨z,hz,hc,ho⟩ := central_involution_in hG hne
  refine ⟨k,Q,zpowers z,⟨e⟩,zpowers_le.mpr hz,(Nat.card_zpowers z).trans ho,
    zpowers_le.mpr hc,?_⟩
  intro x hxc h2
  by_contra hx
  apply hn (plane_of_conjugates hG hc ho hx h2 _)
  intro g
  rw [mem_center_iff.mp hxc g, mul_inv_cancel_right, mul_inv_cancel]
  exact one_mem _

/-- A cyclic subgroup of index two and the full strength of the centralizer
condition, used for the degree bound and for vanishing of characters. -/
theorem cyclic_half (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) {z : G} (hc : z ∈ center G) (ho : orderOf z = 2) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsCyclic A), z ∈ A ∧ A.index = 2 ∧
      centralizer (four A : Set G) = A := by
  obtain ⟨A,ha,hcyc,hz,hne,hcen⟩ := cyclic_centralizer hG hn hnc hc ho
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  exact ⟨A,ha,hcyc,hz,(cyclic_index_two hcen hz ho hc hx).1,hcen⟩

end TopComb.NormalPlane
