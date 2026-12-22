module

public import TopComb.GroupTheory.NormalPlanePresentations
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Finite p-groups without a normal elementary abelian plane

The classification of tom Dieck III(5.11). At the prime two we read off
the presentation from the cyclic subgroup of index two and its action on
the elements of order four. At odd primes the absence of a normal plane
already implies cyclicity.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup

variable {G : Type*} [Group G] [Finite G] {A : Subgroup G} [IsCyclic A] [A.Normal]
    {z a x : G}

omit [A.Normal] in
private theorem middle_power {n : ℕ} (ha : a ∈ A) (horder : orderOf a = 4 * n)
    (hz : z ∈ A) (ho : orderOf z = 2) : a ^ (2 * n) = z := by
  classical
  have hn : 0 < n := by have h := orderOf_pos a; omega
  have he : orderOf (a ^ (2 * n)) = 2 := by
    rw [orderOf_pow_of_dvd (by positivity) (by rw [horder]; exact ⟨2, by omega⟩), horder,
      show 4 * n = 2 * (2 * n) by omega, Nat.mul_div_cancel _ (by positivity)]
  obtain ⟨i,hi,hh⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (mem_line hz ho (A.pow_mem ha (2*n)) (orderOf_dvd_iff_pow_eq_one.mp he.dvd)))
  rw [Finset.mem_range,ho] at hi
  interval_cases i
  · have h1 : a ^ (2 * n) = 1 := by simpa using hh.symm
    rw [h1, orderOf_one] at he
    contradiction
  · simpa using hh.symm

omit [Finite G] [A.Normal] [IsCyclic A] in
private theorem outside_involution (hc : z ∈ center G) (ho : orderOf z = 2)
    (ha : zpowers a = A) (hx : x ∉ A) (hs : x ^ 2 = 1 ∨ x ^ 2 = z)
    (hact : MulAut.conj x a * a = z) :
    ∃ y ∉ zpowers a, y ^ 2 = 1 ∧ MulAut.conj y a = z * a⁻¹ := by
  have hinv : MulAut.conj x a = z * a⁻¹ := by rw [← hact, mul_inv_cancel_right]
  rcases hs with hs | hs
  · exact ⟨x, ha.symm ▸ hx, hs, hinv⟩
  refine ⟨x * a, ?_, ?_, ?_⟩
  · intro h
    exact hx (ha ▸ ((zpowers a).mul_mem_cancel_right (mem_zpowers a)).mp h)
  · calc
      (x * a) ^ 2 = MulAut.conj x a * x ^ 2 * a := by rw [MulAut.conj_apply, sq, sq]; group
      _ = 1 := by
        rw [hs, mem_center_iff.mp hc (MulAut.conj x a), mul_assoc, hact, ← sq]
        exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
  · rw [map_mul, MulAut.mul_apply, show MulAut.conj a a = a by
      rw [MulAut.conj_apply, mul_inv_cancel_right], hinv]

/-- The two-group case, using the standard dihedral and quaternion groups
and the semidihedral presentation. -/
theorem classification_two (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G) :
    IsCyclic G ∨ (∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G)) ∨
      (∃ k : ℕ, Nonempty (QuaternionGroup (2 * 2 ^ k) ≃* G)) ∨ IsSemidihedral G := by
  by_cases hg : IsCyclic G
  · exact .inl hg
  right
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    fun h => hg (by have := h; exact isCyclic_of_subsingleton)
  obtain ⟨z,hc,ho⟩ := central_element hG
  obtain ⟨A,ha,hcyc,hz,hne,hcen⟩ := cyclic_centralizer hG hn hg hc ho
  obtain ⟨a,ha'⟩ := A.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  have haA : a ∈ A := ha' ▸ mem_zpowers a
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨hi,h2,h4⟩ := cyclic_index_two hcen hz ho hc hx
  have hca : Nat.card A = orderOf a := by rw [← ha',Nat.card_zpowers]
  obtain ⟨m,hm⟩ := hG.exists_orderOf_eq_pow a
  have hm2 : 2 ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [←hm, ←hca]
    exact Nat.le_of_dvd Nat.card_pos h4
  let k := m - 2
  let n := 2 ^ k
  have hm' : m = k + 2 := by omega
  have horder : orderOf a = 4 * n := by rw [hm,hm',pow_add]; exact Nat.mul_comm _ _
  have hcard : Nat.card G = 8 * n := by rw [←A.index_mul_card, hi,hca,horder]; omega
  have hzpow := middle_power haA horder hz ho
  have hs := fixed_in_cyclic hG hcen hz ho hx h2 ((Commute.refl x).pow_right 2)
  let u := MulAut.conj x a
  have hu : u ∈ A := Normal.conj_mem a haA x
  have hconj : MulAut.conj x (u * a) = u * a := by
    have he : MulAut.conj x u = a := by
      change (MulAut.conj x * MulAut.conj x) a = a
      rw [← map_mul, ← sq, MulAut.conj_apply, setLike_mul_comm h2 haA, mul_inv_cancel_right]
    rw [map_mul, he]
    exact setLike_mul_comm haA hu
  rcases fixed_in_cyclic hG hcen hz ho hx (A.mul_mem hu haA)
    (mul_inv_eq_iff_eq_mul.mp hconj) with hact | hact
  · have hinv : MulAut.conj x a = a⁻¹ := eq_inv_of_mul_eq_one_left hact
    have hx' : x ∉ zpowers a := by rwa [ha']
    rcases hs with hs | hs
    · exact .inl ⟨k, dihedral_of_relations horder hx' hinv hs (by rw [hcard]; omega)⟩
    · obtain ⟨f,hf⟩ := quaternion_embedding (n := 2*n)
        (by rw [horder]; omega) hx' hinv (hs.trans hzpow.symm)
      have hq : Nat.card (QuaternionGroup (2*n)) = Nat.card G := by
        rw [Nat.card_eq_fintype_card, QuaternionGroup.card,hcard]
        omega
      exact .inr (.inl ⟨k, ⟨MulEquiv.ofBijective f
        ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hq⟩)⟩⟩)
  · have hk : k ≠ 0 := by
      intro hk
      have hz' : a * a = z := by simpa [n, hk, sq] using hzpow
      have hu' : u = a := mul_right_cancel (hact.trans hz'.symm)
      have hcom : Commute x a := mul_inv_eq_iff_eq_mul.mp hu'
      apply hx
      rw [←hcen, mem_centralizer_iff]
      intro y hy
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp (show y ∈ zpowers a from ha'.symm ▸ hy.1)
      exact hcom.symm.zpow_left i
    obtain ⟨y,hy,hsq,hinv⟩ := outside_involution hc ho ha' hx hs hact
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine .inr (.inr ⟨j,a,y,?_⟩)
    change Nat.card G = 8 * 2 ^ (j+1) ∧ _
    rw [← show k = j+1 from hj]
    exact ⟨hcard,horder,hy,hsq,hinv.trans (congrArg (· * a⁻¹) hzpow.symm)⟩

/-- Tom Dieck III(5.11). The alternatives for any finite p-group having no
normal subgroup isomorphic to a product of two cyclic groups of order p. -/
theorem classification {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hn : ¬ HasNormalPlane p G) : IsCyclic G ∨ p = 2 ∧
      ((∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G)) ∨
      (∃ k : ℕ, Nonempty (QuaternionGroup (2 * 2 ^ k) ≃* G)) ∨ IsSemidihedral G) := by
  by_cases hp : p = 2
  · subst p
    exact (classification_two hG hn).imp_right (fun h => ⟨rfl,h⟩)
  · exact .inl (cyclic_of_no_normal_plane hG hp hn)

end TopComb.NormalPlane
