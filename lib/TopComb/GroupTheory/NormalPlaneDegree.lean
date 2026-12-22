module

public import TopComb.GroupTheory.NormalPlaneBounds
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Detecting faithful dimension tables without a normal plane

For a noncyclic two-group without a normal elementary abelian plane, all
faithful irreducibles of equal degree have the same fixed dimensions. To see
this, use the cyclic subgroup A of index two. Its involution acts by minus
the identity. Every element outside A is conjugate to its product with this
involution, so the character vanishes there. Every nontrivial subgroup of A
already contains the involution.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup BorelSmith CategoryTheory Module TauCeti

variable {G : Type*} [Group G] [Fintype G] {A : Subgroup G} [A.Normal] [IsCyclic A]
  {z x : G} {k : Type*} [Field k] [CharZero k]

private theorem conjugate_by_four (hcen : centralizer (four A : Set G) = A)
    (hz : z ∈ A) (ho : orderOf z = 2) (hc : z ∈ center G) (hx : x ∉ A) :
    ∃ b, b * x * b⁻¹ = z * x := by
  classical
  have hn : x ∉ centralizer (four A : Set G) := hcen.symm ▸ hx
  rw [mem_centralizer_iff] at hn
  push Not at hn
  obtain ⟨b,hb,hm⟩ := hn
  have hb2 : b ^ 2 ∈ center G := by
    apply zpowers_le.mpr hc
    apply mem_line hz ho (A.pow_mem hb.1 2)
    rw [← pow_mul]
    exact hb.2
  let t := MulAut.conj x b
  have ht : t ∈ A := Normal.conj_mem b hb.1 x
  have ht2 : t ^ 2 = b ^ 2 := by
    unfold t
    rw [← map_pow, MulAut.conj_apply, mem_center_iff.mp hb2, mul_inv_cancel_right]
  have hd : b * t⁻¹ ∈ zpowers z := by
    apply mem_line hz ho (A.mul_mem hb.1 (A.inv_mem ht))
    rw [(show Commute b t from setLike_mul_comm hb.1 ht).inv_right.mul_pow, inv_pow, ht2,
      mul_inv_cancel]
  have hne : b * t⁻¹ ≠ 1 := fun h => hm
    (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h).symm).symm
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hd)
  rw [Finset.mem_range,ho] at hi
  have heq : z = b * t⁻¹ := by
    interval_cases i
    · exact (hne (by simpa using he.symm)).elim
    · simpa using he
  refine ⟨b,?_⟩
  rw [heq]
  unfold t
  rw [MulAut.conj_apply]
  group

omit [CharZero k] in
/-- The central involution acts by minus the identity in any faithful simple
representation. -/
theorem central_involution_action (V : FDRep k G) [Simple V] (hf : Function.Injective V.ρ)
    (hc : z ∈ center G) (ho : orderOf z = 2) : V.ρ z = -1 := by
  have : (zpowers z).Normal := normal_of_le_center (zpowers_le.mpr hc)
  have hn : ¬ zpowers z ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff]
    intro he
    rw [← Nat.card_zpowers,he,card_bot] at ho
    contradiction
  have hs := fixed_normal_eq_bot V (zpowers z) hn
  ext v
  change V.ρ z v = -v
  apply eq_neg_of_add_eq_zero_left
  rw [← Submodule.mem_bot (R := k), ← hs]
  let w := V.ρ z v + v
  have he : V.ρ z w = w := by
    have h2 : V.ρ z (V.ρ z v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, ← sq, orderOf_dvd_iff_pow_eq_one.mp ho.dvd, map_one]
      rfl
    simp [w,h2,add_comm]
  have hz : ∀ n : ℕ, V.ρ (z ^ n) w = w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, he, ih]
  intro g
  obtain ⟨n,hg⟩ := mem_powers_iff_mem_zpowers.mpr g.property
  change V.ρ g.val w = w
  rw [←hg]
  exact hz n

/-- Vanishing of the character outside the cyclic subgroup. -/
theorem char_zero_outside (V : FDRep k G) [Simple V] (hf : Function.Injective V.ρ)
    (hcen : centralizer (four A : Set G) = A)
    (hz : z ∈ A) (ho : orderOf z = 2) (hc : z ∈ center G) (hx : x ∉ A) :
    V.character x = 0 := by
  obtain ⟨b,hb⟩ := conjugate_by_four hcen hz ho hc hx
  have he := V.char_conj x b
  rw [hb, FDRep.character, map_mul, central_involution_action V hf hc ho, neg_one_mul, map_neg] at he
  exact CharZero.neg_eq_self_iff.mp he

omit [A.Normal] in
private theorem outside_of_avoids (hG : IsPGroup 2 G)
    (hz : z ∈ A) (ho : orderOf z = 2) {K : Subgroup G} (hK : z ∉ K)
    (hx : x ∈ K) (hne : x ≠ 1) : x ∉ A := by
  intro h
  obtain ⟨m,hm⟩ := hG.exists_orderOf_eq_pow x
  have hdiv : orderOf z ∣ orderOf x := by
    rw [ho,hm]
    cases m with
    | zero => exact (hne (orderOf_eq_one_iff.mp (by simpa using hm))).elim
    | succ m => exact dvd_pow_self _ (by omega)
  exact hK (zpowers_le.mpr hx (mem_zpowers_of_order_dvd hz h hdiv))

/-- Equal faithful degrees imply equal dimension functions in the noncyclic
case of III(5.11) at two. -/
theorem table_eq_of_no_plane_two (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (V W : FDRep k G) [Simple V] [Simple W]
    (hV : Function.Injective V.ρ) (hW : Function.Injective W.ρ)
    (hd : finrank k V = finrank k W) : table V = table W := by
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    fun h => hnc (by have := h; exact isCyclic_of_subsingleton)
  obtain ⟨z,hc,ho⟩ := central_element hG
  obtain ⟨A,_,_,hz,_,hcen⟩ := cyclic_half hG hn hnc hc ho
  funext K
  by_cases hK : z ∈ K
  · have : (zpowers z).Normal := normal_of_le_center (zpowers_le.mpr hc)
    have hz' : z ≠ 1 := fun h => by rw [h, orderOf_one] at ho; contradiction
    have he (U : FDRep k G) [Simple U] (hf : Function.Injective U.ρ) : table U K = 0 := by
      by_contra h
      have hk := kernel_le_of_table_ne_zero U (zpowers_le.mpr hK) h
      rw [U.ρ.ker_eq_bot hf] at hk
      exact hz' (mem_bot.mp (hk (mem_zpowers z)))
    rw [he V hV, he W hW]
  apply Int.cast_injective (α := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne')
  rw [table, table, ← sum_character, ← sum_character, repRingCharacter_of, repRingCharacter_of]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g.val = 1
  · rw [hg,FDRep.char_one,FDRep.char_one,hd]
  have hx := outside_of_avoids hG hz ho hK g.property hg
  rw [char_zero_outside V hV hcen hz ho hc hx, char_zero_outside W hW hcen hz ho hc hx]

/-- The two quaternion cases in III(5.11) have a common fixed dimension table
for all faithful irreducibles of equal degree. -/
theorem table_eq_exceptional (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (_hnd : ¬ ∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G))
    (V W : FDRep k G) [Simple V] [Simple W] (hV : Function.Injective V.ρ)
    (hW : Function.Injective W.ρ) (hd : finrank k V = finrank k W) : table V = table W :=
  table_eq_of_no_plane_two hG hn hnc V W hV hW hd

end TopComb.NormalPlane
