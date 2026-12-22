module

public import TopComb.GroupTheory.NormalPlaneOdd
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Commutator

/-!
# The order-four subgroup in the two-group case

For a noncyclic finite two-group with no normal elementary abelian plane, take a
maximal cyclic normal subgroup containing a central involution. Its subgroup of
elements of order dividing four has centralizer the original cyclic subgroup.
This forces index two, the first step towards the presentations of III(5.11).
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {A : Subgroup G} [IsCyclic A]
    {z x d : G}

omit [Finite G] in
/-- Elements of a cyclic subgroup whose fourth power is one. -/
def four (A : Subgroup G) [IsCyclic A] : Subgroup G where
  carrier := {d | d ∈ A ∧ d ^ 4 = 1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨A.mul_mem ha hb, by
      rw [(show Commute a b from setLike_mul_comm ha hb).mul_pow, ha', hb', one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    exact ⟨A.inv_mem ha, by rw [inv_pow, ha', inv_one]⟩

omit [Finite G] in
/-- An element of order greater than two in a two-group has a power of order four. -/
theorem fourth_power_element (hG : IsPGroup 2 G) (hd : d ^ 2 ≠ 1) :
    ∃ k : ℕ, orderOf (d ^ k) = 4 := by
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow d
  have h : 2 ≤ m := by
    by_contra! h
    have hdvd : orderOf d ∣ 2 := by
      rw [hm]
      simpa using pow_dvd_pow 2 (show m ≤ 1 by omega)
    exact hd (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  let k := 2 ^ (m - 2)
  have he : orderOf d = 4 * k := by
    rw [hm, show k = 2 ^ (m - 2) from rfl, show 4 = 2 ^ 2 by decide, ← pow_add,
      show 2 + (m - 2) = m by omega]
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  exact ⟨k, by rw [orderOf_pow_of_dvd hk (by rw [he]; exact dvd_mul_left _ _), he,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)]⟩

omit [Finite G] in
theorem le_centralizer_four : A ≤ centralizer (four A : Set G) :=
  fun _ hx => mem_centralizer_iff.mpr fun _ hd => setLike_mul_comm hd.1 hx

omit [Finite G] in
/-- If `x` centralizes all fourth roots of unity in `A`, anything in `A` it
inverts has square one. -/
theorem square_one_of_inverted (hG : IsPGroup 2 G) (hd : d ∈ A)
    (hx : x ∈ centralizer (four A : Set G)) (hi : MulAut.conj x d = d⁻¹) : d ^ 2 = 1 := by
  by_contra hn
  obtain ⟨k, hk⟩ := fourth_power_element hG hn
  have hf : d ^ k ∈ four A := ⟨A.pow_mem hd k, hk ▸ pow_orderOf_eq_one _⟩
  have he : MulAut.conj x (d ^ k) = d ^ k := by
    rw [MulAut.conj_apply, ← mem_centralizer_iff.mp hx _ hf, mul_inv_cancel_right]
  rw [map_pow, hi, inv_pow] at he
  have h := orderOf_dvd_iff_pow_eq_one.mpr (show (d ^ k) ^ 2 = 1 by
    rw [sq]
    exact (congrArg (· * d ^ k) he.symm).trans (inv_mul_cancel _))
  rw [hk] at h
  exact (by decide : ¬ 4 ∣ 2) h

variable [A.Normal]

omit [Finite G] in
instance four_normal : (four A).Normal where
  conj_mem d hd g := by
    refine ⟨Normal.conj_mem d hd.1 g, ?_⟩
    exact (map_pow (MulAut.conj g) d 4).symm.trans
      ((congrArg (MulAut.conj g) hd.2).trans (map_one _))

/-- A central coset of order two with a representative centralizing the
fourth roots can be represented by an involution, provided that the square
of the representative generates a proper subgroup of `A`. -/
private theorem involution_lift (hG : IsPGroup 2 G)
    (hx : x ∈ centralizer (four A : Set G)) (hlt : zpowers (x ^ 2) < A) :
    ∃ v ∈ centralizer (four A : Set G), v ^ 2 = 1 ∧
      QuotientGroup.mk' A v = QuotientGroup.mk' A x := by
  obtain ⟨a, ha, hsq⟩ := exists_root hG hlt
  let b := a⁻¹
  have hb : b ∈ A := A.inv_mem ha
  have hb2 : b ^ 2 = (x ^ 2)⁻¹ := by rw [show b = a⁻¹ from rfl, inv_pow, hsq]
  let v := b * x
  have hv : v ∈ centralizer (four A : Set G) :=
    (centralizer _).mul_mem (le_centralizer_four hb) hx
  have hq : QuotientGroup.mk' A v = QuotientGroup.mk' A x := by
    rw [show v = b * x from rfl, map_mul, show QuotientGroup.mk' A b = 1 from
      (QuotientGroup.eq_one_iff _).mpr hb, one_mul]
  by_cases he : v ^ 2 = 1
  · exact ⟨v,hv,he,hq⟩
  have hb4 : b ^ 4 ≠ 1 := by
    intro hh
    have hcom : Commute b x := mem_centralizer_iff.mp hx b ⟨hb, hh⟩
    exact he (by unfold v; rw [hcom.mul_pow, hb2, inv_mul_cancel])
  have hc : ⁅x,b⁆ ∈ A := by
    rw [commutatorElement_def]
    exact A.mul_mem (Normal.conj_mem b hb x) (A.inv_mem hb)
  have hcb : Commute b ⁅x,b⁆ := setLike_mul_comm hb hc
  have h2 : ⁅x,b⁆ ^ 2 = 1 := by
    rw [hcb.commutatorElement_pow_right, hb2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl x).pow_right 2).inv_right
  have hs : v ^ 2 = ⁅x,b⁆ := by
    have hu : b * x * b * x = (b * ⁅x,b⁆ * b) * x ^ 2 := by
      rw [commutatorElement_def]
      group
    rw [show v = b * x from rfl, sq, ← mul_assoc, hu, hcb.eq, mul_assoc ⁅x,b⁆, ← sq,
      hb2, mul_assoc, inv_mul_cancel, mul_one]
  have hsub : zpowers (v ^ 2) < A := by
    rw [hs]
    refine lt_of_le_not_ge (zpowers_le.mpr hc) fun h => ?_
    have hd := (Nat.card_zpowers b).symm.dvd.trans
      (Subgroup.card_dvd_of_le (zpowers_le.mpr (h hb)))
    rw [Nat.card_zpowers] at hd
    exact hb4 (orderOf_dvd_iff_pow_eq_one.mp
      (hd.trans ((orderOf_dvd_iff_pow_eq_one.mpr h2).trans (by decide))))
  obtain ⟨c, hca, hcs⟩ := exists_root hG hsub
  have hc4 : c ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hcs, hs, h2]
  have hcv : Commute c v := mem_centralizer_iff.mp hv c ⟨hca, hc4⟩
  refine ⟨c * v, (centralizer _).mul_mem (le_centralizer_four hca) hv, ?_, ?_⟩
  · rw [hcv.mul_pow, hcs, hs, ← sq, h2]
  · rw [map_mul, show QuotientGroup.mk' A c = 1 from (QuotientGroup.eq_one_iff _).mpr hca,
      one_mul, hq]

omit [IsCyclic A] in
/-- A nontrivial normal subgroup of the quotient contains a central element
of order two. -/
private theorem central_lift (hG : IsPGroup 2 G) {C : Subgroup G} [C.Normal]
    (h : ¬ C ≤ A) :
    ∃ x ∈ C, x ∉ A ∧ (QuotientGroup.mk' A) x ∈ center (G ⧸ A) ∧ x ^ 2 ∈ A := by
  let q := QuotientGroup.mk' A
  have hQ := hG.to_quotient A
  have := hQ.isNilpotent
  have : (C.map q).Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective A)
  have hne : C.map q ≠ ⊥ := by
    intro he
    exact h fun x hx => (QuotientGroup.eq_one_iff _).mp
      (mem_bot.mp (he ▸ (show q x ∈ C.map q from ⟨x,hx,rfl⟩)))
  let D := C.map q ⊓ center (G ⧸ A)
  have : Nontrivial D :=
    (nontrivial_iff_ne_bot D).mpr (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  obtain ⟨v, -, hv⟩ := central_element (hQ.to_subgroup D)
  have ho := (orderOf_coe v).trans hv
  obtain ⟨x,hx,he⟩ := v.2.1
  have hc := v.2.2
  rw [← he] at hc ho
  refine ⟨x,hx,fun hx' => ?_,hc,?_⟩
  · rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx', orderOf_one] at ho
    contradiction
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd

/-- The centralizer of the fourth roots is a cyclic maximal normal subgroup. -/
theorem cyclic_centralizer (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hg : ¬ IsCyclic G) (hc : z ∈ center G) (ho : orderOf z = 2) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsCyclic A),
      z ∈ A ∧ A ≠ ⊤ ∧ centralizer (four A : Set G) = A := by
  let S := {A : Subgroup G | A.Normal ∧ IsCyclic A ∧ z ∈ A}
  have hs : S.Nonempty :=
    ⟨zpowers z, normal_of_le_center (zpowers_le.mpr hc), inferInstance, mem_zpowers z⟩
  obtain ⟨B, ⟨hb, hcyc, hz⟩, hm⟩ := (Set.toFinite S).exists_maximal hs
  have hne : B ≠ ⊤ := by
    rintro rfl
    exact hg (isCyclic_of_surjective (topEquiv (G := G)) topEquiv.surjective)
  refine ⟨B,hb,hcyc,hz,hne,le_antisymm ?_ le_centralizer_four⟩
  by_contra h
  obtain ⟨u,hu,hout,huq,hu2⟩ := central_lift hG h
  have hlt : zpowers (u ^ 2) < B := by
    refine lt_of_le_not_ge (zpowers_le.mpr hu2) fun hle => ?_
    have hbu := hle.trans (zpowers_le.mpr (npow_mem_zpowers u 2))
    have hub := hm (show zpowers u ∈ S from ⟨normal_lift huq hbu, inferInstance, hbu hz⟩) hbu
    exact hout (hub (mem_zpowers _))
  obtain ⟨v,hv,hv2,he⟩ := involution_lift hG hu hlt
  have hv' : v ∉ B := by
    intro h
    exact hout ((QuotientGroup.eq_one_iff _).mp
      (he.symm.trans ((QuotientGroup.eq_one_iff _).mpr h)))
  refine hn (plane_of_conjugates hG hc ho (fun h => hv' (zpowers_le.mpr hz h)) hv2 (fun g => ?_))
  let d := g * v * g⁻¹ * v⁻¹
  have hd : d ∈ B := by
    rw [← QuotientGroup.ker_mk' B, MonoidHom.mem_ker]
    unfold d
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, he, mem_center_iff.mp huq,
      mul_inv_cancel_right, mul_inv_cancel]
  have hdv : (d * v) ^ 2 = 1 := by
    unfold d
    rw [inv_mul_cancel_right]
    exact (map_pow (MulAut.conj g) v 2).symm.trans
      ((congrArg (MulAut.conj g) hv2).trans (map_one _))
  have hi : MulAut.conj v d = d⁻¹ := by
    have hinv : v⁻¹ = v := inv_eq_of_mul_eq_one_right (by rw [← sq, hv2])
    rw [MulAut.conj_apply, hinv]
    apply eq_inv_of_mul_eq_one_right
    rw [sq, mul_assoc d v (d * v)] at hdv
    rw [mul_assoc v d]
    exact hdv
  exact mem_line hz ho hd (square_one_of_inverted hG hd hv hi)

end TopComb.NormalPlane
