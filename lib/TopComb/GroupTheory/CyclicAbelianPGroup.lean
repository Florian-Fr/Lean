module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.Commutator

/-!
# Finite p-groups with cyclic abelian subgroups

A cyclic subgroup of maximal order is self-centralizing. An element of prime order
modulo this subgroup forces the prime to be two and acts by inversion. This determines
the normalizer and, by nilpotence, the whole group. We construct the isomorphism with
Mathlib's generalized quaternion group explicitly.
-/

@[expose] public section

namespace TopComb

open Subgroup
open scoped commutatorElement

namespace CyclicAbelianPGroup

variable {G : Type*} [Group G] [Finite G] {a x y : G}

variable (hab : ∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H)
include hab

private theorem power_of_commute (hc : Commute x y) (h : x ^ orderOf y = 1) :
    x ∈ zpowers y := by
  let H := closure ({x, y} : Set G)
  have hpair : ({x, y} : Set G).Pairwise Commute := by
    intro u hu v hv _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact hc | exact hc.symm | exact Commute.refl _
  have : IsMulCommutative H := isMulCommutative_closure hpair
  have : IsCyclic H := hab H fun _ hu _ hv => setLike_mul_comm hu hv
  have hx : x ∈ H := subset_closure (by simp)
  have hy : y ∈ H := subset_closure (by simp)
  have hle : zpowers (⟨x, hx⟩ : H) ≤ zpowers (⟨y, hy⟩ : H) := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_mk, Subgroup.orderOf_mk, orderOf_dvd_iff_pow_eq_one]
    exact h
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (zpowers_le.mp hle)
  exact mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

variable {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
include hG

private theorem central_of_pow_eq_one [Nontrivial G] (hx : x ^ p = 1) :
    x ∈ center G := by
  have := hG.center_nontrivial
  have hdiv := (hG.to_subgroup (center G)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdiv
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  exact zpowers_le.mpr z.property (power_of_commute hab (mem_center_iff.mp z.property x)
    (by rw [hz', hx]))

variable (hmax : ∀ x : G, orderOf x ∣ orderOf a)
include hmax
variable [Nontrivial G]

private theorem small_mem (hx : x ^ p = 1) : x ∈ zpowers a :=
  power_of_commute hab (mem_center_iff.mp (central_of_pow_eq_one hab hG hx) a).symm
    (orderOf_dvd_iff_pow_eq_one.mp (hmax x))

private theorem external_order (hn : x ∈ normalizer (zpowers a : Set G))
    (hx : x ∉ zpowers a) (hxp : x ^ p ∈ zpowers a) : p = 2 ∧ orderOf x = 4 := by
  classical
  have hap : p ∣ orderOf a :=
    (hG.dvd_orderOf (show x ≠ 1 from fun h => hx (h.symm ▸ (zpowers a).one_mem))).trans (hmax x)
  have hpow : (x ^ p) ^ orderOf (a ^ p) = 1 := by
    rw [← pow_mul, orderOf_pow, Nat.gcd_eq_right hap, Nat.mul_div_cancel' hap]
    exact orderOf_dvd_iff_pow_eq_one.mp (hmax x)
  have hm := power_of_commute hab (show Commute (x ^ p) (a ^ p) from
    setLike_mul_comm hxp (npow_mem_zpowers a p)) hpow
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  -- Remove a p-th root of x^p inside the cyclic subgroup.
  let d := (a ^ i)⁻¹
  have hd : d ∈ zpowers a := (zpowers a).inv_mem (npow_mem_zpowers a i)
  have hdp : d ^ p = (x ^ p)⁻¹ := by
    rw [show d = (a ^ i)⁻¹ from rfl, inv_pow, pow_right_comm, hi]
  have hout : d * x ∉ zpowers a := fun h => hx (by
    simpa using (zpowers a).mul_mem ((zpowers a).inv_mem hd) h)
  have hc : ⁅x, d⁆ ∈ zpowers a := by
    rw [commutatorElement_def]
    exact (zpowers a).mul_mem ((mem_normalizer_iff.mp hn d).mp hd) ((zpowers a).inv_mem hd)
  have hdc : Commute d ⁅x, d⁆ := setLike_mul_comm hd hc
  have hcp : ⁅x, d⁆ ^ p = 1 := by
    rw [hdc.commutatorElement_pow_right, hdp]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl x).pow_right p).inv_right
  have hxc : Commute x ⁅x, d⁆ := mem_center_iff.mp (central_of_pow_eq_one hab hG hcp) x
  have hprod := hdc.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hxc p
  rw [hdp, inv_mul_cancel, one_mul] at hprod
  have hp2 : p = 2 := by
    by_contra h
    have hdvd := hp.out.dvd_choose_self (k := 2) (by decide)
      (lt_of_le_of_ne hp.out.two_le (Ne.symm h))
    exact hout (small_mem hab hG hmax (hprod.trans (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr hcp).trans hdvd))))
  subst p
  have hfour : (d * x) ^ 4 = 1 := by
    change (d * x) ^ (2 * 2) = 1
    rw [pow_mul, hprod, Nat.choose_self, pow_one, hcp]
  have hsmall : ¬ 4 ∣ orderOf (x ^ 2) := by
    intro hdvd
    have hcom : Commute (d * x) (x ^ 2) :=
      (show Commute d (x ^ 2) from setLike_mul_comm hd hxp).mul_left ((Commute.refl x).pow_right 2)
    exact hout (zpowers_le.mpr hxp (power_of_commute hab hcom
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hfour).trans hdvd))))
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow (x ^ 2)
  have hle : k ≤ 1 := by
    by_contra! h
    exact hsmall (hk.symm ▸ pow_dvd_pow 2 (show 2 ≤ k from h))
  have hs : x ^ 2 ≠ 1 := fun h => hx (small_mem hab hG hmax h)
  have he : orderOf (x ^ 2) = 2 := by
    interval_cases k
    · exact (hs (orderOf_eq_one_iff.mp hk)).elim
    · exact hk
  rw [orderOf_pow, Nat.gcd_eq_right (hG.dvd_orderOf (show x ≠ 1 by
    rintro rfl
    exact hx (zpowers a).one_mem))] at he
  have hdvd : 2 ∣ orderOf x := hG.dvd_orderOf (by rintro rfl; exact hx (zpowers a).one_mem)
  exact ⟨rfl, by omega⟩

omit hp hG hmax [Nontrivial G] in
private theorem eq_of_involutions (h2 : IsPGroup 2 G) (hx : orderOf x = 2)
    (hy : orderOf y = 2) : x = y := by
  classical
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx
  have := nontrivial_of_ne x 1 hx1
  have hx2 : x ^ 2 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hc : Commute x y := (mem_center_iff.mp (central_of_pow_eq_one hab h2 hx2) y).symm
  have hm := power_of_commute hab hc (by rw [hy, hx2])
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [Finset.mem_range, hy] at hi
  interval_cases i
  · exact (hx1 (by simpa using hi'.symm)).elim
  · simpa using hi'.symm

private theorem external_inverts (hn : x ∈ normalizer (zpowers a : Set G))
    (hx : x ∉ zpowers a) (hxp : x ^ p ∈ zpowers a) :
    p = 2 ∧ orderOf x = 4 ∧ MulAut.conj x a = a⁻¹ := by
  obtain ⟨rfl, ho⟩ := external_order hab hG hmax hn hx hxp
  have hax : a * x ∉ zpowers a := fun h => hx (by
    simpa using (zpowers a).mul_mem ((zpowers a).inv_mem (mem_zpowers a)) h)
  have he : (a * x) ^ 2 = a * (x * a * x⁻¹) * x ^ 2 := by rw [sq (a * x)]; group
  have ham : (a * x) ^ 2 ∈ zpowers a := by
    rw [he]
    exact (zpowers a).mul_mem ((zpowers a).mul_mem (mem_zpowers a)
      ((mem_normalizer_iff.mp hn _).mp (mem_zpowers a))) hxp
  have hao := (external_order hab hG hmax
    ((normalizer _).mul_mem (le_normalizer (mem_zpowers a)) hn) hax ham).2
  have hs : (a * x) ^ 2 = x ^ 2 := eq_of_involutions hab hG
    (by rw [orderOf_pow, hao]; decide) (by rw [orderOf_pow, ho]; decide)
  refine ⟨rfl, ho, ?_⟩
  rw [he, mul_eq_right] at hs
  exact eq_inv_of_mul_eq_one_right hs

omit hp hG hmax hab [Nontrivial G] in
private theorem square_cannot_invert (hn : x ∈ normalizer (zpowers a : Set G))
    (ha : 4 ∣ orderOf a) (hinv : MulAut.conj (x ^ 2) a = a⁻¹) : False := by
  classical
  have hm : MulAut.conj x a ∈ zpowers a := (mem_normalizer_iff.mp hn _).mp (mem_zpowers a)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [sq, map_mul, MulAut.mul_apply, ← hi, map_pow, ← hi, ← pow_mul] at hinv
  have hd : 4 ∣ i * i + 1 := ha.trans (orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [pow_succ, hinv, inv_mul_cancel]))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod] at hd
  have hb : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = k at hb hd
  interval_cases k <;> contradiction

private theorem normalizer_action (hn : x ∈ normalizer (zpowers a : Set G))
    (hx : x ∉ zpowers a) : p = 2 ∧ orderOf x = 4 ∧ MulAut.conj x a = a⁻¹ := by
  obtain ⟨k, hk⟩ := hG x
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, pow_one] at hk
    exact (hx (by rw [hk]; exact (zpowers a).one_mem)).elim
  | succ k ih =>
    by_cases hm : x ^ p ∈ zpowers a
    · exact external_inverts hab hG hmax hn hx hm
    rw [pow_succ', pow_mul] at hk
    obtain ⟨rfl, ho, hinv⟩ := ih ((normalizer _).pow_mem hn p) hm hk
    exact (square_cannot_invert hn (ho ▸ hmax (x ^ 2)) hinv).elim

/-- If the cyclic subgroup has order greater than four, it is characteristic in
its normalizer. At exponent four all squares are central. -/
private theorem normalizer_top (hp2 : p = 2) :
    normalizer (zpowers a : Set G) = ⊤ := by
  subst p
  have := hG.isNilpotent
  by_contra hne
  obtain ⟨g, hg, hg'⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent _ (lt_top_iff_ne_top.mpr hne))
  have hmem : MulAut.conj g a ∈ zpowers a := by
    by_cases ho : orderOf a = 4
    · have hs (y : G) : y ^ 2 ∈ zpowers a := by
        apply small_mem hab hG hmax
        rw [← pow_mul]
        exact orderOf_dvd_iff_pow_eq_one.mp (show orderOf y ∣ 4 from ho ▸ hmax y)
      have he : MulAut.conj g a = (g * a) ^ 2 * a⁻¹ * (g ^ 2)⁻¹ := by
        rw [MulAut.conj_apply, sq (g * a)]
        group
      rw [he]
      exact (zpowers a).mul_mem ((zpowers a).mul_mem (hs _) ((zpowers a).inv_mem (mem_zpowers a)))
        ((zpowers a).inv_mem (hs _))
    · by_contra h
      have hn : MulAut.conj g a ∈ normalizer (zpowers a : Set G) :=
        (mem_normalizer_iff.mp hg a).mp (le_normalizer (mem_zpowers a))
      exact ho (((MulAut.conj g).orderOf_eq a).symm.trans
        (normalizer_action hab hG hmax hn h).2.1)
  apply hg'
  rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hmem)
  rw [Nat.card_zpowers, Nat.card_zpowers, (MulAut.conj g).orderOf_eq]

omit hG hp hab hmax [Nontrivial G] in
private theorem of_quaternion_relations {n : ℕ} [NeZero n]
    (ha : orderOf a = 2 * n) (hx : x ∉ zpowers a)
    (hinv : MulAut.conj x a = a⁻¹) (hxx : x ^ 2 = a ^ n)
    (hcoset : ∀ y ∉ zpowers a, x⁻¹ * y ∈ zpowers a) :
    Nonempty (QuaternionGroup n ≃* G) := by
  classical
  let θ : ZMod (2 * n) → G := fun i => a ^ i.val
  have hcast (i : ℕ) : θ i = a ^ i := by
    dsimp [θ]
    rw [ZMod.val_natCast, ← ha, pow_mod_orderOf]
  have hadd (i j : ZMod (2 * n)) : θ (i + j) = θ i * θ j := by
    change θ (i + j) = a ^ i.val * a ^ j.val
    rw [← pow_add, ← hcast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hsub (i j : ZMod (2 * n)) : θ (j - i) = (θ i)⁻¹ * θ j := by
    rw [← mul_left_cancel_iff (a := θ i), ← hadd, add_sub_cancel, mul_inv_cancel_left]
  have hswap (i : ZMod (2 * n)) : θ i * x = x * (θ i)⁻¹ := by
    have hi : MulAut.conj x (θ i) = (θ i)⁻¹ := by
      change MulAut.conj x (a ^ i.val) = (a ^ i.val)⁻¹
      rw [map_pow, hinv, inv_pow]
    have hi' : MulAut.conj x (θ i)⁻¹ = θ i := by rw [map_inv, hi, inv_inv]
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hi'
    exact hi'.symm
  let f : QuaternionGroup n → G
    | .a i => θ i
    | .xa i => x * θ i
  have hmul (u v : QuaternionGroup n) : f (u * v) = f u * f v := by
    cases u with
    | a i =>
      cases v with
      | a j => exact hadd i j
      | xa j =>
        change x * θ (j - i) = θ i * (x * θ j)
        rw [hsub, ← mul_assoc, ← hswap, mul_assoc]
    | xa i =>
      cases v with
      | a j =>
        change x * θ (i + j) = x * θ i * θ j
        rw [hadd, mul_assoc]
      | xa j =>
        change θ (↑n + j - i) = x * θ i * (x * θ j)
        rw [add_sub_assoc, hadd, hcast, ← hxx, hsub, sq, mul_assoc x x,
          mul_assoc x (θ i), ← mul_assoc (θ i), hswap, mul_assoc x]
  have hθ : Function.Injective θ := by
    intro i j h
    change a ^ i.val = a ^ j.val at h
    rw [pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
    exact h
  have hne (i j : ZMod (2 * n)) : x * θ i ≠ θ j := by
    intro h
    apply hx
    rw [← mul_inv_cancel_right x (θ i), h]
    exact (zpowers a).mul_mem (npow_mem_zpowers _ _) ((zpowers a).inv_mem (npow_mem_zpowers _ _))
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (hθ h)
    · exact (hne j i h.symm).elim
    · exact (hne i j h).elim
    · exact congrArg _ (hθ (mul_left_cancel h))
  have he (y : G) (hy : y ∈ zpowers a) : ∃ i, θ i = y := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
    exact ⟨i, (hcast i).trans hi⟩
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ zpowers a
    · obtain ⟨i, hi⟩ := he y hy
      exact ⟨.a i, hi⟩
    · obtain ⟨i, hi⟩ := he _ (hcoset y hy)
      exact ⟨.xa i, (congrArg (x * ·) hi).trans (mul_inv_cancel_left _ _)⟩
  exact ⟨MulEquiv.ofBijective (⟨f, hmul⟩ : QuaternionGroup n →ₙ* G) ⟨hinj, hsurj⟩⟩

end CyclicAbelianPGroup

open CyclicAbelianPGroup

/-- If every abelian subgroup of a finite p-group is cyclic, then the group is cyclic
or it is a generalized quaternion group of order `2 ^ (k + 3)` and `p = 2`. -/
theorem cyclic_or_quaternion_of_abelian_subgroups_cyclic
    {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
    (hab : ∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, Nonempty (QuaternionGroup (2 ^ (k + 1)) ≃* G)) := by
  classical
  by_cases hcyc : IsCyclic G
  · exact Or.inl hcyc
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    fun h => hcyc (by have := h; exact isCyclic_of_subsingleton)
  let := Fintype.ofFinite G
  obtain ⟨a, -, hmax'⟩ := Finset.univ.exists_max_image (fun x : G => orderOf x) Finset.univ_nonempty
  have hmax (x : G) : orderOf x ∣ orderOf a := by
    have h := hmax' x (Finset.mem_univ _)
    obtain ⟨i, hi⟩ := hG.exists_orderOf_eq_pow x
    obtain ⟨j, hj⟩ := hG.exists_orderOf_eq_pow a
    rw [hi, hj] at h ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp h)
  have hn : zpowers a < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hcyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, h⟩)
  have := hG.isNilpotent
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ hn)
  obtain ⟨rfl, ho, hinv⟩ := normalizer_action hab hG hmax hx hx'
  have hall : normalizer (zpowers a : Set G) = ⊤ := normalizer_top hab hG hmax rfl
  have hcoset (y : G) (hy : y ∉ zpowers a) : x⁻¹ * y ∈ zpowers a := by
    have hnorm : y ∈ normalizer (zpowers a : Set G) := hall.symm ▸ mem_top y
    have hi := (normalizer_action hab hG hmax hnorm hy).2.2
    have hconj : MulAut.conj (x⁻¹ * y) a = a := by
      rw [map_mul, map_inv, MulAut.mul_apply, hi, ← hinv, MulAut.inv_apply_self]
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hconj
    exact power_of_commute hab hconj (orderOf_dvd_iff_pow_eq_one.mp (hmax _))
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow a
  have hd : 4 ∣ orderOf a := ho ▸ hmax x
  have hk2 : 2 ≤ k := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (show 2 ^ 2 ∣ 2 ^ k from hk ▸ hd)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have ha : orderOf a = 2 * 2 ^ (k + 1) := hk.trans (pow_succ' 2 (k + 1))
  have hxx : x ^ 2 = a ^ (2 ^ (k + 1)) := by
    apply eq_of_involutions hab hG
    · rw [orderOf_pow, ho]; decide
    · have h := orderOf_pow_orderOf_div (orderOf_pos a).ne' (show 2 ∣ orderOf a by omega)
      rwa [show orderOf a / 2 = 2 ^ (k + 1) by omega] at h
  exact Or.inr ⟨rfl, k, of_quaternion_relations ha hx' hinv hxx hcoset⟩

end TopComb
