module

public import TopComb.GroupTheory.NormalPlane
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Commutator

/-!
# Normal elementary abelian planes at odd primes

For a noncyclic group of odd prime power order, lift a central element of order
`p` modulo a maximal normal cyclic subgroup `A` containing a central line. The
lift can be chosen of order `p`. Its conjugates differ from it by elements of
the central line, so together they generate a normal plane. This proves the
odd-prime case of tom Dieck III(5.11).
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
  {A : Subgroup G} [IsCyclic A] {z x d : G}

/-- A proper cyclic subgroup of a cyclic p-group lies in its subgroup of p-th powers. -/
theorem exists_root (hG : IsPGroup p G) (h : zpowers x < A) :
    ∃ a ∈ A, a ^ p = x := by
  classical
  obtain ⟨a, ha⟩ := A.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  have hx : x ∈ A := h.le (mem_zpowers x)
  have hy : a ∈ A := ha ▸ mem_zpowers a
  have hlt := card_lt_of_lt h
  rw [← ha, Nat.card_zpowers, Nat.card_zpowers] at hlt
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow x
  obtain ⟨n, hn⟩ := hG.exists_orderOf_eq_pow a
  rw [hm, hn] at hlt
  have hmn : m < n := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
  have hd : orderOf x ∣ orderOf (a ^ p) := by
    obtain _ | n := n
    · omega
    have hd : p ∣ orderOf a := hn.symm ▸ dvd_pow_self p (Nat.succ_ne_zero n)
    rw [orderOf_pow, Nat.gcd_eq_right hd, hm, hn, pow_succ, Nat.mul_div_cancel _ hp.out.pos]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ hmn)
  have hm' := mem_zpowers_of_order_dvd hx (A.pow_mem hy p) hd
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm')
  exact ⟨a ^ k, A.pow_mem hy k, (pow_right_comm a k p).trans hk⟩

omit hp in
/-- In a cyclic subgroup containing a given line of order p, every element
of order dividing p lies on that line. -/
theorem mem_line (hz : z ∈ A) (ho : orderOf z = p) (hd : d ∈ A) (hdp : d ^ p = 1) :
    d ∈ zpowers z :=
  mem_zpowers_of_order_dvd hd hz (ho.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr hdp)

variable [A.Normal]

/-- The error term in taking the p-th power of a product vanishes when the
commutator lies on the central line. -/
private theorem product_power (hodd : p ≠ 2) (hz : z ∈ A) (ho : orderOf z = p)
    (hc : z ∈ center G) (hd : d ∈ A) (hcomm : Commute x (d ^ p)) :
    (d * x) ^ p = d ^ p * x ^ p := by
  have hm : ⁅x, d⁆ ∈ A := by
    rw [commutatorElement_def]
    exact A.mul_mem (Normal.conj_mem d hd x) (A.inv_mem hd)
  have hdc : Commute d ⁅x,d⁆ := setLike_mul_comm hd hm
  have hcp : ⁅x,d⁆ ^ p = 1 := by
    rw [hdc.commutatorElement_pow_right]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  have hcz : ⁅x,d⁆ ∈ center G := zpowers_le.mpr hc (mem_line hz ho hm hcp)
  have hxc : Commute x ⁅x,d⁆ := mem_center_iff.mp hcz x
  have hdvd := hp.out.dvd_choose_self (k := 2) (by decide)
    (lt_of_le_of_ne hp.out.two_le (Ne.symm hodd))
  have he := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hcp).trans hdvd)
  rw [hdc.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hxc p, he, mul_one]

omit [Finite G] in
/-- The product of the first n conjugates of `d` is multiplicative in powers
of `d`, since every conjugate lies in the same cyclic subgroup. -/
private theorem norm_power (hd : d ∈ A) (x : G) (k n : ℕ) :
    (d ^ k * x) ^ n * (x ^ n)⁻¹ = ((d * x) ^ n * (x ^ n)⁻¹) ^ k := by
  have step (a : G) (m : ℕ) :
      (a * x) ^ (m+1) * (x ^ (m+1))⁻¹ =
        (a * x) ^ m * (x ^ m)⁻¹ * (x ^ m * a * (x ^ m)⁻¹) := by
      rw [pow_succ, pow_succ]
      group
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : (d * x) ^ n * (x ^ n)⁻¹ ∈ A := by
      rw [← QuotientGroup.ker_mk' A]
      rw [MonoidHom.mem_ker, map_mul, map_pow, map_mul, map_inv, map_pow,
        show QuotientGroup.mk' A d = 1 from (QuotientGroup.eq_one_iff d).mpr hd, one_mul,
        mul_inv_cancel]
    have hcom : Commute ((d * x) ^ n * (x ^ n)⁻¹) (x ^ n * d * (x ^ n)⁻¹) :=
      setLike_mul_comm hu (Normal.conj_mem d hd (x ^ n))
    rw [step, ih, step, hcom.mul_pow]
    exact congrArg (_ * ·) (map_pow (MulAut.conj (x ^ n)) d k)

/-- If two lifts of order dividing p differ by an element of `A`, that
difference lies on the distinguished central line. Otherwise it has a power
of order `p²`. Its norm is still one, contradicting the product formula. -/
private theorem difference_mem_line (hG : IsPGroup p G) (hodd : p ≠ 2)
    (hz : z ∈ A) (ho : orderOf z = p) (hc : z ∈ center G)
    (hd : d ∈ A) (hx : x ^ p = 1) (hdx : (d * x) ^ p = 1) : d ∈ zpowers z := by
  apply mem_line hz ho hd
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow d
  by_cases h : m ≤ 1
  · apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hm]
    simpa only [pow_one] using pow_dvd_pow p h
  let k := p ^ (m - 2)
  have hk : orderOf d = p ^ 2 * k := by
    rw [hm, show k = p ^ (m - 2) from rfl, ← pow_add, show 2 + (m - 2) = m by omega]
  have he : orderOf (d ^ k) = p ^ 2 := by
    have hk0 : k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    rw [orderOf_pow_of_dvd hk0 (by rw [hk]; exact dvd_mul_left _ _), hk,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
  have hkp : (d ^ k) ^ p ∈ center G := by
    apply zpowers_le.mpr hc
    apply mem_line hz ho (A.pow_mem (A.pow_mem hd k) p)
    rw [← pow_mul, ← sq, ← he, pow_orderOf_eq_one]
  have hh := norm_power hd x k p
  rw [hdx, hx, inv_one, mul_one, mul_one, one_pow,
    product_power hodd hz ho hc (A.pow_mem hd k) (mem_center_iff.mp hkp x),
    hx, mul_one] at hh
  have hle := Nat.le_of_dvd hp.out.pos (orderOf_dvd_iff_pow_eq_one.mpr hh)
  rw [he] at hle
  have hlt := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr (by decide : 1 < (2 : ℕ))
  rw [pow_one] at hlt
  exact (hlt.not_ge hle).elim

/-- A noncyclic finite p-group at an odd prime contains a normal elementary
abelian subgroup of rank two. -/
theorem exists_normal_plane_of_odd (hG : IsPGroup p G) (hodd : p ≠ 2)
    (hn : ¬ IsCyclic G) : HasNormalPlane p G := by
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    fun h => hn (by have := h; exact isCyclic_of_subsingleton)
  obtain ⟨z, hc, ho⟩ := central_element hG
  obtain ⟨A, ha, hcyc, hz, u, hu, huq, hlt⟩ := maximal_cyclic_lift hG hn hc
  obtain ⟨a, ha', hap⟩ := exists_root hG hlt
  let v := a⁻¹ * u
  have hav : a⁻¹ ∈ A := A.inv_mem ha'
  have hv : v ∉ A := fun h => hu (by simpa [v] using A.mul_mem ha' h)
  have hcomm : Commute u ((a⁻¹) ^ p) := by
    rw [inv_pow, hap]
    exact ((Commute.refl u).pow_right p).inv_right
  have hvp : v ^ p = 1 := by
    unfold v
    rw [product_power hodd hz ho hc hav hcomm, inv_pow, hap, inv_mul_cancel]
  let q := QuotientGroup.mk' A
  have hvq : q v ∈ center (G ⧸ A) := by
    rw [show v = a⁻¹ * u from rfl, map_mul, show q a⁻¹ = 1 from
      (QuotientGroup.eq_one_iff _).mpr hav, one_mul]
    exact huq
  refine plane_of_conjugates hG hc ho (fun h => hv (zpowers_le.mpr hz h)) hvp (fun g => ?_)
  have hd : g * v * g⁻¹ * v⁻¹ ∈ A := by
    rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker]
    change q (g * v * g⁻¹ * v⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mem_center_iff.mp hvq (q g),
      mul_inv_cancel_right, mul_inv_cancel]
  apply difference_mem_line hG hodd hz ho hc hd hvp
  rw [inv_mul_cancel_right]
  exact (map_pow (MulAut.conj g) v p).symm.trans
    ((congrArg (MulAut.conj g) hvp).trans (map_one _))

/-- **Tom Dieck III(5.11), odd primes.** -/
theorem cyclic_of_no_normal_plane (hG : IsPGroup p G) (hodd : p ≠ 2)
    (hn : ¬ HasNormalPlane p G) : IsCyclic G :=
  by_contra fun h => hn (exists_normal_plane_of_odd hG hodd h)

end TopComb.NormalPlane
