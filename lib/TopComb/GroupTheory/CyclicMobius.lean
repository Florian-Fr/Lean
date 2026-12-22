module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import TopComb.EquivariantHomotopy.CyclicSubgroupSums
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Möbius inversion over cyclic subgroups

For any abelian-group valued function on a finite group, the total sum is obtained
from its sums over cyclic subgroups by weighting each inclusion D ≤ C by μ([C:D]).
This is the counting argument of tom Dieck, *Transformation Groups*, III(5.5).
-/

@[expose] public section

namespace TopComb

open Subgroup ArithmeticFunction Finset
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {A : Type*} [AddCommGroup A]

private theorem sum_order_dvd_of_cyclic [IsCyclic G] (a : G → A) (D : Subgroup G) :
    (∑ x : G, if orderOf x ∣ Nat.card D then a x else 0) = ∑ x : D, a x := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  intro x
  rw [mem_filter, and_iff_right (mem_univ x), ← Nat.card_zpowers,
    ← IsCyclic.subgroup_le_iff_card_dvd, zpowers_le]

/-- Möbius inversion for the contribution of generators of a cyclic group. -/
theorem sum_generators_of_cyclic [IsCyclic G] (a : G → A) :
    (∑ x : G, if orderOf x = Nat.card G then a x else 0) =
      ∑ D : Subgroup G, moebius D.index • ∑ x : D, a x := by
  let f (n : ℕ) := ∑ x : G, if n = orderOf x then a x else 0
  let g (n : ℕ) := ∑ x : G, if orderOf x ∣ n then a x else 0
  have h : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := by
    intro n hn
    unfold f g
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq']
    simp only [Nat.mem_divisors, and_iff_left hn.ne']
  have inv := (sum_eq_iff_sum_smul_moebius_eq.mp h) (Nat.card G) Nat.card_pos
  have he : f (Nat.card G) = ∑ x : G, if orderOf x = Nat.card G then a x else 0 := by
    simp only [f, eq_comm]
  rw [← he, ← inv]
  symm
  refine Finset.sum_bij (fun D _ => (D.index, Nat.card D)) ?_ ?_ ?_ ?_
  · intro D _
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨D.index_mul_card, Nat.card_pos.ne'⟩
  · intro D _ E _ h
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (congrArg Prod.snd h)
  · rintro ⟨i, j⟩ hij
    have hij : i * j = Nat.card G := (Nat.mem_divisorsAntidiagonal.mp hij).1
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
    have ho := orderOf_eq_card_of_zpowers_eq_top hx
    have hd : j ∣ orderOf x := by rw [ho, ← hij]; exact dvd_mul_left _ _
    let D := zpowers (x ^ (orderOf x / j))
    have hj : Nat.card D = j := (Nat.card_zpowers _).trans
      (orderOf_pow_orderOf_div (orderOf_pos x).ne' hd)
    have hi := D.index_mul_card
    rw [hj, ← hij] at hi
    exact ⟨D, mem_univ _, Prod.ext (Nat.eq_of_mul_eq_mul_right
      (hj ▸ Nat.card_pos (α := D)) hi) hj⟩
  · intro D _
    exact congrArg (moebius D.index • ·) (sum_order_dvd_of_cyclic a D).symm

/-- The summands in the cyclic subgroup partition are the elements of full order there. -/
theorem genSum_eq_sum_full_order (a : G → A) (C : Subgroup G) :
    genSum a C = ∑ x : C, if orderOf x = Nat.card C then a x else 0 := by
  unfold genSum
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro x hx
    have ho := (mem_filter.mp hx).2
    rw [← Subgroup.orderOf_coe x, ← Nat.card_zpowers] at ho
    exact mem_filter.mpr ⟨mem_univ _, Subgroup.eq_of_le_of_card_ge
      (zpowers_le.mpr x.property) ho.ge⟩
  · intro x hx
    have he := (mem_filter.mp hx).2
    have hm : x ∈ C := he ▸ mem_zpowers x
    refine ⟨⟨x, hm⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, he]

/-- Regroup a sum by cyclic subgroups, then invert on each divisor lattice. -/
theorem sum_eq_sum_cyclic_moebius (a : G → A) :
    (∑ x : G, a x) = ∑ C ∈ (Finset.univ.filter (fun C : Subgroup G => IsCyclic C)),
      ∑ D : Subgroup C, moebius D.index • ∑ x : D, a x.val := by
  rw [← Finset.sum_fiberwise Finset.univ Subgroup.zpowers a, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hc : IsCyclic C
  · rw [ite_eq_left hc, ← sum_generators_of_cyclic (fun x : C => a x)]
    exact genSum_eq_sum_full_order a C
  · rw [ite_eq_right hc]
    exact genSum_eq_zero_of_not_isCyclic a hc

end TopComb
