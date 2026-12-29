module

public import TopComb.AlmostCovers.Cycles
public import TopComb.AlmostCovers.Integral
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# A Lubell inequality for subset sums

For arbitrary real entries, the supports summing to one need not form an
antichain. Their disjoint collections of first passages give a weighted
inequality with a factor equal to the reciprocal of the support size.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset
open scoped Nat

variable {α : Type*} [DecidableEq α]

/-- Counting rotated orders of the support with arbitrary orders of the complement. -/
lemma passage_card (a : α → ℝ) {S U : Finset α} (h : S ⊆ U) (ha : ∑ i ∈ S, a i = 1) :
    (S.card - 1)! * (U.card - S.card)! ≤ (passages a U S).card := by
  classical
  have hs : 0 < S.card := card_pos.mpr (by
    by_contra! he
    simp [he] at ha)
  have first (l : orders S) : ∃ i < S.card, First a (l.val.rotate i) := by
    rw [← (order_data l.property).2.2]
    apply rotate_first
    exact (((order_mem.mp l.property).map a).sum_eq.trans (sum_map_toList S a)).trans ha
  choose k hk good using first
  let Y := ↥(orders S) × ↥(orders (U \ S))
  let word (l : Y) := l.1.val.rotate (k l.1) ++ l.2.val
  have mem (l : Y) : word l ∈ passages a U S := by
    have mp : l.1.val.rotate (k l.1) ∈ orders S :=
      order_mem.mpr ((List.rotate_perm _ _).trans (order_mem.mp l.1.property))
    exact mem_filter.mpr ⟨order_append h mp l.2.property, _, mp, good _, l.2.val, rfl⟩
  let f : Y → ↥(passages a U S) × Fin S.card :=
    fun l => (⟨word l, mem l⟩, ⟨k l.1, hk _⟩)
  have inj : Function.Injective f := by
    intro l t e
    have hw : word l = word t := congrArg (fun z => z.1.val) e
    have eq : k l.1 = k t.1 := congrArg (fun z => z.2.val) e
    unfold word at hw
    rw [eq] at hw
    have len : l.1.val.length = t.1.val.length :=
      (order_data l.1.property).2.2.trans (order_data t.1.property).2.2.symm
    obtain ⟨ep, es⟩ := List.append_inj hw (by simpa)
    exact Prod.ext (Subtype.ext (List.rotate_eq_rotate.mp ep)) (Subtype.ext es)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Y, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_orders,
    card_sdiff_of_subset h] at bound
  have fac : S.card ! = S.card * (S.card - 1)! := by
    simpa [Nat.sub_add_cancel hs] using Nat.factorial_succ (S.card - 1)
  rw [fac, mul_assoc, mul_comm S.card] at bound
  exact Nat.le_of_mul_le_mul_right bound hs

/-- The weight assigned to the layer of cardinality `t` in dimension `n`. -/
def weight (n t : ℕ) : ℝ :=
  if t = 0 then 0 else ((((t - 1)! * (n - t)! : ℕ) : ℝ) / n !)

lemma weight_nonneg (n t : ℕ) : 0 ≤ weight n t := by
  unfold weight
  split <;> positivity

lemma weight_choose {n t : ℕ} (h : t ≤ n) :
    weight n t = 1 / ((t : ℝ) * n.choose t) := by
  by_cases he : t = 0
  · simp [he, weight]
  have ht : 0 < t := Nat.pos_of_ne_zero he
  have fac : t ! = t * (t - 1)! := by
    simpa [Nat.sub_add_cancel ht] using Nat.factorial_succ (t - 1)
  have e := Nat.choose_mul_factorial_mul_factorial h
  rw [fac] at e
  have hc := Nat.choose_pos h
  have hn := Nat.factorial_pos n
  rw [weight, ite_eq_right he, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast (show (t - 1)! * (n - t)! * (t * n.choose t) = n.factorial by rw [← e]; ring)

variable {n : ℕ}

/-- Nonempty supports on the hyperplane with equation `∑ aᵢ xᵢ = 1`. -/
def sectionAt (a : Fin n → ℝ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => ∑ i ∈ S, a i = 1

lemma section_mem {a : Fin n → ℝ} {S : Finset (Fin n)} :
    S ∈ sectionAt a ↔ ∑ i ∈ S, a i = 1 := by simp [sectionAt]

lemma weight_section (a : Fin n → ℝ) :
    ∑ S ∈ sectionAt a, weight n S.card ≤ 1 := by
  classical
  let A := sectionAt a
  let B := passages a univ
  have disj : (↑A : Set _).PairwiseDisjoint B := fun _ _ _ _ ne => passages_disjoint _ _ ne
  have sub : A.biUnion B ⊆ orders univ := by
    intro l hl
    obtain ⟨S, _, hs⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hs).1
  have b := card_le_card sub
  rw [card_biUnion disj, card_orders, card_univ, Fintype.card_fin] at b
  have le (S) (hs : S ∈ A) : weight n S.card ≤ (B S).card / (n ! : ℝ) := by
    have h : S.Nonempty := by
      have e := section_mem.mp hs
      by_contra! ne
      simp [ne] at e
    have hs' := passage_card a (subset_univ S) (section_mem.mp hs)
    rw [card_univ, Fintype.card_fin] at hs'
    rw [weight, ite_eq_right h.card_pos.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs') (by positivity)
  apply (sum_le_sum le).trans
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < n !),
    one_mul]
  exact_mod_cast b

/-- Theorem 1.3 in subset form. -/
theorem subset_sum (a : Fin n → ℝ) :
    ∑ S ∈ sectionAt a, 1 / ((S.card : ℝ) * n.choose S.card) ≤ 1 := by
  apply le_trans _ (weight_section a)
  exact (sum_congr rfl fun S _ => (weight_choose (n := n) (t := S.card)
    (by simpa using S.card_le_univ)).symm).le

/-- Theorem 1.3 in layer form. -/
theorem layer_sum (a : Fin n → ℝ) :
    ∑ t ∈ Icc 1 n, ((sectionAt a).filter fun S => S.card = t).card /
      ((t : ℝ) * n.choose t) ≤ 1 := by
  have hm (S) (hs : S ∈ sectionAt a) : S.card ∈ Icc 1 n := by
    refine mem_Icc.mpr ⟨?_, by simpa using S.card_le_univ⟩
    apply card_pos.mpr
    have e := section_mem.mp hs
    by_contra! ne
    simp [ne] at e
  have h := subset_sum a
  rw [← sum_fiberwise_of_maps_to hm] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro t _
  rw [← mul_one_div, ← nsmul_eq_mul, ← sum_const]
  exact (sum_congr rfl fun S hs => by rw [(mem_filter.mp hs).2]).le

end TopComb.AlmostCovers
