module

public import TopComb.AlmostCovers.SubsetSums

@[expose] public section

/-!
# Weights of layers and binary hyperplanes

Adding an unused coordinate splits each nonempty support's weight between
its two extensions. For a binary normal this gives equality in the subset-sum
bound, and by symmetry the same weights give a fractional cover.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset
open scoped Nat

/-- The harmonic number with `n` terms. -/
def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

lemma split_weight {t n : ℕ} (le : t ≤ n) :
    weight (n + 1) t + weight (n + 1) (t + 1) =
      weight n t + if t = 0 then 1 / ((n : ℝ) + 1) else 0 := by
  by_cases h : t = 0
  · subst t
    rw [weight_choose (by omega : 1 ≤ n + 1)]
    simp [weight]
  · have ht : 1 ≤ t := by omega
    have df : (n + 1 - t)! = (n - t + 1) * (n - t)! := by
      rw [show n + 1 - t = n - t + 1 by omega, Nat.factorial_succ]
    have tf : t ! = t * (t - 1)! := by
      simpa [Nat.sub_add_cancel ht] using Nat.factorial_succ (t - 1)
    simp only [weight, h, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero, df, Nat.factorial_succ n, tf, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_sub le, add_zero]
    have hn := Nat.factorial_pos n
    field_simp
    ring

variable {α : Type*} [DecidableEq α]

lemma weight_powerset (S : Finset α) :
    ∑ T ∈ S.powerset, weight S.card T.card = H S.card := by
  induction S using Finset.induction_on with
  | empty => simp [H, weight]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi]
    have eq (T) (ht : T ∈ S.powerset) :
        weight (S.card + 1) T.card + weight (S.card + 1) (insert i T).card =
          weight S.card T.card + if T = ∅ then 1 / ((S.card : ℝ) + 1) else 0 := by
      have sub := mem_powerset.mp ht
      rw [card_insert_of_notMem (mt (@sub i) hi), split_weight (card_le_card sub)]
      simp only [card_eq_zero]
    rw [sum_congr rfl eq, sum_add_distrib, ih, H, H, sum_range_succ]
    simp

lemma normal_mass_aux (S T : Finset α) (hs : S.Nonempty) (hd : Disjoint T S) :
    ∑ U ∈ (T ∪ S).powerset, (if (U ∩ S).card = 1 then weight (T ∪ S).card U.card else 0) =
      1 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_union, ← sum_filter]
    have eq : S.powerset.filter (fun U => (U ∩ S).card = 1) = powersetCard 1 S := by
      rw [powersetCard_eq_filter]
      exact filter_congr fun U hu => by rw [inter_eq_left.mpr (mem_powerset.mp hu)]
    rw [eq, sum_powersetCard, Nat.choose_one_right, nsmul_eq_mul, weight_choose hs.card_pos,
      Nat.choose_one_right]
    have pos := hs.card_pos
    field_simp
    norm_num
  | @insert i T hi ih =>
    obtain ⟨ni, dis⟩ := disjoint_insert_left.mp hd
    have hn : i ∉ T ∪ S := by simp [hi, ni]
    rw [insert_union, sum_powerset_insert hn, ← sum_add_distrib, ← ih dis]
    apply sum_congr rfl
    intro U hu
    have sub := mem_powerset.mp hu
    rw [insert_inter_of_notMem ni, card_insert_of_notMem hn,
      card_insert_of_notMem (mt (@sub i) hn)]
    by_cases h : (U ∩ S).card = 1
    · have ne : U.card ≠ 0 := by
        by_contra e
        simp [card_eq_zero.mp e] at h
      simp [h, split_weight (card_le_card sub), ne]
    · simp [h]

variable {n : ℕ}

lemma weight_total (n : ℕ) : ∑ S : Finset (Fin n), weight n S.card = H n := by
  simpa using weight_powerset (univ : Finset (Fin n))

lemma hits_normal (S T : Finset (Fin n)) :
    hits S (normal T) = true ↔ (S ∩ T).card = 1 := by
  simp only [hits, decide_eq_true_eq, normal, ← sum_filter, filter_mem_eq_inter,
    sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]

lemma normal_mass {T : Finset (Fin n)} (ht : T.Nonempty) :
    ∑ S : Finset (Fin n), (if hits S (normal T) then weight n S.card else 0) = 1 := by
  have h := normal_mass_aux T (univ \ T) ht sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ _), powerset_univ, card_univ, Fintype.card_fin] at h
  simpa only [hits_normal] using h

/-- The same weights on binary normals cover each nonempty support with weight one. -/
lemma support_mass {S : Finset (Fin n)} (hs : S.Nonempty) :
    ∑ T : Finset (Fin n), (if hits S (normal T) then weight n T.card else 0) = 1 := by
  simpa only [hits_normal, inter_comm S] using normal_mass hs

/-- Equality in Theorem 1.3 for every nonzero binary normal. -/
theorem binary_equality {T : Finset (Fin n)} (ht : T.Nonempty) :
    ∑ S ∈ sectionAt (normal T), 1 / ((S.card : ℝ) * n.choose S.card) = 1 := by
  apply Eq.trans _ (normal_mass ht)
  rw [sectionAt, sum_filter]
  apply sum_congr rfl
  intro S _
  simp [hits, weight_choose (by simpa using S.card_le_univ : S.card ≤ n)]

end TopComb.AlmostCovers
