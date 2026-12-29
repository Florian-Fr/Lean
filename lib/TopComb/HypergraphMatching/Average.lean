module

public import TopComb.HypergraphMatching.Permutation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Averaging at equality in Lemma 3.1 of arXiv:1107.5544

When the block sizes sum to the size of the ground set, count the
permutations placing each block in its family. The strict inequality
for the sum of these counts forces a simultaneous placement.
-/

@[expose] public section
noncomputable section
namespace TopComb.HypergraphMatching

open Finset Equiv

/-- The number of `k`-subsets containing one given point, with zero for empty blocks. -/
def star (n k : ℕ) := if k = 0 then 0 else (n-1).choose (k-1)

theorem star_mul (n k : ℕ) (hn : 0 < n) :
    star n k * n = k * n.choose k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => simp [star]
    | succ k =>
      simp only [star,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [mul_comm,Nat.add_one_mul_choose_eq,mul_comm]

variable {α ι : Type*} [DecidableEq α] {V A : Finset α} {I : Finset ι}

private theorem many_hits {r k : ℕ} {F : Finset (Finset α)}
    (hn : 0 < #V) (ha : A ⊆ V) (hc : #A = k)
    (hu : Uniform V k F) (hf : r * star #V k < #F) :
    r * Fintype.card (Perm V) * k < #{σ : Perm V | move V A σ ∈ F} * #V := by
  have hpos : 0 < (#V).choose k := Nat.choose_pos (hc ▸ card_le_card ha)
  have hp := Fintype.card_pos (α := Perm V)
  apply Nat.lt_of_mul_lt_mul_right (a := (#V).choose k)
  calc
    _ = r * star #V k * Fintype.card (Perm V) * #V := by
      rw [mul_assoc _ k,← star_mul _ _ hn]
      ac_rfl
    _ < #F * Fintype.card (Perm V) * #V :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hf hp) hn
    _ = _ := by rw [← count_move ha hc hu]; ac_rfl

private theorem c {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] :
        #(s.filter p) = ∑ i ∈ s, if p i then 1 else 0 := by simp

theorem average [DecidableEq ι] {F : ι → Finset (Finset α)} {k : ι → ℕ}
    (hn : 0 < #V) (hs : ∑ i ∈ I, k i = #V)
    (hu : ∀ i ∈ I, Uniform V (k i) (F i))
    (h : ∀ i ∈ I, (#I-1) * star #V (k i) < #(F i)) :
    Rainbow I F := by
  obtain ⟨f,hf,hd⟩ := blocks I V k hs.le
  have hi : I.Nonempty := by
    by_contra! hi
    simp [hi] at hs
    omega
  by_contra hnR
  have bound (σ : Perm V) : #{i ∈ I | move V (f i) σ ∈ F i} ≤ #I - 1 := by
    by_contra! h'
    have he := eq_of_subset_of_card_le (filter_subset (fun i => move V (f i) σ ∈ F i) I)
      (by omega)
    refine hnR ⟨fun i => move V (f i) σ,?_,?_⟩
    · intro i hi
      have hm : i ∈ I.filter (fun j => move V (f j) σ ∈ F j) := he.symm ▸ hi
      exact (mem_filter.mp hm).2
    exact fun i hi j hj hij => (disjoint_map _).mpr (hd hi hj hij)
  have hb : ∑ i ∈ I, #{σ : Perm V | move V (f i) σ ∈ F i} ≤
      (#I-1) * Fintype.card (Perm V) := by
    have h' := sum_le_sum (s := univ) (fun σ _ => bound σ)
    simp only [c] at h' ⊢
    rw [sum_comm]
    simpa [mul_comm] using h'
  have hl := sum_lt_sum_of_nonempty hi (fun i hi =>
    many_hits hn (hf i hi).1 (hf i hi).2 (hu i hi) (h i hi))
  rw [← mul_sum,hs,← sum_mul] at hl
  exact hl.not_ge (Nat.mul_le_mul_right _ hb)

end TopComb.HypergraphMatching
