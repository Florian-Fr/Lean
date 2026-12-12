module

public import Youden.CoverDefs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # Unordered cuts and the complementary binomial sums in Cover's theorem -/

noncomputable section
namespace Youden.Cover
open Finset
open scoped Classical

/-- Choose one side of each unordered cut by requiring it to contain the distinguished index. -/
def unorderedCuts (n : ℕ) (i : Fin n) (P : Finset (Fin n) → Prop) : Finset (Finset (Fin n)) :=
  (univ.filter (fun A : Finset (Fin n) => i ∈ A)).filter P

@[simp] theorem mem_unorderedCuts {n : ℕ} {i : Fin n} {P : Finset (Fin n) → Prop}
    {A : Finset (Fin n)} : A ∈ unorderedCuts n i P ↔ i ∈ A ∧ P A := by
  simp [unorderedCuts]

/-- Complementation pairs each ordered cut containing `i` with one omitting `i`. -/
theorem two_mul_card_unorderedCuts {n : ℕ} (i : Fin n) (P : Finset (Fin n) → Prop)
    (hP : ∀ A, P A → P Aᶜ) : 2 * (unorderedCuts n i P).card = (univ.filter P).card := by
  let S := univ.filter P
  have hpos : S.filter (fun A => i ∈ A) = unorderedCuts n i P := by
    ext A
    simp [S,and_comm]
  have hflip : (S.filter (fun A => i ∈ A)).card = (S.filter (fun A => i ∉ A)).card := by
    apply card_nbij' (fun A => Aᶜ) (fun A => Aᶜ)
    · intro A hA
      simp only [S, mem_coe, mem_filter, mem_univ, true_and, mem_compl, not_not] at hA ⊢
      exact ⟨hP A hA.1,hA.2⟩
    · intro A hA
      simp only [S, mem_coe, mem_filter, mem_univ, true_and, mem_compl] at hA ⊢
      exact ⟨hP A hA.1,hA.2⟩
    · exact fun A _ => compl_compl A
    · exact fun A _ => compl_compl A
  rw [← hpos, two_mul]
  nth_rw 2 [hflip]
  exact S.card_filter_add_card_filter_not _

/-- The distinguished index only chooses representatives. All choices give the same count. -/
theorem card_unorderedCuts_eq {n : ℕ} (i j : Fin n) (P : Finset (Fin n) → Prop)
    (hP : ∀ A, P A → P Aᶜ) : (unorderedCuts n i P).card = (unorderedCuts n j P).card := by
  have hi := two_mul_card_unorderedCuts i P hP
  have hj := two_mul_card_unorderedCuts j P hP
  omega

theorem card_unorderedCuts_of_ordered {n c : ℕ} (i : Fin n) (P : Finset (Fin n) → Prop)
    (hP : ∀ A, P A → P Aᶜ) (hc : (univ.filter P).card = 2*c) :
    (unorderedCuts n i P).card = c := by
  have h := (two_mul_card_unorderedCuts i P hP).trans hc
  omega

private theorem two_pow_sub_one {n : ℕ} (hn : 0 < n) : 2^n = 2*2^(n-1) := calc
  2^n = 2^(n-1+1) := congrArg ((2:ℕ)^·) (Nat.sub_add_cancel hn).symm
  _ = _ := pow_succ' _ _

/-- There are `2^(n-1)` unordered cuts, including the cut with one empty side. -/
theorem card_all_unorderedCuts {n : ℕ} (i : Fin n) :
    (unorderedCuts n i (fun _ => True)).card = 2^(n-1) := by
  apply card_unorderedCuts_of_ordered i (fun _ => True) (by simp)
  simp only [filter_true, card_univ, Fintype.card_finset, Fintype.card_fin]
  exact two_pow_sub_one (i.pos)

/-- Two complementary predicates partition all unordered cuts once the orientation is fixed. -/
theorem card_complementary_unorderedCuts {n : ℕ} (i : Fin n) (P Q : Finset (Fin n) → Prop)
    (h : ∀ A, Q A ↔ ¬ P A) :
    (unorderedCuts n i P).card + (unorderedCuts n i Q).card = 2^(n-1) := by
  have eq : Q = fun A => ¬ P A := funext fun A => propext (h A)
  rw [eq, ← card_all_unorderedCuts i]
  simp only [unorderedCuts, card_filter_add_card_filter_not, filter_true]

/-- The initial segment and the tail cover the entire binomial row. The formula
also allows a prefix extending beyond the row, where all extra terms vanish. -/
theorem sum_choose_prefix_tail {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∑ j ∈ range (d+1), (n-1).choose j) + (∑ j ∈ Ico (d+1) n, (n-1).choose j) = 2^(n-1) := by
  have row : (∑ j ∈ range n, (n-1).choose j) = 2^(n-1) := by
    simpa only [Nat.sub_add_cancel hn] using Nat.sum_range_choose (n-1)
  by_cases h : d+1 ≤ n
  · exact (sum_range_add_sum_Ico _ h).trans row
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, add_zero, ← row]
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    exact Nat.choose_eq_zero_of_lt (by have := not_lt.mp (mt mem_range.mpr hj); omega)

/-- The tail of Cover's binomial sum counts cuts whose convex hulls intersect,
once the complementary strict affine separations have been counted. -/
theorem card_unorderedCuts_tail {n : ℕ} (i : Fin n) (d : ℕ) (P Q : Finset (Fin n) → Prop)
    (h : ∀ A, Q A ↔ ¬ P A)
    (hc : (unorderedCuts n i P).card = ∑ j ∈ range (d+1), (n-1).choose j) :
    (unorderedCuts n i Q).card = ∑ j ∈ Ico (d+1) n, (n-1).choose j := by
  have total := card_complementary_unorderedCuts i P Q h
  rw [hc, ← sum_choose_prefix_tail (n := n) (by have := i.isLt; omega) d] at total
  exact Nat.add_left_cancel total

/-- Complementary ordered labelings counted by the tail of the binomial sum. -/
theorem card_orderedCuts_tail {n : ℕ} (hn : 0 < n) (d : ℕ) (P Q : Finset (Fin n) → Prop)
    (h : ∀ A, Q A ↔ ¬ P A)
    (hc : (univ.filter P).card = 2 * ∑ j ∈ range (d+1), (n-1).choose j) :
    (univ.filter Q).card = 2 * ∑ j ∈ Ico (d+1) n, (n-1).choose j := by
  have eq : Q = fun A => ¬ P A := funext fun A => propext (h A)
  subst Q
  have total := (univ : Finset (Finset (Fin n))).card_filter_add_card_filter_not P
  rw [hc, card_univ, Fintype.card_finset, Fintype.card_fin, two_pow_sub_one hn,
    ← sum_choose_prefix_tail hn d, Nat.mul_add] at total
  convert Nat.add_left_cancel total using 1
  congr 1
  ext A
  simp

/-- The usual ordered affine-separation formula determines the unordered Radon count. -/
theorem card_unorderedCuts_tail_of_ordered {n : ℕ} (i : Fin n) (d : ℕ) (P Q : Finset (Fin n) → Prop)
    (hP : ∀ A, P A → P Aᶜ) (h : ∀ A, Q A ↔ ¬ P A)
    (hc : (univ.filter P).card = 2 * ∑ j ∈ range (d+1), (n-1).choose j) :
    (unorderedCuts n i Q).card = ∑ j ∈ Ico (d+1) n, (n-1).choose j :=
  card_unorderedCuts_tail i d P Q h (card_unorderedCuts_of_ordered i P hP hc)

/-- Reversing the normal interchanges the two sides of a strict linear separation. -/
theorem StrictSeparation.compl {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : Fin n → Module.Dual ℝ E} {A : Finset (Fin n)} (h : StrictSeparation f A) :
    StrictSeparation f Aᶜ := by
  obtain ⟨v,hp,hn⟩ := h
  refine ⟨-v,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [map_neg, neg_pos] using hn i (mem_compl.mp hi)
  · simpa only [map_neg, neg_lt_zero] using hp i (by simpa only [mem_compl, not_not] using hi)

/-- Reversing the normal and offset interchanges the sides of a strict affine separation. -/
theorem StrictAffineSeparation.compl {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : Fin n → E} {A : Finset (Fin n)} (h : StrictAffineSeparation x A) :
    StrictAffineSeparation x Aᶜ := by
  obtain ⟨u,b,hp,hn⟩ := h
  refine ⟨-u,-b,fun i hi => ?_,fun i hi => ?_⟩
  · change 0 < -(u (x i)) + -b
    linarith [hn i (mem_compl.mp hi)]
  · change -(u (x i)) + -b < 0
    have hA : i ∈ A := by simpa only [mem_compl, not_not] using hi
    linarith [hp i hA]

end Youden.Cover
