module

public import TopComb.CubeRips.Induction

/-! # Reindexing the multiplicities in arXiv:2103.01040

The summation over binary expansions becomes a sum over all words.
The summands are indexed by two bit positions in the word.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset

variable {n : ℕ}

theorem sum_words (f : Word n → ℕ) :
    ∑ k ∈ range (2^n), f (word n k) = ∑ x : Word n, f x := by
  symm
  refine sum_bij (fun x _ => Nat.ofBits x) (fun x _ => mem_range.mpr (Nat.ofBits_lt_two_pow x))
    (fun _ _ _ _ he => value_injective he) ?_ ?_
  · exact fun k hk => ⟨word n k,mem_univ _,ofBits_word (mem_range.mp hk)⟩
  intro x _
  exact congrArg f (value_injective (ofBits_word (Nat.ofBits_lt_two_pow x)).symm)

private theorem sum_succ (s : Finset ℕ) (N : ℕ) (h : ∀ i ∈ s, 0 < i ∧ i ≤ N)
    (f : ℕ → ℕ) :
    ∑ a ∈ s, f a = ∑ i ∈ range N, if i+1 ∈ s then f (i+1) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => i+1) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Nat.succ.inj he) ?_ (fun _ _ => rfl)
  intro a ha
  have := h a ha
  have he : a-1+1 = a := by omega
  exact ⟨a-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [he]⟩,he⟩

theorem alpha_sum (x : Word n) : alpha x =
    ∑ i ∈ range n, ∑ j ∈ range i,
      if i+1 ∈ ones x ∧ (∃ c ∈ ones x, i+1 < c) ∧ j+1 ∈ ones x then j+1 else 0 := by
  unfold alpha
  rw [sum_succ _ n (fun _ h => pos_le (mem_filter.mp h).1)]
  apply sum_congr rfl
  intro i _
  simp only [mem_filter]
  split
  next h =>
    rw [sum_succ _ i]
    · apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp [h.1,h.2,hj']
    exact fun _ hb => ⟨(pos_le (mem_filter.mp hb).1).1,Nat.le_of_lt_succ (mem_filter.mp hb).2⟩
  next h =>
    symm
    apply sum_eq_zero
    intro _ _
    exact ite_eq_right (fun ha => h ⟨ha.1,ha.2.1⟩)

end TopComb.CubeRips
