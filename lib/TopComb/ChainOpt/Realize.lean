module

public import TopComb.ChainOpt.Balance

/-!
# Realizing homology concentrated in even degrees

For even length and equal dimensions the even ranks are partial
sums of the desired Betti numbers. The odd ranks complete each pair
to the ambient dimension.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- Ranks with prescribed Betti numbers in even degrees. -/
def realize (b : ℕ → ℕ) (m i : ℕ) :=
  if i % 2 = 0 then ∑ j ∈ range (i/2), b j
  else m - ∑ j ∈ range (i/2+1), b j

theorem realize_even (b : ℕ → ℕ) (m i : ℕ) :
    realize b m (2*i) = ∑ j ∈ range i, b j := by
  rw [realize,ite_eq_left (by omega),show 2*i/2 = i by omega]

theorem realize_odd (b : ℕ → ℕ) (m i : ℕ) :
    realize b m (2*i+1) = m - ∑ j ∈ range (i+1), b j := by
  rw [realize,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

variable {b : ℕ → ℕ} (hb : (∑ i ∈ range (k+1), b i) = m)

include hb in
theorem partial_le {i : ℕ} (hi : i ≤ k) : (∑ j ∈ range (i+1), b j) ≤ m := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i+v+1 = (i+1)+v by omega,sum_range_add] at hb
  omega

include hb in
theorem realize_even_sum {i : ℕ} (hi : i ≤ k) :
    realize b m (2*i) + realize b m (2*i+1) + b i = m := by
  have h := partial_le hb hi
  rw [sum_range_succ] at h
  rw [realize_even,realize_odd,sum_range_succ]
  omega

include hb in
theorem realize_odd_sum {i : ℕ} (hi : i < k) :
    realize b m (2*i+1) + realize b m (2*i+1+1) = m := by
  rw [show 2*i+1+1 = 2*(i+1) by omega,realize_even,realize_odd]
  have := partial_le hb hi.le
  omega

include hb in
theorem realize_feasible (ha : ∀ i ≤ 2*k, a i = m) : Feasible (2*k) a (realize b m) := by
  refine ⟨by simp [realize],by rw [realize_odd,hb,Nat.sub_self],?_⟩
  intro j hj
  rw [ha j hj]
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · have he := realize_even_sum hb (show j/2 ≤ k by omega)
    rw [show 2*(j/2) = j by omega] at he
    omega
  have he := realize_odd_sum hb (show j/2 < k by omega)
  rw [show 2*(j/2)+1 = j by omega] at he
  exact he.le

include hb in
theorem realize_betti (ha : ∀ i ≤ 2*k, a i = m) :
    (∀ i ≤ k, betti a (realize b m) (2*i) = b i) ∧
    (∀ i < k, betti a (realize b m) (2*i+1) = 0) := by
  constructor
  · intro i hi
    rw [betti,ha _ (by omega)]
    have := realize_even_sum hb hi
    omega
  intro i hi
  rw [betti,ha _ (by omega),realize_odd_sum hb hi,Nat.sub_self]

include hb in
theorem realize_cost (ha : ∀ i ≤ 2*k, a i = m) :
    squares (2*k) a (realize b m) = ∑ i ∈ range (k+1), b i ^ 2 := by
  obtain ⟨he,ho⟩ := realize_betti hb ha
  rw [even_cost,sum_eq_zero (f := fun i => betti a (realize b m) (2*i+1) ^ 2)
    (fun i hi => by rw [ho i (mem_range.mp hi)]; rfl), add_zero]
  exact sum_congr rfl fun i hi => by rw [he _ (Nat.le_of_lt_succ (mem_range.mp hi))]

end TopComb.ChainOpt
