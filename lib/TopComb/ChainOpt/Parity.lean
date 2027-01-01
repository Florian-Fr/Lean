module

public import TopComb.ChainOpt.Options

/-!
# Euler characteristic in even length

Splitting a sum by parity gives two terms. The degrees of even
parity include the terminal degree.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem split_even {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ i ∈ range (2*k), f i) =
      ∑ i ∈ range k, f (2*i) + ∑ i ∈ range k, f (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun i => f (2*i)),sum_range_succ (fun i => f (2*i+1))]
    ac_rfl

theorem split_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ i ∈ range (2*k+1), f i) =
      ∑ i ∈ range (k+1), f (2*i) + ∑ i ∈ range k, f (2*i+1) := by
  rw [sum_range_succ,split_even,sum_range_succ (fun i => f (2*i))]
  ac_rfl

theorem euler_even (a : ℕ → ℕ) (k : ℕ) :
    euler (2*k) a = ((∑ i ∈ range (k+1), a (2*i) : ℕ) : ℤ) -
      ((∑ i ∈ range k, a (2*i+1) : ℕ) : ℤ) := by
  rw [euler,split_odd,sub_eq_add_neg]
  simp [pow_succ,pow_mul,sum_neg_distrib]

theorem constant_euler (h : ∀ i ≤ 2*k, a i = m) : euler (2*k) a = (m : ℤ) := by
  have he : (∑ i ∈ range (k+1), a (2*i)) = (k+1)*m := by
    rw [sum_congr rfl (g := fun _ => m)
      (fun i hi => h _ (by have := mem_range.mp hi; omega))]
    simp
  have ho : (∑ i ∈ range k, a (2*i+1)) = k*m := by
    rw [sum_congr rfl (g := fun _ => m)
      (fun i hi => h _ (by have := mem_range.mp hi; omega))]
    simp
  rw [euler_even,he,ho,Nat.add_mul,one_mul]
  omega

theorem parity_mass (h : Feasible (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    (∑ i ∈ range (k+1), betti a r (2*i)) = m + ∑ i ∈ range k, betti a r (2*i+1) := by
  have he := constant_euler ha
  rw [euler_formula h,euler_even] at he
  omega

theorem even_cost (a r : ℕ → ℕ) (k : ℕ) :
    squares (2*k) a r = (∑ i ∈ range (k+1), betti a r (2*i) ^ 2) +
      ∑ i ∈ range k, betti a r (2*i+1) ^ 2 :=
  split_odd (fun i => betti a r i ^ 2) k

end TopComb.ChainOpt
