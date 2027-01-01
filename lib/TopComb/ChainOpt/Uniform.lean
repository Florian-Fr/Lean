module

public import TopComb.ChainOpt.Minimum

/-!
# Equal dimensions in arbitrary length

Theorems 4.1, 4.2 and 4.3 on maximal rank strata. In even length,
every distribution with the specified total and floor or ceiling entries
is attained.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- The alternating rank vector for odd length. -/
def alternating (m i : ℕ) := if i%2 = 0 then 0 else m

theorem alternating_sum (m i : ℕ) : alternating m i + alternating m (i+1) = m := by
  unfold alternating
  split_ifs <;> omega

/-- Theorem 4.1, zero homology in every degree. -/
theorem odd_exact (h : Maximum (2*k+1) a r) (ha : ∀ i ≤ 2*k+1, a i = m) :
    ∀ i ≤ 2*k+1, betti a r i = 0 := by
  have hf : Feasible (2*k+1) a (alternating m) := by
    refine ⟨rfl,by rw [alternating,ite_eq_left (by omega)],fun i hi => ?_⟩
    rw [alternating_sum,ha i hi]
  have hz (i : ℕ) (hi : i ≤ 2*k+1) : betti a (alternating m) i = 0 := by
    rw [betti,alternating_sum,ha _ hi,Nat.sub_self]
  intro i hi
  by_contra! he
  exact h.no_drop hf (fun j hj => by rw [hz j hj]; omega) ⟨i,hi,by rw [hz i hi]; omega⟩

/-- Theorem 4.2, minimal total homology. -/
theorem even_total (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    total (2*k) a r = (euler (2*k) a).natAbs := by
  rw [total,split_odd,mass h ha,(tight h ha).2,add_zero,constant_euler ha]
  simp

theorem balanced (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    ∀ i ≤ k, betti a r (2*i) = m/(k+1) ∨ betti a r (2*i) = m/(k+1)+1 := by
  have hz : (∑ i ∈ range k, betti a r (2*i+1)^2) = 0 := by
    exact sum_eq_zero (fun i hi => by rw [even_zero h ha i (mem_range.mp hi)]; rfl)
  have ht := (tight h ha).1
  rw [even_cost,hz,add_zero] at ht
  have hu := charge_eq (fun i => betti a r (2*i)) (k+1) (m/(k+1))
  rw [mass h ha] at hu
  exact fun i hi => hu.mp ht i (Nat.lt_succ_of_le hi)

theorem ceil_eq (m k : ℕ) :
    (m+k)/(k+1) = m/(k+1) + if m%(k+1) = 0 then 0 else 1 := by
  have ha := Nat.mod_add_div m (k+1)
  have hb := Nat.mod_lt m (show 0 < k+1 by omega)
  apply Nat.div_eq_of_lt_le
  · rw [add_mul,mul_comm (m/(k+1))]
    split <;> simp only [zero_mul,one_mul] <;> omega
  rw [add_mul,add_mul,mul_comm (m/(k+1))]
  split <;> simp only [zero_mul,one_mul] <;> omega

/-- Theorem 4.3, floor or ceiling in every even degree. -/
theorem even_options (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    ∀ i ≤ k, betti a r (2*i) = m/(k+1) ∨ betti a r (2*i) = (m+k)/(k+1) := by
  intro i hi
  rw [ceil_eq]
  split
  · rename_i hd
    have he := Nat.mod_add_div m (k+1)
    have hm : (∑ i ∈ range (k+1), betti a r (2*i)) = (k+1)*(m/(k+1)) := by
      rw [mass h ha]
      omega
    exact .inl (pure _ _ _ (fun j hj => balanced h ha j (Nat.le_of_lt_succ hj)) hm
      i (Nat.lt_succ_of_le hi))
  exact balanced h ha _ hi

theorem all_options (ha : ∀ i ≤ 2*k, a i = m) {b : ℕ → ℕ}
    (hb : (∑ i ∈ range (k+1), b i) = m)
    (hc : ∀ i ≤ k, b i = m/(k+1) ∨ b i = (m+k)/(k+1)) :
    ∃ s, Maximum (2*k) a s ∧ (∀ i ≤ k, betti a s (2*i) = b i) ∧
      (∀ i < k, betti a s (2*i+1) = 0) := by
  refine ⟨realize b m,balanced_maximum ha hb (q := m/(k+1)) ?_,realize_betti hb ha⟩
  intro i hi
  have he := hc i hi
  rw [ceil_eq] at he
  split at he <;> omega

end TopComb.ChainOpt
