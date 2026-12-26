module

public import TopComb.CohenMacaulay.SemimodularLattice

/-!
# Crapo's complementation theorem

Let `L` be a finite lattice with Möbius function `μ`, and let `z ∈ L`. Then

`μ(0, 1) = ∑ μ(0, x) μ(y, 1)`,

where the sum is over all pairs `x ≤ y` of complements of `z`. In particular `μ(0, 1) = 0` if some
element of `L` has no complement.

* `TopComb.mu_bot_top_eq_sum_isCompl`: the theorem.
* `TopComb.mu_bot_top_eq_sum_isCompl_of_isAntichain`: if the complements of `z` form an antichain,
  the sum is over the complements `y` of `z`, with the terms `μ(0, y) μ(y, 1)`.
* `TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl`: lattices with an element without complements.

## References

* H. H. Crapo, *The Möbius function of a lattice*, J. Combin. Theory 1 (1966), 126–131.
-/

@[expose] public section

open Finset IncidenceAlgebra

namespace TopComb

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
  [DecidableEq L] (z : L) (k : Type*) [CommRing k]

/-- For fixed `x`, the sum of `μ(y, 1)` over the elements `y ≥ x` with `y ∧ z = 0` is the sum of
`μ(0, u)` over the elements `u ≤ z` with `x ∨ u = 1`. -/
theorem sum_mu_top_inf_eq_bot [DecidableLE L] (x : L) :
    ∑ y with x ≤ y ∧ y ⊓ z = ⊥, mu k y (⊤ : L) = ∑ u with u ≤ z ∧ x ⊔ u = ⊤, mu k (⊥ : L) u := by
  have h₁ (y : L) : ∑ u with u ≤ y ⊓ z, mu k (⊥ : L) u = if y ⊓ z = ⊥ then 1 else 0 := by
    rw [show ({u | u ≤ y ⊓ z} : Finset L) = Icc ⊥ (y ⊓ z) by ext; simp, sum_Icc_mu_right]
    exact if_congr eq_comm rfl rfl
  have h₂ (u : L) : ∑ y with x ⊔ u ≤ y, mu k y (⊤ : L) = if x ⊔ u = ⊤ then 1 else 0 := by
    rw [show ({y | x ⊔ u ≤ y} : Finset L) = Icc (x ⊔ u) ⊤ by ext; simp, sum_Icc_mu_left]
  have h₃ : ∑ y with x ≤ y, ∑ u with u ≤ y ⊓ z, mu k (⊥ : L) u * mu k y (⊤ : L) =
      ∑ u with u ≤ z, ∑ y with x ⊔ u ≤ y, mu k (⊥ : L) u * mu k y (⊤ : L) := by
    refine sum_comm' fun y u => ?_
    simp only [mem_filter, mem_univ, true_and, le_inf_iff, sup_le_iff]
    tauto
  simp_rw [← sum_mul, ← mul_sum, h₁, h₂, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    ← sum_filter, filter_filter] at h₃
  exact h₃

/-- **Crapo's complementation theorem** (H. H. Crapo, *The Möbius function of a lattice*). Let `z`
be an element of a finite lattice. Then `μ(0, 1)` is the sum of the products `μ(0, x) μ(y, 1)` over
all pairs `x ≤ y` of complements of `z`. -/
theorem mu_bot_top_eq_sum_isCompl [DecidableLE L] [DecidablePred fun y : L => IsCompl y z] :
    mu k (⊥ : L) ⊤ = ∑ p : L × L with p.1 ≤ p.2 ∧ IsCompl p.1 z ∧ IsCompl p.2 z,
      mu k ⊥ p.1 * mu k p.2 ⊤ := by
  have h₁ : ∑ p : L × L with p.1 ≤ p.2 ∧ IsCompl p.1 z ∧ IsCompl p.2 z, mu k ⊥ p.1 * mu k p.2 ⊤ =
      ∑ x with x ⊔ z = ⊤, ∑ y with x ≤ y ∧ y ⊓ z = ⊥, mu k (⊥ : L) x * mu k y (⊤ : L) := by
    refine sum_finset_product' (f := fun x y => mu k (⊥ : L) x * mu k y (⊤ : L)) _ _ _ fun p => ?_
    obtain ⟨x, y⟩ := p
    simp only [mem_filter, mem_univ, true_and, isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · exact fun h => ⟨h.2.1.2, h.1, h.2.2.1⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, ⟨eq_bot_iff.2 (h₃ ▸ inf_le_inf_right z h₂), h₁⟩, h₃,
        eq_top_iff.2 (h₁ ▸ sup_le_sup_right h₂ z)⟩
  have h₂ : ∑ x with x ⊔ z = ⊤, ∑ u with u ≤ z ∧ x ⊔ u = ⊤, mu k (⊥ : L) x * mu k (⊥ : L) u =
      ∑ u with u ≤ z, ∑ x with x ⊔ u = ⊤, mu k (⊥ : L) x * mu k (⊥ : L) u := by
    refine sum_comm' fun x u => ?_
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.2.2, h.2.1⟩
    · exact fun h => ⟨eq_top_iff.2 (h.1 ▸ sup_le_sup_left h.2 x), h.2, h.1⟩
  rw [h₁]
  simp_rw [← mul_sum, sum_mu_top_inf_eq_bot, mul_sum]
  rw [h₂, sum_eq_single_of_mem ⊥ (by simp) fun u _ hu => ?_]
  · rw [mu_self, sum_congr rfl fun x _ => mul_one _, sum_filter]
    simp
  · rw [← sum_mul]
    have h := sum_mu_sup_eq k hu (x := ⊤) le_top
    rw [Icc_bot_top] at h
    rw [h, zero_mul]

/-- **Crapo's complementation theorem for an antichain of complements.** If the complements of `z`
form an antichain, then `μ(0, 1) = ∑ μ(0, y) μ(y, 1)`, where the sum is over the complements `y` of
`z`. -/
theorem mu_bot_top_eq_sum_isCompl_of_isAntichain {z} [DecidablePred fun y : L => IsCompl y z]
    (h : IsAntichain (· ≤ ·) {y : L | IsCompl y z}) :
    mu k (⊥ : L) ⊤ = ∑ y with IsCompl y z, mu k ⊥ y * mu k y ⊤ := by
  classical
  rw [mu_bot_top_eq_sum_isCompl z k]
  symm
  refine sum_nbij' (fun y => (y, y)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.2.1
  · simp
  · rintro ⟨x, y⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact Prod.ext rfl (h.eq hp.2.1 hp.2.2 hp.1)
  · simp

/-- If some element of a finite lattice has no complement, then `μ(0, 1) = 0`. -/
theorem mu_bot_top_eq_zero_of_forall_not_isCompl {z} (h : ∀ y : L, ¬ IsCompl y z) :
    mu k (⊥ : L) ⊤ = 0 := by
  classical
  rw [mu_bot_top_eq_sum_isCompl z k]
  exact sum_eq_zero fun p hp => (h _ (mem_filter.1 hp).2.2.1).elim

end TopComb
