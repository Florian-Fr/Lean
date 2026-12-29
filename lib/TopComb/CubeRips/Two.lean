module

public import TopComb.CubeRips.Summation
public import TopComb.CubeRips.CoordinateCount

/-! # The scale-two Vietoris–Rips complex of a hypercube

Theorem 1 of M. Adamaszek and H. Adams, *On Vietoris–Rips complexes of hypercube
graphs*, arXiv:2103.01040. The same count also covers the contractible cases
in dimensions zero, one and two.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset HammingVR
open scoped ContinuousMap

/-- The number `cₙ` in Theorem 1 of arXiv:2103.01040. -/
def count (n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range i, (j+1) * (2^(n-2) - 2^(i-1))

theorem sum_alpha (n : ℕ) : ∑ k ∈ range (2^n), alpha (word n k) = count n := by
  rw [sum_words]
  simp_rw [alpha_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact congrArg ((j+1) * ·) (card_marked ⟨i,hi'⟩ ⟨j,hj'.trans hi'⟩ hj')

/-- Theorem 1 of arXiv:2103.01040. For every dimension the scale-two Rips complex
of the Hamming cube is homotopy equivalent to the indicated wedge of 3-spheres. -/
theorem two_homotopyEquiv (n : ℕ) :
    Nonempty ((vr n 2).Realization ≃ₕ TopCat.sphereBouquet (count n) 3) := by
  have h := initial_homotopyEquiv (Nat.two_pow_pos n) (le_refl _)
  rw [initial_full,sum_alpha] at h
  obtain ⟨e⟩ := h
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩

end TopComb.CubeRips
