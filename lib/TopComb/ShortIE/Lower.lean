module

public import TopComb.ShortIE.Subspaces
public import TopComb.ShortIE.Lattice
public import TopComb.ShortIE.Exponent

/-! # Large coefficients are unavoidable

Theorem 1.2 of X. Goaoc, J. Matoušek, P. Paták, Z. Safernová and
M. Tancer, *Simplifying inclusion-exclusion formulas*, arXiv:1207.2591.
The examples are principal filters in lattices of binary subspaces,
with the discrete measurable structure on the finite ground set.
-/

@[expose] public section
noncomputable section
namespace TopComb.ShortIE

open Finset Module
open scoped Classical

/-- The finite set of subspaces of a binary vector space. -/
local instance (k : ℕ) : Fintype (Spaces k) := Fintype.ofFinite _

/-- The discrete measurable structure on the examples. -/
local instance (k : ℕ) : MeasurableSpace (Spaces k) := ⊤

/-- For every nonzero subspace, the set of all subspaces containing it. -/
def family (k : ℕ) : Positive (Spaces k) → Set (Spaces k) := principal

/-- Number of nonempty regions of the example. -/
def regions (k : ℕ) : ℕ := #(venn (family k))

theorem regions_bounds (k : ℕ) : k ≤ regions k ∧ regions k ≤ 2^(k^2+2*k) := by
  have he : regions k + 1 = Nat.card (Spaces k) := by
    rw [Nat.card_eq_fintype_card]
    exact principal_size _
  have hk : k < 2^(k^2) := by
    exact (show k < 2^k from Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  exact ⟨by have := count_lower k; omega,by have := count_upper k; omega⟩

theorem forced {k : ℕ} (hk : 1 ≤ k) (w : Finset (Positive (Spaces k)) → ℝ)
    (h : Formula (family k) w) :
    (2 : ℝ)^((2*k).choose 2) ≤ ∑ T, |w T| := by
  let _ : LocallyFiniteOrder (Spaces k) := Fintype.toLocallyFiniteOrder
  have : Nontrivial (Binary k) := finrank_pos_iff.mp (by rw [binary_dim]; omega :
    0 < finrank (ZMod 2) (Binary k))
  have hm (i : Positive (Spaces k)) : MeasurableSet (family k i) := trivial
  have hw := lattice_bound ((formula_iff hm w).mp h)
  rw [mu_bot_submodule,finrank_top,binary_dim,field_card] at hw
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.cast_ofNat,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] using hw

/-- Theorem 1.2 of arXiv:1207.2591. Given any positive `ε` and any target
size `M`, the example has at least `M` nonempty Venn regions and every
inclusion-exclusion vector has norm at least `m^(2-ε)`. -/
theorem large_norm (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ k : ℕ, M ≤ #(venn (family k)) ∧ Function.Injective (family k) ∧
      ∀ w, Formula (family k) w → (#(venn (family k)) : ℝ)^(2-ε) ≤ ∑ T, |w T| := by
  obtain ⟨j,hj⟩ := exists_nat_gt (5/ε)
  let k := M+j+1
  have hk : 1 ≤ k := by unfold k; omega
  have hv : 5 ≤ ε*k := by
    have hj' := (div_lt_iff₀ hε).mp hj
    exact hj'.le.trans (by rw [mul_comm]; gcongr; unfold k; omega)
  obtain ⟨h₁,h₂⟩ := regions_bounds k
  exact ⟨k,(show M ≤ k by unfold k; omega).trans h₁,principal_injective,
    fun w h => (power_lower hk hv (hk.trans h₁) h₂).trans (forced hk w h)⟩

end TopComb.ShortIE
