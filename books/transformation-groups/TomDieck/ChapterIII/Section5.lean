module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RepresentationTheory.Character
public import TopComb.GroupTheory.NoncyclicPGroupQuotient

/-!
# Chapter III, Section 5: two facts on `p`-groups and characters

tom Dieck, *Transformation Groups*, III.5 (pp. 211–212): Lemma (5.3) (a non-cyclic `p`-group
has a quotient `ℤ/p × ℤ/p`) and the display (5.6) (`|G| dim V^G = Σ_g χ_V(g)` for a real
representation `V`).
-/

@[expose] public section

noncomputable section

namespace TomDieck

/-- **Lemma (5.3)** (p. 211): a finite `p`-group which is not cyclic has a quotient isomorphic to
`ℤ/p × ℤ/p`. -/
theorem lemma_III_5_3 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (G ⧸ N ≃* Multiplicative (ZMod p × ZMod p)) :=
  TopComb.exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic hG hnc

/-- **Display (5.6)** (p. 212): for a finite group `G` and a finite-dimensional real
representation `V`, `|G| dim V^G = Σ_{g ∈ G} χ_V(g)`. -/
theorem display_III_5_6 {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V) :
    (Nat.card G : ℝ) * Module.finrank ℝ ρ.invariants = ∑ g : G, ρ.character g := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℝ) := invertibleOfNonzero hne
  rw [← ρ.card_inv_mul_sum_char_eq_finrank, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end TomDieck
