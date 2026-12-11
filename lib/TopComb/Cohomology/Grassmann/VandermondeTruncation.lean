module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Vandermonde determinants modulo pure powers

A Vandermonde determinant modulo pure powers of the variables detects
classes in the rational presentations of Grassmannians and full flags.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/VandermondeTruncation.lean`.
-/

noncomputable section
namespace TopComb.Geometry.AlternantTest
open Finset MvPolynomial TauCeti

abbrev Roots (b : ℕ) := MvPolynomial (Fin b) ℚ
abbrev staircase (b : ℕ) := alternant (Fin b) ℚ (fun i => b-1-i)
def truncation (a b : ℕ) : Ideal (Roots b) :=
  Ideal.span ((fun d => monomial d 1) '' Set.range (fun i : Fin b => Finsupp.single i (a+b)))

theorem mem_truncation {a b : ℕ} {f : Roots b} :
    f ∈ truncation a b ↔ ∀ d ∈ f.support, ∃ i, a+b ≤ d i := by
  rw [truncation, mem_ideal_span_monomial_image]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff]

theorem alternant_mem_truncation {a b : ℕ} (α : Fin b → ℕ) {k : Fin b} (hk : a+b ≤ α k) :
    alternant (Fin b) ℚ α ∈ truncation a b := by
  classical
  apply mem_truncation.mpr
  intro d hd
  have hc := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_alternant] at hc
  obtain ⟨τ, hτ⟩ := Finset.nonempty_of_sum_ne_zero hc
  have h := congrFun (mem_filter.mp hτ).2 k
  exact ⟨τ k, (show d (τ k) = α k from h) ▸ hk⟩

def annihilator (a b : ℕ) : Ideal (Roots b) :=
  (truncation a b).colon {staircase b}

theorem high_complete {a b j : ℕ} (hj : a < j) : hsymm (Fin b) ℚ j ∈ annihilator a b := by
  apply Submodule.mem_colon_singleton.mpr
  change hsymm (Fin b) ℚ j * staircase b ∈ truncation a b
  cases b with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hj).ne'
    simp [hsymm]
  | succ b =>
    let μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete j)
    have hrow : μ.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one j
    have hcard : μ.card = j := YoungDiagram.card_ofPartition _
    have hlen : μ.rowLen 0 = j := (YoungDiagram.card_eq_rowLen_of_colLen_le_one hrow).symm.trans hcard
    rw [← hcard, ← diagramSchurPoly_eq_hsymm_of_colLen_le_one hrow,
      staircase, diagramSchurPoly_mul_alternant _ _ (hrow.trans (by omega))]
    apply alternant_mem_truncation _ (k := 0)
    simp only [YoungDiagram.betaNumber_def, Fin.val_zero, hlen, Nat.succ_sub_one, Nat.sub_zero]
    omega

abbrev testMap (a b : ℕ) := Ideal.Quotient.mk (annihilator a b)

end TopComb.Geometry.AlternantTest
