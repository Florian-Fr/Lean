module

public import TopComb.StrassenProduct.Grade

/-!
# Minimal second matrices with explicit subcubic dense arithmetic

Instantiate Theorem 25(3) of Dey–Russold with the seven-product
algorithm. Summing the charged Strassen scans over the grades and
adding the unreduced work gives a bound with exponent log₂ 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open TopComb.PersistenceModules TopComb.PosetTowers TopComb.TowerBases
open TopComb.ForestResolution TopComb.TowerWork TopComb.TowerScatter TopComb.TowerEvents
open TopComb.TowerAlgorithm.Elimination

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

/-- A strict decimal upper bound using only integer powers. -/
theorem exponent_bound : exponent < 2.808 := by
  by_contra! h
  have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show ((351 : ℕ) : ℝ) ≤ exponent * ((125 : ℕ) : ℝ) by push_cast; linarith)
  rw [Real.rpow_mul_natCast (by norm_num),base,Real.rpow_natCast] at h'
  rw [show (351:ℕ) = 175 + 176 from rfl,pow_add] at h'
  norm_num at h'

universe v

variable [Fintype P] {α : Type v} {V : P → Type u}
    [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α)
    (j : ℕ) (O : Order (degree k T j)) {L : List P}

/-- Every square product in the ordered principal reductions is
expanded into field operations. The constant also includes the
construction of the unreduced matrices from the compact encoding. -/
theorem reduction (h : Events.Order Finset.univ L) :
    let D := encode T lab
    let N := max 1 D.size
    let B := O.run
    Minimal B.minimal ∧
      (∀ s, (atGrade B s).1 = Set.range (B.F.reduce.value s)) ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        (((Events.sweep D L).2 + O.first + O.second F + ∑ s, (atGrade B s).2 : ℕ) : ℝ) ≤
          1507 * (N : ℝ)^exponent * (size P : ℝ)^(exponent+1) := by
  intro D N B
  obtain ⟨_,_,_,_,_,F,hF,hc⟩ := second_matrix k T lab j O h
  refine ⟨O.minimal,atGrade_selected B,F,hF,?_⟩
  have hg : generators B.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  have hn : 1 ≤ N := le_max_left _ _
  have hu : (((Events.sweep D L).2 + O.first + O.second F : ℕ) : ℝ) ≤
      53 * (N : ℝ)^2 * size P := by exact_mod_cast hc
  rw [Nat.cast_add]
  linarith only [hu,total B hn hg,absorb (t := size P) hn exponent_gt.le]

end TopComb.StrassenProduct
