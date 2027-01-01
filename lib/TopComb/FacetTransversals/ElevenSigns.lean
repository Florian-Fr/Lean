module

public import TopComb.FacetTransversals.LowerLists

/-!
# Integer verification of the eleven-vertex triangulation

For a subset `U` of the eleven positions, multiply the divided difference by
`10!` and extend every denominator to all eleven positions. The resulting
expression is a sum of just five products over the complement of `U`. This
keeps the finite checks of signs entirely in integer arithmetic.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals.ElevenSigns

/-- Signed integer weights after clearing the divided-difference denominators. -/
def scaledWeight : Fin 11 → ℤ :=
  ![0, 0, 0, 0, 0, 0, -95130, 269640, -322020, 178200, -38178]

/-- Product of all signed node differences at each site. -/
def wholeDenom : Fin 11 → ℤ :=
  ![3628800, -362880, 80640, -30240, 17280, -14400, 17280, -30240, 80640, -362880, 3628800]

/-- Product of the differences indexed by a subset of sites. -/
def rowProduct (i : Fin 11) (T : Finset (Fin 11)) : ℤ :=
  ∏ j ∈ T, ((i.val : ℤ) - j.val)

/-- Weighted integer sum of the five nonzero products. -/
def scaledDifference (T : Finset (Fin 11)) : ℤ :=
  -95130 * rowProduct 6 T + 269640 * rowProduct 7 T - 322020 * rowProduct 8 T +
    178200 * rowProduct 9 T - 38178 * rowProduct 10 T

/-- Sign criterion for the complement of a lower facet. -/
def lowerTest (T : Finset (Fin 11)) : Prop :=
  ∀ i ∈ T, 0 < scaledDifference (T.erase i) * wholeDenom i * rowProduct i (T.erase i)

instance (T : Finset (Fin 11)) : Decidable (lowerTest T) := by
  unfold lowerTest
  infer_instance

/-- List form of the product of node differences. -/
def factorList (i : Fin 11) (T : List (Fin 11)) : ℤ :=
  (T.map fun j => (i.val : ℤ) - j.val).prod

/-- List form of the scaled signed sum. -/
def differenceList (T : List (Fin 11)) : ℤ :=
  -95130 * factorList 6 T + 269640 * factorList 7 T - 322020 * factorList 8 T +
    178200 * factorList 9 T - 38178 * factorList 10 T

/-- Boolean test of all the signs at the selected sites. -/
def admissibleList (T : List (Fin 11)) : Bool :=
  T.all fun i => decide (0 < differenceList (T.erase i) * wholeDenom i * factorList i (T.erase i))

/-- All increasing lists of a given length among the eleven sites. -/
def selections (d : ℕ) := (List.finRange 11).sublistsLen d

set_option maxHeartbeats 1200000 in
theorem all_nonzero : (selections 4).all (fun T => decide (differenceList T ≠ 0)) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem all_checked :
    (selections 5).all (fun T => !admissibleList T || decide (univ \ T.toFinset ∈ elevenList)) =
      true := by
  decide +kernel

theorem listedEleven : ∀ B ∈ elevenList, #B = 6 ∧ lowerTest (univ \ B) := by decide +kernel

end TopComb.FacetTransversals.ElevenSigns
