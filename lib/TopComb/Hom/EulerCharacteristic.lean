module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TopComb.Hom.CWStructure

/-!
# The Euler characteristic of a Hom complex

The space `HomSp r s` of a Hom complex with finite sets of vertices is a finite CW complex, whose
cells are the cells of `Hom(r, s)`. Therefore its Euler characteristic is the alternating number of
these cells.

* `HomComplex.HomSp.cwEulerChar_eq_sum`, `HomComplex.HomSp.eulerChar_eq_sum`: the formula
  `χ(Hom(r, s)) = ∑_η (-1)^{dim η}`.
* `ProductComplex.cwEulerChar_eq_sum`: the same formula for a complex of products of simplices.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: the proof of Proposition 19.11,
  p. 333.
-/

@[expose] public section

noncomputable section

open Finset TauCeti Topology

namespace TopComb

namespace ProductComplex

universe u

variable {V W : Type u} [Fintype V] [Fintype W] (K : ProductComplex V W)

omit [Fintype W] in
/-- An alternating sum over the numbers of cells of dimension `n` is a sum over all cells. -/
theorem finsum_neg_one_pow_card_cell [Fintype K] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (K.Cell n) = ∑ η : K, (-1) ^ dim η.1 := by
  classical
  let e (n : ℕ) : K.Cell n ≃ {η : K // dim η.1 = n} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  have h (n : ℕ) : (-1 : ℤ) ^ n * Nat.card (K.Cell n) =
      ∑ η : K with dim η.1 = n, (-1) ^ dim η.1 := by
    rw [Nat.card_congr (e n), Nat.card_eq_fintype_card, Fintype.card_subtype, sum_congr rfl
      fun η hη => congrArg ((-1 : ℤ) ^ ·) (mem_filter.1 hη).2, sum_const, nsmul_eq_mul, mul_comm]
  rw [finsum_congr h, finsum_eq_sum_of_support_subset (s := univ.image fun η : K => dim η.1)]
  · exact sum_fiberwise_of_maps_to (fun η _ => mem_image_of_mem _ (mem_univ η)) _
  · intro n hn
    obtain ⟨η, hη, -⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact mem_coe.2 (mem_image.2 ⟨η, mem_univ _, (mem_filter.1 hη).2⟩)

/-- **The Euler characteristic of a complex of products of simplices** is the alternating number of
its cells. -/
theorem cwEulerChar_eq_sum [Fintype K] :
    cwEulerChar K.pointSet = ∑ η : K, (-1) ^ dim η.1 :=
  (cwEulerChar_def _).trans K.finsum_neg_one_pow_card_cell

end ProductComplex

namespace HomComplex.HomSp

open ProductComplex

variable {V W : Type} [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}

/-- The space of a finite Hom complex has the homotopy type of a finite CW complex. -/
instance finiteCWType : FiniteCWType (HomSp r s) :=
  (Homeomorph.Set.univ (HomSp r s)).symm.finiteCWType

/-- The alternating number of the cells of the CW structure on `HomSp r s`. -/
theorem cwEulerChar_eq_sum [Fintype (HomCell r s)] :
    cwEulerChar (Set.univ : Set (HomSp r s)) = ∑ η : HomCell r s, (-1) ^ dim η.1 :=
  (cwEulerChar_def _).trans (homCells r s).finsum_neg_one_pow_card_cell

/-- **The Euler characteristic of a Hom complex** is the alternating number of its cells. -/
theorem eulerChar_eq_sum [Fintype (HomCell r s)] :
    eulerChar (HomSp r s) = ∑ η : HomCell r s, (-1) ^ dim η.1 :=
  (eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv).trans cwEulerChar_eq_sum

end HomComplex.HomSp

end TopComb
