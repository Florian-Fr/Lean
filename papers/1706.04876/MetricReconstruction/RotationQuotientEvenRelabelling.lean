module

public import MetricReconstruction.RotationQuotientCubicRelabelling

public section

/-! # Even relabelling and cubic generators on eight vertices -/

open Equiv Equiv.Perm

namespace MetricReconstruction

/-- An even relabelling of eight vertices that fixes `0` and `1` can carry any ordered
pair of distinct remaining vertices to any other such pair. -/
theorem exists_even_relabelling_pair_fixing_zero_one (i j k l : Fin 6)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : alternatingGroup (Fin 8), σ.val 0 = 0 ∧ σ.val 1 = 1 ∧
      σ.val (Fin.natAdd 2 i) = Fin.natAdd 2 k ∧ σ.val (Fin.natAdd 2 j) = Fin.natAdd 2 l :=
  exists_even_relabelling_pair_fixing_zero_one_general (n := 6) le_rfl i j k l hij hkl

/-- The three-cycle `(0 1 i)` formed from the two transpositions based at zero. -/
@[expose] def simplexSixCubicGenerator (i : Fin 6) : alternatingGroup (Fin 8) :=
  simplexCubicGenerator i

/-- The cubic generator as a product of two transpositions. -/
theorem simplexSixCubicGenerator_val (i : Fin 6) :
    (simplexSixCubicGenerator i).val = swap 0 (Fin.natAdd 2 i) * swap 0 1 := rfl

/-- The six three-cycles through the pair of vertices `0` and `1` generate `A₈`. -/
theorem closure_range_simplexSixCubicGenerator :
    Subgroup.closure (Set.range simplexSixCubicGenerator) = ⊤ :=
  closure_range_simplexCubicGenerator 6

end MetricReconstruction
