module

public import TopComb.GroupTheory.EffectiveDimensions

/-!
# Real dimension functions for abelian groups

Tom Dieck, *Transformation Groups*, III(5.4). At a maximal element of the support
the Borel–Smith conditions force a cyclic quotient and precisely the divisibility
needed to subtract an integral multiple of a real cyclic character. This strictly
shrinks the downward closure of the support, even when new values appear below
the chosen subgroup.
-/

@[expose] public section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

variable {G : Type*} [CommGroup G] [Fintype G]

/-- For finite abelian groups every Borel–Smith function is the fixed-dimension
function of a virtual real representation, and conversely. -/
theorem functions_eq_dimensions_of_comm :
    functions G = dimensions ℝ G := by
  refine le_antisymm (fun f hf => ?_) dimensions_le_functions
  obtain ⟨w, rfl, hw, hd⟩ := exists_expansion f hf
  exact expand_mem_dimensions hw hd

/-- **tom Dieck III(5.13)** for finite abelian p-groups, in both directions.
Monotonicity forces the cyclic coefficients to be nonnegative. -/
theorem effective_iff_monotone_of_comm {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (f : Subgroup G → ℤ) :
    f ∈ effectiveDimensions ℝ G ↔ IsBorelSmith f ∧ IsMonotone f := by
  constructor
  · intro h
    exact ⟨dimensions_le_functions (effectiveDimensions_le ℝ G h), effective_monotone h⟩
  rintro ⟨hf, hm⟩
  obtain ⟨w, rfl, hw, hd⟩ := exists_expansion f hf
  exact expand_mem_effective hw hd (expansion_nonneg hG hw hm)

end TopComb.BorelSmith
