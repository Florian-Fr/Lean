module

public import TopComb.FacetTransversals.Profile

/-!
# The local triangulations on seven and eleven vertices

The two facet lists in Section 5.2 of arXiv:2407.19693 have rational lifting
functions. For each list, check the divided differences and the signs selecting
the lower facets. All indices here start at zero.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

variable {b d : ℕ}

/-- The lower-facet test on a block of consecutive integers. -/
def LowerFacet (z : Fin b → ℚ) (B : Finset (Fin b)) : Prop :=
  ∀ i ∉ B, 0 < rationalDiff z (insert i B) * ∏ j ∈ B, ((i.val : ℚ) - j.val)

instance (z : Fin b → ℚ) (B : Finset (Fin b)) : Decidable (LowerFacet z B) := by
  unfold LowerFacet
  infer_instance

/-- All `d+1`-point determinants are nonzero and the lower facets are exactly
the members of `L`. -/
structure LowerList (d : ℕ) (z : Fin b → ℚ) (L : List (Finset (Fin b))) : Prop where
  generic : ∀ U, #U = d + 1 → rationalDiff z U ≠ 0
  facets : ∀ B, #B = d → (B ∈ L ↔ LowerFacet z B)
  uniform : ∀ B ∈ L, #B = d

/-- The facets of `L₇` in Theorem 5.5. -/
def sevenList : List (Finset (Fin 7)) :=
  [{0, 1, 2, 6}, {0, 2, 3, 4}, {0, 2, 4, 6}, {2, 3, 4, 6}, {0, 4, 5, 6}]

/-- Heights realizing `L₇`. -/
def sevenHeight : Fin 7 → ℚ := ![0, 0, 0, 0, -8, -24, -56]

/-- The facets of `L₁₁` in Theorem 5.6. -/
def elevenList : List (Finset (Fin 11)) :=
  [{0, 1, 2, 3, 4, 10}, {0, 1, 2, 4, 6, 10}, {1, 2, 4, 5, 6, 10}, {0, 1, 2, 4, 5, 6},
    {0, 1, 2, 6, 8, 10}, {0, 1, 6, 7, 8, 10}, {0, 2, 3, 4, 9, 10}, {0, 1, 4, 5, 6, 10},
    {0, 2, 4, 6, 8, 10}, {0, 2, 4, 8, 9, 10}, {0, 4, 6, 8, 9, 10}, {0, 4, 5, 6, 9, 10},
    {0, 4, 5, 6, 8, 9}, {0, 6, 7, 8, 9, 10}, {2, 3, 4, 8, 9, 10}, {2, 3, 4, 6, 8, 10},
    {4, 5, 6, 8, 9, 10}, {2, 3, 4, 5, 6, 10}, {0, 1, 2, 8, 9, 10}, {0, 2, 3, 4, 8, 9},
    {0, 1, 2, 6, 7, 8}, {0, 2, 4, 6, 7, 8}, {2, 3, 4, 6, 7, 8}, {0, 2, 3, 4, 7, 8},
    {1, 2, 6, 7, 8, 10}, {0, 4, 5, 6, 7, 8}, {0, 2, 3, 4, 6, 7}, {0, 2, 3, 4, 5, 6},
    {2, 3, 6, 7, 8, 10}, {3, 4, 6, 7, 8, 10}, {4, 5, 6, 7, 8, 10}]

/-- Heights realizing `L₁₁`. -/
def elevenHeight : Fin 11 → ℚ :=
  ![0, 0, 0, 0, 0, 0, -453, -2247, -7156, -17820, -38178]

set_option maxHeartbeats 1200000 in
theorem seven_lower : LowerList 4 sevenHeight sevenList := by
  have hg : ∀ U ∈ univ.powersetCard 5, rationalDiff sevenHeight U ≠ 0 := by decide +kernel
  have hf : ∀ B ∈ univ.powersetCard 4, B ∈ sevenList ↔ LowerFacet sevenHeight B := by
    decide +kernel
  exact ⟨fun U h => hg U (mem_powersetCard.2 ⟨subset_univ _, h⟩),
    fun B h => hf B (mem_powersetCard.2 ⟨subset_univ _, h⟩), by decide +kernel⟩

end TopComb.FacetTransversals
