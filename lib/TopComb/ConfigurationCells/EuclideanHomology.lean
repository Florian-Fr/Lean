module

public import TopComb.ConfigurationCells.EuclideanBetti
public import TopComb.EulerCharacteristic.SingularComparison

@[expose] public section

/-!
# The mod-2 homology of unordered configurations in Euclidean space

The singular homology groups of `F(ℝ^{d+1}, n)/𝔖_n` with coefficients in `𝔽₂` have finite dimension,
and their dimensions are the numbers of multisets in `finrank_unorderedEuclidean`
(`finrank_homology_unorderedEuclidean`). This follows from the duality between cohomology and
homology over a field.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CategoryTheory Module
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)

/-- The singular homology `H_i(X; 𝔽₂)`. -/
abbrev HomologyModTwo (X : Type) [TopologicalSpace X] (i : ℕ) : ModuleCat.{0} F :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) i).obj (ModuleCat.of F F)).obj
    (TopCat.of X)

/-- The group `Hⁱ(X; 𝔽₂)` is the dual space of `H_i(X; 𝔽₂)`. -/
def cohomologyModTwoDualEquiv (X : Type) [TopologicalSpace X] (i : ℕ) :
    H X i ≃ₗ[F] Dual F (HomologyModTwo X i) :=
  (eqToIso (Cech.singularCohomologyOf_eq (TopCat.of X) F R i)).toLinearEquiv.symm.trans
    (singularCohomologyDualEquiv F (TopCat.of X) i)

/-- The groups `Hⁱ(F(ℝ^d, n)/𝔖_n; 𝔽₂)` have finite dimension. -/
instance finite_cohomology_unorderedEuclidean (d n i : ℕ) :
    Module.Finite F (H (UnorderedEuclidean d n) i) := by
  cases n with
  | zero => exact (finrank_of_contractibleSpace i).1
  | succ N => infer_instance

instance finite_homology_unorderedEuclidean (d n i : ℕ) :
    Module.Finite F (HomologyModTwo (UnorderedEuclidean d n) i) :=
  finite_dual_iff F |>.mp (Module.Finite.equiv (cohomologyModTwoDualEquiv _ i))

/-- **The mod-2 homology of `F(ℝ^{d+1}, n)/𝔖_n`.** The dimension of `H_i(F(ℝ^{d+1}, n)/𝔖_n; 𝔽₂)` is
the number of multisets of sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d`, `s ≥ 0`, for which the sum of the
numbers `2 ^ s` is `n` and the sum of the degrees `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s` is `i`. -/
theorem finrank_homology_unorderedEuclidean (d n i : ℕ) :
    finrank F (HomologyModTwo (UnorderedEuclidean (d + 1) n) i) =
      Nat.card (IndexMonomial d n i) := by
  rw [← finrank_unorderedEuclidean, (cohomologyModTwoDualEquiv _ i).finrank_eq,
    Subspace.dual_finrank_eq]

end TopComb.ConfigurationCells
