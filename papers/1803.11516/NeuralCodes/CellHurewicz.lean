module

public import NeuralCodes.CellWhitehead
public import NeuralCodes.RabinCollapse
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Integral homology of labeled polyhedra

The comparison with singular homology gives homotopy invariance in positive
degrees. In degree one the Hurewicz isomorphism identifies homology with
the abelianization of the fundamental group of a path-connected polyhedron.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain
open scoped ContinuousMap

variable {K L : PreAbstractSimplicialComplex ℕ}

/-- Vanishing of simplicial homology agrees with vanishing of singular homology
of the polyhedron, including when the vertex labeling has unused labels. -/
theorem hZero_iff_singular (K : PreAbstractSimplicialComplex ℕ) (j : ℕ) (hj : 1 ≤ j) :
    HZero ℤ {s | s = ∅ ∨ s ∈ K} j ↔
      CategoryTheory.Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Nerve.Poly K))) := by
  let e : (PreCx.toCx K).Realization ≃ₜ Nerve.Poly K :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  cases j with
  | zero => omega
  | succ m =>
    rw [← hZero_active K, ← isZero_singularHomology_iff_hZero]
    exact (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) (m + 1)).isZero_iff

/-- A perfect fundamental group forces the first integral homology group to vanish. -/
theorem hOne_perfect [PathConnectedSpace (Nerve.Poly K)] (y : Nerve.Poly K)
    (hp : Group.IsPerfect (FundamentalGroup (Nerve.Poly K) y)) :
    HZero ℤ {s | s = ∅ ∨ s ∈ K} 1 := by
  rw [hZero_iff_singular K 1 le_rfl, ModuleCat.isZero_iff_subsingleton]
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup (Nerve.Poly K) y))) :=
    Group.subsingleton_abelianization_iff_isPerfect.mpr hp
  exact (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of (Nerve.Poly K)) y).surjective.subsingleton

/-- Vanishing of positive-degree integral homology is homotopy invariant. -/
theorem hZero_equiv (e : Nerve.Poly K ≃ₕ Nerve.Poly L) (j : ℕ) (hj : 1 ≤ j) :
    HZero ℤ {s | s = ∅ ∨ s ∈ K} j ↔ HZero ℤ {s | s = ∅ ∨ s ∈ L} j := by
  rw [hZero_iff_singular K j hj, hZero_iff_singular L j hj]
  exact (e.singularHomologyIso (ModuleCat.of ℤ ℤ) j).isZero_iff

end NeuralCodes.Cells
