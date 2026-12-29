module

public import TopComb.AlgebraicHelly.ShatterDualCohomology
public import TopComb.AlgebraicHelly.ShatterSingularHomology
public import TopComb.AlgebraicHelly.ShatterOpenApproximation
public import TopComb.AlgebraicHelly.ShatterWitnessRank

/-! # The geometric input to fractional Helly rank transfer

For arbitrary sets, simultaneously construct finite diagrams with prescribed
small-intersection cohomological rank bounds and an open thickening with
the same nerve. All rank statements refer to the support complexes
used in the Koszul spectral sequences. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex
open TopComb.Leray

namespace TopComb.AlgebraicHelly

universe u

variable (X : TopCat.{u}) (K : Type u) [Field K]
variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- Ordinary singular homology of the intersection. -/
abbrev intersectionHomology (A : ι → Set X) (S : Finset ι) (q : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)).obj
    (TopCat.of (familyIntersection X A S))

/-- Supported chains compute the singular homology of the intersection. -/
def intersectionHomologyEquiv (A : ι → Set X) (S : Finset ι) (q : ℕ) :
    (singularIntersectionDiagram X K A).homologySpace S q ≃ₗ[K]
      intersectionHomology X K A S q :=
  supportedHomologyEquiv X K (familyIntersection X A S) q

variable {D E : SubchainDiagram (K := K) (C := SingularChainSpace X K)
    (ι := Finset ι) (singularBoundary X K)}

omit [Fintype ι] in
/-- The cohomological stage-map rank is bounded by the true
singular Betti number of the original intersection. -/
theorem finrank_supportMap_le_betti (A : ι → Set X)
    (hDE : ∀ S q, D.V S q ≤ E.V S q)
    (hDA : ∀ S q, D.V S q ≤ (singularIntersectionDiagram X K A).V S q)
    (S : Finset ι) (hs : S ≠ ∅) (q : ℕ)
    (hD : (D.V S q).FG) (hE : (E.V S q).FG)
    [Module.Finite K (intersectionHomology X K A S q)]
    (hfill : D.V S q ⊓ (singularIntersectionDiagram X K A).boundarySpace S q ≤
      E.boundarySpace S q) :
    Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap
      (SubchainDiagram.supportDualMap (singularBoundary_comp X K) S hDE) (q:ℤ)).hom) ≤
      Module.finrank K (intersectionHomology X K A S q) := by
  let _ : Module.Finite K ((singularIntersectionDiagram X K A).homologySpace S q) :=
    (intersectionHomologyEquiv X K A S q).symm.finiteDimensional
  rw [SubchainDiagram.finrank_supportDualMap _ _ _ hs,
    ← (intersectionHomologyEquiv X K A S q).finrank_eq]
  exact SubchainDiagram.finrank_dual_homologyMap_le hDE hDA S q hD hE hfill

/-- Each retained intersection witness contributes nonzero rank
to the cohomology map from a larger diagram. -/
theorem finrank_supportMap_witness (A : ι → Set X)
    (hDE : ∀ S q, (witnessSubchainDiagram X K A).V S q ≤ E.V S q)
    (S : Finset ι) (hs : S ≠ ∅) (hA : (familyIntersection X A S).Nonempty) :
    1 ≤ Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap
      (SubchainDiagram.supportDualMap (singularBoundary_comp X K) S hDE) (0:ℤ)).hom) := by
  rw [← Int.natCast_zero, SubchainDiagram.finrank_supportDualMap _ _ _ hs]
  obtain ⟨x,_,hσ,_⟩ := exists_witness_chain X K A S hA
  exact shatter_witness_dual_rank_pos X K hDE S
    (witnessSubchainDiagram_fg X K A S 0) (ContinuousMap.const _ x) hσ

section Approximation

variable {Y : Type u} [MetricSpace Y] [Nonempty Y]
variable (A : ι → Set Y) (d : ℕ)

omit [DecidableEq ι] in
/-- Finite chains and finite-ball open sets simultaneously realizing
the original nerve, witness ranks, and bounded support-rank losses. -/
theorem exists_geometric_rank_stages :
    ∃ T : ℕ → SubchainDiagram (K := K) (C := SingularChainSpace (TopCat.of Y) K)
        (ι := Finset ι) (singularBoundary (TopCat.of Y) K),
      ∃ U : ι → Set Y,
        T 0 = witnessSubchainDiagram (TopCat.of Y) K A ∧
      (∀ i, ∃ c : Set Y, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε) ∧
      (∀ i, IsOpen (U i)) ∧ nerveFaces U = nerveFaces A ∧
      (∀ j S q, (T j).V S q ≤ (singularIntersectionDiagram (TopCat.of Y) K A).V S q) ∧
      (∀ j S q, ((T j).V S q).FG) ∧
      (∀ j S q, (T j).V S q ≤ (T (j+1)).V S q) ∧
      (∀ j S q, d < q → (T j).V S q = ⊥) ∧
      (∀ j S q, q < d → (T j).V S q ⊓
        (singularIntersectionDiagram (TopCat.of Y) K A).boundarySpace S q ≤ (T (j+1)).boundarySpace S q) ∧
      (∀ S q, (T d).V S q ≤ (singularIntersectionDiagram (TopCat.of Y) K U).V S q) := by
  obtain ⟨T,h0,hA,hFG,hmono,hhigh,hfill⟩ :=
    exists_singular_boundary_stages (TopCat.of Y) K A d
  obtain ⟨U,hballs,hopen,hnerve,hU⟩ := exists_open_diagram_approximation K A d (T d)
    (hA d) (hFG d) (hhigh d)
  exact ⟨T,U,h0,hballs,hopen,hnerve,hA,hFG,hmono,hhigh,hfill,hU⟩

end Approximation

end TopComb.AlgebraicHelly
