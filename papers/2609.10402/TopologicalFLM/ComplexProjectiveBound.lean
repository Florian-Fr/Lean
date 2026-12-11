module

public import TopologicalFLM.HomotopyGap
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact

@[expose] public section
noncomputable section

namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Topology ContinuousMap Postnikov
open scoped Topology.Homotopy

/-- The Hopf fibration gives the homotopy gap above degree two of complex projective space. -/
theorem complex_projective_gap (n k : ℕ) (hk : 2 < k) (hd : k ≤ 2*n) (x : ComplexProjectiveSpace n) :
    Subsingleton (π_ k (ComplexProjectiveSpace n) x) := by
  obtain ⟨v,rfl⟩ := ComplexProjectiveSpace.mk_surjective n x
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  apply (HomotopyGroup.congrEquiv (finSuccEquiv' (0 : Fin (j+3)))).subsingleton_congr.2
  apply ComplexProjectiveSpace.subsingleton_homotopyGroup v
  simp only [Nat.card_fin]
  omega

/-- The complex projective bound of Corollary 26, obtained from the Hopf fibration
and additive integral cohomology. -/
theorem complex_projective {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (ComplexProjectiveSpace n)) :
    Estimates 2 (2*n) (Fintype.card V) := by
  cases n with
  | zero => exact estimate_zero K 2 e
  | succ m =>
    let M := ModuleCat.of ℤ ℤ
    let iso := ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ M (n := m+1) le_rfl
    apply homotopy_gap_bound K (by omega) e (complex_projective_gap (m+1)) (x := iso.symm (1 : ℤ))
    exact (map_ne_zero_iff iso.symm iso.symm.injective).mpr one_ne_zero

end TopologicalFLM.Geometry
