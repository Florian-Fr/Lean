module

public import TopologicalFLM.EquivariantSphereBound
public import TopologicalFLM.Grassmannians
public import TauCeti.Topology.Grassmannian.Oriented
public import TopComb.Cohomology.Grassmann.Orientation

/-! Fixing all but one vector of a frame gives an odd sphere in the orientation
cover of a real Grassmannian. Orthogonal complementation gives the complementary
estimate from the same construction. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Examples ConnectedCover
open scoped MatrixGroups

private theorem vertices_corank {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (a d : ℕ) (e : ContinuousMap.HomotopyEquiv K.Realization (RGr (a+1) (a+(d+1)))) :
    Bound d 2 (Fintype.card V) := by
  let r : ℕ+ := ⟨a+1, by omega⟩
  let := grassmannOrientationSigns r (a+(d+1))
  exact vertices_of_coindex (grassmann_orientation_principal r (a+(d+1))) (grassmann_orientation_coindex a d) K e

/-- Every finite simplicial homotopy model of a real Grassmannian with positive
rank and corank has at least `exp(sqrt(max k (n-k))/2)/2` vertices. -/
theorem real_grassmannian_orientation_vertices {V : Type} [Fintype V]
    (K : AbstractSimplicialComplex V) (k n : ℕ) (hk : 0 < k) (hn : k < n)
    (e : ContinuousMap.HomotopyEquiv K.Realization (RGr k n)) :
    Bound (max k (n-k)) 2 (Fintype.card V) := by
  have oneSide (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
      (f : ContinuousMap.HomotopyEquiv K.Realization (RGr r n)) :
      Bound (n-r) 2 (Fintype.card V) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    let d := n - (a+1)
    have h : n = a+(d+1) := by dsimp [d]; omega
    exact vertices_corank K a d (h ▸ f)
  rcases le_total k (n-k) with h | h
  · rw [max_eq_right h]
    exact oneSide k hk hn.le e
  · rw [max_eq_left h]
    have h' := oneSide (n-k) (by omega) (by omega)
      (e.trans (grassmannDuality ℝ (show k+(n-k)=n by omega)).toHomotopyEquiv)
    simpa only [Nat.sub_sub_self hn.le] using h'

end TopologicalFLM.Geometry
