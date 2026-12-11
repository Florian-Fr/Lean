module

public import TopologicalFLM.EquivariantSphereBound
public import TopologicalFLM.ClassicalGroups
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.ReflectionPair
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
public import TopComb.Cohomology.LieGroups.Spin

/-! Multiplication by a fixed unit vector in the Clifford algebra gives an
equivariant sphere in the compact Spin group. Its projection is the product
of the corresponding two reflections in the special orthogonal group. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Examples ConnectedCover
open _root_.CliffordAlgebra

/-- A lower coindex bound on the Spin cover passes to any simplicial homotopy
model of the corresponding special orthogonal group. -/
theorem spin_cover_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) [NeZero n] {d : ℕ}
    (hd : CoindexGE (fun g : realCliffordSpinGroupZero n => spinSign n * g) d)
    (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) : Bound d 2 (Fintype.card V) := by
  let := spinSigns n
  exact vertices_of_coindex (spin_principal n) hd K e

/-- The n−1 estimate of (34) in every positive rank. -/
theorem special_orthogonal_spin_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 0 < n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Bound (n-1) 2 (Fintype.card V) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact spin_cover_vertices K (d+1) (spin_reflection_coindex d) e

/-- The stronger rank-three exponent follows from Spin(3) being the unit quaternion sphere. -/
theorem special_orthogonal_three_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : ContinuousMap.HomotopyEquiv K.Realization (SO 3)) : Bound 3 2 (Fintype.card V) := by
  let S := realCliffordSpinGroupZero 3
  let H : S ≃ₜ Sphere 3 := realSpinThreeHomeomorphQuaternionSphere.trans
    (sphereHomeomorphOfFinrankEq (by simp [Quaternion.finrank_eq_four]))
  let τ : C(S, S) := ⟨fun g => spinSign 3 * g, continuous_const.mul continuous_id⟩
  have hi : Function.Involutive τ := fun g => (mul_assoc _ _ _).symm.trans
    (by rw [_root_.CliffordAlgebra.spinGroup.negOne_mul_self, one_mul])
  apply spin_cover_vertices K 3 (coindex (τ := τ) hi _) e
  have hc := sphere_connectivity 2
  have := hc.1
  refine ⟨H.symm.surjective.pathConnectedSpace H.symm.continuous, fun k hk hk' g => ?_⟩
  have := hc.2 k hk hk' (H g)
  exact (HomotopyGroup.homeomorphEquiv (N := Fin k) H g).subsingleton

/-- At powers of two the Spin estimate attains the exponent in the first inequality of (34). -/
theorem special_orthogonal_pow_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (s : ℕ) (e : ContinuousMap.HomotopyEquiv K.Realization (SO (2^s))) :
    Bound (maxPow (2^s)-1) 2 (Fintype.card V) := by
  simpa [maxPow, Nat.clog_pow] using special_orthogonal_spin_vertices K (2^s) (by positivity) e

end TopologicalFLM.Geometry
