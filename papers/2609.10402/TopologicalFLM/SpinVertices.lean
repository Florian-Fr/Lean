module

public import TopologicalFLM.EquivariantSphereBound
public import TopologicalFLM.ClassicalGroups
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.ReflectionPair
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

/-! Multiplication by a fixed unit vector in the Clifford algebra gives an
equivariant sphere in the compact Spin group. Its projection is the product
of the corresponding two reflections in the special orthogonal group. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry

open TauCeti Examples ConnectedCover
open _root_.CliffordAlgebra

/-- The central scalar `-1` in the compact Spin group. -/
abbrev spinSign (n : ℕ) [NeZero n] :=
  _root_.CliffordAlgebra.spinGroup.negOne (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero

/-- The central involution of `Spin(d+1)` has coindex at least `d`. -/
theorem spin_reflection_coindex (d : ℕ) :
    CoindexGE (fun g : realCliffordSpinGroupZero (d+1) => spinSign (d+1) * g) d := by
  let e := EuclideanSpace.equiv (Fin (d+1)) ℝ
  let b : Sphere d := (sphere_nonempty d).some
  let f (x : Sphere d) := spinReflectionPair (realCliffordForm (d+1) 0)
    (e x) (e b) (realCliffordForm_zero_euclideanSpaceEquiv_eq_one x)
    (realCliffordForm_zero_euclideanSpaceEquiv_eq_one b)
  refine ⟨⟨f, continuous_spinReflectionPair _ _ _ _ (e.continuous.comp continuous_subtype_val)
    continuous_const⟩, ?_⟩
  intro x
  apply Subtype.ext
  change (f (-x)).val = (spinSign (d+1) * f x).val
  simp [f, spinSign, coe_spinReflectionPair, coe_neg_sphere, _root_.CliffordAlgebra.spinGroup.coe_negOne]

/-- The compact Spin projection in matrix coordinates. -/
def spinProj (n : ℕ) [NeZero n] : realCliffordSpinGroupZero n →ₜ* SO n :=
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm n).symm
  ⟨e.toMulEquiv.toMonoidHom.comp (realCliffordSpinDoubleCoverZero n).rightHom,
    e.continuous.comp (continuous_realCliffordSpinDoubleCoverZero_rightHom n)⟩

/-- The nonidentity deck transformation of the compact Spin cover. -/
@[expose] def spinFlip (n : ℕ) [NeZero n] : C(realCliffordSpinGroupZero n, realCliffordSpinGroupZero n) :=
  ⟨fun x => spinSign n * x, continuous_const.mul continuous_id⟩

theorem spinFlip_involutive (n : ℕ) [NeZero n] : Function.Involutive (spinFlip n) :=
  fun x => (mul_assoc _ _ _).symm.trans (by rw [_root_.CliffordAlgebra.spinGroup.negOne_mul_self, one_mul])

/-- The two integer units act by the identity and the central sign in Spin(n). -/
abbrev spinSigns (n : ℕ) [NeZero n] : MulAction ℤˣ (realCliffordSpinGroupZero n) :=
  OrbitCover.signs (spinFlip n) (spinFlip_involutive n)

/-- The compact Spin projection is the principal double cover of matrix SO(n). -/
theorem spin_principal (n : ℕ) [NeZero n] :
    letI := spinSigns n
    IsQuotientCoveringMap (spinProj n).toContinuousMap ℤˣ := by
  let := spinSigns n
  let Q := realCliffordForm n 0
  let S := realCliffordSpinDoubleCoverZero n
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm n).symm
  apply principal_of_involution _ (spinFlip n) (spinFlip_involutive n)
  · intro x hx
    change spinSign n * x = x at hx
    exact _root_.CliffordAlgebra.spinGroup.negOne_ne_one Q _ (mul_right_cancel
      (show spinSign n * x = 1 * x by simpa only [one_mul] using hx))
  · exact e.surjective.comp S.rightHom_surjective
  · intro x y
    change e (S.rightHom x) = e (S.rightHom y) ↔ x = y ∨ x = spinSign n * y
    rw [e.injective.eq_iff, show S.rightHom = spinToSpecialOrthogonal Q from realCliffordSpinDoubleCoverZero_rightHom n]
    refine ⟨eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq Q (nondegenerate_realCliffordForm n 0) x y, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · rw [map_mul, show spinToSpecialOrthogonal Q (spinSign n) = 1 from
        _root_.CliffordAlgebra.spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q _, one_mul]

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
