module

public import TopologicalFLM.EquivariantSphereBound
public import TopologicalFLM.Grassmannians
public import TauCeti.Topology.Grassmannian.Oriented

/-! Fixing all but one vector of a frame gives an odd sphere in the orientation
cover of a real Grassmannian. Orthogonal complementation gives the complementary
estimate from the same construction. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry

open TauCeti Examples ConnectedCover
open scoped MatrixGroups

private def blockCoordinates (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (a+b) → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℝ ℝ)).symm

private def lineFrame (d : ℕ) (x : Sphere d) : finiteFullRankFrame ℝ 1 (d+1) :=
  ⟨fun _ => EuclideanSpace.equiv _ ℝ x, linearIndependent_unique_iff.mpr (by
    intro h
    have hz : x.val = 0 := (EuclideanSpace.equiv _ ℝ).map_eq_zero_iff.mp h
    simpa [hz] using x.property)⟩

private def sphereFrame (a d : ℕ) (x : Sphere d) : finiteFullRankFrame ℝ (a+1) (a+(d+1)) :=
  let b := Pi.basisFun ℝ (Fin a)
  finiteFullRankFrame.directSum (blockCoordinates a (d+1)).toLinearMap
    (blockCoordinates _ _).injective ⟨b, b.linearIndependent⟩ (lineFrame d x)

private theorem continuous_sphereFrame (a d : ℕ) : Continuous (sphereFrame a d) := by
  have hl : Continuous (lineFrame d) := ((continuous_pi fun _ =>
    (EuclideanSpace.equiv _ ℝ).continuous.comp continuous_subtype_val)).subtype_mk _
  exact (finiteFullRankFrame.continuous_directSum _ (blockCoordinates a (d+1)).injective
    (blockCoordinates a (d+1)).toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_const.prodMk hl)

private def flipLast (a : ℕ) : GL (Fin (a+1)) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun i => if i = Fin.last a then (-1 : ℝ) else 1) (by simp)

private theorem sphereFrame_neg (a d : ℕ) (x : Sphere d) :
    sphereFrame a d (-x) = flipLast a • sphereFrame a d x := by
  apply Subtype.ext
  rw [finiteFullRankFrame.coe_smul]
  funext j
  change _ = ∑ i, Matrix.diagonal (fun t => if t = Fin.last a then (-1 : ℝ) else 1) j i • _
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq, sphereFrame, finiteFullRankFrame.coe_directSum]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hn : Fin.castAdd 1 i ≠ Fin.last a := fun h => i.isLt.ne (congrArg Fin.val h)
      simp [hn]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [Fin.append_right, Fin.append_right, ite_eq_left (show Fin.natAdd a (0 : Fin 1) = Fin.last a from rfl),
        neg_one_smul]
      change (blockCoordinates a (d+1)) (0, (EuclideanSpace.equiv _ ℝ) (-x.val)) = -_
      rw [map_neg]
      rw [show ((0 : Fin a → ℝ), -((EuclideanSpace.equiv _ ℝ) x.val)) =
        -((0 : Fin a → ℝ), (EuclideanSpace.equiv _ ℝ) x.val) by simp]
      exact (blockCoordinates a (d+1)).map_neg _
  · intro i _ hij
    simp [Matrix.diagonal_apply_ne _ hij.symm]
  · simp

/-- The orientation cover of rank `a+1` has coindex at least its corank `d`. -/
theorem grassmann_orientation_coindex (a d : ℕ) :
    CoindexGE (VectorBundleOrientationCover.deck :
      finiteOrientedGrassmannian ⟨a+1, by omega⟩ (a+(d+1)) ≃ₜ _) d := by
  refine ⟨⟨fun x => finiteOrientedGrassmannian.orientedFrameSpan (sphereFrame a d x),
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp (continuous_sphereFrame a d)⟩, ?_⟩
  intro x
  change finiteOrientedGrassmannian.orientedFrameSpan (r := ⟨a+1, by omega⟩) (sphereFrame a d (-x)) = _
  rw [sphereFrame_neg]
  apply finiteOrientedGrassmannian.orientedFrameSpan_smul_of_det_neg
  change (Matrix.diagonal fun i : Fin (a+1) => if i = Fin.last a then (-1 : ℝ) else 1).det < 0
  simp

/-- The sheet action on the orientation cover of a real Grassmannian. -/
abbrev grassmannOrientationSigns (r : ℕ+) (n : ℕ) : MulAction ℤˣ (finiteOrientedGrassmannian r n) :=
  OrbitCover.signs VectorBundleOrientationCover.deck VectorBundleOrientationCover.deck_deck

/-- Forgetting the orientation of a positive-rank plane is a principal double cover. -/
theorem grassmann_orientation_principal (r : ℕ+) (n : ℕ) :
    letI := grassmannOrientationSigns r n
    IsQuotientCoveringMap (finiteOrientedGrassmannian.forget (r := r) (N := n)) ℤˣ := by
  let := grassmannOrientationSigns r n
  let p := finiteOrientedGrassmannian.forget (r := r) (N := n)
  apply principal_of_involution p ⟨_, VectorBundleOrientationCover.deck.continuous⟩
    VectorBundleOrientationCover.deck_deck VectorBundleOrientationCover.deck_ne_self
    (VectorBundleOrientationCover.surjective_proj (by simp))
  intro x y
  exact ⟨VectorBundleOrientationCover.eq_or_eq_deck (by simp), fun h => h.elim (congrArg p)
    (fun h' => (congrArg p h').trans (VectorBundleOrientationCover.proj_deck y))⟩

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
