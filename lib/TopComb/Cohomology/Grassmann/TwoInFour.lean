module

public import TopComb.Cohomology.Grassmann.ExactHeight

public section

/-!
# The orientation height of two-planes in four-space

The self-dual part of the unit bivector of an oriented two-plane defines an odd
map to the two-sphere. A sphere in the orientation cover comes from the planes
through a fixed line. Together these maps give height two.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Set
open scoped Matrix

private def pairColumns (i j : Fin 4) (h : i < j) : Fin (2 : ℕ+) ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (lt_irrefl _ hab).elim
    · exact h
    · exact (Fin.not_lt.mpr (by decide) hab).elim
    · exact (lt_irrefl _ hab).elim)

private def minor (i j : Fin 4) (h : i < j) (p : finiteOrientedGrassmannian 2 4) : ℝ :=
  orientedPlucker 2 4 p (powersetCard.ofFinEmbEquiv (pairColumns i j h))

private theorem minor_frameSpan (i j : Fin 4) (h : i < j) (f : finiteOrthonormalFrame ℝ (2 : ℕ+) 4) :
    minor i j h (finiteOrientedGrassmannian.orientedFrameSpan (r := 2) f.toFullRankFrame) =
      f.val 0 i * f.val 1 j - f.val 0 j * f.val 1 i := by
  rw [minor, orientedPlucker_orientedFrameSpan (r := 2) (n := 4) f, plucker_apply,
    Equiv.symm_apply_apply]
  change (Matrix.of (fun a b : Fin 2 => f.val a (pairColumns i j h b))).det = _
  rw [Matrix.det_fin_two]
  rfl

private theorem minor_deck (i j : Fin 4) (h : i < j) (p : finiteOrientedGrassmannian 2 4) :
    minor i j h (VectorBundleOrientationCover.deck p) = -minor i j h p :=
  congrFun (orientedPlucker_deck (r := 2) (n := 4) p)
    (powersetCard.ofFinEmbEquiv (pairColumns i j h))

private def selfDualCoordinates (p : finiteOrientedGrassmannian 2 4) : Fin 3 → ℝ :=
  ![minor 0 1 (by decide) p + minor 2 3 (by decide) p,
    minor 0 2 (by decide) p - minor 1 3 (by decide) p,
    minor 0 3 (by decide) p + minor 1 2 (by decide) p]

private theorem sum_sq_selfDualCoordinates (p : finiteOrientedGrassmannian 2 4) :
    (∑ i, selfDualCoordinates p i ^ 2) = 1 := by
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
  let x := f.val 0
  let y := f.val 1
  have hdot (i j : Fin (2 : ℕ+)) :
      f.val i ⬝ᵥ f.val j = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using
      (orthonormal_iff_ite.mp f.property i j)
  have hx : x ⬝ᵥ x = 1 := by simpa only [x, ite_true] using hdot 0 0
  have hy : y ⬝ᵥ y = 1 := by simpa only [y, ite_true] using hdot 1 1
  have hxy : x ⬝ᵥ y = 0 := by
    simpa only [x, y, ite_eq_right (show (0 : Fin (2 : ℕ+)) ≠ 1 by decide)] using hdot 0 1
  calc
    _ = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
      simp only [selfDualCoordinates, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, minor_frameSpan, x, y, dotProduct,
        Fin.sum_univ_four]
      ring
    _ = 1 := by rw [hx, hy, hxy]; norm_num

/-- The orientation cover of two-planes in four-space admits an odd map to `S²`. -/
theorem grassmann_orientation_indexLE_two_four :
    IndexLE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian 2 4 ≃ₜ _) 2 := by
  have hc (i j : Fin 4) (h : i < j) : Continuous (minor i j h) :=
    (continuous_apply _).comp (orientedPlucker 2 4).continuous
  refine indexLE_of_coordinates (fun i p => selfDualCoordinates p i) (fun i => ?_)
    (fun i p => ?_) (fun p => ?_)
  · fin_cases i
    · exact (hc 0 1 _).add (hc 2 3 _)
    · exact (hc 0 2 _).sub (hc 1 3 _)
    · exact (hc 0 3 _).add (hc 1 2 _)
  · change finiteOrientedGrassmannian 2 4 at p
    fin_cases i
    · change minor 0 1 _ (VectorBundleOrientationCover.deck p) +
        minor 2 3 _ (VectorBundleOrientationCover.deck p) = _
      rw [minor_deck 0 1 _ p, minor_deck 2 3 _ p]
      exact (neg_add _ _).symm
    · change minor 0 2 _ (VectorBundleOrientationCover.deck p) -
        minor 1 3 _ (VectorBundleOrientationCover.deck p) = _
      rw [minor_deck 0 2 _ p, minor_deck 1 3 _ p]
      change -minor 0 2 _ p - -minor 1 3 _ p = -(minor 0 2 _ p - minor 1 3 _ p)
      ring
    · change minor 0 3 _ (VectorBundleOrientationCover.deck p) +
        minor 1 2 _ (VectorBundleOrientationCover.deck p) = _
      rw [minor_deck 0 3 _ p, minor_deck 1 2 _ p]
      exact (neg_add _ _).symm
  · by_contra! h
    simpa only [h, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_ne_one] using
      sum_sq_selfDualCoordinates p

/-- The first Stiefel–Whitney class of the tautological two-plane bundle on
`Gr₂(ℝ⁴)` has height two. -/
theorem grassmann_orientation_ht_two_four :
    letI := grassmannOrientationSigns 2 4
    Z2.ht (finiteOrientedGrassmannian 2 4) = (2 : WithBot ℕ∞) := by
  let := grassmannOrientationSigns 2 4
  let hp := grassmann_orientation_principal 2 4
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian 2 4) := ⟨hp.continuous_const_smul⟩
  let := hp.isCancelSMul
  refine le_antisymm (Z2.ht_le_iff.mpr
    ((Z2.indexLE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
      grassmann_orientation_indexLE_two_four).heightLE) ?_
  exact (Z2.CoindexGE.heightGE_of_cover hp
    ((Z2.coindexGE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
      (grassmann_orientation_coindex 1 2))).le_ht

end TopComb.Geometry
