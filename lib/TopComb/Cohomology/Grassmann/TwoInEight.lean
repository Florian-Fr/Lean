module

public import TopComb.Cohomology.Grassmann.ExactHeight
import TauCeti.Algebra.CayleyDickson.Quaternion

public section

/-!
# The orientation height of two-planes in eight-space

For an orthonormal pair of real octonions `x, y`, the octonion `conj x * y`
is imaginary and has unit norm. This gives an odd sphere map from the
orientation cover, and the coindex lower bound gives height six.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Topology
open scoped Matrix MatrixGroups Quaternion

private abbrev Oct := CayleyDickson ℍ[ℝ]

private def oct (x : Fin 8 → ℝ) : Oct :=
  ⟨⟨x 0, x 1, x 2, x 3⟩, ⟨x 4, x 5, x 6, x 7⟩⟩

private def imaginaryCoordinates (x : Oct) : Fin 7 → ℝ :=
  ![x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]

private abbrev TwoFrames := finiteOrthonormalFrame ℝ (2 : ℕ+) 8

private def frameProduct (f : TwoFrames) : Oct :=
  star (oct (f.val 0)) * oct (f.val 1)

private def frameCoordinates : C(TwoFrames, Fin 7 → ℝ) :=
  ⟨fun f => imaginaryCoordinates (frameProduct f), continuous_pi fun i => by
    let x : TwoFrames → Fin 8 → ℝ := fun f => f.val 0
    let y : TwoFrames → Fin 8 → ℝ := fun f => f.val 1
    have hx : Continuous x := (continuous_apply 0).comp continuous_subtype_val
    have hy : Continuous y := (continuous_apply 1).comp continuous_subtype_val
    change Continuous (fun f => imaginaryCoordinates (star (oct (x f)) * oct (y f)) i)
    fin_cases i <;> simp [imaginaryCoordinates, oct] <;> fun_prop⟩

private theorem frameCoordinates_smul (A : Matrix.unitaryGroup (Fin (2 : ℕ+)) ℝ) (f : TwoFrames) :
    frameCoordinates (A • f) = A.val.det • frameCoordinates f := by
  let m : Matrix (Fin 2) (Fin 2) ℝ := A.val
  let g : Fin 2 → Fin 8 → ℝ := (A • f).val
  have hg (j : Fin 2) (k : Fin 8) :
      g j k = m j 0 * f.val 0 k + m j 1 * f.val 1 k := by
    unfold g m
    rw [finiteOrthonormalFrame.coe_smul]
    change ((∑ i : Fin 2, A.val j i • f.val i) : Fin 8 → ℝ) k = _
    rw [Fin.sum_univ_two]
    rfl
  funext i
  change imaginaryCoordinates (star (oct (g 0)) * oct (g 1)) i =
    m.det * imaginaryCoordinates (frameProduct f) i
  fin_cases i <;> simp [imaginaryCoordinates, frameProduct, oct, hg, Matrix.det_fin_two] <;> ring

private theorem frameCoordinates_ne_zero (f : TwoFrames) : frameCoordinates f ≠ 0 := by
  have dot (i j : Fin (2 : ℕ+)) : f.val i ⬝ᵥ f.val j = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using
      (orthonormal_iff_ite.mp f.property i j)
  have hnorm (i : Fin (2 : ℕ+)) : CayleyDickson.normSq (oct (f.val i)) = 1 := by
    have hd := dot i i
    rw [ite_eq_left rfl] at hd
    simp [oct, CayleyDickson.normSq_def, Quaternion.normSq_def']
    simp [dotProduct, Fin.sum_univ_succ] at hd
    linear_combination hd
  have hre : (frameProduct f).fst.re = 0 := by
    have hd := dot 0 1
    rw [ite_eq_right (show (0 : Fin (2 : ℕ+)) ≠ 1 by decide)] at hd
    simp [frameProduct, oct]
    simp [dotProduct, Fin.sum_univ_succ] at hd
    linear_combination hd
  have hnorm' : CayleyDickson.normSq (frameProduct f) = 1 := by
    simp only [frameProduct, CayleyDickson.normSq_mul, CayleyDickson.normSq_star, hnorm, mul_one]
  intro hz
  have eq (i : Fin 7) : imaginaryCoordinates (frameProduct f) i = 0 :=
    congrFun hz i
  simp only [CayleyDickson.normSq_def, Quaternion.normSq_def', hre] at hnorm'
  have e0 : (frameProduct f).fst.imI = 0 := eq 0
  have e1 : (frameProduct f).fst.imJ = 0 := eq 1
  have e2 : (frameProduct f).fst.imK = 0 := eq 2
  have e3 : (frameProduct f).snd.re = 0 := eq 3
  have e4 : (frameProduct f).snd.imI = 0 := eq 4
  have e5 : (frameProduct f).snd.imJ = 0 := eq 5
  have e6 : (frameProduct f).snd.imK = 0 := eq 6
  simp [e0, e1, e2, e3, e4, e5, e6] at hnorm'

private def spanMap : C(TwoFrames, finiteOrientedGrassmannian 2 8) :=
  ⟨fun f => finiteOrientedGrassmannian.orientedFrameSpan f.toFullRankFrame,
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      finiteOrthonormalFrame.continuous_toFullRankFrame⟩

private theorem coordinateFactors : Function.FactorsThrough frameCoordinates spanMap := by
  intro f g h
  change finiteOrientedGrassmannian.orientedFrameSpan f.toFullRankFrame =
    finiteOrientedGrassmannian.orientedFrameSpan g.toFullRankFrame at h
  obtain ⟨A, hA⟩ := finiteOrientedGrassmannian.orientedFrameSpan_toFullRankFrame_eq_iff.mp h
  change A • f = g at hA
  rw [← hA, finiteOrthonormalFrame.specialUnitaryGroup_smul_def, frameCoordinates_smul]
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
  change _ = A.val.det • _
  rw [hd, one_smul]

private def coordinates : C(finiteOrientedGrassmannian 2 8, Fin 7 → ℝ) :=
  finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame.lift
    (f := spanMap) frameCoordinates coordinateFactors

private theorem coordinates_span (f : TwoFrames) :
    coordinates (spanMap f) = frameCoordinates f :=
  DFunLike.congr_fun (finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame.lift_comp
    (f := spanMap) frameCoordinates coordinateFactors) f

/-- Imaginary octonion multiplication gives an odd map to `S⁶` on the orientation cover of
two-planes in eight-space. -/
theorem grassmann_orientation_indexLE_two_eight :
    IndexLE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian 2 8 ≃ₜ _) 6 := by
  refine indexLE_of_coordinates (fun i p => coordinates p i)
    (fun _ => (continuous_apply _).comp coordinates.continuous) (fun i p => ?_) (fun p => ?_)
  · obtain ⟨f, hf⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
    change spanMap f = p at hf
    rw [← hf]
    obtain ⟨g, hg⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame
      (VectorBundleOrientationCover.deck (spanMap f))
    change spanMap g = _ at hg
    have hspan : finiteGrassmannian.frameSpan f.toFullRankFrame =
        finiteGrassmannian.frameSpan g.toFullRankFrame := by
      simpa only [spanMap, ContinuousMap.coe_mk, VectorBundleOrientationCover.proj_deck,
        finiteOrientedGrassmannian.proj_orientedFrameSpan] using
        (congrArg VectorBundleOrientationCover.proj hg).symm
    obtain ⟨A, hA⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp hspan
    change A • f = g at hA
    have hdet : A.val.det = -1 := by
      have hsq := (Matrix.det_of_mem_unitary A.property).2
      rw [star_trivial] at hsq
      rcases mul_self_eq_one_iff.mp hsq with hpos | hneg
      · exfalso
        apply VectorBundleOrientationCover.deck_ne_self (spanMap f)
        rw [← hg, ← hA, spanMap, ContinuousMap.coe_mk,
          finiteOrthonormalFrame.toFullRankFrame_smul]
        exact (finiteOrientedGrassmannian.orientedFrameSpan_smul_eq_iff
          (Unitary.toUnits A) f.toFullRankFrame).mpr (by
            change 0 < A.val.det
            rw [hpos]
            exact zero_lt_one)
      · exact hneg
    rw [← hg, coordinates_span, coordinates_span, ← hA, frameCoordinates_smul, hdet, neg_one_smul]
    rfl
  · obtain ⟨f, hf⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
    change spanMap f = p at hf
    rw [← hf, coordinates_span]
    exact Function.ne_iff.mp (frameCoordinates_ne_zero f)

/-- The first Stiefel–Whitney class on `Gr₂(ℝ⁸)` has height six. -/
theorem grassmann_orientation_ht_two_eight :
    letI := grassmannOrientationSigns 2 8
    Z2.ht (finiteOrientedGrassmannian 2 8) = (6 : WithBot ℕ∞) := by
  let := grassmannOrientationSigns 2 8
  let hp := grassmann_orientation_principal 2 8
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian 2 8) := ⟨hp.continuous_const_smul⟩
  let := hp.isCancelSMul
  refine le_antisymm (Z2.ht_le_iff.mpr
    ((Z2.indexLE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
      grassmann_orientation_indexLE_two_eight).heightLE) ?_
  exact (Z2.CoindexGE.heightGE_of_cover hp
    ((Z2.coindexGE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
      (grassmann_orientation_coindex 1 6))).le_ht

end TopComb.Geometry
