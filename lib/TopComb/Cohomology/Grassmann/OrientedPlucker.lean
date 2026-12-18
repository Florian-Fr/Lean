module

public import TopComb.Cohomology.Grassmann.Orientation
public import TopComb.Cohomology.Grassmann.Duality
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.SumElim

public section

/-!
# Plücker coordinates on the oriented real Grassmannian

An orthonormal basis of an oriented plane defines a nonzero vector of signed maximal minors.
Changing to another compatible orthonormal basis preserves the vector. Deck reversal negates it.
The coordinates also give a continuous lift of orthogonal complementation to the orientation
covers of the two Grassmannians.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Set Topology
open scoped MatrixGroups Matrix

private def orientedSpan {r : ℕ+} {n : ℕ} (f : finiteOrthonormalFrame ℝ r n) :
    finiteOrientedGrassmannian r n :=
  finiteOrientedGrassmannian.orientedFrameSpan f.toFullRankFrame

private def framePlucker (r n : ℕ) :
    C(finiteOrthonormalFrame ℝ r n, powersetCard (Fin n) r → ℝ) :=
  ⟨fun f => plucker f.val, continuous_plucker.comp continuous_subtype_val⟩

private theorem framePlucker_smul {r n : ℕ} (A : Matrix.unitaryGroup (Fin r) ℝ)
    (f : finiteOrthonormalFrame ℝ r n) :
    framePlucker r n (A • f) = A.val.det • framePlucker r n f := by
  funext s
  change plucker (A • f).val s = A.val.det * plucker f.val s
  rw [finiteOrthonormalFrame.coe_smul, plucker_sum_smul]

private theorem framePlucker_factorsThrough (r : ℕ+) (n : ℕ) :
    Function.FactorsThrough (fun f : finiteOrthonormalFrame ℝ r n => plucker f.val) orientedSpan := by
  intro f g h
  obtain ⟨A, rfl⟩ := finiteOrientedGrassmannian.orientedFrameSpan_toFullRankFrame_eq_iff.mp h
  change plucker f.val = plucker (A • f).val
  rw [finiteOrthonormalFrame.specialUnitaryGroup_smul_def]
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
  have hp := framePlucker_smul (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A) f
  change plucker _ = A.val.det • plucker f.val at hp
  rw [hdet, one_smul] at hp
  exact hp.symm

/-- The vector of signed maximal minors of an oriented orthonormal basis of the plane. -/
def orientedPlucker (r : ℕ+) (n : ℕ) :
    C(finiteOrientedGrassmannian r n, powersetCard (Fin n) r → ℝ) :=
  (finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame
    (r := r) (N := n)).lift
    (f := ⟨orientedSpan, finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      finiteOrthonormalFrame.continuous_toFullRankFrame⟩)
    (framePlucker r n) (framePlucker_factorsThrough r n)

@[simp] theorem orientedPlucker_orientedFrameSpan {r : ℕ+} {n : ℕ}
    (f : finiteOrthonormalFrame ℝ r n) :
    orientedPlucker r n (finiteOrientedGrassmannian.orientedFrameSpan f.toFullRankFrame) =
      plucker f.val :=
  DFunLike.congr_fun
    ((finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame
      (r := r) (N := n)).lift_comp
      (f := ⟨orientedSpan, finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
        finiteOrthonormalFrame.continuous_toFullRankFrame⟩)
      (framePlucker r n) (framePlucker_factorsThrough r n)) f

theorem orientedPlucker_ne_zero {r : ℕ+} {n : ℕ} (x : finiteOrientedGrassmannian r n) :
    orientedPlucker r n x ≠ 0 := by
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame x
  rw [orientedPlucker_orientedFrameSpan]
  exact (plucker_ne_zero_iff _).mpr (by simpa only [finiteOrthonormalFrame.coe_toFullRankFrame]
    using f.toFullRankFrame.property)

/-- Orientation reversal negates the signed maximal minors. -/
theorem orientedPlucker_deck {r : ℕ+} {n : ℕ} (x : finiteOrientedGrassmannian r n) :
    orientedPlucker r n (VectorBundleOrientationCover.deck x) = -orientedPlucker r n x := by
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame x
  obtain ⟨g, hg⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame
    (VectorBundleOrientationCover.deck (orientedSpan f))
  change orientedSpan g = VectorBundleOrientationCover.deck (orientedSpan f) at hg
  change orientedPlucker r n (VectorBundleOrientationCover.deck (orientedSpan f)) =
    -orientedPlucker r n (orientedSpan f)
  have hs : finiteGrassmannian.frameSpan f.toFullRankFrame =
      finiteGrassmannian.frameSpan g.toFullRankFrame := by
    simpa only [orientedSpan, VectorBundleOrientationCover.proj_deck,
      finiteOrientedGrassmannian.proj_orientedFrameSpan] using
      (congrArg VectorBundleOrientationCover.proj hg).symm
  obtain ⟨A, rfl⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp hs
  have hneg : A.val.det = -1 := by
    have hsq := (Matrix.det_of_mem_unitary A.property).2
    rw [star_trivial] at hsq
    rcases (mul_self_eq_one_iff.mp hsq) with hpos | hneg
    · exfalso
      apply VectorBundleOrientationCover.deck_ne_self (orientedSpan f)
      rw [← hg, orientedSpan, orientedSpan, finiteOrthonormalFrame.toFullRankFrame_smul]
      exact (finiteOrientedGrassmannian.orientedFrameSpan_smul_eq_iff
        (Unitary.toUnits A) f.toFullRankFrame).mpr (by
          change 0 < A.val.det
          rw [hpos]
          exact zero_lt_one)
    · exact hneg
  rw [← hg, orientedSpan, orientedSpan, orientedPlucker_orientedFrameSpan,
    orientedPlucker_orientedFrameSpan]
  simpa only [framePlucker, ContinuousMap.coe_mk, hneg, neg_one_smul] using framePlucker_smul A f

/-- The signed maximal minors give an odd map to a sphere of dimension `(n.choose r) - 1`. -/
theorem grassmann_orientation_indexLE_choose (r : ℕ+) (n : ℕ) (hr : r.val ≤ n) :
    IndexLE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian r n ≃ₜ _)
      (n.choose r - 1) := by
  classical
  have hc : Fintype.card (powersetCard (Fin n) (r : ℕ)) = n.choose r - 1 + 1 := by
    rw [Fintype.card_eq_nat_card, powersetCard.card, Nat.card_fin,
      Nat.sub_add_cancel (Nat.choose_pos hr)]
  let e := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin _).symm)
  refine indexLE_of_coordinates
    (fun i x => orientedPlucker r n x (e.symm i))
    (fun _ => (continuous_apply _).comp (orientedPlucker r n).continuous) (fun i x => ?_) ?_
  · rw [orientedPlucker_deck]
    rfl
  · intro x
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (orientedPlucker_ne_zero x)
    exact ⟨e s, by simpa using hs⟩

/-- The signed Plücker coordinates determine both the plane and its orientation. -/
theorem orientedPlucker_injective (r : ℕ+) (n : ℕ) : Function.Injective (orientedPlucker r n) := by
  intro p q hpq
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
  obtain ⟨g, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame q
  have hproj : (orientedSpan f).proj = (orientedSpan g).proj := by
    apply finiteGrassmannian.pluckerMap_injective
    simp only [orientedSpan, finiteOrientedGrassmannian.proj_orientedFrameSpan,
      finiteGrassmannian.pluckerMap_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
    rw [orientedPlucker_orientedFrameSpan, orientedPlucker_orientedFrameSpan] at hpq
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa only [one_smul] using hpq.symm⟩
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hproj with h | h
  · exact h
  · change orientedPlucker r n (orientedSpan f) = orientedPlucker r n (orientedSpan g) at hpq
    rw [h, orientedPlucker_deck] at hpq
    exact (orientedPlucker_ne_zero (orientedSpan g) (by
      ext t
      have ht := congrFun hpq t
      change -(orientedPlucker r n (orientedSpan g) t) =
        orientedPlucker r n (orientedSpan g) t at ht
      change orientedPlucker r n (orientedSpan g) t = 0
      linarith)).elim

/-! ### Orthogonal complementation -/

private def stackedMatrix {k l n : ℕ} (h : k + l = n)
    (f : Fin k → Fin n → ℝ) (g : Fin l → Fin n → ℝ) :
    Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ :=
  .of fun i j => Sum.elim f g i ((finSumFinEquiv.trans (finCongr h)) j)

private def standardRows {l n : ℕ} (t : powersetCard (Fin n) l) : Fin l → Fin n → ℝ :=
  fun j => Pi.single (powersetCard.ofFinEmbEquiv.symm t j) 1

private theorem stackedMatrix_smul_det {k l n : ℕ} (h : k + l = n)
    (A : Matrix.unitaryGroup (Fin k) ℝ) (f : finiteOrthonormalFrame ℝ k n)
    (g : Fin l → Fin n → ℝ) :
    (stackedMatrix h (A • f).val g).det = A.val.det * (stackedMatrix h f.val g).det := by
  have hM : stackedMatrix h (A • f).val g =
      Matrix.fromBlocks A.val 0 0 1 * stackedMatrix h f.val g := by
    ext i j
    rcases i with i | i
    · simp [stackedMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, smul_eq_mul]
    · simp [stackedMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hM, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def frameDualCoordinates {k l n : ℕ} (h : k + l = n) :
    C(finiteOrthonormalFrame ℝ k n, powersetCard (Fin n) l → ℝ) :=
  ⟨fun f t => (stackedMatrix h f.val (standardRows t)).det, continuous_pi fun t => by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i
    · change Continuous (fun f : finiteOrthonormalFrame ℝ k n =>
        f.val i ((finSumFinEquiv.trans (finCongr h)) j))
      exact (continuous_apply _).comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (fun f : finiteOrthonormalFrame ℝ k n => f.val)))
    · exact continuous_const⟩

private theorem frameDualCoordinates_factorsThrough {r s : ℕ+} {n : ℕ}
    (h : (r : ℕ) + s = n) : Function.FactorsThrough (frameDualCoordinates h) orientedSpan := by
  intro f g hfg
  obtain ⟨A, rfl⟩ := finiteOrientedGrassmannian.orientedFrameSpan_toFullRankFrame_eq_iff.mp hfg
  funext t
  change (stackedMatrix h f.val (standardRows t)).det =
    (stackedMatrix h (A • f).val (standardRows t)).det
  rw [finiteOrthonormalFrame.specialUnitaryGroup_smul_def, stackedMatrix_smul_det]
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
  change _ = A.val.det * _
  rw [hdet, one_mul]

private def dualCoordinates {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n) :
    C(finiteOrientedGrassmannian r n, powersetCard (Fin n) s → ℝ) :=
  (finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame
    (r := r) (N := n)).lift
    (f := ⟨orientedSpan, finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      finiteOrthonormalFrame.continuous_toFullRankFrame⟩) (frameDualCoordinates h)
    (frameDualCoordinates_factorsThrough h)

private theorem dualCoordinates_span {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n)
    (f : finiteOrthonormalFrame ℝ r n) (t : powersetCard (Fin n) s) :
    dualCoordinates h (orientedSpan f) t = (stackedMatrix h f.val (standardRows t)).det := by
  exact congrFun (DFunLike.congr_fun (IsQuotientMap.lift_comp
      (f := ⟨orientedSpan, finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
        finiteOrthonormalFrame.continuous_toFullRankFrame⟩)
      finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame
      (frameDualCoordinates h) (frameDualCoordinates_factorsThrough h)) f) t

private theorem dotProduct_of_orthonormal {k n : ℕ} (f : finiteOrthonormalFrame ℝ k n)
    (i j : Fin k) :
    f.val i ⬝ᵥ f.val j = if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using
    (orthonormal_iff_ite.mp f.property i j)

private theorem dotProduct_of_complement {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n)
    (f : finiteOrthonormalFrame ℝ r n) (g : finiteOrthonormalFrame ℝ s n)
    (hg : (orientedSpan g).proj = orthogonalPlane h (orientedSpan f).proj)
    (i : Fin r) (j : Fin s) :
    f.val i ⬝ᵥ g.val j = 0 := by
  have hfg := congrArg finiteGrassmannian.toEuclidean hg
  simp only [orientedSpan, finiteOrientedGrassmannian.proj_orientedFrameSpan,
    toEuclidean_orthogonalPlane, finiteGrassmannian.toEuclidean_frameSpan,
    finiteOrthonormalFrame.coe_toFullRankFrame] at hfg
  have hx : WithLp.toLp 2 (f.val i) ∈
      Submodule.span ℝ (range fun i => (WithLp.toLp 2 (f.val i) : EuclideanSpace ℝ (Fin n))) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hy : WithLp.toLp 2 (g.val j) ∈
      (Submodule.span ℝ (range fun i => (WithLp.toLp 2 (f.val i) : EuclideanSpace ℝ (Fin n))))ᗮ :=
    hfg ▸ Submodule.subset_span ⟨j, rfl⟩
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using
    ((Submodule.mem_orthogonal _ _).mp hy _ hx)

private theorem stackedMatrix_det_sign {k l n : ℕ} (h : k + l = n)
    (f : finiteOrthonormalFrame ℝ k n) (g : finiteOrthonormalFrame ℝ l n)
    (hfg : ∀ i j, f.val i ⬝ᵥ g.val j = 0) :
    (stackedMatrix h f.val g.val).det = 1 ∨ (stackedMatrix h f.val g.val).det = -1 := by
  let A := stackedMatrix h f.val g.val
  have hAA : A * A.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e := finSumFinEquiv.trans (finCongr h)
    change (∑ k, Sum.elim f.val g.val i (e k) * Sum.elim f.val g.val j (e k)) = _
    rw [e.sum_comp (fun k => Sum.elim f.val g.val i k * Sum.elim f.val g.val j k)]
    rcases i with i | i <;> rcases j with j | j
    · simpa only [Sum.inl.injEq, Sum.elim_inl, dotProduct] using dotProduct_of_orthonormal f i j
    · simpa only [reduceCtorEq, ite_false, Sum.elim_inl, Sum.elim_inr, dotProduct] using hfg i j
    · simpa only [reduceCtorEq, ite_false, Sum.elim_inl, Sum.elim_inr, dotProduct] using
        (dotProduct_comm (g.val i) (f.val j)).trans (hfg j i)
    · simpa only [Sum.inr.injEq, Sum.elim_inr, dotProduct] using dotProduct_of_orthonormal g i j
  have hh := congrArg Matrix.det hAA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
  exact mul_self_eq_one_iff.mp hh

private theorem dualCoordinates_eq_det_smul {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n)
    (f : finiteOrthonormalFrame ℝ r n) (g : finiteOrthonormalFrame ℝ s n)
    (hfg : ∀ i j, f.val i ⬝ᵥ g.val j = 0) :
    dualCoordinates h (orientedSpan f) =
      (stackedMatrix h f.val g.val).det • orientedPlucker s n (orientedSpan g) := by
  have hf : LinearIndependent ℝ f.val := by
    simpa only [finiteOrthonormalFrame.coe_toFullRankFrame] using f.toFullRankFrame.property
  have hg : LinearIndependent ℝ g.val := by
    simpa only [finiteOrthonormalFrame.coe_toFullRankFrame] using g.toFullRankFrame.property
  have hx := (_root_.Matrix.ker_mulVecLin_eq_span_of_dotProduct_eq_zero
    (A := Matrix.of g.val) (by simpa only [Fintype.card_fin] using h)
    hf (by simpa only [Matrix.row_of] using hg)
    (by simpa only [Matrix.row_of] using hfg)).le
  have hw (j : Fin s) : Matrix.of g.val *ᵥ g.val j = Pi.single j 1 := by
    ext i
    simpa only [Matrix.mulVec, Matrix.of_apply, Pi.single_apply, eq_comm (a := i)] using
      dotProduct_of_orthonormal g i j
  funext t
  rw [dualCoordinates_span, orientedSpan, orientedPlucker_orientedFrameSpan]
  change _ = (stackedMatrix h f.val g.val).det * plucker g.val t
  rw [stackedMatrix, TauCeti.Matrix.det_sumElim_eq_det_mul _ hx hw, mul_comm]
  congr 1
  rw [plucker_apply]
  congr 1
  ext i j
  simp [Matrix.mul_apply, standardRows, Pi.single_apply, Function.swap]

private theorem dualCoordinates_deck {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n)
    (p : finiteOrientedGrassmannian r n) :
    dualCoordinates h (VectorBundleOrientationCover.deck p) = -dualCoordinates h p := by
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
  obtain ⟨g, hg⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame
    (VectorBundleOrientationCover.deck (orientedSpan f))
  change orientedSpan g = _ at hg
  have hp : finiteGrassmannian.frameSpan f.toFullRankFrame =
      finiteGrassmannian.frameSpan g.toFullRankFrame := by
    simpa only [orientedSpan, VectorBundleOrientationCover.proj_deck,
      finiteOrientedGrassmannian.proj_orientedFrameSpan] using
      (congrArg VectorBundleOrientationCover.proj hg).symm
  obtain ⟨A, rfl⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp hp
  have hdet : A.val.det = -1 := by
    have hpl := orientedPlucker_deck (orientedSpan f)
    rw [← hg, orientedSpan, orientedSpan, orientedPlucker_orientedFrameSpan,
      orientedPlucker_orientedFrameSpan] at hpl
    have hA := framePlucker_smul A f
    change plucker (A • f).val = A.val.det • plucker f.val at hA
    change plucker (A • f).val = -plucker f.val at hpl
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (show plucker f.val ≠ 0 by
      simpa only [orientedSpan, orientedPlucker_orientedFrameSpan] using
        orientedPlucker_ne_zero (orientedSpan f))
    have heq := congrFun (hA.symm.trans hpl) t
    exact mul_right_cancel₀ ht (by simpa only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      neg_one_mul] using heq)
  change dualCoordinates h (VectorBundleOrientationCover.deck (orientedSpan f)) = _
  rw [← hg]
  funext t
  change dualCoordinates h (orientedSpan (A • f)) t = -dualCoordinates h (orientedSpan f) t
  rw [dualCoordinates_span, dualCoordinates_span, stackedMatrix_smul_det, hdet, neg_one_mul]

private theorem exists_complement {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n)
    (p : finiteOrientedGrassmannian r n) :
    ∃ q : finiteOrientedGrassmannian s n, q.proj = orthogonalPlane h p.proj ∧
      orientedPlucker s n q = dualCoordinates h p := by
  obtain ⟨f, rfl⟩ := finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame p
  obtain ⟨g, hg⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_surjective
    (orthogonalPlane h (orientedSpan f).proj)
  have hg' : (orientedSpan g).proj = orthogonalPlane h (orientedSpan f).proj :=
    (finiteOrientedGrassmannian.proj_orientedFrameSpan _).trans hg
  have ho := dotProduct_of_complement h f g hg'
  change ∃ q : finiteOrientedGrassmannian s n, q.proj = orthogonalPlane h (orientedSpan f).proj ∧
    orientedPlucker s n q = dualCoordinates h (orientedSpan f)
  rcases stackedMatrix_det_sign h f g ho with hpos | hneg
  · exact ⟨orientedSpan g, hg', by simpa only [hpos, one_smul] using
      (dualCoordinates_eq_det_smul h f g ho).symm⟩
  · exact ⟨VectorBundleOrientationCover.deck (orientedSpan g),
      (VectorBundleOrientationCover.proj_deck _).trans hg', by
        simpa only [hneg, neg_one_smul, orientedPlucker_deck] using
          (dualCoordinates_eq_det_smul h f g ho).symm⟩

/-- Orthogonal complementation lifts to an odd map between orientation covers.
The complement is oriented so that adjoining its basis to the given basis has positive determinant. -/
def orientedOrthogonalPlane {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n) :
    C(finiteOrientedGrassmannian r n, finiteOrientedGrassmannian s n) := by
  let f := fun p => (exists_complement h p).choose
  have hf (p) : orientedPlucker s n (f p) = dualCoordinates h p :=
    (exists_complement h p).choose_spec.2
  have he := (orientedPlucker s n).continuous.isClosedEmbedding (orientedPlucker_injective s n)
  refine ⟨f, he.isEmbedding.continuous_iff.mpr ?_⟩
  simpa only [Function.comp_def, hf] using (dualCoordinates h).continuous

@[simp] theorem orientedOrthogonalPlane_proj {r s : ℕ+} {n : ℕ}
    (h : (r : ℕ) + s = n) (p : finiteOrientedGrassmannian r n) :
    (orientedOrthogonalPlane h p).proj = orthogonalPlane h p.proj :=
  (exists_complement h p).choose_spec.1

theorem orientedOrthogonalPlane_deck {r s : ℕ+} {n : ℕ}
    (h : (r : ℕ) + s = n) (p : finiteOrientedGrassmannian r n) :
    orientedOrthogonalPlane h (VectorBundleOrientationCover.deck p) =
      VectorBundleOrientationCover.deck (orientedOrthogonalPlane h p) := by
  apply orientedPlucker_injective s n
  rw [orientedPlucker_deck]
  exact ((exists_complement h _).choose_spec.2.trans (dualCoordinates_deck h p)).trans
    (congrArg Neg.neg (exists_complement h p).choose_spec.2).symm

end TopComb.Geometry
