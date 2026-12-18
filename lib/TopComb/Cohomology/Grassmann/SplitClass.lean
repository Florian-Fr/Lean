module

public import TopComb.Cohomology.Grassmann.Height
public import TopComb.Cohomology.Grassmann.SplitCover
public import TopComb.ProjectiveConf.Flag
public import TauCeti.Topology.Grassmannian.Tautological

public section

/-!
# Orientation class of a plane split as a line plus its orthogonal complement

Prepending a unit vector of the line to a frame of the complement orients the
whole plane. The change-of-basis determinant is the product of the sign of the
unit vector and the determinant of the change of the remaining frame. This gives
the sum formula for the two orientation classes in singular cohomology.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Topology ProjectiveConf Examples Height.DoubleCover
open finiteOrientedGrassmannian
open scoped MatrixGroups RealInnerProductSpace

namespace SplitClass

private def block {k : ℕ} (a : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons a (fun _ => 0)) (fun i => Fin.cons 0 (A i)))

private theorem det_block {k : ℕ} (a : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    (block a A).det = a * A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have he : (block a A).submatrix Fin.succ (0 : Fin (k+1)).succAbove = A := by
    ext i j
    simp [block, Matrix.submatrix_apply]
  rw [he]
  simp [block]

variable {r : ℕ+} {n : ℕ} {X : Type} [TopologicalSpace X]

private abbrev Frame (r : ℕ+) (n : ℕ) := finiteOrthonormalFrame ℝ r (n+1)
private abbrev Oriented (r : ℕ+) (n : ℕ) := finiteOrientedGrassmannian r (n+1)

private def frameMap (r : ℕ+) (n : ℕ) : C(Frame r n, Oriented r n) :=
  ⟨fun f => orientedFrameSpan f.toFullRankFrame,
    continuous_orientedFrameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame⟩

variable (l : C(X, RP n)) (c : C(X, RGr r.val (n+1)))

private abbrev Pairs := liftPairs (projection n) (forget (r := r)) l c

private def orient : C(X × Sphere n × Frame r n, X × Sphere n × Oriented r n) :=
  ContinuousMap.id _ |>.prodMap ((ContinuousMap.id _).prodMap (frameMap r n))

private abbrev Reps := ↥(orient ⁻¹' Pairs l c)

private def toPairs : C(Reps l c, Pairs l c) := orient.restrictPreimage _

private theorem quotient : IsQuotientMap (toPairs l c) := by
  have hp : IsProperMap (orient (X := X) (r := r) (n := n)) :=
    isProperMap_id.prodMap (isProperMap_id.prodMap (frameMap r n).continuous.isProperMap)
  apply (hp.restrictPreimage _).isClosedMap.isQuotientMap (toPairs l c).continuous
  have hs : Function.Surjective (frameMap r n) := surjective_orientedFrameSpan_toFullRankFrame
  exact (Function.surjective_id.prodMap (Function.surjective_id.prodMap hs)).restrictPreimage _

private theorem plane (z : Reps l c) :
    finiteGrassmannian.frameSpan z.1.2.2.toFullRankFrame = c z.1.1 :=
  (proj_orientedFrameSpan (r := r) z.1.2.2.toFullRankFrame).symm.trans z.2.2

variable (ho : ∀ x (u : Sphere n), projection n u = l x →
  ∀ v ∈ (c x).toEuclidean, ⟪u.val, v⟫ = 0)

include ho in
private theorem indep (z : Reps l c) : LinearIndependent ℝ
    (Fin.cons z.1.2.1.val (fun i => WithLp.toLp 2 (z.1.2.2.val i) : Fin r → Vec n)) := by
  apply z.1.2.2.property.linearIndependent.finCons
  intro h
  have hm : z.1.2.1.val ∈ (c z.1.1).toEuclidean := by
    rw [← plane l c z, finiteGrassmannian.toEuclidean_frameSpan,
      finiteOrthonormalFrame.coe_toFullRankFrame]
    exact h
  have he := ho z.1.1 z.1.2.1 z.2.1 _ hm
  rw [inner_self_sphere] at he
  exact one_ne_zero he

private def frame (z : Reps l c) : finiteFullRankFrame ℝ (r.val+1) (n+1) :=
  ⟨Fin.cons (EuclideanSpace.equiv _ ℝ z.1.2.1.val) z.1.2.2.val, by
    let e := (EuclideanSpace.equiv (Fin (n+1)) ℝ).toLinearEquiv
    have h := (indep l c ho z).map' _ e.ker
    convert h using 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Function.comp_apply, Fin.cons_succ]
      rfl⟩

private theorem continuous_frame : Continuous (frame l c ho) := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

private def big : C(Reps l c, Oriented r.val.succPNat n) :=
  ⟨fun z => orientedFrameSpan (frame l c ho z),
    continuous_orientedFrameSpan.comp (continuous_frame l c ho)⟩

private theorem frame_smul {z w : Reps l c} {a : ℝ} (ha : a ≠ 0)
    (hu : w.1.2.1.val = a • z.1.2.1.val) (A : GL (Fin r) ℝ)
    (hf : w.1.2.2.toFullRankFrame = A • z.1.2.2.toFullRankFrame) :
    ∃ B : GL (Fin (r.val+1)) ℝ,
      frame l c ho w = B • frame l c ho z ∧
        (B : Matrix (Fin (r.val+1)) (Fin (r.val+1)) ℝ).det =
          a * (A : Matrix (Fin r) (Fin r) ℝ).det := by
  let B : GL (Fin (r.val+1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (block a A) (by rw [det_block]; exact mul_ne_zero ha A.det_ne_zero)
  refine ⟨B, ?_, det_block (k := r.val) a A⟩
  apply Subtype.ext
  rw [finiteFullRankFrame.coe_smul]
  funext i
  change _ = ∑ j, block a A i j • (frame l c ho z).1 j
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [frame, block, hu]
  · have he := congrFun (congrArg Subtype.val hf) j
    rw [finiteFullRankFrame.coe_smul, finiteOrthonormalFrame.coe_toFullRankFrame,
      finiteOrthonormalFrame.coe_toFullRankFrame] at he
    simpa [frame, block] using he

private theorem compare {z w : Reps l c} (hx : w.1.1 = z.1.1) {a : ℝ} (ha : a ≠ 0)
    (hu : w.1.2.1.val = a • z.1.2.1.val) :
    ∃ d : ℝ, d ≠ 0 ∧
      (frameMap r n w.1.2.2 = frameMap r n z.1.2.2 ↔ 0 < d) ∧
      (0 < a * d → big l c ho w = big l c ho z) ∧
      (a * d < 0 → big l c ho w = VectorBundleOrientationCover.deck (big l c ho z)) := by
  have he : finiteGrassmannian.frameSpan z.1.2.2.toFullRankFrame =
      finiteGrassmannian.frameSpan w.1.2.2.toFullRankFrame := by
    rw [plane, plane, hx]
  obtain ⟨M, hM⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp he
  let A : GL (Fin r) ℝ := Unitary.toUnits M
  have hf : w.1.2.2.toFullRankFrame = A • z.1.2.2.toFullRankFrame := by
    rw [← hM]
    exact finiteOrthonormalFrame.toFullRankFrame_smul M _
  obtain ⟨B, hB, hd⟩ := frame_smul l c ho ha hu A hf
  refine ⟨(A : Matrix (Fin r) (Fin r) ℝ).det, A.det_ne_zero, ?_, ?_, ?_⟩
  · change orientedFrameSpan (r := r) w.1.2.2.toFullRankFrame = _ ↔ _
    rw [hf]
    exact orientedFrameSpan_smul_eq_iff A _
  · intro hp
    change orientedFrameSpan (r := r.val.succPNat) (frame l c ho w) = _
    rw [hB]
    exact (orientedFrameSpan_smul_eq_iff (r := r.val.succPNat) B _).mpr (hp.trans_eq hd.symm)
  · intro hn
    change orientedFrameSpan (r := r.val.succPNat) (frame l c ho w) = _
    rw [hB]
    exact orientedFrameSpan_smul_of_det_neg (r := r.val.succPNat) (A := B) (hd.trans_lt hn) _

private theorem factors : Function.FactorsThrough (big l c ho) (toPairs l c) := by
  intro w z hw
  have hx : w.1.1 = z.1.1 := congrArg (fun t => t.val.1) hw
  have hv : w.1.2.1.val = (1 : ℝ) • z.1.2.1.val := by
    rw [one_smul]
    exact congrArg (fun t => t.val.2.1.val) hw
  have he : frameMap r n w.1.2.2 = frameMap r n z.1.2.2 :=
    congrArg (fun t => t.val.2.2) hw
  obtain ⟨d, _, hd, hp, _⟩ := compare l c ho hx one_ne_zero hv
  exact hp (mul_pos one_pos (hd.mp he))

private def lift : C(Pairs l c, Oriented r.val.succPNat n) :=
  (quotient l c).lift _ (factors l c ho)

private theorem lift_pairs (z : Reps l c) :
    lift l c ho (toPairs l c z) = big l c ho z :=
  DFunLike.congr_fun ((quotient l c).lift_comp _ (factors l c ho)) z

private theorem lift_left (z' w' : Pairs l c) (h : w'.val = (z'.val.1, -z'.val.2.1, z'.val.2.2)) :
    lift l c ho w' = VectorBundleOrientationCover.deck (lift l c ho z') := by
  obtain ⟨z, rfl⟩ := (quotient l c).surjective z'
  obtain ⟨w, rfl⟩ := (quotient l c).surjective w'
  rw [lift_pairs, lift_pairs]
  have hx : w.1.1 = z.1.1 := congrArg (fun t => t.1) h
  have hv : w.1.2.1.val = (-1 : ℝ) • z.1.2.1.val := by
    rw [neg_one_smul]
    exact congrArg (fun t => t.2.1.val) h
  have he : frameMap r n w.1.2.2 = frameMap r n z.1.2.2 :=
    congrArg (fun t => t.2.2) h
  obtain ⟨d, _, hd, _, hn⟩ := compare l c ho hx (neg_ne_zero.mpr one_ne_zero) hv
  exact hn (mul_neg_of_neg_of_pos neg_one_lt_zero (hd.mp he))

private theorem lift_right (z' w' : Pairs l c)
    (h : w'.val = (z'.val.1, z'.val.2.1, VectorBundleOrientationCover.deck z'.val.2.2)) :
    lift l c ho w' = VectorBundleOrientationCover.deck (lift l c ho z') := by
  obtain ⟨z, rfl⟩ := (quotient l c).surjective z'
  obtain ⟨w, rfl⟩ := (quotient l c).surjective w'
  rw [lift_pairs, lift_pairs]
  have hx : w.1.1 = z.1.1 := congrArg (fun t => t.1) h
  have hv : w.1.2.1.val = (1 : ℝ) • z.1.2.1.val := by
    rw [one_smul]
    exact congrArg (fun t => t.2.1.val) h
  have he : frameMap r n w.1.2.2 = VectorBundleOrientationCover.deck (frameMap r n z.1.2.2) :=
    congrArg (fun t => t.2.2) h
  obtain ⟨d, hne, hd, _, hn⟩ := compare l c ho hx one_ne_zero hv
  have hneg : d < 0 := (lt_or_gt_of_ne hne).resolve_right fun hd' =>
    VectorBundleOrientationCover.deck_ne_self _ (he.symm.trans (hd.mpr hd'))
  exact hn (mul_neg_of_pos_of_neg one_pos hneg)

private theorem lift_proj (p : C(X, RGr (r.val+1) (n+1)))
    (hc : ∀ x, (c x).toEuclidean ≤ (p x).toEuclidean)
    (hu : ∀ x (u : Sphere n), projection n u = l x → u.val ∈ (p x).toEuclidean)
    (z' : Pairs l c) : forget (lift l c ho z') = p z'.1.1 := by
  obtain ⟨z, rfl⟩ := (quotient l c).surjective z'
  rw [lift_pairs]
  refine (proj_orientedFrameSpan (r := r.val.succPNat) (frame l c ho z)).trans ?_
  change finiteGrassmannian.frameSpan (frame l c ho z) = p z.1.1
  apply finiteGrassmannian.toEuclidean_injective
  apply Submodule.eq_of_le_of_finrank_le _ (by simp)
  rw [finiteGrassmannian.toEuclidean_frameSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hu z.1.1 z.1.2.1 z.2.1
  · apply hc z.1.1
    rw [← plane l c z, finiteGrassmannian.toEuclidean_frameSpan,
      finiteOrthonormalFrame.coe_toFullRankFrame]
    exact Submodule.subset_span ⟨j, by simp [frame]⟩

end SplitClass

/-- A varying plane split as an orthogonal direct sum of a line and a positive-rank
subspace has orientation class equal to the sum of their two classes. -/
theorem pull_orientation_split {r : ℕ+} {n : ℕ} {X : Type} [TopologicalSpace X]
    (p : C(X, RGr (r.val+1) (n+1))) (l : C(X, RP n)) (c : C(X, RGr r.val (n+1)))
    (hc : ∀ x, (c x).toEuclidean ≤ (p x).toEuclidean)
    (hu : ∀ x (u : Sphere n), projection n u = l x →
      u.val ∈ (p x).toEuclidean ∧ ∀ v ∈ (c x).toEuclidean, ⟪u.val, v⟫ = 0) :
    Postnikov.pull p Height.R 1 (grassmannOrientationClass ⟨r.val+1, Nat.succ_pos _⟩ (n+1)) =
      Postnikov.pull l Height.R 1 (rpClass n) +
        Postnikov.pull c Height.R 1 (grassmannOrientationClass r (n+1)) := by
  let := grassmannOrientationSigns r (n+1)
  let := grassmannOrientationSigns r.val.succPNat (n+1)
  have ho := fun x u h => (hu x u h).2
  refine w₁_split_pullback (isQuotientCoveringMap_projection n)
    (grassmann_orientation_principal r (n+1))
    (grassmann_orientation_principal r.val.succPNat (n+1)) l c p (SplitClass.lift l c ho)
    (SplitClass.lift_proj l c ho p hc (fun x u h => (hu x u h).1)) ?_
    (SplitClass.lift_right l c ho)
  intro z w h
  rw [TauCeti.Sphere.neg_one_smul] at h
  exact SplitClass.lift_left l c ho z w h

end TopComb.Geometry
