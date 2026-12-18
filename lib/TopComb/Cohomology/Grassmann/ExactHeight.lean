module

public import TopComb.Cohomology.Grassmann.Height
public import TopComb.Cohomology.Grassmann.OrientedPlucker
public import TopComb.Index.Relations

public section

/-!
# Heights of real Grassmannians

The orientation cover of the space of lines in `ℝ^{d+1}` is the antipodal `d`-sphere.
The tautological bundle therefore has first Stiefel–Whitney height `d` for both
lines and hyperplanes. The height is zero in full ambient rank.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Examples Topology Postnikov
open scoped MatrixGroups

/-- The oriented span of a unit vector identifies the sphere with the Grassmannian of oriented
lines. -/
def sphereOrientedLines (d : ℕ) : Sphere d ≃ₜ finiteOrientedGrassmannian 1 (d + 1) := by
  let e := (finiteOrthonormalFrame.sphereHomeomorph (d + 1)).symm
  let f : Sphere d → finiteOrientedGrassmannian 1 (d + 1) :=
    fun x => finiteOrientedGrassmannian.orientedFrameSpan (e x).toFullRankFrame
  refine IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨?_, ?_, ?_⟩)
  · exact finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      (finiteOrthonormalFrame.continuous_toFullRankFrame.comp e.continuous)
  · intro x y h
    obtain ⟨A, hA⟩ := finiteOrientedGrassmannian.orientedFrameSpan_toFullRankFrame_eq_iff.mp h
    change Matrix.specialOrthogonalGroup (Fin 1) ℝ at A
    have hdet : Matrix.det A.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
    have hone : A.val = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.ext
      intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply_eq]
      simpa only [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1)] using hdet
    have hA1 : A = 1 := Subtype.ext hone
    rw [hA1] at hA
    have hxy : e x = e y := (one_smul (Matrix.specialOrthogonalGroup (Fin 1) ℝ) (e x)).symm.trans hA
    exact e.injective hxy
  · exact finiteOrientedGrassmannian.surjective_orientedFrameSpan_toFullRankFrame.comp e.surjective

/-- Reversing the unit vector reverses its orientation. -/
theorem sphereOrientedLines_neg (d : ℕ) (x : Sphere d) :
    sphereOrientedLines d (-x) = VectorBundleOrientationCover.deck (sphereOrientedLines d x) := by
  let e := (finiteOrthonormalFrame.sphereHomeomorph (d + 1)).symm
  let A : GL (Fin 1) ℝ := -1
  change finiteOrientedGrassmannian.orientedFrameSpan (r := 1) (e (-x)).toFullRankFrame =
    VectorBundleOrientationCover.deck
      (finiteOrientedGrassmannian.orientedFrameSpan (r := 1) (e x).toFullRankFrame)
  have hf : (e (-x)).toFullRankFrame = A • (e x).toFullRankFrame := by
    apply Subtype.ext
    rw [finiteFullRankFrame.coe_smul]
    funext i j
    rw [Subsingleton.elim i 0, Fintype.sum_unique]
    simp [A, e]
  rw [hf]
  apply finiteOrientedGrassmannian.orientedFrameSpan_smul_of_det_neg
  change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).det < 0
  rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1)]
  norm_num

/-- The first Stiefel–Whitney class on the Grassmannian of lines in `ℝ^{d+1}` has height `d`. -/
theorem grassmann_orientation_ht_lines (d : ℕ) :
    letI := grassmannOrientationSigns 1 (d + 1)
    Z2.ht (finiteOrientedGrassmannian 1 (d + 1)) = (d : WithBot ℕ∞) := by
  let := grassmannOrientationSigns 1 (d + 1)
  let hcover := grassmann_orientation_principal 1 (d + 1)
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian 1 (d + 1)) :=
    ⟨hcover.continuous_const_smul⟩
  let := hcover.isCancelSMul
  let e := sphereOrientedLines d
  have hodd (x) : e.symm (VectorBundleOrientationCover.deck x) = -e.symm x :=
    e.injective (by
      have h := sphereOrientedLines_neg d (e.symm x)
      change e (-e.symm x) = VectorBundleOrientationCover.deck (e (e.symm x)) at h
      simpa only [Homeomorph.apply_symm_apply] using h.symm)
  have hIndex : IndexLE (VectorBundleOrientationCover.deck :
      finiteOrientedGrassmannian 1 (d + 1) ≃ₜ _) d :=
    (indexLE_antipode d).pullback ⟨e.symm, e.symm.continuous⟩ hodd
  refine le_antisymm (Z2.ht_le_iff.mpr
    ((Z2.indexLE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr hIndex).heightLE) ?_
  have hs : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  apply Z2.HeightGE.le_ht
  exact (Z2.heightGE_iff_of_cover (grassmann_orientation_principal 1 (d + 1))).mpr
    ⟨hs.map e, fun j hj => by
      simpa only [grassmannOrientationClass] using
        grassmann_orientation_powers 1 (d + 1) j (by simpa using hj)⟩

/-- Orthogonal complementation pulls the tautological orientation class back to the
tautological orientation class of the original rank. -/
theorem grassmannOrientationClass_pull_duality {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n) :
    pull (grassmannDuality ℝ h).toHomotopyEquiv.toFun Height.R 1 (grassmannOrientationClass s n) =
      grassmannOrientationClass r n := by
  let := grassmannOrientationSigns r n
  let := grassmannOrientationSigns s n
  exact Height.DoubleCover.w₁_natural (grassmann_orientation_principal r n)
    (grassmann_orientation_principal s n) (orientedOrthogonalPlane h)
    (grassmannDuality ℝ h).toHomotopyEquiv.toFun (orientedOrthogonalPlane_proj h)
    (orientedOrthogonalPlane_deck h)

/-- The orientation class has nonzero powers through the larger of rank and corank. -/
theorem grassmann_orientation_powers_max {r : ℕ+} {n j : ℕ} (hr : r.val < n)
    (hj : j < max r.val (n - r.val)) :
    Height.power (grassmannOrientationClass r n) j ≠ 0 := by
  rcases lt_max_iff.mp hj with hj | hj
  · let s : ℕ+ := ⟨n - r.val, by omega⟩
    have h : (r : ℕ) + s = n := by dsimp [s]; omega
    rw [← grassmannOrientationClass_pull_duality h, ← height_map]
    let e := (grassmannDuality ℝ h).toHomotopyEquiv
    exact pull_ne e (grassmann_orientation_powers s n j (by dsimp [s]; omega))
  · exact grassmann_orientation_powers r n j hj

/-- Complementary real Grassmannians have the same Stiefel–Whitney height. -/
theorem grassmann_orientation_ht_dual {r s : ℕ+} {n : ℕ} (h : (r : ℕ) + s = n) :
    (letI := grassmannOrientationSigns r n; Z2.ht (finiteOrientedGrassmannian r n)) =
      (letI := grassmannOrientationSigns s n; Z2.ht (finiteOrientedGrassmannian s n)) := by
  have le {a b : ℕ+} (hab : (a : ℕ) + b = n) :
      (letI := grassmannOrientationSigns a n; Z2.ht (finiteOrientedGrassmannian a n)) ≤
        (letI := grassmannOrientationSigns b n; Z2.ht (finiteOrientedGrassmannian b n)) := by
    let := grassmannOrientationSigns a n
    let := grassmannOrientationSigns b n
    let ha := grassmann_orientation_principal a n
    let hb := grassmann_orientation_principal b n
    let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian a n) := ⟨ha.continuous_const_smul⟩
    let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian b n) := ⟨hb.continuous_const_smul⟩
    let := ha.isCancelSMul
    let := hb.isCancelSMul
    apply Z2.ht_le_of_equivariantMap
    exact ⟨orientedOrthogonalPlane hab, fun g p => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact orientedOrthogonalPlane_deck hab p⟩
  exact le_antisymm (le h) (le ((Nat.add_comm _ _).trans h))

/-- The first Stiefel–Whitney class on the Grassmannian of hyperplanes in `ℝ^{r+1}`
has height `r`. -/
theorem grassmann_orientation_ht_hyperplanes (r : ℕ+) :
    letI := grassmannOrientationSigns r (r.val + 1)
    Z2.ht (finiteOrientedGrassmannian r (r.val + 1)) = (r.val : WithBot ℕ∞) :=
  (grassmann_orientation_ht_dual (s := 1) rfl).trans (grassmann_orientation_ht_lines r.val)

/-- The orientation class vanishes when the tautological plane fills the ambient space. -/
theorem grassmann_orientation_ht_fullRank (r : ℕ+) :
    letI := grassmannOrientationSigns r r
    Z2.ht (finiteOrientedGrassmannian r r) = 0 := by
  let := grassmannOrientationSigns r r
  let hcover := grassmann_orientation_principal r r
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian r r) := ⟨hcover.continuous_const_smul⟩
  let := hcover.isCancelSMul
  have hi : IndexLE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian r r ≃ₜ _) 0 := by
    simpa only [Nat.choose_self, Nat.sub_self] using grassmann_orientation_indexLE_choose r r le_rfl
  have hu := ((Z2.indexLE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr hi).heightLE
  obtain ⟨V⟩ := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ) (r := r.val) (N := r.val)).mpr le_rfl
  have hn : Nonempty (finiteOrientedGrassmannian r r) :=
    ⟨(hcover.surjective V).choose⟩
  exact le_antisymm (by simpa using Z2.ht_le_iff.mpr hu)
    (by simpa using (Z2.heightGE_zero_iff.mpr hn).le_ht)

end TopComb.Geometry
