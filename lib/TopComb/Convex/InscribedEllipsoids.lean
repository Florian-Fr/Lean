module

public import TopComb.Convex.EllipsoidContactPoints
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The inscribed ellipsoid of largest volume and John's lemma

Every compact set `K` with interior points in an `n`-dimensional Euclidean space contains an
ellipsoid of largest volume, and if `K` is convex, then there is exactly one. **John's lemma** says
that `K` lies in the image of this ellipsoid under the homothety with ratio `n` from its centre. If
`K` is symmetric about the origin, then so is the ellipsoid, and the ratio `√n` is sufficient.

The affine map that takes the ellipsoid to the unit ball reduces the statements to the contact
points of `TopComb.Convex.EllipsoidContactPoints`.

## Main results

* `TopComb.IsMaxInscribedEllipsoid`: ellipsoids of largest volume in a set.
* `TopComb.existsUnique_isMaxInscribedEllipsoid`: existence and uniqueness in a convex body.
* `TopComb.isMaxInscribedEllipsoid_closedBall_iff`: John's characterization by contact points.
* `TopComb.IsMaxInscribedEllipsoid.subset_smul`,
  `TopComb.IsMaxInscribedEllipsoid.subset_sqrt_smul`: John's lemma for the ellipsoid of largest
  volume.
* `TopComb.exists_affineEllipsoid_subset_subset`,
  `TopComb.exists_affineEllipsoid_subset_subset_sqrt`:
  John's lemma as an existence statement, with the ratios `n` and `√n`.
* `TopComb.exists_equiv_closedBall_subset_image`,
  `TopComb.exists_linearEquiv_closedBall_subset_image`: an affine, respectively linear, image of `K`
  lies between the unit ball and the ball of radius `n`, respectively `√n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 13.4.1
* F. John, *Extremum problems with inequalities as subsidiary conditions*, 1948
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K S : Set E}

/-- The set `S` is an ellipsoid in `K` whose volume is largest among all ellipsoids in `K`. -/
structure IsMaxInscribedEllipsoid (K S : Set E) : Prop where
  isEllipsoid : IsEllipsoid S
  subset : S ⊆ K
  volume_le : ∀ S', IsEllipsoid S' → S' ⊆ K → volume S' ≤ volume S

/-- **Existence of an inscribed ellipsoid of largest volume** in a compact set with interior
points. -/
theorem exists_isMaxInscribedEllipsoid (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ S, IsMaxInscribedEllipsoid K S := by
  let Z : Set (E × (E →L[ℝ] E)) := {p | ∀ x ∈ closedBall (0 : E) 1, p.1 + p.2 x ∈ K}
  have hZc : IsClosed Z := by
    have h : Z = ⋂ x ∈ closedBall (0 : E) 1, (fun p : E × (E →L[ℝ] E) ↦ p.1 + p.2 x) ⁻¹' K := by
      ext p
      simp [Z]
    rw [h]
    exact isClosed_biInter fun x _ ↦ hK.isClosed.preimage (by fun_prop)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hZb : Z ⊆ closedBall 0 (max R (2 * R)) := by
    rintro ⟨c, T⟩ hp
    have h1 : ‖c‖ ≤ R := by simpa using hR (hp 0 (by simp))
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le_max h1 (ContinuousLinearMap.opNorm_le_of_unit_norm (by
      linarith [norm_nonneg c]) fun x hx ↦ ?_)
    have h2 : ‖c + T x‖ ≤ R := by simpa using hR (hp x (by simp [hx]))
    calc ‖T x‖ = ‖(c + T x) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have hZ : IsCompact Z :=
    (isCompact_closedBall (0 : E × (E →L[ℝ] E)) _).of_isClosed_subset hZc hZb
  obtain ⟨z, hz⟩ := hi
  obtain ⟨r, hr, hzr⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hzZ : (z, r • ContinuousLinearMap.id ℝ E) ∈ Z := fun x hx ↦ hzr (by
    rw [mem_closedBall_zero_iff] at hx
    simpa [norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le hx)
  obtain ⟨⟨c, T⟩, hT, hmax⟩ := hZ.exists_isMaxOn ⟨_, hzZ⟩
    ((ContinuousLinearMap.continuous_det.comp continuous_snd).abs.continuousOn)
  have hdet : T.det ≠ 0 := by
    have h1 := hmax hzZ
    simp only [Function.comp_apply, mem_ofPred_eq, ContinuousLinearMap.det_smul,
      ContinuousLinearMap.det_id, mul_one] at h1
    exact abs_pos.1 ((abs_pos.2 (pow_ne_zero _ hr.ne')).trans_le h1)
  refine ⟨affineEllipsoid c T, isEllipsoid_affineEllipsoid c hdet,
    affineEllipsoid_subset_iff.2 fun x hx ↦ hT x (mem_closedBall_zero_iff.2 hx), ?_⟩
  rintro _ ⟨c', T', rfl⟩ hsub
  exact volume_affineEllipsoid_le_iff.2 (hmax (show (c', (T' : E →L[ℝ] E)) ∈ Z from fun x hx ↦
    affineEllipsoid_subset_iff.1 hsub x (mem_closedBall_zero_iff.1 hx)))

/-! ### Transfer to the unit ball -/

section Preimage

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem affineEllipsoid_subset_preimage_iff {c d : E} {T : E ≃L[ℝ] E} {S : E →L[ℝ] E} :
    affineEllipsoid d S ⊆ (fun x ↦ c + T x) ⁻¹' K ↔
      affineEllipsoid (c + T d) ((T : E →L[ℝ] E).comp S) ⊆ K := by
  have h := image_affineEllipsoid c (T : E →L[ℝ] E) d S
  rw [← ContinuousLinearEquiv.coe_coe, ← h, image_subset_iff]

theorem convex_preimage_add_map (hK : Convex ℝ K) (c : E) (T : E →L[ℝ] E) :
    Convex ℝ ((fun x ↦ c + T x) ⁻¹' K) :=
  (hK.translate_preimage_right c).linear_preimage (T : E →ₗ[ℝ] E)

theorem isCompact_preimage_add_map (hK : IsCompact K) (c : E) (T : E ≃L[ℝ] E) :
    IsCompact ((fun x ↦ c + T x) ⁻¹' K) :=
  (T.toHomeomorph.trans (Homeomorph.addLeft c)).isCompact_preimage.2 hK

theorem closedBall_subset_preimage_iff {c : E} {T : E →L[ℝ] E} :
    closedBall (0 : E) 1 ⊆ (fun x ↦ c + T x) ⁻¹' K ↔ affineEllipsoid c T ⊆ K := by
  rw [affineEllipsoid, image_subset_iff]

end Preimage

/-- The coordinates in which the inscribed ellipsoid of largest volume is the unit ball. -/
theorem IsMaxInscribedEllipsoid.abs_det_le_one {c : E} {T : E ≃L[ℝ] E}
    (h : IsMaxInscribedEllipsoid K (affineEllipsoid c (T : E →L[ℝ] E))) (d : E) (S : E →L[ℝ] E)
    (hS : affineEllipsoid d S ⊆ (fun x ↦ c + T x) ⁻¹' K) : |S.det| ≤ 1 := by
  rcases eq_or_ne S.det 0 with h0 | h0
  · simp [h0]
  have hT : 0 < |(T : E →L[ℝ] E).det| :=
    abs_pos.2 (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have h1 := h.volume_le _
    (isEllipsoid_affineEllipsoid (c + T d) (T := (T : E →L[ℝ] E).comp S) (by
      rw [ContinuousLinearMap.det_comp]
      exact mul_ne_zero (abs_pos.1 hT) h0))
    (affineEllipsoid_subset_preimage_iff.1 hS)
  rw [volume_affineEllipsoid_le_iff, ContinuousLinearMap.det_comp, abs_mul] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) hT

/-- The contact points of the inscribed ellipsoid of largest volume, in the coordinates in which the
ellipsoid is the unit ball. -/
theorem IsMaxInscribedEllipsoid.exists_isContactDecomposition (hK : Convex ℝ K)
    (hKc : IsCompact K) {c : E} {T : E ≃L[ℝ] E}
    (h : IsMaxInscribedEllipsoid K (affineEllipsoid c (T : E →L[ℝ] E))) :
    ∃ (m : ℕ) (u : Fin m → E) (w : Fin m → ℝ),
      IsContactDecomposition ((fun x ↦ c + T x) ⁻¹' K) u w :=
  TopComb.exists_isContactDecomposition (convex_preimage_add_map hK c T)
    (isCompact_preimage_add_map hKc c T) (closedBall_subset_preimage_iff.2 h.subset)
    h.abs_det_le_one

/-! ### Uniqueness -/

/-- **Uniqueness of the inscribed ellipsoid of largest volume** in a convex body. -/
theorem IsMaxInscribedEllipsoid.eq (hK : Convex ℝ K) (hKc : IsCompact K) {S' : Set E}
    (h : IsMaxInscribedEllipsoid K S) (h' : IsMaxInscribedEllipsoid K S') : S = S' := by
  obtain ⟨c, T, rfl⟩ := h.isEllipsoid
  obtain ⟨d, A, rfl⟩ := h'.isEllipsoid
  obtain ⟨m, u, w, hu⟩ := h.exists_isContactDecomposition hK hKc
  let B : E →L[ℝ] E := (T.symm : E →L[ℝ] E).comp (A : E →L[ℝ] E)
  have hTB : (T : E →L[ℝ] E).comp B = A := by
    ext x
    simp [B]
  have hA : affineEllipsoid (c + T (T.symm (d - c))) ((T : E →L[ℝ] E).comp B) =
      affineEllipsoid d (A : E →L[ℝ] E) := by
    rw [hTB]
    simp
  have hT : 0 < |(T : E →L[ℝ] E).det| :=
    abs_pos.2 (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hdet : 1 ≤ |B.det| := by
    have h1 := h'.volume_le _ h.isEllipsoid h.subset
    rw [volume_affineEllipsoid_le_iff, ← hTB, ContinuousLinearMap.det_comp, abs_mul] at h1
    exact le_of_mul_le_mul_left ((mul_one _).trans_le h1) hT
  have h2 := hu.affineEllipsoid_eq_closedBall (convex_preimage_add_map hK c T)
    (closedBall_subset_preimage_iff.2 h.subset) (c := T.symm (d - c)) (T := B)
    (affineEllipsoid_subset_preimage_iff.2 (by
      have := h'.subset
      rw [← hA] at this
      exact this)) hdet
  have h3 := image_affineEllipsoid c (T : E →L[ℝ] E) (T.symm (d - c)) B
  rw [h2] at h3
  exact h3.trans hA

/-- A convex body contains exactly one ellipsoid of largest volume. See J. Matoušek, *Lectures on
Discrete Geometry*, pp. 325–327. -/
theorem existsUnique_isMaxInscribedEllipsoid (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) : ∃! S, IsMaxInscribedEllipsoid K S := by
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hKc hi
  exact ⟨S, hS, fun S' hS' ↦ hS'.eq hK hKc hS⟩

/-- **John's theorem.** The closed unit ball is the ellipsoid of largest volume in the convex body
`K` if and only if it is contained in `K` and there are contact points `uᵢ` with weights `wᵢ > 0`,
`∑ wᵢ uᵢ = 0` and `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`. See J. Matoušek, *Lectures on Discrete
Geometry*, p. 327. -/
theorem isMaxInscribedEllipsoid_closedBall_iff (hK : Convex ℝ K) (hKc : IsCompact K) :
    IsMaxInscribedEllipsoid K (closedBall 0 1) ↔ closedBall 0 1 ⊆ K ∧
      ∃ (m : ℕ) (u : Fin m → E) (w : Fin m → ℝ), IsContactDecomposition K u w := by
  constructor
  · intro h
    refine ⟨h.subset, ?_⟩
    have h1 : closedBall (0 : E) 1 =
        affineEllipsoid 0 ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) :=
      (affineEllipsoid_id 0).symm
    rw [h1] at h
    simpa using h.exists_isContactDecomposition hK hKc
  · rintro ⟨hB, m, u, w, h⟩
    refine ⟨isEllipsoid_closedBall 0 one_pos, hB, ?_⟩
    rintro _ ⟨c, T, rfl⟩ hsub
    rw [← affineEllipsoid_id, volume_affineEllipsoid_le_iff, ContinuousLinearMap.det_id, abs_one]
    exact h.abs_det_le_one hK hB hsub

/-! ### John's lemma -/

/-- **John's lemma** for the inscribed ellipsoid `c + T(B)` of largest volume: the convex body `K`
lies in `c + n T(B)`. See J. Matoušek, *Lectures on Discrete Geometry*, Theorem 13.4.1. -/
theorem IsMaxInscribedEllipsoid.subset_smul (hK : Convex ℝ K) (hKc : IsCompact K) {c : E}
    {T : E ≃L[ℝ] E} (h : IsMaxInscribedEllipsoid K (affineEllipsoid c (T : E →L[ℝ] E))) :
    K ⊆ affineEllipsoid c ((finrank ℝ E : ℝ) • (T : E →L[ℝ] E)) := by
  obtain ⟨m, u, w, hu⟩ := h.exists_isContactDecomposition hK hKc
  intro y hy
  have h1 := hu.norm_le_finrank (convex_preimage_add_map hK c T)
    (closedBall_subset_preimage_iff.2 h.subset) (x := T.symm (y - c)) (by simpa using hy)
  have h2 : T.symm (y - c) ∈ affineEllipsoid (0 : E)
      ((finrank ℝ E : ℝ) • ContinuousLinearMap.id ℝ E) := by
    rw [affineEllipsoid_smul_id _ (Nat.cast_nonneg _)]
    simpa using h1
  obtain ⟨x, hx, hxy⟩ := mem_affineEllipsoid.1 h2
  refine mem_affineEllipsoid.2 ⟨x, hx, ?_⟩
  have h3 := congrArg T hxy
  simp only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply] at h3
  simp [h3]

/-- An inscribed ellipsoid of largest volume in a convex body that is symmetric about the origin has
its centre at the origin. -/
theorem IsMaxInscribedEllipsoid.center_eq_zero (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) {c : E} {T : E ≃L[ℝ] E}
    (h : IsMaxInscribedEllipsoid K (affineEllipsoid c (T : E →L[ℝ] E))) : c = 0 := by
  let N : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
  have h1 : (fun x ↦ 0 + N x) '' affineEllipsoid c (T : E →L[ℝ] E) =
      affineEllipsoid (-c) (N.comp (T : E →L[ℝ] E)) := by
    rw [image_affineEllipsoid]
    simp [N]
  have h2 : N.comp (T : E →L[ℝ] E) =
      ((T.trans (ContinuousLinearEquiv.neg ℝ) : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext x
    simp [N]
  have h3 : |(N.comp (T : E →L[ℝ] E)).det| = |(T : E →L[ℝ] E).det| := by
    have hN : N = (-1 : ℝ) • ContinuousLinearMap.id ℝ E := by simp [N]
    rw [ContinuousLinearMap.det_comp, abs_mul, hN, ContinuousLinearMap.det_smul,
      ContinuousLinearMap.det_id, abs_mul, abs_pow, abs_neg]
    simp
  have h4 : IsMaxInscribedEllipsoid K (affineEllipsoid (-c) (N.comp (T : E →L[ℝ] E))) := by
    refine ⟨h2 ▸ isEllipsoid_affineEllipsoid_equiv _ _, ?_, fun S' hS' hsub ↦ ?_⟩
    · rw [← h1, image_subset_iff]
      intro x hx
      simpa [N] using hsymm x (h.subset hx)
    · refine (h.volume_le S' hS' hsub).trans_eq ?_
      rw [volume_affineEllipsoid, volume_affineEllipsoid, h3]
  have h5 : c = -c := affineEllipsoid_center_eq (h.eq hK hKc h4)
  have h6 : (2 : ℝ) • c = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h5]
    exact add_neg_cancel c
  exact (smul_eq_zero.1 h6).resolve_left two_ne_zero

/-- **John's lemma for symmetric bodies.** The inscribed ellipsoid of largest volume is `T(B)`, and
the body lies in `√n T(B)`. See J. Matoušek, *Lectures on Discrete Geometry*, Theorem 13.4.1. -/
theorem IsMaxInscribedEllipsoid.subset_sqrt_smul (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) {c : E} {T : E ≃L[ℝ] E}
    (h : IsMaxInscribedEllipsoid K (affineEllipsoid c (T : E →L[ℝ] E))) :
    K ⊆ affineEllipsoid c (√(finrank ℝ E) • (T : E →L[ℝ] E)) := by
  obtain rfl := h.center_eq_zero hK hKc hsymm
  obtain ⟨m, u, w, hu⟩ := h.exists_isContactDecomposition hK hKc
  intro y hy
  have h1 := hu.norm_le_sqrt_finrank (convex_preimage_add_map hK 0 T)
    (fun x hx ↦ by simpa using hsymm _ hx)
    (closedBall_subset_preimage_iff.2 h.subset) (x := T.symm y) (by simpa using hy)
  have h2 : T.symm y ∈ affineEllipsoid (0 : E) (√(finrank ℝ E) • ContinuousLinearMap.id ℝ E) := by
    rw [affineEllipsoid_smul_id _ (Real.sqrt_nonneg _)]
    simpa using h1
  obtain ⟨x, hx, hxy⟩ := mem_affineEllipsoid.1 h2
  refine mem_affineEllipsoid.2 ⟨x, hx, ?_⟩
  have h3 := congrArg T hxy
  simpa using h3

omit [MeasurableSpace E] [BorelSpace E]

/-- **John's lemma.** Every convex body `K` in an `n`-dimensional Euclidean space contains an
ellipsoid `c + T(B)` with `K ⊆ c + n T(B)`. See J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 13.4.1. -/
theorem exists_affineEllipsoid_subset_subset (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) : ∃ (c : E) (T : E ≃L[ℝ] E),
      affineEllipsoid c (T : E →L[ℝ] E) ⊆ K ∧
        K ⊆ affineEllipsoid c ((finrank ℝ E : ℝ) • (T : E →L[ℝ] E)) := by
  borelize E
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hKc hi
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  exact ⟨c, T, hS.subset, hS.subset_smul hK hKc⟩

/-- **John's lemma for symmetric bodies.** Every convex body `K` with `K = -K` in an
`n`-dimensional Euclidean space contains an ellipsoid `T(B)` with `K ⊆ √n T(B)`. See J. Matoušek,
*Lectures on Discrete Geometry*, Theorem 13.4.1. -/
theorem exists_affineEllipsoid_subset_subset_sqrt (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty) : ∃ T : E ≃L[ℝ] E,
      affineEllipsoid 0 (T : E →L[ℝ] E) ⊆ K ∧
        K ⊆ affineEllipsoid 0 (√(finrank ℝ E) • (T : E →L[ℝ] E)) := by
  borelize E
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hKc hi
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  obtain rfl := hS.center_eq_zero hK hKc hsymm
  exact ⟨T, hS.subset, hS.subset_sqrt_smul hK hKc hsymm⟩

omit [FiniteDimensional ℝ E] in
private theorem closedBall_subset_image_subset {c : E} {T : E ≃L[ℝ] E} {r : ℝ} (hr : 0 ≤ r)
    (h1 : affineEllipsoid c (T : E →L[ℝ] E) ⊆ K)
    (h2 : K ⊆ affineEllipsoid c (r • (T : E →L[ℝ] E))) :
    closedBall 0 1 ⊆ (fun x ↦ T.symm (x - c)) '' K ∧
      (fun x ↦ T.symm (x - c)) '' K ⊆ closedBall 0 r := by
  constructor
  · intro x hx
    exact ⟨c + T x, h1 (mem_affineEllipsoid.2 ⟨x, mem_closedBall_zero_iff.1 hx, rfl⟩), by simp⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_affineEllipsoid.1 (h2 hy)
    simpa [norm_smul, abs_of_nonneg hr] using mul_le_of_le_one_right hr hx

/-- Every convex body in an `n`-dimensional Euclidean space has an affine image between the unit
ball and the ball of radius `n`. -/
theorem exists_equiv_closedBall_subset_image (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) : ∃ (c : E) (A : E ≃L[ℝ] E),
      closedBall 0 1 ⊆ (fun x ↦ A (x - c)) '' K ∧
        (fun x ↦ A (x - c)) '' K ⊆ closedBall 0 (finrank ℝ E) := by
  obtain ⟨c, T, h1, h2⟩ := exists_affineEllipsoid_subset_subset hK hKc hi
  exact ⟨c, T.symm, closedBall_subset_image_subset (Nat.cast_nonneg _) h1 h2⟩

/-- Every symmetric convex body in an `n`-dimensional Euclidean space has a linear image between the
unit ball and the ball of radius `√n`. -/
theorem exists_linearEquiv_closedBall_subset_image (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty) : ∃ A : E ≃L[ℝ] E,
      closedBall 0 1 ⊆ A '' K ∧ A '' K ⊆ closedBall 0 √(finrank ℝ E) := by
  obtain ⟨T, h1, h2⟩ := exists_affineEllipsoid_subset_subset_sqrt hK hKc hsymm hi
  refine ⟨T.symm, ?_⟩
  simpa using closedBall_subset_image_subset (Real.sqrt_nonneg _) h1 h2

end TopComb
