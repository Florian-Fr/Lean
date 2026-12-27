module

public import TopComb.Convex.InscribedEllipsoids
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The enclosing ellipsoid of smallest volume

A bounded set `X` in a finite-dimensional Euclidean space that is not contained in a hyperplane has
exactly one enclosing ellipsoid of smallest volume, its Löwner ellipsoid.

An ellipsoid that contains `X` is given by an inequality `‖A x + d‖ ≤ 1`. The pairs `(d, A)` with
`‖A x + d‖ ≤ 1` for all `x ∈ X` form a compact set, and `|det A|` has a maximum on it. For the
uniqueness let the unit ball and the ellipsoid `‖A x + d‖ ≤ 1` both be of smallest volume, where `A`
is diagonal with the entries `μᵢ > 0`. The ellipsoid `‖(x + A x + d) / 2‖ ≤ 1` contains `X`, too,
and its volume is smaller by the factor `∏ 2 / (1 + μᵢ) ≤ ∏ μᵢ^(-1/2) = 1`, with equality only for
`A = 1`. Finally, the intersection of two different unit balls lies in a smaller ball.

## Main results

* `TopComb.IsMinEnclosingEllipsoid`: ellipsoids of smallest volume that contain a set.
* `TopComb.exists_isMinEnclosingEllipsoid`: existence.
* `TopComb.IsMinEnclosingEllipsoid.eq`, `TopComb.existsUnique_isMinEnclosingEllipsoid`: uniqueness.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.4, Exercise 13.4.3
-/

public section

open Module Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X S : Set E}

/-- The set `S` is an ellipsoid that contains `X`, and its volume is smallest among all ellipsoids
that contain `X`. -/
structure IsMinEnclosingEllipsoid (X S : Set E) : Prop where
  isEllipsoid : IsEllipsoid S
  subset : X ⊆ S
  le_volume : ∀ S', IsEllipsoid S' → X ⊆ S' → volume S ≤ volume S'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_det_symm (T : E ≃L[ℝ] E) :
    0 < |(T : E →L[ℝ] E).det| ∧ |(T.symm : E →L[ℝ] E).det| = |(T : E →L[ℝ] E).det|⁻¹ := by
  have h : (T : E →L[ℝ] E).det * (T.symm : E →L[ℝ] E).det = 1 := by
    rw [← ContinuousLinearMap.det_comp, T.coe_comp_coe_symm, ContinuousLinearMap.det_id]
  have h1 : |(T : E →L[ℝ] E).det| * |(T.symm : E →L[ℝ] E).det| = 1 := by
    rw [← abs_mul, h, abs_one]
  exact ⟨abs_pos.2 (left_ne_zero_of_mul_eq_one h), eq_inv_of_mul_eq_one_right h1⟩

/-- **Existence of an enclosing ellipsoid of smallest volume** for a bounded set that is not
contained in a hyperplane. -/
theorem exists_isMinEnclosingEllipsoid (hX : Bornology.IsBounded X)
    (hspan : affineSpan ℝ X = ⊤) : ∃ S, IsMinEnclosingEllipsoid X S := by
  obtain ⟨z, hz⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨r, hr, hzr⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  let Z : Set (E × (E →L[ℝ] E)) := {p | ∀ x ∈ X, ‖p.2 x + p.1‖ ≤ 1}
  have hZc : IsClosed Z := by
    have h : Z = ⋂ x ∈ X, {p : E × (E →L[ℝ] E) | ‖p.2 x + p.1‖ ≤ 1} := by
      ext p
      simp [Z]
    rw [h]
    exact isClosed_biInter fun x _ ↦ isClosed_le (by fun_prop) continuous_const
  have hconv {d : E} {A : E →L[ℝ] E} (hp : (d, A) ∈ Z) {y : E} (hy : y ∈ convexHull ℝ X) :
      ‖A y + d‖ ≤ 1 := by
    have h1 : Convex ℝ ((fun x ↦ A x + d) ⁻¹' closedBall 0 1) :=
      ((convex_closedBall (0 : E) 1).translate_preimage_left d).linear_preimage (A : E →ₗ[ℝ] E)
    have h2 : X ⊆ (fun x ↦ A x + d) ⁻¹' closedBall 0 1 := fun x hx ↦
      mem_closedBall_zero_iff.2 (hp x hx)
    exact mem_closedBall_zero_iff.1 (convexHull_min h2 h1 hy)
  have hZb : Z ⊆ closedBall 0 (max (1 + 2 / r * ‖z‖) (2 / r)) := by
    rintro ⟨d, A⟩ hp
    have hA : ‖A‖ ≤ 2 / r := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
      have h1 := hconv hp (hzr (show z + r • v ∈ closedBall z r by
        simp [norm_smul, hv, abs_of_pos hr]))
      have h2 := hconv hp (hzr (mem_closedBall_self hr.le))
      rw [le_div_iff₀' hr]
      calc r * ‖A v‖ = ‖(A (z + r • v) + d) - (A z + d)‖ := by
            rw [map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hr.le]
        _ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le_max ?_ hA
    calc ‖d‖ = ‖(A z + d) - A z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖A z + d‖ + ‖A z‖ := norm_sub_le _ _
      _ ≤ 1 + 2 / r * ‖z‖ :=
        add_le_add (hconv hp (hzr (mem_closedBall_self hr.le))) (A.le_of_opNorm_le hA z)
  have hZ : IsCompact Z :=
    (isCompact_closedBall (0 : E × (E →L[ℝ] E)) _).of_isClosed_subset hZc hZb
  obtain ⟨R, hR0, hR⟩ := hX.exists_pos_norm_le
  have hRZ : ((0 : E), R⁻¹ • ContinuousLinearMap.id ℝ E) ∈ Z := fun x hx ↦ by
    simpa [norm_smul, abs_of_pos hR0] using (inv_mul_le_one₀ hR0).2 (hR x hx)
  obtain ⟨⟨d, A⟩, hA, hmax⟩ := hZ.exists_isMaxOn ⟨_, hRZ⟩
    ((ContinuousLinearMap.continuous_det.comp continuous_snd).abs.continuousOn)
  have hdet : A.det ≠ 0 := by
    have h1 := hmax hRZ
    simp only [Function.comp_apply, mem_ofPred_eq, ContinuousLinearMap.det_smul,
      ContinuousLinearMap.det_id, mul_one] at h1
    exact abs_pos.1 ((abs_pos.2 (pow_ne_zero _ (inv_ne_zero hR0.ne'))).trans_le h1)
  let T : E ≃L[ℝ] E := A.toContinuousLinearEquivOfDetNeZero hdet
  have hT (x : E) : T x = A x := rfl
  have hTA : (T : E →L[ℝ] E) = A := rfl
  refine ⟨affineEllipsoid (T.symm (-d)) (T.symm : E →L[ℝ] E), isEllipsoid_affineEllipsoid_equiv _ _,
    fun x hx ↦ mem_affineEllipsoid_equiv.2 ?_, ?_⟩
  · rw [ContinuousLinearEquiv.symm_symm, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      sub_neg_eq_add, hT]
    exact hA x hx
  · rintro _ ⟨c, B, rfl⟩ hsub
    have hB : (-B.symm c, (B.symm : E →L[ℝ] E)) ∈ Z := fun x hx ↦ by
      have := mem_affineEllipsoid_equiv.1 (hsub hx)
      rwa [map_sub, sub_eq_add_neg] at this
    have h1 : |(B.symm : E →L[ℝ] E).det| ≤ |A.det| := hmax hB
    rw [volume_affineEllipsoid_le_iff, (abs_det_symm T).2, hTA]
    rw [(abs_det_symm B).2] at h1
    exact (inv_le_comm₀ (abs_pos.2 hdet) (abs_det_symm B).1).2 h1

/-! ### Uniqueness -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the unit ball is an enclosing ellipsoid of smallest volume, then it is the only one. -/
private theorem eq_closedBall_of_forall_one_le (hX : X ⊆ closedBall 0 1)
    (hmin : ∀ (c : E) (T : E →L[ℝ] E), T.det ≠ 0 → X ⊆ affineEllipsoid c T → 1 ≤ |T.det|)
    {d : E} {B : E →L[ℝ] E} (hB : |B.det| = 1) (hXB : X ⊆ affineEllipsoid d B) :
    affineEllipsoid d B = closedBall 0 1 := by
  obtain ⟨b, a, ha0, -, hBa, hprod⟩ := exists_affineEllipsoid_eq_diagonalMap d B
  rw [hB] at hprod
  have ha (i) : 0 < a i := (ha0 i).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (hprod ▸ one_ne_zero) i (Finset.mem_univ i))
  rw [hBa] at hXB ⊢
  -- The mean of the two inequalities `‖x‖ ≤ 1` and `‖D⁻¹ (x - d)‖ ≤ 1`.
  let ν : Fin (finrank ℝ E) → ℝ := fun i ↦ 2 * a i / (1 + a i)
  have hν (i) : 0 < ν i := by have := ha i; positivity
  let e : E := diagonalMap b ν ((1 / 2 : ℝ) • diagonalMap b (fun i ↦ (a i)⁻¹) d)
  have hinv {f : Fin (finrank ℝ E) → ℝ} (hf : ∀ i, 0 < f i) (x : E) :
      diagonalMap b (fun i ↦ (f i)⁻¹) (diagonalMap b f x) = x := by
    rw [← ContinuousLinearMap.comp_apply, diagonalMap_comp]
    simp [(hf _).ne', diagonalMap_one]
  have hmean : X ⊆ affineEllipsoid e (diagonalMap b ν) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_affineEllipsoid.1 (hXB hx)
    have hx1 := mem_closedBall_zero_iff.1 (hX hx)
    refine mem_affineEllipsoid.2 ⟨(1 / 2 : ℝ) • (x + y), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le x y]
    · have h1 : y = diagonalMap b (fun i ↦ (a i)⁻¹) x - diagonalMap b (fun i ↦ (a i)⁻¹) d := by
        rw [← hxy, map_add, hinv ha, add_sub_cancel_left]
      have h2 : diagonalMap b ν ((1 / 2 : ℝ) • (x + diagonalMap b (fun i ↦ (a i)⁻¹) x)) = x := by
        refine InnerProductSpace.ext_inner_left_basis b.toBasis fun i ↦ ?_
        have := (ha i).ne'
        have h3 : 1 + a i ≠ 0 := by have := ha i; positivity
        simp only [OrthonormalBasis.coe_toBasis, inner_diagonalMap, inner_add_right,
          real_inner_smul_right, ν]
        field_simp
        ring
      simp only [e]
      rw [← map_add, ← smul_add, h1]
      conv_rhs => rw [← h2]
      congr 2
      abel
  have hνdet : 1 ≤ ∏ i, ν i := by
    have h1 := hmin e (diagonalMap b ν) (by
      rw [det_diagonalMap]
      exact (Finset.prod_pos fun i _ ↦ hν i).ne') hmean
    rwa [det_diagonalMap, abs_of_pos (Finset.prod_pos fun i _ ↦ hν i)] at h1
  have hle (i) : ν i ^ 2 / a i ≤ 1 := by
    have := ha i
    rw [div_le_one this, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - a i)]
  have hprod1 : ∏ i, ν i ^ 2 / a i = (∏ i, ν i) ^ 2 := by
    rw [Finset.prod_div_distrib, hprod, div_one, Finset.prod_pow]
  have ha1 : a = fun _ ↦ 1 := by
    funext i
    by_contra hne
    have h1 : ν i ^ 2 / a i < 1 := by
      have := ha i
      have h2 : 0 < (1 - a i) ^ 2 := by
        have : 1 - a i ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        positivity
      rw [div_lt_one this, div_pow, div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 : ∏ j, ν j ^ 2 / a j < ∏ _j : Fin (finrank ℝ E), (1 : ℝ) :=
      Finset.prod_lt_prod₀ (fun j _ ↦ div_pos (pow_pos (hν j) 2) (ha j)) (fun j _ ↦ hle j)
        ⟨i, Finset.mem_univ i, h1⟩
    rw [hprod1, Finset.prod_const_one] at h2
    nlinarith
  rw [ha1, diagonalMap_one, affineEllipsoid_id] at hXB ⊢
  -- The intersection of two different unit balls lies in a smaller ball.
  by_contra hne
  have hd : d ≠ 0 := fun h ↦ hne (by rw [h])
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have : Nontrivial E := ⟨d, 0, hd⟩
  set ρ := max (√(1 - ‖d‖ ^ 2 / 4)) (1 / 2)
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hball : X ⊆ affineEllipsoid ((1 / 2 : ℝ) • d) (ρ • ContinuousLinearMap.id ℝ E) := by
    intro x hx
    rw [affineEllipsoid_smul_id _ hρ0.le, mem_closedBall_iff_norm]
    refine le_max_of_le_left (Real.le_sqrt_of_sq_le ?_)
    have h1 := mem_closedBall_zero_iff.1 (hX hx)
    have h2 := mem_closedBall_iff_norm.1 (hXB hx)
    have h3 := parallelogram_law_with_norm ℝ x (x - d)
    have h4 : x + (x - d) = (2 : ℝ) • (x - (1 / 2 : ℝ) • d) := by module
    rw [h4, sub_sub_cancel, norm_smul, Real.norm_of_nonneg zero_le_two] at h3
    nlinarith [norm_nonneg x, norm_nonneg (x - d)]
  have h1 := hmin _ _ (by
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one]
    exact (pow_pos hρ0 _).ne') hball
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_pos (pow_pos hρ0 _)] at h1
  exact (pow_lt_one₀ hρ0.le hρ1 finrank_pos.ne').not_ge h1

/-- **Uniqueness of the enclosing ellipsoid of smallest volume.** -/
theorem IsMinEnclosingEllipsoid.eq {S' : Set E} (h : IsMinEnclosingEllipsoid X S)
    (h' : IsMinEnclosingEllipsoid X S') : S = S' := by
  obtain ⟨c, T, rfl⟩ := h.isEllipsoid
  obtain ⟨d, A, rfl⟩ := h'.isEllipsoid
  have hT := (abs_det_symm T).1
  let f : E → E := fun x ↦ c + T x
  have hf : Function.Surjective f := fun y ↦ ⟨T.symm (y - c), by simp [f]⟩
  have himg (e : E) (B : E →L[ℝ] E) :
      f '' affineEllipsoid e B = affineEllipsoid (c + T e) ((T : E →L[ℝ] E).comp B) :=
    image_affineEllipsoid c (T : E →L[ℝ] E) e B
  have hsub {e : E} {B : E →L[ℝ] E} (hB : f ⁻¹' X ⊆ affineEllipsoid e B) :
      X ⊆ affineEllipsoid (c + T e) ((T : E →L[ℝ] E).comp B) := by
    rw [← himg, ← image_preimage_eq X hf]
    exact image_mono hB
  let B : E →L[ℝ] E := (T.symm : E →L[ℝ] E).comp (A : E →L[ℝ] E)
  have hA : f '' affineEllipsoid (T.symm (d - c)) B = affineEllipsoid d (A : E →L[ℝ] E) := by
    have hTB : (T : E →L[ℝ] E).comp B = A := by
      ext x
      simp [B]
    rw [himg, hTB]
    simp
  have hfi : Function.Injective f := fun x y hxy ↦ T.injective (add_left_cancel hxy)
  have hball : f '' closedBall 0 1 = affineEllipsoid c (T : E →L[ℝ] E) := rfl
  have hdet : |B.det| = 1 := by
    have h1 : |(T : E →L[ℝ] E).det| = |(A : E →L[ℝ] E).det| :=
      le_antisymm (volume_affineEllipsoid_le_iff.1 (h.le_volume _ h'.isEllipsoid h'.subset))
        (volume_affineEllipsoid_le_iff.1 (h'.le_volume _ h.isEllipsoid h.subset))
    rw [ContinuousLinearMap.det_comp, abs_mul, (abs_det_symm T).2, ← h1, inv_mul_cancel₀ hT.ne']
  have key := eq_closedBall_of_forall_one_le (X := f ⁻¹' X)
    (by
      rw [← hfi.preimage_image (closedBall 0 1), hball]
      exact preimage_mono h.subset)
    (fun e C hC hXC ↦ by
      have h1 := h.le_volume _ (isEllipsoid_affineEllipsoid (c + T e)
        (T := (T : E →L[ℝ] E).comp C) (by
          rw [ContinuousLinearMap.det_comp]
          exact mul_ne_zero (abs_pos.1 hT) hC)) (hsub hXC)
      rw [volume_affineEllipsoid_le_iff, ContinuousLinearMap.det_comp, abs_mul] at h1
      exact le_of_mul_le_mul_left ((mul_one _).trans_le h1) hT)
    hdet (d := T.symm (d - c)) (by
      rw [← hfi.preimage_image (affineEllipsoid _ _), hA]
      exact preimage_mono h'.subset)
  rw [← hA, key, hball]

/-- A bounded set that is not contained in a hyperplane has exactly one enclosing ellipsoid of
smallest volume. See J. Matoušek, *Lectures on Discrete Geometry*, p. 327 and Exercise 13.4.3. -/
theorem existsUnique_isMinEnclosingEllipsoid (hX : Bornology.IsBounded X)
    (hspan : affineSpan ℝ X = ⊤) : ∃! S, IsMinEnclosingEllipsoid X S := by
  obtain ⟨S, hS⟩ := exists_isMinEnclosingEllipsoid hX hspan
  exact ⟨S, hS, fun S' hS' ↦ hS'.eq hS⟩

end TopComb
