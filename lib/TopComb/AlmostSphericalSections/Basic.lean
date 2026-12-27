module

public import TopComb.Convex.EllipsoidSections
public import TopComb.Convex.SymmetricBodies

/-!
# Almost spherical and almost ellipsoidal bodies

A set `K` in a Euclidean space is `t`-almost spherical if it contains a ball of some radius `r > 0`
and is contained in the ball of radius `t r` with the same center. It is `t`-almost ellipsoidal if
the same holds for an ellipsoid and its homothetic copy with the factor `t`. For a symmetric convex
body `K` the center can be taken to be `0`, and the two properties say that the norm of `K` is close
to a multiple of the Euclidean norm, or to a Euclidean norm.

Sections of a set `K` by a linear subspace `L` are written as `((↑) ⁻¹' K : Set L)`.

* `TopComb.IsAlmostSpherical`, `TopComb.IsAlmostEllipsoidal`: the definitions.
* `TopComb.IsSymmetricBody.isAlmostSpherical_iff`,
  `TopComb.IsSymmetricBody.isAlmostEllipsoidal_iff`: the forms with the norm of a symmetric body.
* `TopComb.IsSymmetricBody.isAlmostSpherical_section_iff`: the form for sections, on the unit
  sphere of the subspace.
* `TopComb.IsSymmetricBody.isAlmostEllipsoidal_section_range`: sections given by linear maps.
* `TopComb.IsSymmetricBody.exists_isAlmostSpherical_section`: a `t`-almost ellipsoidal section of
  dimension at least `2 k - 1` contains a `t`-almost spherical section of dimension `k`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

@[expose] public section

open Metric Module

namespace TopComb

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {K : Set E} {s t : ℝ}

/-- A set in a Euclidean space is **`t`-almost spherical** if it contains a ball of some radius
`r > 0` and is contained in the ball of radius `t r` with the same center. -/
def IsAlmostSpherical (t : ℝ) (K : Set E) : Prop :=
  ∃ (c : E) (r : ℝ), 0 < r ∧ closedBall c r ⊆ K ∧ K ⊆ closedBall c (t * r)

/-- A set in a Euclidean space is **`t`-almost ellipsoidal** if it contains an ellipsoid and is
contained in the ellipsoid that is obtained from it by the homothety with the same center and the
factor `t`. -/
def IsAlmostEllipsoidal (t : ℝ) (K : Set E) : Prop :=
  ∃ (c : E) (T : E ≃L[ℝ] E), affineEllipsoid c (T : E →L[ℝ] E) ⊆ K ∧
    K ⊆ AffineMap.homothety c t '' affineEllipsoid c (T : E →L[ℝ] E)

omit [InnerProductSpace ℝ E] in
/-- A `t`-almost spherical set is `s`-almost spherical for `s ≥ t`. -/
theorem IsAlmostSpherical.mono (h : IsAlmostSpherical t K) (hts : t ≤ s) :
    IsAlmostSpherical s K := by
  obtain ⟨c, r, hr, h1, h2⟩ := h
  exact ⟨c, r, hr, h1, h2.trans (closedBall_subset_closedBall (by gcongr))⟩

/-- The homothetic copy of an ellipsoid, in coordinates. -/
private theorem mem_homothety_iff {c : E} {T : E ≃L[ℝ] E} (ht : 0 < t) {y : E} :
    y ∈ AffineMap.homothety c t '' affineEllipsoid c (T : E →L[ℝ] E) ↔ ‖T.symm (y - c)‖ ≤ t := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_affineEllipsoid_equiv] at hx
    rw [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right, map_smul,
      norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hx
  · intro h
    refine ⟨c + t⁻¹ • (y - c), ?_, ?_⟩
    · rw [mem_affineEllipsoid_equiv, add_sub_cancel_left, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 ht).le, inv_mul_le_iff₀ ht, mul_one]
      exact h
    · rw [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left,
        smul_inv_smul₀ ht.ne', sub_add_cancel]

/-- A set is `t`-almost ellipsoidal if and only if some linear image of it is `t`-almost
spherical. -/
theorem isAlmostEllipsoidal_iff_exists_image (ht : 0 < t) :
    IsAlmostEllipsoidal t K ↔ ∃ A : E ≃L[ℝ] E, IsAlmostSpherical t (A '' K) := by
  constructor
  · rintro ⟨c, T, h1, h2⟩
    refine ⟨T.symm, T.symm c, 1, one_pos, fun x hx => ⟨T x, h1 ?_, by simp⟩, ?_⟩
    · rw [mem_affineEllipsoid_equiv, map_sub, T.symm_apply_apply, ← dist_eq_norm]
      exact hx
    · rintro _ ⟨x, hx, rfl⟩
      have h3 := (mem_homothety_iff ht).1 (h2 hx)
      rwa [mem_closedBall, mul_one, dist_eq_norm, ← map_sub]
  · rintro ⟨A, c, r, hr, h1, h2⟩
    have hr' : IsUnit r := hr.ne'.isUnit
    have hS : ∀ y : E, ((ContinuousLinearEquiv.smulLeft hr'.unit).trans A.symm).symm
        (y - A.symm c) = r⁻¹ • (A y - c) := fun y => by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      simp [Units.smul_def, smul_smul, hr.ne']
    refine ⟨A.symm c, (ContinuousLinearEquiv.smulLeft hr'.unit).trans A.symm, fun y hy => ?_,
      fun y hy => ?_⟩
    · rw [mem_affineEllipsoid_equiv, hS, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
        inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm] at hy
      obtain ⟨z, hz, h⟩ := h1 hy
      rwa [← A.injective h]
    · rw [mem_homothety_iff ht, hS, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
        inv_mul_le_iff₀ hr, ← dist_eq_norm, mul_comm]
      exact h2 ⟨y, hy, rfl⟩

/-- A `t`-almost spherical set is `t`-almost ellipsoidal. -/
theorem IsAlmostSpherical.isAlmostEllipsoidal (h : IsAlmostSpherical t K) (ht : 0 < t) :
    IsAlmostEllipsoidal t K :=
  (isAlmostEllipsoidal_iff_exists_image ht).2 ⟨.refl ℝ E, by simpa using h⟩

namespace IsSymmetricBody

/-- The balls in the definition of an almost spherical symmetric body can be centered at `0`. -/
theorem isAlmostSpherical_iff_center (hK : IsSymmetricBody K) :
    IsAlmostSpherical t K ↔ ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ K ∧ K ⊆ closedBall 0 (t * r) := by
  refine ⟨fun ⟨c, r, hr, h1, h2⟩ => ⟨r, hr, fun x hx => ?_, fun x hx => ?_⟩,
    fun ⟨r, hr, h1, h2⟩ => ⟨0, r, hr, h1, h2⟩⟩
  · have h3 : c + x ∈ K := h1 (by simpa [dist_eq_norm] using hx)
    have h4 : -(c - x) ∈ K := hK.neg_mem _ (h1 (by simpa [dist_eq_norm] using hx))
    have h5 := hK.convex h3 h4 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert h5 using 1
    module
  · have h3 := h2 hx
    have h4 := h2 (hK.neg_mem _ hx)
    rw [mem_closedBall, dist_eq_norm] at h3 h4
    rw [mem_closedBall_zero_iff]
    have h5 : (2 : ℝ) • x = (x - c) - (-x - c) := by module
    have h6 := norm_sub_le (x - c) (-x - c)
    rw [← h5, norm_smul, Real.norm_of_nonneg two_pos.le] at h6
    linarith

/-- **Almost spherical bodies and norms.** A symmetric convex body `K` is `t`-almost spherical if
and only if its norm satisfies `a ‖x‖ ≤ ‖x‖_K ≤ t a ‖x‖` for some `a > 0`. -/
theorem isAlmostSpherical_iff (hK : IsSymmetricBody K) (ht : 0 < t) :
    IsAlmostSpherical t K ↔
      ∃ a : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ ≤ gauge K x ∧ gauge K x ≤ t * a * ‖x‖ := by
  rw [hK.isAlmostSpherical_iff_center]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    rw [hK.closedBall_subset_iff hr] at h1
    rw [hK.subset_closedBall_iff (by positivity)] at h2
    refine ⟨(t * r)⁻¹, by positivity, fun x => ⟨?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ (by positivity)]
      exact h2 x
    · rw [mul_inv, mul_inv_cancel_left₀ ht.ne', ← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
      exact h1 x
  · rintro ⟨a, ha, h⟩
    refine ⟨(t * a)⁻¹, by positivity, ?_, ?_⟩
    · rw [hK.closedBall_subset_iff (by positivity)]
      intro x
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (h x).2
    · rw [mul_inv, mul_inv_cancel_left₀ ht.ne', hK.subset_closedBall_iff (by positivity)]
      intro x
      rw [← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]
      exact (h x).1

/-- **Almost ellipsoidal bodies and norms.** A symmetric convex body `K` is `t`-almost ellipsoidal
if and only if its norm satisfies `‖A x‖ ≤ ‖x‖_K ≤ t ‖A x‖` for some invertible linear map `A`. -/
theorem isAlmostEllipsoidal_iff (hK : IsSymmetricBody K) (ht : 0 < t) :
    IsAlmostEllipsoidal t K ↔
      ∃ A : E ≃L[ℝ] E, ∀ x, ‖A x‖ ≤ gauge K x ∧ gauge K x ≤ t * ‖A x‖ := by
  rw [isAlmostEllipsoidal_iff_exists_image ht]
  constructor
  · rintro ⟨A, h⟩
    obtain ⟨a, ha, h⟩ := ((hK.image A).isAlmostSpherical_iff ht).1 h
    refine ⟨A.trans (ContinuousLinearEquiv.smulLeft ha.ne'.isUnit.unit), fun x => ?_⟩
    have h1 : ‖(A.trans (ContinuousLinearEquiv.smulLeft ha.ne'.isUnit.unit)) x‖ = a * ‖A x‖ := by
      simp [Units.smul_def, norm_smul, abs_of_pos ha]
    have h2 := h (A x)
    rwa [gauge_image_apply, mul_assoc, ← h1] at h2
  · rintro ⟨A, h⟩
    refine ⟨A, ((hK.image A).isAlmostSpherical_iff ht).2 ⟨1, one_pos, fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [gauge_image_apply, one_mul, mul_one]
    exact h x

/-- **Almost spherical sections.** The section of a symmetric convex body `K` by a subspace `L` is
`t`-almost spherical if and only if there is `a > 0` with `a ≤ ‖x‖_K ≤ t a` for all unit vectors
`x ∈ L`. -/
theorem isAlmostSpherical_section_iff (hK : IsSymmetricBody K) (ht : 0 < t) (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] :
    IsAlmostSpherical t ((↑) ⁻¹' K : Set L) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ L, ‖x‖ = 1 → a ≤ gauge K x ∧ gauge K x ≤ t * a := by
  rw [(hK.preimage_subtype L).isAlmostSpherical_iff ht]
  refine exists_congr fun a => and_congr_right fun ha => ⟨fun h x hx h1 => ?_, fun h x => ?_⟩
  · have h2 := h ⟨x, hx⟩
    rwa [gauge_preimage_subtype, ← Submodule.norm_coe, h1, mul_one, mul_one] at h2
  · rw [gauge_preimage_subtype, ← Submodule.norm_coe]
    rcases eq_or_ne (x : E) 0 with h0 | h0
    · simp [h0]
    have hx : 0 < ‖(x : E)‖ := norm_pos_iff.2 h0
    have h2 := h (‖(x : E)‖⁻¹ • (x : E)) (L.smul_mem _ x.2) (norm_smul_inv_norm (𝕜 := ℝ) h0)
    rwa [hK.gauge_smul, abs_of_pos (inv_pos.2 hx), ← div_eq_inv_mul, le_div_iff₀ hx,
      div_le_iff₀ hx] at h2

/-- **Sections given by linear maps.** Let `S` be an injective linear map with
`a ‖x‖ ≤ ‖S x‖_K ≤ t a ‖x‖` for all `x`, where `a > 0`. Then the section of `K` by the range of `S`
is `t`-almost ellipsoidal. -/
theorem isAlmostEllipsoidal_section_range [FiniteDimensional ℝ V] (hK : IsSymmetricBody K)
    (ht : 0 < t) {S : V →ₗ[ℝ] E} (hS : Function.Injective S) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * ‖x‖ ≤ gauge K (S x) ∧ gauge K (S x) ≤ t * a * ‖x‖) :
    IsAlmostEllipsoidal t ((↑) ⁻¹' K : Set S.range) := by
  rw [(hK.preimage_subtype _).isAlmostEllipsoidal_iff ht]
  let e : V ≃ₗ[ℝ] S.range := LinearEquiv.ofInjective S hS
  let o : V ≃ₗᵢ[ℝ] S.range := (stdOrthonormalBasis ℝ V).equiv
    (stdOrthonormalBasis ℝ S.range) (finCongr e.finrank_eq)
  refine ⟨((e.symm.trans o.toLinearEquiv).toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.smulLeft ha.ne'.isUnit.unit), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  have h1 : ((e x : S.range) : E) = S x := LinearEquiv.ofInjective_apply _ _
  have h2 := h x
  rw [mul_assoc] at h2
  simpa [gauge_preimage_subtype, h1, Units.smul_def, norm_smul, abs_of_pos ha] using h2

/-- **From ellipsoidal to spherical sections.** If the section of `K` by a subspace `M` of dimension
at least `2 k - 1` is `t`-almost ellipsoidal, then `M` has a subspace `L` of dimension `k` such that
the section of `K` by `L` is `t`-almost spherical. -/
theorem exists_isAlmostSpherical_section (hK : IsSymmetricBody K) (ht : 0 < t) (M : Submodule ℝ E)
    [FiniteDimensional ℝ M] (h : IsAlmostEllipsoidal t ((↑) ⁻¹' K : Set M)) {k : ℕ}
    (hk : 2 * k ≤ finrank ℝ M + 1) :
    ∃ L ≤ M, finrank ℝ L = k ∧ IsAlmostSpherical t ((↑) ⁻¹' K : Set L) := by
  obtain ⟨A, hA⟩ := ((hK.preimage_subtype M).isAlmostEllipsoidal_iff ht).1 h
  obtain ⟨L, hLM, hL, r, hr, h1⟩ := exists_submodule_le_norm_map_eq M (A : M →L[ℝ] M) hk
  have : FiniteDimensional ℝ L := Submodule.finiteDimensional_of_le hLM
  refine ⟨L, hLM, hL, (hK.isAlmostSpherical_section_iff ht L).2 ?_⟩
  by_cases h0 : ∃ x ∈ L, ‖x‖ = 1
  · obtain ⟨x, hx, hx1⟩ := h0
    refine ⟨r, hr.lt_of_ne fun h2 => ?_, fun y hy hy1 => ?_⟩
    · have h3 := h1 x hx
      rw [← h2, zero_mul, norm_eq_zero] at h3
      have h4 : (⟨x, hLM hx⟩ : M) = 0 := A.injective (h3.trans (map_zero A).symm)
      have h5 : x = 0 := congrArg Subtype.val h4
      rw [h5, norm_zero] at hx1
      exact zero_ne_one hx1
    · have h3 := h1 y hy
      have h4 := hA ⟨y, hLM hy⟩
      rw [gauge_preimage_subtype] at h4
      rw [hy1, mul_one] at h3
      rw [ContinuousLinearEquiv.coe_coe] at h3
      rwa [h3] at h4
  · push Not at h0
    exact ⟨1, one_pos, fun x hx hx1 => absurd hx1 (h0 x hx)⟩

end IsSymmetricBody

end TopComb
