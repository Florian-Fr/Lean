module

public import TauCeti.Analysis.Normed.Module.BanachMazur
public import TopComb.AlmostSphericalSections.Basic

/-!
# The Banach–Mazur distance of symmetric convex bodies

The Banach–Mazur distance of two symmetric convex bodies `K₁`, `K₂` of the same dimension is the
smallest number `t > 0` for which there is an invertible linear map `T` with
`T(K₁) ⊆ K₂ ⊆ t T(K₁)`. It is equal to the Banach–Mazur distance of the two normed spaces with the
unit balls `K₁` and `K₂`. Its logarithm is a metric on the classes of linearly equivalent bodies.
By John's lemma the distance of an `n`-dimensional body from the ball is at most `√n`, hence the
distance of two `n`-dimensional bodies is at most `n`. A body is `t`-almost ellipsoidal if and only
if its distance from the ball is at most `t`.

* `TopComb.IsSymmetricBody.NormedSpaceOf`: the space with the norm of a symmetric body.
* `TopComb.bodyDist`: the Banach–Mazur distance of two sets.
* `TopComb.IsSymmetricBody.bodyDist_eq_banachMazurDist`, `TopComb.IsSymmetricBody.bodyDist_le_iff`:
  the comparison with the distance of normed spaces, and the minimum.
* `TopComb.IsSymmetricBody.one_le_bodyDist`, `TopComb.IsSymmetricBody.bodyDist_eq_one_iff`,
  `TopComb.IsSymmetricBody.bodyDist_comm`, `TopComb.IsSymmetricBody.bodyDist_triangle`: the
  properties of a multiplicative metric.
* `TopComb.IsSymmetricBody.bodyDist_closedBall_le`, `TopComb.IsSymmetricBody.bodyDist_le_finrank`:
  the bounds `√n` and `n`.
* `TopComb.IsSymmetricBody.isAlmostEllipsoidal_iff_bodyDist_le`: almost ellipsoidal bodies.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

@[expose] public section

open Metric Module TauCeti

open scoped Pointwise

namespace TopComb

section Definition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **Banach–Mazur distance** of two sets, usually symmetric convex bodies: the infimum of the
numbers `t > 0` such that `T(K₁) ⊆ K₂ ⊆ t T(K₁)` for an invertible linear map `T`. -/
noncomputable def bodyDist (K₁ : Set E) (K₂ : Set F) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ T : E ≃L[ℝ] F, T '' K₁ ⊆ K₂ ∧ K₂ ⊆ t • (T '' K₁)}

end Definition

namespace IsSymmetricBody

section NormedSpaceOf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The vector space `E` with the norm whose unit ball is the symmetric convex body `K`. -/
@[nolint unusedArguments]
def NormedSpaceOf (_ : IsSymmetricBody K) : Type _ := E

variable (hK : IsSymmetricBody K)

noncomputable instance : AddCommGroup hK.NormedSpaceOf := inferInstanceAs (AddCommGroup E)

noncomputable instance : Module ℝ hK.NormedSpaceOf := inferInstanceAs (Module ℝ E)

/-- The identity from `E` to the space with the norm of `K`. -/
def toNormedSpaceOf : E ≃ₗ[ℝ] hK.NormedSpaceOf := LinearEquiv.refl ℝ E

noncomputable instance : Norm hK.NormedSpaceOf := ⟨fun x => gauge K (hK.toNormedSpaceOf.symm x)⟩

/-- The norm of the space `hK.NormedSpaceOf` is the gauge of `K`. -/
theorem norm_toNormedSpaceOf (x : E) : ‖hK.toNormedSpaceOf x‖ = gauge K x := rfl

/-- The gauge of a symmetric convex body has the properties of a norm. -/
theorem normedSpaceOf_core : NormedSpace.Core ℝ hK.NormedSpaceOf where
  norm_nonneg _ := gauge_nonneg _
  norm_smul c x := by
    change gauge K (c • hK.toNormedSpaceOf.symm x) = _
    rw [hK.gauge_smul]
    rfl
  norm_triangle x y := hK.gauge_add_le _ _
  norm_eq_zero_iff _ := hK.gauge_eq_zero_iff

noncomputable instance : NormedAddCommGroup hK.NormedSpaceOf :=
  NormedAddCommGroup.ofCore hK.normedSpaceOf_core

noncomputable instance : NormedSpace ℝ hK.NormedSpaceOf := NormedSpace.ofCore hK.normedSpaceOf_core

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ hK.NormedSpaceOf :=
  hK.toNormedSpaceOf.finiteDimensional

end NormedSpaceOf

section Distance

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {K₁ : Set E} {K₂ : Set F}
  {K₃ : Set G} {t : ℝ}

/-- One symmetric body contains the image of another if the norms are comparable. -/
theorem image_subset_iff_gauge_le (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (T : E ≃L[ℝ] F) : T '' K₁ ⊆ K₂ ↔ ∀ x, gauge K₂ (T x) ≤ gauge K₁ x := by
  constructor
  · intro h x
    rw [← gauge_image_apply K₁ T x]
    exact gauge_mono (h₁.image T).absorbent h _
  · rintro h _ ⟨x, hx, rfl⟩
    exact h₂.mem_iff_gauge_le_one.2 ((h x).trans (h₁.mem_iff_gauge_le_one.1 hx))

/-- A symmetric body is contained in a multiple of the image of another if the norms are
comparable. -/
theorem subset_smul_image_iff_gauge_le (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (T : E ≃L[ℝ] F) (ht : 0 < t) :
    K₂ ⊆ t • (T '' K₁) ↔ ∀ x, gauge K₁ x ≤ t * gauge K₂ (T x) := by
  constructor
  · intro h x
    obtain ⟨z, hz, hzx⟩ := h₂.exists_mem_smul_eq (T x)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := Set.mem_smul_set.1 (h hz)
    have h3 : x = (gauge K₂ (T x) * t) • w := T.injective (by
      rw [map_smul, mul_smul, hwz, hzx])
    have h4 : 0 ≤ gauge K₂ (T x) * t := mul_nonneg (gauge_nonneg _) ht.le
    calc gauge K₁ x = gauge K₂ (T x) * t * gauge K₁ w := by
          conv_lhs => rw [h3]
          rw [h₁.gauge_smul, abs_of_nonneg h4]
      _ ≤ gauge K₂ (T x) * t := mul_le_of_le_one_right h4 (h₁.mem_iff_gauge_le_one.1 hw)
      _ = t * gauge K₂ (T x) := mul_comm _ _
  · intro h y hy
    refine Set.mem_smul_set.2 ⟨T (t⁻¹ • T.symm y), ⟨_, h₁.mem_iff_gauge_le_one.2 ?_, rfl⟩, ?_⟩
    · have h3 := h (T.symm y)
      rw [T.apply_symm_apply] at h3
      rw [h₁.gauge_smul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]
      exact h3.trans (mul_le_mul_of_nonneg_left (h₂.mem_iff_gauge_le_one.1 hy) ht.le)
    · rw [map_smul, T.apply_symm_apply, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

private theorem nonempty_equiv (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (hEF : finrank ℝ E = finrank ℝ F) :
    Nonempty (h₁.NormedSpaceOf ≃L[ℝ] h₂.NormedSpaceOf) :=
  ⟨((h₁.toNormedSpaceOf.symm.trans (LinearEquiv.ofFinrankEq E F hEF)).trans
    h₂.toNormedSpaceOf).toContinuousLinearEquiv⟩

omit [FiniteDimensional ℝ E] in
private theorem nontrivial_space [Nontrivial E] (h₁ : IsSymmetricBody K₁) :
    Nontrivial h₁.NormedSpaceOf :=
  h₁.toNormedSpaceOf.symm.toEquiv.nontrivial

/-- **The smallest factor.** The Banach–Mazur distance of the normed spaces with the unit balls `K₁`
and `K₂` is at most `t` if and only if `T(K₁) ⊆ K₂ ⊆ t T(K₁)` for an invertible linear map `T`. -/
theorem exists_image_subset_iff [Nontrivial E] (h₁ : IsSymmetricBody K₁)
    (h₂ : IsSymmetricBody K₂) (hEF : finrank ℝ E = finrank ℝ F) (ht : 0 < t) :
    (∃ T : E ≃L[ℝ] F, T '' K₁ ⊆ K₂ ∧ K₂ ⊆ t • (T '' K₁)) ↔
      banachMazurDist ℝ h₁.NormedSpaceOf h₂.NormedSpaceOf ≤ t := by
  constructor
  · rintro ⟨T, hT1, hT2⟩
    rw [h₁.image_subset_iff_gauge_le h₂] at hT1
    rw [h₁.subset_smul_image_iff_gauge_le h₂ T ht] at hT2
    let S : h₁.NormedSpaceOf ≃L[ℝ] h₂.NormedSpaceOf :=
      ((h₁.toNormedSpaceOf.symm.trans T.toLinearEquiv).trans
        h₂.toNormedSpaceOf).toContinuousLinearEquiv
    refine (banachMazurDist_le S).trans ?_
    rw [← one_mul t]
    refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ ht.le fun y => ?_) (norm_nonneg _) zero_le_one
    · rw [one_mul]
      exact hT1 (h₁.toNormedSpaceOf.symm x)
    · obtain ⟨x, rfl⟩ := S.surjective y
      rw [ContinuousLinearEquiv.coe_coe, S.symm_apply_apply]
      exact hT2 (h₁.toNormedSpaceOf.symm x)
  · intro h
    have := h₁.nontrivial_space
    obtain ⟨S, hS⟩ := exists_norm_mul_norm_symm_eq_banachMazurDist (nonempty_equiv h₁ h₂ hEF)
    set c := ‖(S : h₁.NormedSpaceOf →L[ℝ] h₂.NormedSpaceOf)‖ with hc
    have hc0 : 0 < c := S.norm_pos
    have hc0' : c⁻¹ ≠ 0 := (inv_pos.2 hc0).ne'
    let T : E ≃L[ℝ] F := (((h₁.toNormedSpaceOf.trans S.toLinearEquiv).trans
      h₂.toNormedSpaceOf.symm).trans (LinearEquiv.smulOfNeZero ℝ F c⁻¹
        hc0')).toContinuousLinearEquiv
    have hT : ∀ x, gauge K₂ (T x) = c⁻¹ * ‖S (h₁.toNormedSpaceOf x)‖ := fun x => by
      change gauge K₂ (c⁻¹ • h₂.toNormedSpaceOf.symm (S (h₁.toNormedSpaceOf x))) = _
      rw [h₂.gauge_smul, abs_of_pos (inv_pos.2 hc0)]
      rfl
    refine ⟨T, (h₁.image_subset_iff_gauge_le h₂ T).2 fun x => ?_,
      (h₁.subset_smul_image_iff_gauge_le h₂ T ht).2 fun x => ?_⟩
    · rw [hT, inv_mul_le_iff₀ hc0]
      exact (S : h₁.NormedSpaceOf →L[ℝ] h₂.NormedSpaceOf).le_opNorm (h₁.toNormedSpaceOf x)
    · have h3 := (S.symm : h₂.NormedSpaceOf →L[ℝ] h₁.NormedSpaceOf).le_opNorm
        (S (h₁.toNormedSpaceOf x))
      rw [ContinuousLinearEquiv.coe_coe, S.symm_apply_apply] at h3
      rw [hT, ← mul_assoc]
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← div_eq_mul_inv, le_div_iff₀ hc0, mul_comm, hS]
      exact h

/-- **Bodies and normed spaces.** The Banach–Mazur distance of two symmetric convex bodies of the
same positive dimension is the distance of the normed spaces that have these bodies as unit
balls. -/
theorem bodyDist_eq_banachMazurDist [Nontrivial E] (h₁ : IsSymmetricBody K₁)
    (h₂ : IsSymmetricBody K₂) (hEF : finrank ℝ E = finrank ℝ F) :
    bodyDist K₁ K₂ = banachMazurDist ℝ h₁.NormedSpaceOf h₂.NormedSpaceOf := by
  have := h₁.nontrivial_space
  have h1 : 1 ≤ banachMazurDist ℝ h₁.NormedSpaceOf h₂.NormedSpaceOf :=
    one_le_banachMazurDist (nonempty_equiv h₁ h₂ hEF)
  have h2 : {t : ℝ | 0 < t ∧ ∃ T : E ≃L[ℝ] F, T '' K₁ ⊆ K₂ ∧ K₂ ⊆ t • (T '' K₁)} =
      Set.Ici (banachMazurDist ℝ h₁.NormedSpaceOf h₂.NormedSpaceOf) := by
    ext t
    refine ⟨fun ⟨ht, h⟩ => (h₁.exists_image_subset_iff h₂ hEF ht).1 h, fun h => ?_⟩
    have ht : 0 < t := by linarith [Set.mem_Ici.1 h]
    exact ⟨ht, (h₁.exists_image_subset_iff h₂ hEF ht).2 h⟩
  rw [bodyDist, h2, csInf_Ici]

/-- **The infimum is attained.** The Banach–Mazur distance of two symmetric convex bodies of the
same positive dimension is at most `t > 0` if and only if `T(K₁) ⊆ K₂ ⊆ t T(K₁)` for an invertible
linear map `T`. -/
theorem bodyDist_le_iff [Nontrivial E] (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (hEF : finrank ℝ E = finrank ℝ F) (ht : 0 < t) :
    bodyDist K₁ K₂ ≤ t ↔ ∃ T : E ≃L[ℝ] F, T '' K₁ ⊆ K₂ ∧ K₂ ⊆ t • (T '' K₁) := by
  rw [h₁.bodyDist_eq_banachMazurDist h₂ hEF, h₁.exists_image_subset_iff h₂ hEF ht]

/-- The Banach–Mazur distance of symmetric convex bodies is at least `1`. -/
theorem one_le_bodyDist [Nontrivial E] (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (hEF : finrank ℝ E = finrank ℝ F) : 1 ≤ bodyDist K₁ K₂ := by
  have := h₁.nontrivial_space
  rw [h₁.bodyDist_eq_banachMazurDist h₂ hEF]
  exact one_le_banachMazurDist (nonempty_equiv h₁ h₂ hEF)

/-- The Banach–Mazur distance of two symmetric convex bodies is `1` if and only if an invertible
linear map carries one body to the other. -/
theorem bodyDist_eq_one_iff [Nontrivial E] (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (hEF : finrank ℝ E = finrank ℝ F) :
    bodyDist K₁ K₂ = 1 ↔ ∃ T : E ≃L[ℝ] F, T '' K₁ = K₂ := by
  rw [← (h₁.one_le_bodyDist h₂ hEF).ge_iff_eq', h₁.bodyDist_le_iff h₂ hEF one_pos]
  simp only [one_smul]
  exact exists_congr fun T => ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- The Banach–Mazur distance of symmetric convex bodies is symmetric. -/
theorem bodyDist_comm [Nontrivial E] (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (hEF : finrank ℝ E = finrank ℝ F) : bodyDist K₁ K₂ = bodyDist K₂ K₁ := by
  have : Nontrivial F := (LinearEquiv.ofFinrankEq E F hEF).symm.toEquiv.nontrivial
  rw [h₁.bodyDist_eq_banachMazurDist h₂ hEF, h₂.bodyDist_eq_banachMazurDist h₁ hEF.symm,
    banachMazurDist_comm]

/-- **The multiplicative triangle inequality** for the Banach–Mazur distance of symmetric convex
bodies. The logarithm of the distance satisfies the triangle inequality. -/
theorem bodyDist_triangle [Nontrivial E] (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (h₃ : IsSymmetricBody K₃) (hEF : finrank ℝ E = finrank ℝ F) (hFG : finrank ℝ F = finrank ℝ G) :
    bodyDist K₁ K₃ ≤ bodyDist K₁ K₂ * bodyDist K₂ K₃ := by
  have : Nontrivial F := (LinearEquiv.ofFinrankEq E F hEF).symm.toEquiv.nontrivial
  rw [h₁.bodyDist_eq_banachMazurDist h₂ hEF, h₂.bodyDist_eq_banachMazurDist h₃ hFG,
    h₁.bodyDist_eq_banachMazurDist h₃ (hEF.trans hFG)]
  exact banachMazurDist_triangle (nonempty_equiv h₁ h₂ hEF)

end Distance

section Ball

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Set E} {L : Set F}
  {t : ℝ}

omit [InnerProductSpace ℝ E] in
/-- The unit ball of a finite-dimensional normed space is a symmetric convex body. -/
theorem _root_.TopComb.isSymmetricBody_closedBall [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsSymmetricBody (closedBall (0 : E) 1) where
  convex := convex_closedBall 0 1
  isCompact := isCompact_closedBall 0 1
  neg_mem x hx := by simpa using hx
  interior_nonempty := ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩

/-- **Almost ellipsoidal bodies.** A symmetric convex body is `t`-almost ellipsoidal if and only if
its Banach–Mazur distance from the unit ball is at most `t`. -/
theorem isAlmostEllipsoidal_iff_bodyDist_le [Nontrivial E] (hK : IsSymmetricBody K) (ht : 0 < t) :
    IsAlmostEllipsoidal t K ↔ bodyDist K (closedBall (0 : E) 1) ≤ t := by
  rw [hK.isAlmostEllipsoidal_iff ht, hK.bodyDist_le_iff isSymmetricBody_closedBall rfl ht]
  refine exists_congr fun A => ?_
  rw [hK.image_subset_iff_gauge_le isSymmetricBody_closedBall,
    hK.subset_smul_image_iff_gauge_le isSymmetricBody_closedBall A ht, ← forall_and]
  simp only [gauge_closedBall zero_le_one, div_one]

/-- **John's lemma as a bound for the distance.** The Banach–Mazur distance of a symmetric convex
body in the `n`-dimensional Euclidean space from the unit ball is at most `√n`. -/
theorem bodyDist_closedBall_le [Nontrivial E] (hK : IsSymmetricBody K) :
    bodyDist K (closedBall (0 : E) 1) ≤ √(finrank ℝ E) := by
  have hn : 0 < √(finrank ℝ E : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast finrank_pos)
  rw [← hK.isAlmostEllipsoidal_iff_bodyDist_le hn, hK.isAlmostEllipsoidal_iff hn]
  obtain ⟨A, hA⟩ := hK.exists_linearEquiv_norm_le_gauge
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (inv_pos.2 hn).ne'.isUnit.unit
  have hD : ∀ x, ‖(A.trans D) x‖ = (√(finrank ℝ E : ℝ))⁻¹ * ‖A x‖ := fun x => by
    change ‖(√(finrank ℝ E : ℝ))⁻¹ • A x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hn).le]
  refine ⟨A.trans D, fun x => ?_⟩
  rw [hD, inv_mul_le_iff₀ hn, mul_inv_cancel_left₀ hn.ne']
  exact (hA x).symm

/-- **The distance of two bodies.** The Banach–Mazur distance of two symmetric convex bodies in
`n`-dimensional Euclidean spaces is at most `n`. -/
theorem bodyDist_le_finrank [Nontrivial E] (hK : IsSymmetricBody K) (hL : IsSymmetricBody L)
    (hEF : finrank ℝ E = finrank ℝ F) : bodyDist K L ≤ finrank ℝ E := by
  have : Nontrivial F := (LinearEquiv.ofFinrankEq E F hEF).symm.toEquiv.nontrivial
  have h1 := hK.bodyDist_closedBall_le
  have h2 := hL.bodyDist_closedBall_le
  have h3 : bodyDist (closedBall (0 : E) 1) (closedBall (0 : F) 1) = 1 := by
    refine (isSymmetricBody_closedBall.bodyDist_eq_one_iff isSymmetricBody_closedBall hEF).2 ?_
    let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr hEF)
    exact ⟨e.toContinuousLinearEquiv, by simp⟩
  have h4 := hK.bodyDist_triangle isSymmetricBody_closedBall hL rfl hEF
  have h5 := (isSymmetricBody_closedBall (E := E)).bodyDist_triangle
    (isSymmetricBody_closedBall (E := F)) hL hEF rfl
  rw [h3, one_mul, isSymmetricBody_closedBall.bodyDist_comm hL rfl] at h5
  have h6 : (0 : ℝ) ≤ bodyDist (closedBall (0 : E) 1) L :=
    zero_le_one.trans (isSymmetricBody_closedBall.one_le_bodyDist hL hEF)
  rw [← hEF] at h2
  calc bodyDist K L ≤ √(finrank ℝ E) * √(finrank ℝ E) :=
        h4.trans (mul_le_mul h1 (h5.trans h2) h6 (Real.sqrt_nonneg _))
    _ = finrank ℝ E := Real.mul_self_sqrt (Nat.cast_nonneg _)

end Ball

end IsSymmetricBody

end TopComb
