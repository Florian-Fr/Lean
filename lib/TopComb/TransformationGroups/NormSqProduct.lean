module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Products of squared norms on a sphere

Let `P x` be the product of the squared norms of finitely many linear images of `x`.
Near a unit zero `z`, the derivative at a nearby unit vector `x` with `P x > 0`
is positive along the projection of `-z` to the tangent hyperplane at `x`.
Indeed, the factors vanishing at `z` are constant along lines parallel to `z`.
The remaining product has smaller degree, so Euler's identity gives the sign.
This is the linear case of the estimate used in Lemmas 3.6 and 3.7 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TopComb

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : ι → E →L[ℝ] E) (s : Finset ι)

/-- Product of squared norms of linear images, vanishing on the union of the kernels. -/
def normSqProduct (x : E) : ℝ := ∏ i ∈ s, ‖T i x‖ ^ 2

theorem normSqProduct_nonneg (x : E) : 0 ≤ normSqProduct T s x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem normSqProduct_eq_zero_iff (x : E) :
    normSqProduct T s x = 0 ↔ ∃ i ∈ s, T i x = 0 := by
  simp [normSqProduct, Finset.prod_eq_zero_iff]

theorem contDiff_normSqProduct : ContDiff ℝ ∞ (normSqProduct T s) :=
  contDiff_prod (f := fun i x => ‖T i x‖ ^ 2) fun i _ => (T i).contDiff.norm_sq ℝ

/-- Euler's identity along any vector on which the operators act as on `r • x`. -/
theorem fderiv_normSqProduct_of_eq (x v : E) (r : ℝ)
    (h : ∀ i ∈ s, T i v = r • T i x) :
    fderiv ℝ (normSqProduct T s) x v = 2 * s.card * r * normSqProduct T s x := by
  classical
  have hd (i : ι) := ((T i).hasFDerivAt (x := x)).norm_sq
  conv_lhs => unfold normSqProduct
  rw [fderiv_finsetProd (g := fun i x => ‖T i x‖ ^ 2)
    (fun i _ => (hd i).differentiableAt), sum_apply]
  calc
    _ = ∑ _i ∈ s, 2 * r * normSqProduct T s x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_apply, (hd i).fderiv, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, h i hi, real_inner_smul_right,
        real_inner_self_eq_norm_sq, smul_eq_mul, two_smul]
      rw [normSqProduct, ← Finset.mul_prod_erase s (fun j => ‖T j x‖ ^ 2) hi]
      ring
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The radial derivative equals the degree times the product. -/
theorem fderiv_normSqProduct_self (x : E) :
    fderiv ℝ (normSqProduct T s) x x = 2 * s.card * normSqProduct T s x := by
  simpa using fderiv_normSqProduct_of_eq T s x x 1 (fun _ _ => (one_smul ℝ _).symm)

/-- At a unit zero `z`, the product increases in the direction `⟪x,z⟫ x - z` at all
nearby points off its zero set. On the unit sphere this direction is tangent. -/
theorem eventually_fderiv_normSqProduct_pos {z : E} (hz : ‖z‖ = 1)
    (hzero : normSqProduct T s z = 0) :
    ∀ᶠ x in 𝓝 z, 0 < normSqProduct T s x →
      0 < fderiv ℝ (normSqProduct T s) x (⟪x, z⟫ • x - z) := by
  classical
  let a := s.filter fun i => T i z = 0
  let b := s.filter fun i => ¬ T i z = 0
  have hprod : normSqProduct T s = normSqProduct T a * normSqProduct T b := by
    funext x
    exact (Finset.prod_filter_mul_prod_filter_not s (fun i => T i z = 0)
      (fun i => ‖T i x‖ ^ 2)).symm
  have hcard : (b.card : ℝ) < s.card := by
    obtain ⟨i, hi, hiz⟩ := (normSqProduct_eq_zero_iff T s z).mp hzero
    exact Nat.cast_lt.mpr (Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun h => (Finset.mem_filter.mp (h hi)).2 hiz⟩)
  have hb : 0 < normSqProduct T b z := by
    refine (normSqProduct_nonneg T b z).lt_of_ne fun h => ?_
    obtain ⟨i, hi, hiz⟩ := (normSqProduct_eq_zero_iff T b z).mp h.symm
    exact (Finset.mem_filter.mp hi).2 hiz
  have ha (x : E) : fderiv ℝ (normSqProduct T a) x z = 0 := by
    rw [fderiv_normSqProduct_of_eq T a x z 0 (by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, zero_smul]), mul_zero, zero_mul]
  have hdz (x : E) : fderiv ℝ (normSqProduct T s) x z =
      normSqProduct T a x * fderiv ℝ (normSqProduct T b) x z := by
    rw [hprod, fderiv_mul ((contDiff_normSqProduct T a).differentiable (by simp) x)
      ((contDiff_normSqProduct T b).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, ha, mul_zero, add_zero]
  have hlt : ∀ᶠ x in 𝓝 z, fderiv ℝ (normSqProduct T b) x z <
      ⟪x, z⟫ * (2 * s.card * normSqProduct T b x) := by
    have h₁ : Continuous fun x => fderiv ℝ (normSqProduct T b) x z :=
      ((contDiff_normSqProduct T b).continuous_fderiv (by simp)).clm_apply continuous_const
    have h₂ : Continuous fun x => ⟪x, z⟫ * (2 * s.card * normSqProduct T b x) :=
      (continuous_id.inner (𝕜 := ℝ) continuous_const).mul
        (continuous_const.mul (contDiff_normSqProduct T b).continuous)
    refine (isOpen_lt h₁ h₂).mem_nhds ?_
    change fderiv ℝ (normSqProduct T b) z z < ⟪z, z⟫ * (2 * s.card * normSqProduct T b z)
    rw [fderiv_normSqProduct_self, real_inner_self_eq_norm_sq, hz, one_pow, one_mul]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcard (by norm_num)) hb
  filter_upwards [hlt] with x hx hpos
  have hax : 0 < normSqProduct T a x := by
    refine (normSqProduct_nonneg T a x).lt_of_ne fun h => hpos.ne' ?_
    rw [hprod, Pi.mul_apply, ← h, zero_mul]
  rw [map_sub, map_smul, smul_eq_mul, fderiv_normSqProduct_self, hdz, sub_pos]
  refine (mul_lt_mul_of_pos_left hx hax).trans_eq ?_
  rw [hprod, Pi.mul_apply]
  ring

/-- On a finite-dimensional unit sphere all sufficiently small positive levels
are regular. The conclusion exhibits a tangent vector with positive derivative. -/
theorem exists_regular_levels_normSqProduct [FiniteDimensional ℝ E] :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖x‖ = 1 → 0 < normSqProduct T s x →
      normSqProduct T s x ≤ c →
      ∃ v : E, ⟪x, v⟫ = 0 ∧ 0 < fderiv ℝ (normSqProduct T s) x v := by
  let P := {x : E | ‖x‖ = 1 → 0 < normSqProduct T s x →
    ∃ v : E, ⟪x, v⟫ = 0 ∧ 0 < fderiv ℝ (normSqProduct T s) x v}
  have hp (z : E) (hz : ‖z‖ = 1) (hzero : normSqProduct T s z = 0) :
      z ∈ interior P := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [eventually_fderiv_normSqProduct_pos T s hz hzero] with x hx hx1 hxpos
    refine ⟨⟪x, z⟫ • x - z, ?_, hx hxpos⟩
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1,
      one_pow, mul_one, sub_self]
  let K := Metric.sphere (0 : E) 1 ∩ (interior P)ᶜ
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right isOpen_interior.isClosed_compl
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c < normSqProduct T s x := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨z, hz, hmin⟩ :=
      hk.exists_isMinOn hne (contDiff_normSqProduct T s).continuous.continuousOn
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz.1
    have hpos := (normSqProduct_nonneg T s z).lt_of_ne fun h => hz.2 (hp z hz1 h.symm)
    exact ⟨_, half_pos hpos, fun x hx => (half_lt_self hpos).trans_le (hmin hx)⟩
  obtain ⟨c, hc, hlt⟩ := hbound
  refine ⟨c, hc, fun x hx hpos hle => ?_⟩
  have hxP : x ∈ interior P := by
    by_contra h
    exact hle.not_gt (hlt x ⟨by simpa [Metric.mem_sphere] using hx, h⟩)
  exact (show x ∈ P from interior_subset hxP) hx hpos

end TopComb
