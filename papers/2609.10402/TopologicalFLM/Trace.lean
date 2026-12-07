module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The dimension estimate in equation (10)

Bessel's inequality on a subspace gives the bound without ordering the
singular values. Row weights can be left outside the squares throughout.
-/

noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace TopologicalFLM

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A lower frame bound on L bounds its dimension by the weighted sum of
squared row norms. No positivity assumption on t is needed until division. -/
theorem weighted_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Submodule ℝ V) [FiniteDimensional ℝ L]
    (u : I → V) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (t : ℝ)
    (hl : ∀ w ∈ L, t * ‖w‖ ^ 2 ≤ ∑ i, q i * ⟪w, u i⟫ ^ 2) :
    t * (finrank ℝ L : ℝ) ≤ ∑ i, q i * ‖u i‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ L
  let e : Fin (finrank ℝ L) → V := fun j => b j
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hb (i : I) : ∑ j, ⟪e j, u i⟫ ^ 2 ≤ ‖u i‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (he.sum_inner_products_le (s := univ) (u i))
  calc
    _ = ∑ j, t * ‖e j‖ ^ 2 := by simp [he.norm_eq_one, mul_comm]
    _ ≤ ∑ j, ∑ i, q i * ⟪e j, u i⟫ ^ 2 := sum_le_sum fun j _ => hl _ (b j).property
    _ = ∑ i, q i * ∑ j, ⟪e j, u i⟫ ^ 2 := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hq i)

/-- The analytic part of the Hessian bound in the original (unscaled)
coordinates. The injective linear map z parametrizes the directions
on which the Hessian is nonnegative. -/
theorem weighted_dimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : V →ₗ[ℝ] (J → ℝ)) (hz : Function.Injective z)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hsq : ∑ i, q i = 1)
    (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1) (t : ℝ)
    (hl : ∀ x, t * (∑ j, (z x j) ^ 2 / p j) ≤ ∑ i, q i * (∑ j, B i j * z x j) ^ 2) :
    t * (finrank ℝ V : ℝ) ≤ 1 := by
  have hp' (j : J) : √(p j) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
  let f : V →ₗ[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun x => WithLp.toLp 2 (fun j => z x j / √(p j))
      map_add' := by
        intro x y
        ext j
        change z (x + y) j / _ = z x j / _ + z y j / _
        rw [map_add, Pi.add_apply, add_div]
      map_smul' := by
        intro c x
        ext j
        change z (c • x) j / _ = c * (z x j / _)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc] }
  have hf : Function.Injective f := by
    intro x y h
    apply hz
    funext j
    exact (div_left_inj₀ (hp' j)).mp (congrArg (fun w : EuclideanSpace ℝ J => w j) h)
  let u : I → EuclideanSpace ℝ J := fun i => WithLp.toLp 2 (fun j => B i j * √(p j))
  have hnorm (x : V) : ‖f x‖ ^ 2 = ∑ j, (z x j) ^ 2 / p j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro j _
    change (z x j / √(p j)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (hp j).le]
  have hinner (x : V) (i : I) : ⟪f x, u i⟫ = ∑ j, B i j * z x j := by
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    change z x j / √(p j) * (B i j * √(p j)) = _
    field_simp [hp']
  have hr (i : I) : ‖u i‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← hs]
    apply sum_le_sum
    intro j _
    change (B i j * √(p j)) ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (hp j).le]
    apply mul_le_of_le_one_left (hp j).le
    simpa only [sq_abs, one_pow] using (pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2)
  rw [← LinearMap.finrank_range_of_inj hf]
  calc
    _ ≤ ∑ i, q i * ‖u i‖ ^ 2 := weighted_trace f.range u q hq t (by
      rintro _ ⟨x, rfl⟩
      simp only [hnorm, hinner]
      exact hl x)
    _ ≤ ∑ i, q i := sum_le_sum fun i _ => mul_le_of_le_one_right (hq i) (hr i)
    _ = 1 := hsq

end TopologicalFLM
