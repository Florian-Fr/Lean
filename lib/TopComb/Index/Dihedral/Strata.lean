module

public import TopComb.Index.Dihedral.Join
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Small strata of the join

The join is `{jn z = 1}` in `Amb n`, with `jn z = |x|² + |y|²`. For a linear subspace `V` of
`Amb n`, every differentiable `g : ℝ × Amb n → Y` maps `[0, 1] × (V ∩ join)` to a set of Hausdorff
dimension at most `dim V` (`dimH_image_Icc_prod_le`): the set is the image of the shell
`{v ∈ V | 1 ≤ jn v}` under `v ↦ (√(jn v) − 1, v / √(jn v))`, which is differentiable there.

The strata avoided on `θ₀` are cut out by two linear equations (`dimH_image_Icc_prod_ker_le`),
so their dimension is `2n` (`finrank_ker_of_surjective`), one less than the dimension `2n + 1`
of the target.
-/

noncomputable section

open Set Module

namespace TopComb.Dihedral

variable {n : ℕ}

/-- The quadratic form `|x|² + |y|²` of the join. -/
def jn (z : Amb n) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2

theorem jn_smul (a : ℝ) (z : Amb n) : jn (a • z) = a ^ 2 * jn z := by
  simp only [jn, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem differentiable_jn : Differentiable ℝ (jn (n := n)) := by
  unfold jn
  have h (i : Fin 2) : Differentiable ℝ fun z : Amb n => ‖z i‖ ^ 2 :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).comp (differentiable_apply i)
  exact (h 0).add (h 1)

theorem continuous_jn : Continuous (jn (n := n)) := differentiable_jn.continuous

theorem finrank_amb : finrank ℝ (Amb n) = 2 * (n + 1) := by
  rw [Module.finrank_pi_fintype]; simp

/-- `[0, 1] × (V ∩ join)` has small images under differentiable maps. -/
theorem dimH_image_Icc_prod_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : Submodule ℝ (Amb n)) {g : ℝ × Amb n → Y} (hg : Differentiable ℝ g) :
    dimH (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ V ∧ jn z = 1})) ≤ finrank ℝ V := by
  let Γ : V → ℝ × Amb n := fun v => (√(jn (v : Amb n)) - 1, (√(jn (v : Amb n)))⁻¹ • (v : Amb n))
  let t : Set V := {v | 1 ≤ jn (v : Amb n)}
  have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ V ∧ jn z = 1}) ⊆ (g ∘ Γ) '' t := by
    rintro _ ⟨⟨s, z⟩, ⟨hs, hzV, hz⟩, rfl⟩
    have h1 : 0 < 1 + s := by linarith [hs.1]
    refine ⟨⟨(1 + s) • z, V.smul_mem _ hzV⟩, ?_, ?_⟩
    · show 1 ≤ jn ((1 + s) • z)
      rw [jn_smul, hz, mul_one]; nlinarith [hs.1]
    · have hj : √(jn ((1 + s) • z)) = 1 + s := by
        rw [jn_smul, hz, mul_one, Real.sqrt_sq h1.le]
      simp only [Function.comp_apply, Γ, hj, smul_smul,
        inv_mul_cancel₀ h1.ne', one_smul, add_sub_cancel_left]
  have hd : DifferentiableOn ℝ (g ∘ Γ) t := by
    intro v hv
    have hv' : jn (v : Amb n) ≠ 0 := by
      have : (1 : ℝ) ≤ jn (v : Amb n) := hv
      linarith
    have hjv : DifferentiableAt ℝ (fun v : V => jn (v : Amb n)) v :=
      (differentiable_jn.comp V.subtypeL.differentiable) v
    have hsq : DifferentiableAt ℝ (fun v : V => √(jn (v : Amb n))) v := hjv.sqrt hv'
    have hsq0 : √(jn (v : Amb n)) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne
      (by have : (1 : ℝ) ≤ jn (v : Amb n) := hv; linarith) (Ne.symm hv'))
    have hΓ : DifferentiableAt ℝ Γ v :=
      (hsq.sub_const 1).prodMk ((hsq.inv hsq0).smul V.subtypeL.differentiableAt)
    exact (hg.differentiableAt.comp v hΓ).differentiableWithinAt
  calc dimH (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ V ∧ jn z = 1}))
      ≤ dimH ((g ∘ Γ) '' t) := dimH_mono hsub
    _ ≤ dimH t := hd.dimH_image_le
    _ ≤ dimH (univ : Set V) := dimH_mono (subset_univ _)
    _ = finrank ℝ V := Real.dimH_univ_eq_finrank V

/-- The kernel of a surjection `Amb n → ℝ²` has dimension `2n`. -/
theorem finrank_ker_of_surjective {L : Amb n →ₗ[ℝ] (Fin 2 → ℝ)} (hL : Function.Surjective L) :
    finrank ℝ (LinearMap.ker L) = 2 * n := by
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_amb] at h
  simp at h
  omega

end TopComb.Dihedral
