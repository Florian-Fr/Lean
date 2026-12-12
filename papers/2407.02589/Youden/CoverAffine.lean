module

public import Youden.CoverLinear

@[expose] public section

/-! # Affine separations from homogeneous linear separations -/

noncomputable section
namespace Youden.Cover

open Module Finset

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {x : Fin n → E}

/-- A point gives a linear functional on the space of affine coefficients. -/
def affineEvaluation (p : E) : Module.Dual ℝ (Module.Dual ℝ E × ℝ) :=
  (Module.Dual.eval ℝ E p).coprod LinearMap.id

@[simp] theorem affineEvaluation_apply (p : E) (s : Module.Dual ℝ E × ℝ) :
    affineEvaluation p s = s.1 p + s.2 := rfl

/-- Passing from affine separators to their coefficient pairs preserves each label. -/
theorem strictAffineSeparation_iff_homogeneous (x : Fin n → E) (A : Finset (Fin n)) :
    StrictAffineSeparation x A ↔ StrictSeparation (fun i => affineEvaluation (x i)) A := by
  constructor
  · rintro ⟨u,b,hu,hb⟩
    exact ⟨(u,b), hu, hb⟩
  · rintro ⟨⟨u,b⟩,hu,hb⟩
    exact ⟨u,b,hu,hb⟩

/-- Homogenizing points in affine general position gives a linear arrangement in
general position in dimension one higher. -/
theorem AffineGeneralPosition.homogenize [FiniteDimensional ℝ E] (h : AffineGeneralPosition x) :
    GeneralPosition (fun i => affineEvaluation (x i)) := by
  intro m e hm
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self] at hm
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have eval_zero (u : Module.Dual ℝ E) (b : ℝ) :
      ∑ j, w j * (u (x (e j))+b) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, affineEvaluation_apply,
      smul_eq_mul, LinearMap.zero_apply] using
      congrArg (fun g : Module.Dual ℝ (Module.Dual ℝ E × ℝ) => g (u,b)) hw
  have hsum : ∑ j, w j = 0 := by simpa using eval_zero 0 1
  have hv : ∑ j, w j • x (e j) = 0 := by
    apply (Module.eval_apply_eq_zero_iff ℝ _).mp
    ext u
    simpa only [Module.Dual.eval_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      add_zero] using eval_zero u 0
  exact affineIndependent_iff.mp (h e hm) univ w hsum hv i (mem_univ _)

/-- Cover–Eckhoff's count of strict ordered affine separations. -/
theorem count_affineSeparations [FiniteDimensional ℝ E] (hn : 0 < n) (h : AffineGeneralPosition x) :
    (affineSeparations x).card = 2 * ∑ i ∈ Finset.range (finrank ℝ E + 1), (n-1).choose i := by
  have hsets : affineSeparations x = strictSeparations (fun i => affineEvaluation (x i)) := by
    ext A
    rw [mem_affineSeparations, mem_strictSeparations, strictAffineSeparation_iff_homogeneous]
  rw [hsets]
  simpa only [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self] using
    (count_strictSeparations (E := Dual ℝ E × ℝ) (f := fun i => affineEvaluation (x i))
      hn (AffineGeneralPosition.homogenize (x := x) h))

end Youden.Cover
