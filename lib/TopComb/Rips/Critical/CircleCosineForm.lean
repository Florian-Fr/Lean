module

public import TopComb.Rips.Critical.CircleMoments
public import TopComb.Rips.Critical.CircleSignedSupport

@[expose] public section

/-! # Cosine comparison in homogeneous circle coordinates -/

noncomputable section
open TopComb Real
open TopComb.Rips (circlePoint angle_circlePoint circlePoint_add_pi)

namespace TopComb.Rips

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- The shifted cosine and sine at the top frequency are both linear
functionals of the degree-`D` homogeneous moments. -/
theorem exists_cosine_sine_forms (D : ℕ) (a : ℝ) :
    ∃ F G : V (D+1) →ₗ[ℝ] ℝ, ∀ t : ℝ,
      F (circleMoment D (circlePoint t).val) = cos ((D:ℝ)*(t-a)) ∧
      G (circleMoment D (circlePoint t).val) = sin ((D:ℝ)*(t-a)) := by
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  let A := cos a • p₀ + sin a • p₁
  let B := cos a • p₁ - sin a • p₀
  have c (t : ℝ) : A (circlePoint t).val = cos (t-a) := by
    simp [A,p₀,p₁,circlePoint,cos_sub]
    ring
  have s (t : ℝ) : B (circlePoint t).val = sin (t-a) := by
    simp [B,p₀,p₁,circlePoint,sin_sub]
    ring
  induction D with
  | zero =>
    exact ⟨(EuclideanSpace.proj (0 : Fin 1)).toLinearMap,0,fun t => by simp [circleMoment]⟩
  | succ D ih =>
    obtain ⟨F,G,h⟩ := ih
    obtain ⟨FA,hFA⟩ := exists_circleMoment_mul_linear F A
    obtain ⟨GB,hGB⟩ := exists_circleMoment_mul_linear G B
    obtain ⟨GA,hGA⟩ := exists_circleMoment_mul_linear G A
    obtain ⟨FB,hFB⟩ := exists_circleMoment_mul_linear F B
    refine ⟨FA-GB, GA+FB, fun t => ?_⟩
    have step : ((D+1:ℕ):ℝ)*(t-a) = D*(t-a)+(t-a) := by push_cast; ring
    rw [step, cos_add, sin_add, LinearMap.sub_apply, LinearMap.add_apply, hFA, hGB, hGA, hFB,
      c, s, (h t).1, (h t).2]
    exact ⟨rfl,rfl⟩

theorem exists_cosine_form (D : ℕ) (a : ℝ) :
    ∃ L : V (D+1) →ₗ[ℝ] ℝ, ∀ t : ℝ,
      L (circleMoment D (circlePoint t).val) = cos ((D:ℝ)*(t-a)) := by
  obtain ⟨F,_,h⟩ := exists_cosine_sine_forms D a
  exact ⟨F,fun t => (h t).1⟩

/-- Angle lifts of two points can be chosen on their shorter arc. -/
theorem exists_short_arc_lifts (x y : Rips.S 1) :
    ∃ u v : ℝ, circlePoint u = x ∧ circlePoint v = y ∧ |v-u| = Rips.θ x y := by
  obtain ⟨u,rfl⟩ := circlePoint_surjective x
  obtain ⟨a,⟨ha,ha'⟩,hy⟩ := TopComb.Circle.exists_halfTurn_rep u y
  have len : Rips.θ (circlePoint u) (circlePoint (u+a)) = a := by
    rw [angle_circlePoint (by linarith) (by linarith)]
    ring
  rcases hy with hy | hy
  · refine ⟨u,u+a,rfl,hy.symm,?_⟩
    rw [hy,len,add_sub_cancel_left,abs_of_nonneg ha]
  · have flip : circlePoint (u+a-π) = -circlePoint (u+a) := by
      have hh := circlePoint_add_pi (u+a-π)
      rw [sub_add_cancel] at hh
      rw [hh,neg_neg]
    refine ⟨u,u+a-π,rfl,flip.trans hy.symm,?_⟩
    rw [hy,Rips.neg_right,len,abs_of_nonpos (by linarith)]
    ring

end TopComb.Rips
