module

public import TopComb.MassAssignments.Integrals

/-!
# Continuity of integrals over parts of the spheres of a vector bundle

Let `F` be a vector bundle over a topological space `X`, given as a continuous family of orthogonal
projections, and let `φ` be a continuous function on the sphere bundle `S(F)`.

* `TopComb.MassAssignments.continuous_regionIntegral`: the integral of `φ` over the part of
  `S(F_b)` on which finitely many functions have prescribed signs is continuous in the point `b` and
  in the functions, if the zero sets of these functions are null sets;
* `TopComb.MassAssignments.continuous_orthantIntegral`: in particular, the integrals over the parts
  of `S(F_b)` cut out by hyperplanes are continuous in `b` and in the normals.

The parameters are points of an arbitrary topological space. The surface area of `S(F_b)` depends
only on the rank, and is locally constant (`TopComb.MassAssignments.isLocallyConstant_sphereArea`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology Function
open scoped RealInnerProductSpace

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : ProjectionBundle X V}
  {κ : Type*} [Fintype κ]

/-- The surface area of the unit sphere of a fibre is locally constant. -/
theorem isLocallyConstant_sphereArea : IsLocallyConstant (sphereArea F) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 F.isLocallyConstant_rank b] with b' hb'
  let e : F.fiber b' ≃ₗᵢ[ℝ] F.fiber b :=
    (stdOrthonormalBasis ℝ (F.fiber b')).equiv (stdOrthonormalBasis ℝ (F.fiber b)) (finCongr hb')
  have h := (measurePreserving_sphereMap e).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [sphereArea, sphereArea, measureReal_def, measureReal_def, ← h, preimage_univ]

/-- **Continuity of the integrals over the regions of the spheres.** -/
theorem continuous_regionIntegral {T : Type*} [TopologicalSpace T] {f : T → X} (hf : Continuous f)
    (hF : ∀ t, F.fiber (f t) ≠ ⊥) {φ : F.Sph → ℝ} (hφ : Continuous φ) {h : κ → T → F.Sph → ℝ}
    (hh : ∀ r, Continuous (uncurry (h r)))
    (h0 : ∀ r t, ∀ᵐ z ∂(volume : Measure (F.fiber (f t))).toSphere,
      h r t (fiberPoint F (f t) z) ≠ 0) (ε : κ → ℤˣ) :
    Continuous fun t => regionIntegral φ (f t) (fun r => h r t) ε := by
  have hh' (r : κ) (t : T) : Continuous (h r t) :=
    (hh r).comp (continuous_const.prodMk continuous_id)
  have hP (t : T) : ∀ᵐ x ∂stdGaussian V, F.pr (f t) x ≠ 0 := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hF t)
    exact ae_pr_ne_zero hu hu0
  have hm (r : κ) (t : T) : AEStronglyMeasurable (radial (h r t) (f t)) (stdGaussian V) :=
    (measurable_radial (hh' r t) (f t)).aestronglyMeasurable
  have hne (r : κ) (t : T) := ae_radial_ne_zero (hF t) (hh' r t) (h0 r t)
  -- The integral as a combination of the sign components.
  have key (t : T) : regionIntegral φ (f t) (fun r => h r t) ε = sphereArea F (f t) *
      ((2 ^ Fintype.card κ)⁻¹ * ∑ S : Finset κ, charSign S ε * signIntegral (stdGaussian V)
        (fun r => radial (h r t) (f t)) (radial φ (f t)) S) := by
    rw [regionIntegral_eq hφ _ fun r => hh' r t,
      ← two_pow_mul_setIntegral_orthant (fun r => hm r t) (fun r => hne r t)
        (integrable_radial hφ (f t)) ε, inv_mul_cancel_left₀ (by positivity)]
  simp_rw [key]
  refine (isLocallyConstant_sphereArea.continuous.comp hf).mul (continuous_const.mul
    (continuous_finsetSum _ fun S _ => continuous_const.mul ?_))
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨C, hC⟩ := exists_eventually_abs_radial_le hφ (f t)
  refine continuousAt_signIntegral (h := fun r t => radial (h r t) (f t))
    (Φ := fun t => radial φ (f t)) (bound := fun _ => C) S hm (fun r => hne r t) (fun r => ?_)
    (fun t => (integrable_radial hφ (f t)).1) ?_
    ((hf.continuousAt.eventually hC).mono fun t' h' => .of_forall h') (integrable_const C)
  · filter_upwards [hP t] with x hx
    exact continuousAt_radial_param hf (hh r) hx
  · filter_upwards [hP t] with x hx
    exact continuousAt_radial_param hf (Ψ := fun _ => φ) (hφ.comp continuous_snd) hx

/-- **Continuity of the integrals over the parts cut out by hyperplanes**, in the point of the base
and in the normals of the hyperplanes. -/
theorem continuous_orthantIntegral {T : Type*} [TopologicalSpace T] {f : T → X} (hf : Continuous f)
    (hF : ∀ t, F.fiber (f t) ≠ ⊥) {φ : F.Sph → ℝ} (hφ : Continuous φ) {u : κ → T → V}
    (hu : ∀ r, Continuous (u r)) (hmem : ∀ r t, u r t ∈ F.fiber (f t)) (hu0 : ∀ r t, u r t ≠ 0)
    (ε : κ → ℤˣ) : Continuous fun t => orthantIntegral φ (f t) (fun r => u r t) ε := by
  refine continuous_regionIntegral hf hF hφ (h := fun r t z => ⟪z.vec, u r t⟫)
    (fun r => (ProjectionBundle.Sph.continuous_vec.comp continuous_snd).inner
      ((hu r).comp continuous_fst)) (fun r t => ?_) ε
  have h1 : (⟨u r t, hmem r t⟩ : F.fiber (f t)) ≠ 0 := fun h' => hu0 r t (congrArg Subtype.val h')
  rw [ae_iff]
  simp only [not_not]
  exact toSphere_setOf_inner_eq_zero h1

end TopComb.MassAssignments
