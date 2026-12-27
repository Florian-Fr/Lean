module

public import TopComb.MassAssignments.Orthants
public import TopComb.MassAssignments.UniformSphere
public import TopComb.StiefelWhitney.FamilyProjective

/-!
# Integrals over the spheres of a vector bundle

Let `F` be a vector bundle over a topological space `X`, given as a continuous family of orthogonal
projections of the Euclidean space `V`, with unit sphere bundle `S(F)`. The unit sphere `S(F_b)` of
a fibre carries the surface measure `(volume : Measure (F.fiber b)).toSphere`.

* `TopComb.MassAssignments.sphereIntegral φ b`: the integral of `φ : S(F) → ℝ` over `S(F_b)`;
* `TopComb.MassAssignments.orthantIntegral φ b u ε`: for vectors `u r` and signs `ε r`, `r ∈ κ`,
  the integral over the set of all `z ∈ S(F_b)` with `ε r * ⟪z, u r⟫ > 0` for every `r`. For unit
  vectors `u r ∈ F_b` these are the components of the complement of the hyperplanes with the
  normals `u r`, for all signs `ε`;
* `TopComb.MassAssignments.regionIntegral φ b h ε`: the same for the sets `ε r * h r z > 0`, where
  the `h r` are arbitrary functions on the sphere bundle, for instance homogeneous polynomials;
* `TopComb.MassAssignments.sphereIntegral_eq`, `TopComb.MassAssignments.regionIntegral_eq`: these
  integrals are expectations over one probability space, the space `V` with the standard Gaussian:
  the point `P_b x / ‖P_b x‖` is uniformly distributed on `S(F_b)` for the projection `P_b` onto the
  fibre;
* `TopComb.MassAssignments.radial`: the function `φ (P_b x / ‖P_b x‖)` of `b` and `x`, with its
  continuity (`TopComb.MassAssignments.continuousAt_radial`) and local bounds
  (`TopComb.MassAssignments.exists_eventually_abs_radial_le`). No hypothesis on `X` is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology Function
open scoped RealInnerProductSpace

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : ProjectionBundle X V} {κ : Type*}

/-- A point of the unit sphere of the fibre over `b`, as a point of the sphere bundle. -/
def fiberPoint (F : ProjectionBundle X V) (b : X) (z : sphere (0 : F.fiber b) 1) : F.Sph :=
  .of b (z : F.fiber b) (z : F.fiber b).2 (mem_sphere_zero_iff_norm.1 z.2)

@[simp] theorem pt_fiberPoint (b : X) (z : sphere (0 : F.fiber b) 1) :
    (fiberPoint F b z).pt = b := rfl

@[simp] theorem vec_fiberPoint (b : X) (z : sphere (0 : F.fiber b) 1) :
    (fiberPoint F b z).vec = (z : F.fiber b) := rfl

theorem continuous_fiberPoint (b : X) : Continuous (fiberPoint F b) :=
  ProjectionBundle.Sph.continuous_iff.2 ⟨continuous_const,
    continuous_subtype_val.comp continuous_subtype_val⟩

section Radial

/-! ### The radial extension -/

open scoped Classical in
/-- The value of `φ` at the point `P_b x / ‖P_b x‖` of the unit sphere of the fibre over `b`, where
`P_b` is the projection onto the fibre, and `0` if `P_b x = 0`. -/
def radial (φ : F.Sph → ℝ) (b : X) (x : V) : ℝ :=
  if h : F.pr b x = 0 then 0 else φ (.of b (‖F.pr b x‖⁻¹ • F.pr b x)
    ((F.fiber b).smul_mem _ (F.pr_mem b x)) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]))

theorem radial_of_ne_zero (φ : F.Sph → ℝ) {b : X} {x : V} (h : F.pr b x ≠ 0) :
    radial φ b x = φ (.of b (‖F.pr b x‖⁻¹ • F.pr b x)
      ((F.fiber b).smul_mem _ (F.pr_mem b x)) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])) :=
  dite_eq_right h

/-- On the sphere bundle the radial extension is the given function. -/
theorem radial_vec (φ : F.Sph → ℝ) (z : F.Sph) : radial φ z.pt z.vec = φ z := by
  have h : F.pr z.pt z.vec = z.vec := F.mem_fiber.1 z.vec_mem
  rw [radial, dite_eq_right (by rw [h]; exact z.vec_ne_zero)]
  exact congrArg φ (ProjectionBundle.Sph.ext rfl (by simp [h]))

/-- The projection of `V` onto the fibre over `b`. -/
def toFiber (F : ProjectionBundle X V) (b : X) : V →L[ℝ] F.fiber b :=
  (F.pr b).codRestrict (F.fiber b) (F.pr_mem b)

@[simp] theorem coe_toFiber (b : X) (x : V) : (toFiber F b x : V) = F.pr b x := rfl

theorem radial_eq_coneExtend (φ : F.Sph → ℝ) (b : X) (x : V) :
    radial φ b x = coneExtend (fun z => φ (fiberPoint F b z)) (toFiber F b x) := by
  by_cases h : F.pr b x = 0
  · rw [radial, dite_eq_left h, coneExtend, dite_eq_left (Subtype.ext h)]
  · rw [radial, dite_eq_right h, coneExtend, dite_eq_right fun h' => h (congrArg Subtype.val h')]
    rfl

/-- **Continuity with a parameter.** Let `Ψ` be a continuous function on `T × S(F)`. Its radial
extension over the points `f t ∈ X` is continuous, in both variables, at the points `(t, x)` such
that the projection of `x` to the fibre over `f t` is not zero. -/
theorem continuousAt_radial_param {T : Type*} [TopologicalSpace T] {f : T → X} (hf : Continuous f)
    {Ψ : T → F.Sph → ℝ} (hΨ : Continuous (uncurry Ψ)) {t : T} {x : V} (h : F.pr (f t) x ≠ 0) :
    ContinuousAt (uncurry fun t => radial (Ψ t) (f t)) (t, x) := by
  have hc : Continuous fun z : T × V => F.pr (f z.1) z.2 :=
    (F.pr.continuous.comp (hf.comp continuous_fst)).clm_apply continuous_snd
  have hO : IsOpen {z : T × V | F.pr (f z.1) z.2 ≠ 0} := isOpen_ne_fun hc continuous_const
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds h)
  rw [continuousOn_iff_continuous_domRestrict]
  let U := {z : T × V | F.pr (f z.1) z.2 ≠ 0}
  have h1 : Continuous fun z : U => z.1.1 := continuous_fst.comp continuous_subtype_val
  have hq : Continuous fun z : U => ‖F.pr (f z.1.1) z.1.2‖⁻¹ • F.pr (f z.1.1) z.1.2 :=
    ((hc.comp continuous_subtype_val).norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
      (hc.comp continuous_subtype_val)
  refine (hΨ.comp (h1.prodMk (ProjectionBundle.Sph.continuous_iff (E := F) (f := fun z : U =>
    .of (f z.1.1) (‖F.pr (f z.1.1) z.1.2‖⁻¹ • F.pr (f z.1.1) z.1.2)
      ((F.fiber (f z.1.1)).smul_mem _ (F.pr_mem (f z.1.1) z.1.2)) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])).2
    ⟨hf.comp h1, hq⟩))).congr fun z => ?_
  exact (radial_of_ne_zero (Ψ z.1.1) z.2).symm

/-- The radial extension of a continuous function is continuous in both variables at the points
`(b, x)` with `P_b x ≠ 0`. -/
theorem continuousAt_radial {φ : F.Sph → ℝ} (hφ : Continuous φ) {b : X} {x : V}
    (h : F.pr b x ≠ 0) : ContinuousAt (uncurry (radial φ)) (b, x) :=
  continuousAt_radial_param continuous_id (Ψ := fun _ => φ) (hφ.comp continuous_snd) h

/-- **Local bounds.** A continuous function on the sphere bundle is bounded on the unit spheres of
the fibres over a neighbourhood of `b`. -/
theorem exists_eventually_abs_le [FiniteDimensional ℝ V] {φ : F.Sph → ℝ} (hφ : Continuous φ)
    (b : X) : ∃ C : ℝ, ∀ᶠ b' in 𝓝 b, ∀ z : F.Sph, z.pt = b' → |φ z| ≤ C := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : FiniteDimensional ℝ (F.fiber b) := inferInstance
  have : ProperSpace (F.fiber b) := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC⟩ := (isCompact_range (hφ.comp (continuous_fiberPoint b))).isBounded.exists_norm_le
  have hC' (z : F.Sph) (hz : z.pt = b) : |φ z| < C + 1 := by
    subst hz
    have h1 := hC _ ⟨⟨⟨z.vec, z.vec_mem⟩, mem_sphere_zero_iff_norm.2 z.norm_vec⟩, rfl⟩
    exact lt_of_le_of_lt h1 (lt_add_one C)
  refine ⟨C + 1, ?_⟩
  have h1 : ∀ᶠ b' in 𝓝 b, ∀ v ∈ sphere (0 : V) 1, ∀ h : F.pr b' v = v ∧ ‖v‖ = 1,
      |φ ⟨(b', v), h⟩| ≤ C + 1 := by
    refine (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    by_cases h : F.pr b v = v
    · have h2 : ∀ᶠ z in 𝓝 (ProjectionBundle.Sph.of b v (F.mem_fiber.2 h)
          (mem_sphere_zero_iff_norm.1 hv)), |φ z| < C + 1 :=
        (continuous_abs.comp hφ).continuousAt.eventually_lt continuousAt_const (hC' _ rfl)
      have h3 : IsInducing (fun z : F.Sph => z.1) := ⟨rfl⟩
      rw [h3.nhds_eq_comap] at h2
      obtain ⟨O, hO, hOU⟩ := mem_comap.1 h2
      filter_upwards [hO] with z hz hz'
      exact le_of_lt (hOU (show (⟨z, hz'⟩ : F.Sph) ∈ _ from hz))
    · have hc : Continuous fun z : X × V => F.pr z.1 z.2 :=
        (F.pr.continuous.comp continuous_fst).clm_apply continuous_snd
      filter_upwards [(isOpen_ne_fun hc continuous_snd).mem_nhds h] with z hz hz'
      exact (hz hz'.1).elim
  filter_upwards [h1] with b' hb' z hz
  subst hz
  exact hb' z.vec (mem_sphere_zero_iff_norm.2 z.norm_vec) z.2

theorem exists_eventually_abs_radial_le [FiniteDimensional ℝ V] {φ : F.Sph → ℝ}
    (hφ : Continuous φ) (b : X) : ∃ C : ℝ, ∀ᶠ b' in 𝓝 b, ∀ x, |radial φ b' x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_eventually_abs_le hφ b
  refine ⟨|C|, hC.mono fun b' h x => ?_⟩
  by_cases hx : F.pr b' x = 0
  · rw [radial, dite_eq_left hx, abs_zero]
    exact abs_nonneg C
  · rw [radial, dite_eq_right hx]
    exact (h _ rfl).trans (le_abs_self C)

end Radial

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### The integrals -/

/-- The integral of `φ` over the unit sphere of the fibre over `b`, for the surface measure. -/
def sphereIntegral (φ : F.Sph → ℝ) (b : X) : ℝ :=
  ∫ z, φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere

/-- The integral of `φ`, for the surface measure, over the set of all points `z` of the unit sphere
of the fibre over `b` with `ε r * h r z > 0` for every `r`. -/
def regionIntegral (φ : F.Sph → ℝ) (b : X) (h : κ → F.Sph → ℝ) (ε : κ → ℤˣ) : ℝ :=
  ∫ z in {z : sphere (0 : F.fiber b) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r (fiberPoint F b z)},
    φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere

/-- The integral of `φ`, for the surface measure, over the set of all points `z` of the unit sphere
of the fibre over `b` with `ε r * ⟪z, u r⟫ > 0` for every `r`. -/
def orthantIntegral (φ : F.Sph → ℝ) (b : X) (u : κ → V) (ε : κ → ℤˣ) : ℝ :=
  ∫ z in {z : sphere (0 : F.fiber b) 1 |
      ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪((z : F.fiber b) : V), u r⟫},
    φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere

/-- The surface area of the unit sphere of the fibre over `b`. -/
def sphereArea (F : ProjectionBundle X V) (b : X) : ℝ :=
  (volume : Measure (F.fiber b)).toSphere.real univ

/-- The projection onto the fibre maps the standard Gaussian of `V` to that of the fibre. -/
theorem map_toFiber_stdGaussian (b : X) :
    (stdGaussian V).map (toFiber F b) = stdGaussian (F.fiber b) :=
  map_stdGaussian_of_idem (F.pr b) (F.fiber b) (F.pr_mem b) (fun _ h => F.mem_fiber.1 h) (F.symm b)

theorem measurable_radial {φ : F.Sph → ℝ} (hφ : Continuous φ) (b : X) :
    Measurable (radial φ b) := by
  rw [show radial φ b = _ from funext (radial_eq_coneExtend φ b)]
  exact (measurable_coneExtend (hφ.comp (continuous_fiberPoint b)).measurable).comp
    (toFiber F b).continuous.measurable

theorem integrable_radial {φ : F.Sph → ℝ} (hφ : Continuous φ) (b : X) :
    Integrable (radial φ b) (stdGaussian V) := by
  obtain ⟨C, hC⟩ := exists_eventually_abs_radial_le hφ b
  exact .of_bound (measurable_radial hφ b).aestronglyMeasurable C (.of_forall hC.self_of_nhds)

private theorem integral_sphere_eq (b : X) {f : sphere (0 : F.fiber b) 1 → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(volume : Measure (F.fiber b)).toSphere =
      sphereArea F b * ∫ x, coneExtend f (toFiber F b x) ∂stdGaussian V := by
  rw [integral_sphere_eq_smul_integral_stdGaussian hf, ← map_toFiber_stdGaussian b,
    integral_map (toFiber F b).continuous.aemeasurable
      (measurable_coneExtend hf).aestronglyMeasurable]
  rfl

/-- **The integral over the sphere of a fibre as an expectation over `V`.** -/
theorem sphereIntegral_eq {φ : F.Sph → ℝ} (hφ : Continuous φ) (b : X) :
    sphereIntegral φ b = sphereArea F b * ∫ x, radial φ b x ∂stdGaussian V := by
  rw [sphereIntegral, integral_sphere_eq b (f := fun z => φ (fiberPoint F b z))
    (hφ.comp (continuous_fiberPoint b)).measurable]
  simp_rw [radial_eq_coneExtend]

/-- **The integral over a region of the sphere as an expectation over `V`.** -/
theorem regionIntegral_eq [Finite κ] {φ : F.Sph → ℝ} (hφ : Continuous φ) (b : X)
    {h : κ → F.Sph → ℝ} (hh : ∀ r, Continuous (h r)) (ε : κ → ℤˣ) :
    regionIntegral φ b h ε = sphereArea F b *
      ∫ x in {x : V | ∀ r, 0 < ((ε r : ℤ) : ℝ) * radial (h r) b x}, radial φ b x
        ∂stdGaussian V := by
  let O : Set (sphere (0 : F.fiber b) 1) :=
    {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r (fiberPoint F b z)}
  let O' : Set V := {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * radial (h r) b x}
  have hm : MeasurableSet O := by
    rw [show O = _ from ofPred_forall _]
    exact MeasurableSet.iInter fun r => (isOpen_lt continuous_const (continuous_const.mul
      ((hh r).comp (continuous_fiberPoint b)))).measurableSet
  have hm' : MeasurableSet O' := by
    rw [show O' = _ from ofPred_forall _]
    exact MeasurableSet.iInter fun r => measurableSet_lt measurable_const
      ((measurable_radial (hh r) b).const_mul _)
  have hφ' : Measurable fun z => φ (fiberPoint F b z) :=
    (hφ.comp (continuous_fiberPoint b)).measurable
  change ∫ z in O, φ (fiberPoint F b z) ∂_ = _ * ∫ x in O', radial φ b x ∂_
  rw [← integral_indicator hm, integral_sphere_eq b (hφ'.indicator hm), ← integral_indicator hm']
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h0 : F.pr b x = 0
  · have h1 : radial φ b x = 0 := dite_eq_left h0
    dsimp only
    rw [coneExtend, dite_eq_left (Subtype.ext h0)]
    by_cases hx : x ∈ O'
    · rw [indicator_of_mem hx, h1]
    · rw [indicator_of_notMem hx]
  · have h4 : toFiber F b x ≠ 0 := fun h' => h0 (congrArg Subtype.val h')
    have h3 (ψ : F.Sph → ℝ) := radial_eq_coneExtend ψ b x
    simp only [coneExtend, dite_eq_right h4] at h3
    dsimp only
    rw [coneExtend, dite_eq_right h4]
    by_cases hx : x ∈ O'
    · rw [indicator_of_mem hx, h3]
      exact indicator_of_mem (s := O) (fun r => by rw [← h3 (h r)]; exact hx r) _
    · rw [indicator_of_notMem hx]
      exact indicator_of_notMem (s := O) (fun h' => hx fun r => by rw [h3 (h r)]; exact h' r) _

theorem orthantIntegral_eq_regionIntegral (φ : F.Sph → ℝ) (b : X) (u : κ → V) (ε : κ → ℤˣ) :
    orthantIntegral φ b u ε = regionIntegral φ b (fun r z => ⟪z.vec, u r⟫) ε := rfl

/-- A nonzero vector is orthogonal to almost no vector. -/
theorem ae_inner_ne_zero {u : V} (hu : u ≠ 0) : ∀ᵐ x ∂stdGaussian V, ⟪x, u⟫ ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (Gaussian.stdGaussian_setOf_inner_eq hu 0)
  exact (real_inner_comm _ _).trans (not_not.1 hx)

/-- If the fibre over `b` is not zero, then almost every vector has a nonzero projection. -/
theorem ae_pr_ne_zero {b : X} {u : V} (hu : u ∈ F.fiber b) (h0 : u ≠ 0) :
    ∀ᵐ x ∂stdGaussian V, F.pr b x ≠ 0 := by
  filter_upwards [ae_inner_ne_zero h0] with x hx h
  rw [← F.mem_fiber.1 hu, ← F.symm, h, inner_zero_left] at hx
  exact hx rfl

/-- A set of points of the sphere of a nonzero fibre that is a null set for the surface measure is a
null set for the distribution of `P_b x / ‖P_b x‖`. -/
theorem ae_radial_ne_zero {b : X} (hb : F.fiber b ≠ ⊥) {h : F.Sph → ℝ} (hh : Continuous h)
    (h0 : ∀ᵐ z ∂(volume : Measure (F.fiber b)).toSphere, h (fiberPoint F b z) ≠ 0) :
    ∀ᵐ x ∂stdGaussian V, radial h b x ≠ 0 := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have : Nontrivial (F.fiber b) := (Submodule.nontrivial_iff_ne_bot).2 hb
  let N : Set (sphere (0 : F.fiber b) 1) := {z | h (fiberPoint F b z) = 0}
  have hN : MeasurableSet N :=
    (isClosed_eq (hh.comp (continuous_fiberPoint b)) continuous_const).measurableSet
  have hN0 : (volume : Measure (F.fiber b)).toSphere N = 0 := by
    refine (measure_congr ?_).trans measure_empty
    exact h0.mono fun z hz => ⟨fun h' => hz h', fun h' => h'.elim⟩
  have harea : sphereArea F b ≠ 0 := by
    rw [sphereArea, measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _),
      measure_ne_top _ _⟩
  have hone : Measurable (N.indicator (1 : sphere (0 : F.fiber b) 1 → ℝ)) :=
    measurable_one.indicator hN
  have h1 := integral_sphere_eq b hone
  rw [integral_indicator_one hN, measureReal_def, hN0, ENNReal.toReal_zero, eq_comm,
    mul_eq_zero, or_iff_right harea, integral_eq_zero_iff_of_nonneg] at h1
  · filter_upwards [h1, ae_pr_ne_zero hu hu0] with x hx hx0 hx1
    have h4 : toFiber F b x ≠ 0 := fun h' => hx0 (congrArg Subtype.val h')
    rw [radial_eq_coneExtend, coneExtend, dite_eq_right h4] at hx1
    rw [coneExtend, dite_eq_right h4, indicator_of_mem (s := N) hx1] at hx
    exact one_ne_zero hx
  · intro x
    dsimp only
    rw [coneExtend]
    split_ifs
    · exact le_rfl
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
  · refine .of_bound ((measurable_coneExtend hone).comp
      (toFiber F b).continuous.measurable).aestronglyMeasurable 1 (.of_forall fun x => ?_)
    rw [coneExtend]
    split_ifs
    · simp
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      simp

end TopComb.MassAssignments
