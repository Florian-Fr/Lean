module

public import TransversalEquipartitions.DegreeProduct

@[expose] public section

/-!
# The product extension in its normal charts

In the normal charts the map is the radial projection of the original map in the base,
and a positive rescaling on each normal block. Interpolating these positive factors to
one does not move the fibre over a point on the equator.
-/

noncomputable section

open Metric Module Set Topology
open TopComb TopComb.Examples

namespace TransversalEquipartitions

variable {a e : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm of the first output component, on a source-tube parameter. -/
def degreeTubeWeight (f : C(Fin 2 → Sphere a, V)) (x : (Fin 2 → Sphere a) × DegreeNormal e) : ℝ :=
  (degreeTubeFactor x 0 * degreeTubeFactor x 1) * ‖f x.1‖

omit [InnerProductSpace ℝ V] in
theorem degreeTubeWeight_pos (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0)
    (x : (Fin 2 → Sphere a) × DegreeNormal e) : 0 < degreeTubeWeight f x :=
  mul_pos (mul_pos (degreeTubeFactor_pos x 0) (degreeTubeFactor_pos x 1)) (norm_pos_iff.2 (hf x.1))

omit [InnerProductSpace ℝ V] in
theorem continuous_degreeTubeWeight (f : C(Fin 2 → Sphere a, V)) :
    Continuous (degreeTubeWeight (e := e) f) := by
  have h i : Continuous (fun x : (Fin 2 → Sphere a) × DegreeNormal e => degreeTubeFactor x i) :=
    (sphereTubeVector.continuous.comp ((continuous_apply i).comp (degreeTubeParams a e).continuous)).norm.inv₀
      fun _ => norm_ne_zero_iff.2 (sphereTubeVector_ne_zero _)
  exact ((h 0).mul (h 1)).mul (f.continuous.comp continuous_fst).norm

/-- The normal component of the extension in the two tube charts. -/
def degreeChartNormal (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0) :
    C((Fin 2 → Sphere a) × DegreeNormal e, DegreeNormal e) :=
  ⟨fun x => (degreeTubeWeight f x)⁻¹ • degreeHigh a e (degreeSourceTube a e x),
    ((continuous_degreeTubeWeight f).inv₀ (fun x => (degreeTubeWeight_pos f hf x).ne')).smul
      ((continuous_degreeHigh a e).comp (degreeSourceTube a e).continuous)⟩

/-- The normal-coordinate expression of the product extension. -/
def degreeChartLift (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0) :
    C((Fin 2 → Sphere a) × DegreeNormal e, sphere (0 : V) 1 × DegreeNormal e) :=
  ((degreeNormalize f hf).comp ContinuousMap.fst).prodMk (degreeChartNormal f hf)

theorem degreeLift_in_charts (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0)
    (x : (Fin 2 → Sphere a) × DegreeNormal e) :
    degreeNormalize (degreeLift f) (degreeLift_ne_zero f hf) (degreeSourceTube a e x) =
      sphereTube (degreeChartLift f hf x) := by
  have h := degreeTubeWeight_pos f hf x
  have hn := norm_ne_zero_iff.2 (hf x.1)
  have he : degreeLift f (degreeSourceTube a e x) =
      degreeTubeWeight f x • sphereTubeVector (degreeChartLift f hf x) := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · change degreeLiftLow f (degreeSourceTube a e x) =
        degreeTubeWeight f x • ((degreeNormalize f hf x.1).1 : V)
      rw [degreeLiftLow_sourceTube, coe_degreeNormalize, smul_smul, degreeTubeWeight,
        mul_assoc, mul_inv_cancel₀ hn, mul_one]
    · change degreeHigh a e (degreeSourceTube a e x) =
        degreeTubeWeight f x • ((degreeTubeWeight f x)⁻¹ • degreeHigh a e (degreeSourceTube a e x))
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  apply Subtype.ext
  rw [sphereTube, coe_degreeNormalize, coe_degreeNormalize, he, norm_smul,
    Real.norm_of_nonneg h.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem degreeLift_fibre_subset (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0)
    (y : sphere (0 : V) 1) :
    degreeNormalize (degreeLift (e := e) f) (degreeLift_ne_zero f hf) ⁻¹' {sphereTube (y, (0 : DegreeNormal e))} ⊆
      range (degreeSourceTube a e) := by
  intro x hx
  have hzero : degreeHigh a e x = 0 := by
    have hs := congrArg (fun z : sphere (0 : WithLp 2 (V × DegreeNormal e)) 1 => (WithLp.ofLp z.1).2)
      (mem_singleton_iff.1 hx)
    rw [coe_degreeNormalize, sphereTube_blocks] at hs
    change ‖degreeLift f x‖⁻¹ • degreeHigh a e x = ‖sphereTubeVector (y, (0 : DegreeNormal e))‖⁻¹ • 0 at hs
    rw [smul_zero] at hs
    exact (smul_eq_zero.1 hs).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (degreeLift_ne_zero f hf x)))
  apply degreeSourceTube_range x
  intro i hi
  have hzi : (degreeSplit a e (x i).1).2 = 0 := by
    ext j
    exact congrArg (fun w : DegreeNormal e => w (i, j)) hzero
  simpa [hi, hzi] using degreeLow_norm_sq x i

/-- Interpolate the normal-coordinate rescalings to the identity. -/
def degreeChartHomotopy (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0) :
    (degreeChartLift (e := e) f hf).Homotopy
      ((degreeNormalize f hf).prodMap (ContinuousMap.id (DegreeNormal e))) where
  toFun p := (degreeNormalize f hf p.2.1,
    (1 - p.1.1) • degreeChartNormal f hf p.2 + p.1.1 • p.2.2)
  continuous_toFun := ((degreeNormalize f hf).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((degreeChartNormal f hf).continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_snd.comp continuous_snd)))
  map_zero_left x := by change (_, (1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = _; simp [degreeChartLift]
  map_one_left x := by change (_, (1 - (1 : ℝ)) • _ + (1 : ℝ) • _) = _; simp; rfl

theorem degreeChartHomotopy_fibre_compact (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0)
    (y : sphere (0 : V) 1) : IsCompact (degreeChartHomotopy f hf ⁻¹' {(y, (0 : DegreeNormal e))}) := by
  let j : unitInterval × (Fin 2 → Sphere a) → unitInterval × ((Fin 2 → Sphere a) × DegreeNormal e) :=
    fun p => (p.1, p.2, 0)
  have hj : Continuous j := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hK : IsCompact (range j) := isCompact_range hj
  refine hK.of_isClosed_subset (isClosed_singleton.preimage (degreeChartHomotopy f hf).continuous) ?_
  rintro ⟨t, x⟩ hx
  have hz : x.2 = 0 := by
    ext ⟨i, k⟩
    have hEq := congrArg (fun w : sphere (0 : V) 1 × DegreeNormal e => w.2 (i, k)) (mem_singleton_iff.1 hx)
    change ((1 - t.1) • ((degreeTubeWeight f x)⁻¹ • degreeHigh a e (degreeSourceTube a e x)) +
      t.1 • x.2) (i, k) = 0 at hEq
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, degreeHigh_sourceTube] at hEq
    have hEq' : ((1 - t.1) * (degreeTubeWeight f x)⁻¹ * degreeTubeFactor x i + t.1) * x.2 (i, k) = 0 := by
      linear_combination hEq
    have hc : 0 < (1 - t.1) * (degreeTubeWeight f x)⁻¹ * degreeTubeFactor x i + t.1 := by
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht, sub_zero, one_mul, add_zero]
        exact mul_pos (inv_pos.2 (degreeTubeWeight_pos f hf x)) (degreeTubeFactor_pos x i)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.2 t.2.2)
          (inv_nonneg.mpr (degreeTubeWeight_pos f hf x).le)) (degreeTubeFactor_pos x i).le) ht
    exact (mul_eq_zero.1 hEq').resolve_left hc.ne'
  exact ⟨(t, x.1), Prod.ext rfl (Prod.ext rfl hz.symm)⟩

end TransversalEquipartitions
