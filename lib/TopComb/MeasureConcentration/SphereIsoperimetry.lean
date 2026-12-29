module

public import TopComb.MeasureConcentration.Neighbourhoods
public import TopComb.MeasureConcentration.SphericalCaps
public import TopComb.MeasureConcentration.TwoPointSymmetrization
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# The isoperimetric inequality on the sphere

Let `P` be the uniform probability measure on the unit sphere of a Euclidean space `E`. Among the
sets of a given measure the spherical caps `⟪v, u⟫ ≥ c` have the closed `t`-neighbourhoods of the
smallest measure.

The proof uses two-point symmetrization by the reflections in the hyperplanes through `0`. If `U`
and `V` are disjoint sets of positive measure on the sphere, then some reflection maps a part of `U`
of positive measure to `V`: for a fixed point `x` a set of points `y` of positive measure
corresponds to a set of positive measure of the unit vectors `w` whose reflections map `x` to `y`.

* `TopComb.uniformSphereMeasure_cthickening_cap_le`: the isoperimetric inequality.
* `TopComb.one_sub_uniformSphereMeasure_cthickening_le`: if `P A ≥ 1 / 2`, then
  `1 - P A_t ≤ max (1 - t² / 2) 0 ^ (n - 1) / 2`, where `n ≥ 2` is the dimension of `E`.
* `TopComb.hasConcentration_uniformSphereMeasure_exp`: concentration with the bound
  `2 exp (-n t² / 2)`, for `n ≥ 2`; `TopComb.uniformSphereMeasure_add_le_exp`,
  `TopComb.uniformSphereMeasure_le_sub_exp`, `TopComb.uniformSphereMeasure_le_abs_sub_exp`: Lévy's
  lemma with this exponent.
* `TopComb.closedBall_sphere_eq`, `TopComb.exists_uniformSphereMeasure_cap_eq`: balls are caps, and
  there are caps of every measure.

## References

* E. Schmidt, *Die Brunn-Minkowskische Ungleichung und ihr Spiegelbild sowie die isoperimetrische
  Eigenschaft der Kugel in der euklidischen und nichteuklidischen Geometrie. I*, Math. Nachr. 1
  (1948), 81–157.
* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

@[expose] public section

open Filter MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace TopComb

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection of the sphere that maps `w` to `-w`. -/
private noncomputable def refl (w u : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  Subtype.map ((ℝ ∙ (w : E))ᗮ.reflection) (fun x hx => by simpa using hx) u

private theorem coe_refl (w u : sphere (0 : E) 1) :
    (refl w u : E) = u - (2 * ⟪(w : E), u⟫) • (w : E) := by
  have hw : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  change (ℝ ∙ (w : E))ᗮ.reflection (u : E) = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [hw, two_smul, mul_smul]

private theorem inner_refl (z : E) (w u : sphere (0 : E) 1) :
    ⟪z, (refl w u : E)⟫ = ⟪z, (u : E)⟫ - 2 * ⟪(w : E), u⟫ * ⟪z, (w : E)⟫ := by
  rw [coe_refl, inner_sub_right, inner_smul_right]

private theorem refl_neg (w u : sphere (0 : E) 1) : refl (-w) u = refl w u :=
  Subtype.ext (by simp [coe_refl])

private theorem inner_self_refl (w u : sphere (0 : E) 1) :
    ⟪(w : E), (refl w u : E)⟫ = -⟪(w : E), u⟫ := by
  rw [inner_refl, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 w.2]
  ring

/-- Two different points of the sphere are exchanged by a reflection. -/
private theorem exists_refl_eq {x y : sphere (0 : E) 1} (h : x ≠ y) : ∃ w, refl w x = y := by
  have h1 : (x : E) - y ≠ 0 := sub_ne_zero.2 fun h2 => h (Subtype.ext h2)
  refine ⟨⟨‖(x : E) - y‖⁻¹ • ((x : E) - y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]⟩, Subtype.ext ?_⟩
  have h2 : 2 * ⟪(x : E) - y, (x : E)⟫ = ‖(x : E) - y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 y.2, real_inner_comm]
    ring
  have h3 : ‖(x : E) - y‖ ≠ 0 := norm_ne_zero_iff.2 h1
  rw [coe_refl, inner_smul_left, conj_trivial, mul_left_comm, h2, smul_smul]
  rw [show ‖(x : E) - y‖⁻¹ * ‖(x : E) - y‖ ^ 2 * ‖(x : E) - y‖⁻¹ = 1 by field_simp, one_smul,
    sub_sub_cancel]

end Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isTwoPointReflection_refl (w : sphere (0 : E) 1) :
    IsTwoPointReflection (uniformSphereMeasure E) (refl w) {u | 0 ≤ ⟪(w : E), u⟫} where
  isometry := Isometry.of_dist_eq fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact ((ℝ ∙ (w : E))ᗮ.reflection).dist_map x y
  involutive x := Subtype.ext ((ℝ ∙ (w : E))ᗮ.reflection_reflection x)
  measurePreserving := ⟨((ℝ ∙ (w : E))ᗮ.reflection.continuous.measurable).subtype_map
    fun x hx => by simpa using hx,
    (ℝ ∙ (w : E))ᗮ.reflection.map_uniformSphereMeasure⟩
  isClosed := isClosed_le (by fun_prop) (by fun_prop)
  mem_or x := by
    simp only [Set.mem_ofPred_eq, inner_self_refl]
    rcases le_total 0 ⟪(w : E), (x : E)⟫ with h | h
    exacts [.inl h, .inr (neg_nonneg.2 h)]
  eq_of_mem x hx hx' := by
    simp only [Set.mem_ofPred_eq, inner_self_refl] at hx hx'
    refine Subtype.ext ?_
    rw [coe_refl, le_antisymm (neg_nonneg.1 hx') hx, mul_zero, zero_smul, sub_zero]
  dist_le x hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_refl, mem_sphere_zero_iff_norm.1 y.2,
      mem_sphere_zero_iff_norm.1 (refl w y).2, real_inner_comm]
    nlinarith [mul_nonneg hx hy, real_inner_comm (x : E) (w : E)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_refl :
    Continuous fun p : sphere (0 : E) 1 × sphere (0 : E) 1 => refl p.1 p.2 :=
  continuous_induced_rng.2 <| by
    simp only [Function.comp_def, coe_refl]
    fun_prop

/-- If the set of the unit vectors whose reflections map `x` to a point of `V` has measure `0`, then
so has `V`, for every set `V` of points `y ≠ x`. -/
private theorem uniformSphereMeasure_eq_zero_of_refl {x : sphere (0 : E) 1}
    {V : Set (sphere (0 : E) 1)} (hV : MeasurableSet V) (hx : x ∉ V)
    (h : uniformSphereMeasure E {w | refl w x ∈ V} = 0) : uniformSphereMeasure E V = 0 := by
  have : Nontrivial E := ⟨x, 0, ne_zero_of_mem_unit_sphere x⟩
  set N := {w | refl w x ∈ V} with hN
  have hNm : MeasurableSet N :=
    (continuous_refl.comp (continuous_id.prodMk continuous_const)).measurable hV
  have hcone : ∀ W : Set (sphere (0 : E) 1),
      volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' W : Set E)) ≠ ∞ := fun W => by
    refine ((measure_mono ?_).trans_lt (measure_ball_lt_top (x := (0 : E)) (r := 1))).ne
    rintro _ ⟨r, hr, _, ⟨u, -, rfl⟩, rfl⟩
    simp only [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h1 : volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' N : Set E)) = 0 := by
    have h2 := uniformSphereMeasure_real_mul_volume hNm
    rw [measureReal_def, h, ENNReal.toReal_zero, zero_mul] at h2
    exact (measureReal_eq_zero_iff (hcone N)).1 h2.symm
  -- the cone over `N` is mapped to the cone over `V`
  set G : E → E := fun z => ‖z‖ • (x : E) - (2 * ⟪z, (x : E)⟫ / ‖z‖) • z with hG
  have h2 : volume (G '' (Set.Ioo (0 : ℝ) 1 • ((↑) '' N : Set E))) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun z hz => ?_) h1
    have hz0 : z ≠ 0 := by
      obtain ⟨r, hr, _, ⟨u, -, rfl⟩, rfl⟩ := hz
      exact smul_ne_zero hr.1.ne' (ne_zero_of_mem_unit_sphere u)
    have h3 : DifferentiableAt ℝ (fun z : E => ‖z‖) z := differentiableAt_id.norm ℝ hz0
    have h4 : DifferentiableAt ℝ (fun z : E => 2 * ⟪z, (x : E)⟫) z :=
      (differentiableAt_id.inner ℝ (differentiableAt_const _)).const_mul 2
    have h5 := h4.fun_mul (h3.fun_inv (norm_ne_zero_iff.2 hz0))
    exact ((h3.smul_const _).sub ((h5.congr_of_eventuallyEq (.of_forall fun z =>
      div_eq_mul_inv _ _)).smul differentiableAt_id)).differentiableWithinAt
  have h3 : volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' V : Set E)) = 0 := by
    refine measure_mono_null ?_ h2
    rintro _ ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := exists_refl_eq (fun h => hx (h ▸ hy) : x ≠ y)
    refine ⟨r • (w : E), ⟨r, hr, _, ⟨w, by rwa [hN, Set.mem_ofPred_eq, hw], rfl⟩, rfl⟩, ?_⟩
    have hr0 := hr.1.ne'
    simp only [hG, norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one,
      Real.norm_of_nonneg hr.1.le, inner_smul_left, conj_trivial]
    rw [← hw, coe_refl, smul_sub, smul_smul, smul_smul]
    congr 2
    field_simp
  have h4 := uniformSphereMeasure_real_mul_volume hV
  rw [measureReal_def _ (Set.Ioo (0 : ℝ) 1 • _), h3, ENNReal.toReal_zero] at h4
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ((mul_eq_zero.1 h4).resolve_right
    (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne')

/-- For disjoint sets `U` and `V` of positive measure some reflection maps a part of `U` of positive
measure to `V`. -/
private theorem exists_refl_measure_ne_zero {U V : Set (sphere (0 : E) 1)} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hUV : Disjoint U V) (hU0 : uniformSphereMeasure E U ≠ 0)
    (hV0 : uniformSphereMeasure E V ≠ 0) :
    ∃ w, uniformSphereMeasure E (U ∩ refl w ⁻¹' V) ≠ 0 := by
  by_contra! h
  set P := uniformSphereMeasure E
  set S : Set (sphere (0 : E) 1 × sphere (0 : E) 1) :=
    Prod.snd ⁻¹' U ∩ (fun p => refl p.1 p.2) ⁻¹' V with hS
  have hSm : MeasurableSet S :=
    (measurable_snd hU).inter (continuous_refl.measurable hV)
  have h1 : P.prod P S = 0 := (Measure.measure_prod_null hSm).2 (.of_forall h)
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap hSm,
    Measure.measure_prod_null (measurable_swap hSm)] at h1
  have h2 : ∃ x ∈ U, P (Prod.mk x ⁻¹' (Prod.swap ⁻¹' S)) = 0 := by
    by_contra! h3
    exact hU0 (measure_mono_null (fun x hx => h3 x hx) (ae_iff.1 h1))
  obtain ⟨x, hx, h3⟩ := h2
  refine hV0 (uniformSphereMeasure_eq_zero_of_refl hV (hUV.notMem_of_mem_left hx) ?_)
  refine (congrArg P ?_).trans h3
  ext w
  simp [hS, hx]

/-! ### Caps -/

/-- Every nonempty open set of the sphere has positive measure. -/
private theorem uniformSphereMeasure_pos {U : Set (sphere (0 : E) 1)} (hU : IsOpen U)
    (hU' : U.Nonempty) : 0 < uniformSphereMeasure E U := by
  obtain ⟨u, hu⟩ := hU'
  exact (Measure.mem_support_iff_forall u).1 (support_uniformSphereMeasure (E := E) ▸
    Set.mem_univ u) U (hU.mem_nhds hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point of a cap other than a single point is a limit of interior points of the cap. -/
private theorem exists_dist_lt_inner {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Set.Ioo (-1) 1)
    {u : sphere (0 : E) 1} (hu : c ≤ ⟪v, (u : E)⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : sphere (0 : E) 1, dist y u < ε ∧ c < ⟪v, (y : E)⟫ := by
  rcases hu.lt_or_eq with h | h
  · exact ⟨u, by rwa [dist_self], h⟩
  have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < s ∧ s < min (ε / 2) 1 := exists_between (by positivity)
  have hs1 : s < 1 := hs.trans_le (min_le_right _ _)
  have hs2 : s < ε / 2 := hs.trans_le (min_le_left _ _)
  set z := (u : E) + s • v with hz
  have hsv : ‖s • v‖ = s := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs0.le]
  have h1 : ‖z‖ ≤ 1 + s := by
    have := norm_add_le (u : E) (s • v)
    rwa [hu1, hsv] at this
  have h2 : 1 - s ≤ ‖z‖ := by
    have := norm_sub_le_norm_add (u : E) (s • v)
    rwa [hu1, hsv] at this
  have hz0 : 0 < ‖z‖ := by linarith
  refine ⟨⟨‖z‖⁻¹ • z, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hz0.ne']⟩, ?_, ?_⟩
  · rw [Subtype.dist_eq, dist_eq_norm]
    have h3 : ‖z‖⁻¹ • z - (u : E) = (‖z‖⁻¹ - 1) • z + s • v := by
      rw [sub_smul, one_smul, hz]
      abel
    have h4 : ‖(‖z‖⁻¹ - 1) • z‖ = |1 - ‖z‖| := by
      have h5 : (‖z‖⁻¹ - 1) * ‖z‖ = 1 - ‖z‖ := by rw [sub_mul, inv_mul_cancel₀ hz0.ne', one_mul]
      rw [norm_smul, Real.norm_eq_abs, ← h5, abs_mul, abs_norm]
    change ‖‖z‖⁻¹ • z - (u : E)‖ < ε
    rw [h3]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h4, hsv]
    have h5 : |1 - ‖z‖| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · change c < ⟪v, ‖z‖⁻¹ • z⟫
    rw [inner_smul_right, hz, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv,
      ← h, one_pow, mul_one, ← hz, lt_inv_mul_iff₀ hz0]
    rcases le_total 0 c with h0 | h0 <;> nlinarith [hc.1, hc.2]

/-- The inequality for open neighbourhoods. -/
private theorem uniformSphereMeasure_thickening_cap_le {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : c < 1)
    {A : Set (sphere (0 : E) 1)} (hA : uniformSphereMeasure E {u | c ≤ ⟪v, (u : E)⟫} ≤
      uniformSphereMeasure E A) (t : ℝ) :
    uniformSphereMeasure E (thickening t {u | c ≤ ⟪v, (u : E)⟫}) ≤
      uniformSphereMeasure E (thickening t A) := by
  set P := uniformSphereMeasure E
  set C : Set (sphere (0 : E) 1) := {u | c ≤ ⟪v, (u : E)⟫} with hCdef
  have hC : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hO : IsOpen {u : sphere (0 : E) 1 | c < ⟪v, (u : E)⟫} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hvC : c < ⟪v, v⟫ := by rwa [real_inner_self_eq_norm_sq, hv, one_pow]
  have hA' : A.Nonempty := by
    by_contra! h
    rw [h, measure_empty] at hA
    exact ((uniformSphereMeasure_pos hO ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, hvC⟩).trans_le
      (measure_mono fun u (hu : c < _) => (hu.le : c ≤ _))).not_ge hA
  obtain ⟨B, hB, hB0, hBt⟩ := exists_measure_diff_eq_zero (P := P) isClosed_closure hA'.closure hC
    (hA.trans (measure_mono subset_closure)) fun B hB h1 h2 => by
      obtain ⟨w, hw⟩ := exists_refl_measure_ne_zero (hC.measurableSet.diff hB.measurableSet)
        (hB.measurableSet.diff hC.measurableSet)
        (Set.disjoint_left.2 fun x hx hx' => hx.2 hx'.1) h1 h2
      -- the side of the reflection that contains `v`
      have key : ∀ w : sphere (0 : E) 1, 0 ≤ ⟪v, (w : E)⟫ →
          ∀ x ∈ C, refl w x ∈ {u : sphere (0 : E) 1 | 0 ≤ ⟪(w : E), u⟫} → refl w x ∈ C := by
        intro w hvw x hx hxw
        simp only [Set.mem_ofPred_eq, inner_self_refl] at hxw
        simp only [hCdef, Set.mem_ofPred_eq, inner_refl] at hx ⊢
        nlinarith [mul_nonneg hxw hvw]
      rcases le_total 0 ⟪v, (w : E)⟫ with h3 | h3
      · exact ⟨refl w, _, isTwoPointReflection_refl w, key w h3, hw⟩
      · have h4 : refl (-w) = refl w := funext (refl_neg w)
        refine ⟨refl (-w), _, isTwoPointReflection_refl (-w), key (-w) (by simpa using h3), ?_⟩
        rwa [h4]
  have hCB : C ⊆ B := by
    intro u hu
    by_contra huB
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB.isOpen_compl u huB
    have hball' : ∀ y ∈ ball u ε, y ∉ B := fun y hy => hball hy
    refine (?_ : P (C \ B) ≠ 0) hB0
    rcases le_or_gt c (-1) with hc1 | hc1
    · refine ((uniformSphereMeasure_pos isOpen_ball ⟨u, mem_ball_self hε⟩).trans_le
        (measure_mono (t := C \ B) fun y hy => ⟨?_, hball' y hy⟩)).ne'
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm v (y : E))
      rw [hv, mem_sphere_zero_iff_norm.1 y.2, one_mul] at h1
      exact hc1.trans h1
    · obtain ⟨y, hy, hy'⟩ := exists_dist_lt_inner hv ⟨hc1, hc⟩ hu hε
      exact ((uniformSphereMeasure_pos (isOpen_ball.inter hO) ⟨y, hy, hy'⟩).trans_le
        (measure_mono (t := C \ B) fun y hy =>
          ⟨(show c < _ from hy.2).le, hball' y hy.1⟩)).ne'
  rw [← thickening_closure (s := A)]
  exact (measure_mono (thickening_subset_of_subset t hCB)).trans (hBt t)

/-- **The isoperimetric inequality on the sphere.** Let `C` be the cap of the points `u` with
`⟪v, u⟫ ≥ c`, where `v` is a unit vector, and let `A` be a nonempty set. If `P C ≤ P A`, then the
closed `t`-neighbourhoods satisfy `P C_t ≤ P A_t`. The set `A` need not be measurable; it has to be
nonempty because the cap `{v}` may have measure `0`. -/
theorem uniformSphereMeasure_cthickening_cap_le {v : E} (hv : ‖v‖ = 1) {c : ℝ}
    {A : Set (sphere (0 : E) 1)} (hA' : A.Nonempty)
    (hA : (uniformSphereMeasure E).real {u | c ≤ ⟪v, (u : E)⟫} ≤ (uniformSphereMeasure E).real A)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real (cthickening t {u | c ≤ ⟪v, (u : E)⟫}) ≤
      (uniformSphereMeasure E).real (cthickening t A) := by
  set P := uniformSphereMeasure E
  rcases lt_or_ge c 1 with hc | hc
  · refine le_measureReal_cthickening_of_forall_lt fun r hr => ?_
    have h1 := uniformSphereMeasure_thickening_cap_le hv hc
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hA) r
    exact (measureReal_mono (cthickening_subset_thickening' (ht.trans_lt hr) hr _)).trans
      ((ENNReal.toReal_mono (measure_ne_top _ _) h1).trans
        (measureReal_mono (thickening_subset_cthickening _ _)))
  · -- a cap with at most one point
    obtain ⟨a, ha⟩ := hA'
    have hv1 : ‖v‖ = ‖(a : E)‖ := by rw [hv, mem_sphere_zero_iff_norm.1 a.2]
    set f := (ℝ ∙ (v - (a : E)))ᗮ.reflection with hf
    have hfv : f (a : E) = v := by
      rw [← Submodule.reflection_sub hv1]
      exact Submodule.reflection_reflection _ v
    have h1 : {u : sphere (0 : E) 1 | c ≤ ⟪v, (u : E)⟫} ⊆ {⟨v, mem_sphere_zero_iff_norm.2 hv⟩} := by
      intro u hu
      have h2 : ⟪v, (u : E)⟫ = 1 := le_antisymm (by
        have h3 := real_inner_le_norm v (u : E)
        rwa [hv, mem_sphere_zero_iff_norm.1 u.2, one_mul] at h3) (hc.trans hu)
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hv
        (mem_sphere_zero_iff_norm.1 u.2)).1 h2).symm
    refine (measureReal_mono (cthickening_subset_of_subset t h1)).trans ?_
    refine le_trans (le_of_eq ?_)
      (measureReal_mono (cthickening_subset_of_subset t (Set.singleton_subset_iff.2 ha)))
    rw [← uniformSphereMeasure_real_preimage f isClosed_cthickening.measurableSet]
    refine congrArg _ (Set.ext fun u => ?_)
    rw [Set.mem_preimage, cthickening_singleton _ ht, cthickening_singleton _ ht, mem_closedBall,
      mem_closedBall, Subtype.dist_eq, Subtype.dist_eq]
    change dist (f (u : E)) v ≤ t ↔ dist (u : E) (a : E) ≤ t
    rw [← hfv, f.dist_map]

/-- The closed balls of the sphere are caps: `‖u - v‖ ≤ r` if and only if `⟪v, u⟫ ≥ 1 - r² / 2`. -/
theorem closedBall_sphere_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) :
    closedBall v r = {u : sphere (0 : E) 1 | 1 - r ^ 2 / 2 ≤ ⟪(v : E), (u : E)⟫} := by
  ext u
  rw [mem_closedBall, Set.mem_ofPred_eq, Subtype.dist_eq, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 u.2,
    mem_sphere_zero_iff_norm.1 v.2, real_inner_comm]
  constructor <;> intro h <;> linarith

/-- **Caps of every measure.** For a unit vector `v` in a space of dimension at least `2` and
`0 < p < 1` there is a cap `⟪v, u⟫ ≥ c` of measure `p`. -/
theorem exists_uniformSphereMeasure_cap_eq (hn : 2 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, (uniformSphereMeasure E).real {u | c ≤ ⟪v, (u : E)⟫} = p := by
  have hnt : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hm : Measurable fun u : sphere (0 : E) 1 => ⟪-v, (u : E)⟫ := by fun_prop
  set L := (uniformSphereMeasure E).map fun u : sphere (0 : E) 1 => ⟪-v, (u : E)⟫ with hL
  have : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : NullSingletonClass L := by
    rw [hL, map_inner_uniformSphereMeasure hn, norm_neg, hv]
    simp only [one_mul]
    rw [betaMeasure_map_centered_eq_withDensity]
    infer_instance
  have h := Measure.cdf_quantile L L.continuous_cdf_of_noAtoms hp.1 hp.2
  rw [cdf_eq_real] at h
  generalize L.quantile p = q at h
  rw [hL, map_measureReal_apply hm measurableSet_Iic] at h
  refine ⟨-q, Eq.trans (congrArg _ (Set.ext fun u => ?_)) h⟩
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, inner_neg_left]
  constructor <;> intro h <;> linarith

/-! ### Concentration -/

/-- **Neighbourhoods of sets that cover half of the sphere.** Let `n ≥ 2` be the dimension of `E`.
If `P A ≥ 1 / 2`, then `1 - P A_t ≤ max (1 - t² / 2) 0 ^ (n - 1) / 2` for all `t ≥ 0`. -/
theorem one_sub_uniformSphereMeasure_cthickening_le (hn : 2 ≤ finrank ℝ E)
    {A : Set (sphere (0 : E) 1)} (hA : 1 / 2 ≤ (uniformSphereMeasure E).real A) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - (uniformSphereMeasure E).real (cthickening t A) ≤
      max (1 - t ^ 2 / 2) 0 ^ (finrank ℝ E - 1) / 2 := by
  have hnt : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hA' : A.Nonempty := by
    by_contra! h
    norm_num [h] at hA
  have hneg : {u : sphere (0 : E) 1 | ⟪v, (u : E)⟫ ≤ 0} =
      {u : sphere (0 : E) 1 | 0 ≤ ⟪-v, (u : E)⟫} := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inner_neg_left, neg_nonneg]
  have h1 := uniformSphereMeasure_le_inner (v := -v) (by rwa [norm_neg]) le_rfl zero_le_one
  have h2 := uniformSphereMeasure_cthickening_cap_le (v := -v) (by rwa [norm_neg]) hA'
    ((h1.trans (by simp)).trans hA) ht
  have h3 := (uniformSphereMeasure_compl_cthickening_hemisphere_le hn hv ht).1
  rw [probReal_compl_eq_one_sub isClosed_cthickening.measurableSet, hneg] at h3
  linarith

/-- **Concentration of measure on the sphere** with the exponent `n t² / 2` (J. Matoušek, *Lectures
on Discrete Geometry*, Theorem 14.1.1): the uniform probability measure on the unit sphere of a
space of dimension `n ≥ 2` has concentration with the bound `2 exp (-n t² / 2)`. -/
theorem hasConcentration_uniformSphereMeasure_exp (hn : 2 ≤ finrank ℝ E) :
    HasConcentration (uniformSphereMeasure E) fun t => 2 * Real.exp (-t ^ 2 * finrank ℝ E / 2) := by
  have hnt : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  exact hasConcentration_of_cthickening (by fun_prop) (by simp) fun A _ hA t ht =>
    (one_sub_uniformSphereMeasure_cthickening_le hn hA ht).trans
      (uniformSphereMeasure_compl_cthickening_hemisphere_le hn hv ht).2

section Lipschitz

variable {f : sphere (0 : E) 1 → ℝ} {K : ℝ≥0} {M : ℝ}

/-- **Lévy's lemma**, upper tail, with the exponent `n t² / 2` (J. Matoušek, *Lectures on Discrete
Geometry*, Theorem 14.3.2). Let `f` be a function on the unit sphere of a space of dimension `n ≥ 2`
with the Lipschitz constant `K`, and let `f ≤ M` with probability at least `1 / 2`. Then `f ≥ M + t`
with probability at most `2 exp (-n t² / (2 K²))`. -/
theorem uniformSphereMeasure_add_le_exp (hn : 2 ≤ finrank ℝ E) (hf : LipschitzWith K f)
    (hK : 0 < K) (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | M + t ≤ f x} ≤
      2 * Real.exp (-t ^ 2 * finrank ℝ E / (2 * K ^ 2)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h := (hasConcentration_uniformSphereMeasure_exp hn).measureReal_add_mul_le hf hK hM
    (t := t / K) (by positivity)
  rw [mul_div_cancel₀ _ hK'.ne'] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  field_simp

/-- **Lévy's lemma**, lower tail, with the exponent `n t² / 2`. -/
theorem uniformSphereMeasure_le_sub_exp (hn : 2 ≤ finrank ℝ E) (hf : LipschitzWith K f)
    (hK : 0 < K) (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | f x ≤ M - t} ≤
      2 * Real.exp (-t ^ 2 * finrank ℝ E / (2 * K ^ 2)) := by
  have h := uniformSphereMeasure_add_le_exp hn hf.neg hK (M := -M) (by simpa using hM) ht
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_)) h
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Lévy's lemma**, both tails, with the exponent `n t² / 2`, for a median `M` of `f`. -/
theorem uniformSphereMeasure_le_abs_sub_exp (hn : 2 ≤ finrank ℝ E) (hf : LipschitzWith K f)
    (hK : 0 < K) (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | t ≤ |f x - M|} ≤
      4 * Real.exp (-t ^ 2 * finrank ℝ E / (2 * K ^ 2)) := by
  have h1 : {x | t ≤ |f x - M|} ⊆ {x | M + t ≤ f x} ∪ {x | f x ≤ M - t} := fun x hx =>
    (le_abs.1 (show t ≤ |f x - M| from hx)).imp
      (fun h => show M + t ≤ f x by linarith) fun h => show f x ≤ M - t by linarith
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith [uniformSphereMeasure_add_le_exp hn hf hK hM ht,
    uniformSphereMeasure_le_sub_exp hn hf hK hM' ht]

end Lipschitz

end TopComb
