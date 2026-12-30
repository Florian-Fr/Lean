module

public import TopComb.MetricThickening.CriticalSphere.CriticalDisks
public import TopComb.MetricThickening.WeakTopology

@[expose] public section

/-!
# The third moment of a regular simplex

Let `s` be the vertex set of a regular simplex inscribed in the unit sphere of a Euclidean space `E`
of dimension `d ≥ 1`. The third moment of the uniform measure of `s` in the direction `y` is
`simplexCubic s y = (∑ v ∈ s, ⟪y, v⟫ ^ 3) / (d + 1)`.

* `simplexCubic_le`, `simplexCubic_eq_iff`: on the unit sphere the maximum of this function is
  `(d - 1) / d ^ 2`, and it is attained exactly at the vertices. This is Lemma 2.4 of S. Lim,
  F. Mémoli, Q. Wang, *The first plateau for the Vietoris–Rips coindex of spheres*,
  arXiv:2612.10355, where `d = m + 1`.
* `tensorCube x` is the tensor `x ⊗ x ⊗ x`, written as the bilinear map
  `(u, v) ↦ (⟪x, u⟫ * ⟪x, v⟫) • x`, and `thirdMoment μ` is its integral, the third moment tensor of
  a measure `μ` on the sphere. It is continuous and odd in `μ`.
* `thirdMoment_injective`: the third moment tensor determines an inscribed regular simplex.
-/

noncomputable section

open MeasureTheory Set Topology Real TopComb.Discontinuity TopComb.CriticalSphere
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The cubic function of a regular simplex -/

/-- The third moment of the uniform measure on the vertices of a regular simplex in the direction
`y`, the function `f_P` of arXiv:2612.10355. -/
def simplexCubic (s : Finset (AngSphere E)) (y : E) : ℝ :=
  1 / ((Module.finrank ℝ E : ℝ) + 1) * ∑ v ∈ s, ⟪y, (v : E)⟫ ^ 3

theorem sum_inner_eq_zero_of_regular (hdim : 0 < Module.finrank ℝ E) {s : Finset (AngSphere E)}
    (hs : IsRegularSphereSimplex s) (y : E) : ∑ v ∈ s, ⟪y, (v : E)⟫ = 0 := by
  rw [← inner_sum, sum_eq_zero_of_isRegularSphereSimplex hdim hs, inner_zero_right]

/-- The vertices of an inscribed regular simplex form a tight frame. -/
theorem sum_inner_smul_of_regular [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) (y : E) :
    ∑ v ∈ s, ⟪y, (v : E)⟫ • (v : E) = (1 + 1 / (Module.finrank ℝ E : ℝ)) • y := by
  classical
  refine eq_of_inner_eq_regular hdim hs fun x hx => ?_
  have h0 := sum_inner_eq_zero_of_regular hdim hs y
  rw [← Finset.add_sum_erase _ _ hx] at h0
  rw [inner_sum, ← Finset.add_sum_erase _ _ hx]
  have h : ∑ v ∈ s.erase x, ⟪(x : E), ⟪y, (v : E)⟫ • (v : E)⟫ =
      (∑ v ∈ s.erase x, ⟪y, (v : E)⟫) * (-1 / (Module.finrank ℝ E : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [real_inner_smul_right, hs.2 x hx v (Finset.mem_of_mem_erase hv)
      (Finset.mem_erase.1 hv).1.symm]
  rw [h, eq_neg_of_add_eq_zero_right h0, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, AngSphere.coe_norm, real_inner_comm y (x : E)]
  ring

theorem sum_inner_sq_of_regular [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) (y : AngSphere E) :
    ∑ v ∈ s, ⟪(y : E), (v : E)⟫ ^ 2 = 1 + 1 / (Module.finrank ℝ E : ℝ) := by
  have h := congrArg (fun z => ⟪(y : E), z⟫) (sum_inner_smul_of_regular hdim hs (y : E))
  simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, AngSphere.coe_norm] at h
  simpa [sq] using h

/-- The defect of the cubic function from its maximum is a sum of nonnegative terms. -/
theorem simplexCubic_eq_sub [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) (y : AngSphere E) :
    simplexCubic s (y : E) =
      ((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ) ^ 2 -
        1 / ((Module.finrank ℝ E : ℝ) + 1) * ∑ v ∈ s, (1 - ⟪(y : E), (v : E)⟫) *
          (⟪(y : E), (v : E)⟫ + 1 / (Module.finrank ℝ E : ℝ)) ^ 2 := by
  have h1 := sum_inner_eq_zero_of_regular hdim hs (y : E)
  have h2 := sum_inner_sq_of_regular hdim hs y
  have hc := hs.1
  have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  rw [simplexCubic]
  generalize (Module.finrank ℝ E) = n at *
  have h : ∑ v ∈ s, (1 - ⟪(y : E), (v : E)⟫) * (⟪(y : E), (v : E)⟫ + 1 / (n : ℝ)) ^ 2 =
      -∑ v ∈ s, ⟪(y : E), (v : E)⟫ ^ 3 + (1 - 2 * (1 / (n : ℝ))) * ∑ v ∈ s, ⟪(y : E), (v : E)⟫ ^ 2 +
        (2 * (1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2) * ∑ v ∈ s, ⟪(y : E), (v : E)⟫ +
          (s.card : ℝ) * (1 / (n : ℝ)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← nsmul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h, h1, h2, hc]
  push_cast
  field_simp
  ring

theorem inner_le_one (x y : AngSphere E) : ⟪(x : E), (y : E)⟫ ≤ 1 := by
  simpa using real_inner_le_norm (x : E) (y : E)

/-- **Lemma 2.4 of arXiv:2612.10355**, the maximum: with `d = m + 1` the bound is
`m / (m + 1) ^ 2`. -/
theorem simplexCubic_le [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) (y : AngSphere E) :
    simplexCubic s (y : E) ≤
      ((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ) ^ 2 := by
  rw [simplexCubic_eq_sub hdim hs y]
  refine sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => ?_))
  exact mul_nonneg (sub_nonneg.2 (inner_le_one y v)) (sq_nonneg _)

/-- **Lemma 2.4 of arXiv:2612.10355**, the maximizers: the cubic function attains its maximum on the
sphere exactly at the vertices. -/
theorem simplexCubic_eq_iff [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) (y : AngSphere E) :
    simplexCubic s (y : E) = ((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ) ^ 2 ↔
      y ∈ s := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  have hnn : ∀ v ∈ s, 0 ≤ (1 - ⟪(y : E), (v : E)⟫) *
      (⟪(y : E), (v : E)⟫ + 1 / (Module.finrank ℝ E : ℝ)) ^ 2 := fun v _ =>
    mul_nonneg (sub_nonneg.2 (inner_le_one y v)) (sq_nonneg _)
  rw [simplexCubic_eq_sub hdim hs y, sub_eq_self, mul_eq_zero_iff_left (by positivity),
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h
    by_contra hy
    have hv : ∀ v ∈ s, ⟪(y : E), (v : E)⟫ = -(1 / (Module.finrank ℝ E : ℝ)) := by
      intro v hv
      rcases mul_eq_zero.1 (h v hv) with h' | h'
      · have h1 : (y : E) = v := (inner_eq_one_iff_of_norm_eq_one y.coe_norm v.coe_norm).1
          (sub_eq_zero.1 h').symm
        exact absurd (AngSphere.ext h1 ▸ hv) hy
      · exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h')
    have h0 := sum_inner_eq_zero_of_regular hdim hs (y : E)
    rw [Finset.sum_congr rfl hv, Finset.sum_const, hs.1, nsmul_eq_mul] at h0
    have : (0 : ℝ) < ((Module.finrank ℝ E + 1 : ℕ) : ℝ) * (1 / (Module.finrank ℝ E : ℝ)) := by
      positivity
    linarith
  · intro hy v hv
    by_cases hyv : y = v
    · subst hyv
      simp
    · rw [hs.2 y hy v hv hyv]
      ring

/-- **Lemma 2.4 of arXiv:2612.10355**: the set of maximizers of the cubic function on the sphere is
the set of vertices. -/
theorem setOf_isMaxOn_simplexCubic [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) :
    {y : AngSphere E | IsMaxOn (fun z : AngSphere E => simplexCubic s (z : E)) univ y} = s := by
  ext y
  rw [Finset.mem_coe, ← simplexCubic_eq_iff hdim hs y]
  refine ⟨fun h => le_antisymm (simplexCubic_le hdim hs y) ?_, fun h z _ => ?_⟩
  · obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by rw [hs.1]; omega)
    exact ((simplexCubic_eq_iff hdim hs v).2 hv).ge.trans (h (mem_univ v))
  · exact (simplexCubic_le hdim hs z).trans h.ge

/-! ### The third moment tensor -/

/-- The tensor `x ⊗ x ⊗ x` as the bilinear map `(u, v) ↦ (⟪x, u⟫ * ⟪x, v⟫) • x`. -/
def tensorCube (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (innerSL ℝ x).smulRight ((innerSL ℝ x).smulRight x)

@[simp] theorem tensorCube_apply (x u v : E) :
    tensorCube x u v = (⟪x, u⟫ * ⟪x, v⟫) • x := by
  simp [tensorCube, smul_smul]

theorem tensorCube_neg (x : E) : tensorCube (-x) = -tensorCube x := by
  ext u v
  simp

theorem continuous_tensorCube [FiniteDimensional ℝ E] :
    Continuous (tensorCube : E → E →L[ℝ] E →L[ℝ] E) := by
  refine continuous_clm_apply.2 fun u => continuous_clm_apply.2 fun v => ?_
  simp only [tensorCube_apply]
  fun_prop

/-- The third moment tensor of a measure on the sphere, the map `T_3` of arXiv:2612.10355. -/
def thirdMoment [MeasurableSpace (AngSphere E)] (μ : Measure (AngSphere E)) :
    E →L[ℝ] E →L[ℝ] E :=
  ∫ x, tensorCube (x : E) ∂μ

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)]

theorem continuous_thirdMoment :
    Continuous fun μ : ProbabilityMeasure (AngSphere E) => thirdMoment (μ : Measure (AngSphere E)) :=
  continuous_integral_of_finiteDimensional (continuous_tensorCube.comp AngSphere.continuous_coe)

omit [FiniteDimensional ℝ E] in
/-- The third moment is odd: the antipodal map changes its sign. -/
theorem thirdMoment_map_neg (μ : Measure (AngSphere E)) :
    thirdMoment (μ.map fun x => -x) = -thirdMoment μ := by
  rw [thirdMoment, thirdMoment, ← integral_neg]
  exact ((Homeomorph.neg (AngSphere E)).measurableEmbedding.integral_map _).trans
    (integral_congr_ae (.of_forall fun x => tensorCube_neg (x : E)))

omit [BorelSpace (AngSphere E)] in
/-- The third moment tensor of a finite law gives its third moments in all directions. -/
theorem inner_thirdMoment_toMeasure [MeasurableSingletonClass (AngSphere E)]
    (μ : FiniteProbability (AngSphere E)) (y : E) :
    ⟪thirdMoment μ.toMeasure y y, y⟫ = ∑ x ∈ μ.weights.support, μ.weights x * ⟪y, (x : E)⟫ ^ 3 := by
  have := FiniteDimensional.completeSpace ℝ E
  rw [thirdMoment, FiniteProbability.integral_toMeasure, Finsupp.sum]
  simp only [_root_.sum_apply, _root_.smul_apply, sum_inner, tensorCube_apply,
    real_inner_smul_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_comm y (x : E)]
  ring

/-- The third moment tensor of the uniform law of a regular simplex gives the cubic function. -/
theorem inner_thirdMoment_zeroMeanLaw (hdim : 0 < Module.finrank ℝ E) (ν : zeroMeanLaws E) (y : E) :
    ⟪thirdMoment ν.1.1.toMeasure y y, y⟫ = simplexCubic ν.1.1.weights.support y := by
  rw [inner_thirdMoment_toMeasure, simplexCubic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [weights_of_regular_support hdim (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim ν.2) ν.1.1
    Subset.rfl hx, show sphereMean ν.1.1 = 0 from ν.2]
  simp

omit [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)] in
theorem zeroMeanLaw_eq_of_support_eq (hdim : 0 < Module.finrank ℝ E) {μ ν : zeroMeanLaws E}
    (h : μ.1.1.weights.support = ν.1.1.weights.support) : μ = ν := by
  refine Subtype.ext (Subtype.ext (FiniteProbability.ext (Finsupp.ext fun x => ?_)))
  by_cases hx : x ∈ μ.1.1.weights.support
  · rw [weights_of_regular_support hdim (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim μ.2) μ.1.1
      Subset.rfl hx, show sphereMean μ.1.1 = 0 from μ.2,
      weights_of_regular_support hdim (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim ν.2) ν.1.1
      Subset.rfl (h ▸ hx), show sphereMean ν.1.1 = 0 from ν.2]
  · rw [Finsupp.notMem_support_iff.1 hx, Finsupp.notMem_support_iff.1 (h ▸ hx)]

/-- The third moment tensor determines an inscribed regular simplex. -/
theorem thirdMoment_injective (hdim : 0 < Module.finrank ℝ E) :
    Function.Injective fun ν : zeroMeanLaws E => thirdMoment ν.1.1.toMeasure := by
  intro μ ν h
  refine zeroMeanLaw_eq_of_support_eq hdim (Finset.coe_injective ?_)
  rw [← setOf_isMaxOn_simplexCubic hdim (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim μ.2),
    ← setOf_isMaxOn_simplexCubic hdim (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim ν.2)]
  simp only [← inner_thirdMoment_zeroMeanLaw hdim]
  exact congrArg (fun T : E →L[ℝ] E →L[ℝ] E =>
    {y : AngSphere E | IsMaxOn (fun z : AngSphere E => ⟪T z z, (z : E)⟫) univ y}) h

end Measure

end TopComb.Rips.Plateau
