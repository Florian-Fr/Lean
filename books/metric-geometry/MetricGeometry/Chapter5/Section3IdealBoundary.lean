module

public import TopComb.HyperbolicPlane.Trigonometry
public import TopComb.IdealBoundary.HalfPlaneBoundary
import Mathlib.Tactic.Linarith

/-!
# Chapter 5, Section 3: the ideal boundary of the hyperbolic plane

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.3, pp. 168-170. The disc
model is `ScaledSpace 2 PoincareDisc` with the map `discCoe` to the open unit disc in `ℂ`, and the
isometry `inversionIsometryEquiv` maps the upper half-plane `ℍ` onto it. A parametrized line of `ℍ`
is `geodesicLine g`, `g : PSL(2, ℝ)`.
-/

@[expose] public section

open Set Filter Metric TauCeti TauCeti.UpperHalfPlane TopComb.HadamardSpaces
  TopComb.HyperbolicPlane TopComb.IdealBoundary TopComb.LengthSpaces TopComb.MetricConvergence
  Topology
open _root_.UpperHalfPlane (interiorAngle interiorAngle_nonneg interiorAngle_le_pi)
open scoped NNReal UpperHalfPlane MatrixGroups OnePoint

noncomputable section

namespace MetricGeometry

/-! ### Asymptotic lines -/

/-- Two parametrized lines are **asymptotic** (p. 169) if the distance `d(γ t, σ t)` is bounded for
`t > 0`. -/
def Asymptotic {X : Type*} [PseudoMetricSpace X] (γ σ : ℝ → X) : Prop :=
  ∃ C, ∀ t > 0, dist (γ t) (σ t) ≤ C

/-- To be asymptotic is an equivalence relation (p. 169). -/
theorem statement_asymptotic_equivalence {X : Type*} [PseudoMetricSpace X] :
    Equivalence (Asymptotic (X := X)) where
  refl γ := ⟨0, fun t _ ↦ (dist_self _).le⟩
  symm := fun ⟨C, h⟩ ↦ ⟨C, fun t ht ↦ by rw [dist_comm]; exact h t ht⟩
  trans := fun ⟨C, h⟩ ⟨D, h'⟩ ↦ ⟨C + D, fun t ht ↦
    (dist_triangle _ _ _).trans (add_le_add (h t ht) (h' t ht))⟩

/-- The rays of two lines that start at the parameter `0`. -/
private theorem asymptotic_iff {X : Type*} [PseudoMetricSpace X] (γ σ : ℝ → X) :
    Asymptotic γ σ ↔ AtBoundedDist (fun t : ℝ≥0 ↦ γ t) (fun t : ℝ≥0 ↦ σ t) := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨max C (dist (γ 0) (σ 0)), fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · exact le_max_right _ _
    · exact (h t (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))).trans (le_max_left _ _)
  · rintro ⟨C, h⟩
    exact ⟨C, fun t ht ↦ h ⟨t, ht.le⟩⟩

private theorem isometry_restrict {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : Isometry γ) :
    Isometry fun t : ℝ≥0 ↦ γ t := hγ.comp NNReal.isometry_coe

private theorem tendsto_restrict_iff {f : ℝ → ℂ} {u : ℂ} :
    Tendsto (fun t : ℝ≥0 ↦ f t) atTop (𝓝 u) ↔ Tendsto f atTop (𝓝 u) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)⟩
  refine (h.comp tendsto_real_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, Real.coe_toNNReal t ht]

/-- **Exercise 5.3.22, part 1** (p. 169): two lines of the disc model are asymptotic if and only if
they converge to the same point of the boundary circle for `t → ∞`. -/
theorem exercise_5_3_22_1 {γ σ : ℝ → ScaledSpace 2 PoincareDisc} (hγ : Isometry γ)
    (hσ : Isometry σ) : Asymptotic γ σ ↔ ∃ u : ℂ, ‖u‖ = 1 ∧
      Tendsto (fun t ↦ discCoe (γ t)) atTop (𝓝 u) ∧
      Tendsto (fun t ↦ discCoe (σ t)) atTop (𝓝 u) := by
  rw [asymptotic_iff, atBoundedDist_iff_exists_tendsto_discCoe (isometry_restrict hγ)
    (isometry_restrict hσ)]
  simp only [tendsto_restrict_iff (f := fun t ↦ discCoe (γ t)),
    tendsto_restrict_iff (f := fun t ↦ discCoe (σ t))]

/-- Exercise 5.3.22, part 1, in the upper half-plane: two lines are asymptotic if and only if they
have the same end point in the union of the real line and the point `∞`. -/
theorem exercise_5_3_22_1_halfPlane (g h : PSL(2, ℝ)) :
    Asymptotic (geodesicLine g) (geodesicLine h) ↔ g • (∞ : OnePoint ℝ) = h • ∞ := by
  rw [asymptotic_iff, ← atBoundedDist_lineRay_iff]
  rfl

/-- **Exercise 5.3.22, part 2** (p. 169): for asymptotic lines there is exactly one constant `t₀`
for which the distance of `γ t` and `γ₁ (t + t₀)` tends to `0`. -/
theorem exercise_5_3_22_2 {g h : PSL(2, ℝ)} (H : Asymptotic (geodesicLine g) (geodesicLine h)) :
    ∃! t₀ : ℝ, Tendsto (fun t ↦ dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop (𝓝 0) := by
  obtain ⟨t₀, L, h1, -⟩ := exists_tendsto_exp_mul_dist ((exercise_5_3_22_1_halfPlane g h).1 H)
  refine ⟨t₀, h1, fun s hs ↦ ?_⟩
  have h2 : Tendsto (fun _ : ℝ ↦ |s - t₀|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) (by simpa using hs.add h1)
    have h3 := dist_triangle_left (geodesicLine h (t + s)) (geodesicLine h (t + t₀))
      (geodesicLine g t)
    rwa [(isometry_geodesicLine h).dist_eq, Real.dist_eq, add_sub_add_left_eq_sub] at h3
  exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2))

/-- **Exercise 5.3.22, part 3** (p. 169), with the factor `exp t`: for different asymptotic lines
and the constant `t₀` of part 2, the product of `exp t` and the distance has a finite positive
limit. -/
theorem exercise_5_3_22_3 {g h : PSL(2, ℝ)} (H : Asymptotic (geodesicLine g) (geodesicLine h))
    (hgh : range (geodesicLine g) ≠ range (geodesicLine h)) {t₀ : ℝ}
    (ht₀ : Tendsto (fun t ↦ dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop (𝓝 0)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto
      (fun t ↦ Real.exp t * dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop (𝓝 L) := by
  obtain ⟨s, L, h1, h2, h3, h4⟩ :=
    exists_tendsto_exp_mul_dist ((exercise_5_3_22_1_halfPlane g h).1 H)
  obtain rfl : t₀ = s := (exercise_5_3_22_2 H).unique ht₀ h1
  exact ⟨L, h3.lt_of_ne' fun h ↦ hgh (h4.1 h), h2⟩

/-- With the factor `exp (-t)` in place of `exp t` the limit in part 3 is always `0`. -/
theorem exercise_5_3_22_3_neg {g h : PSL(2, ℝ)} {t₀ : ℝ}
    (ht₀ : Tendsto (fun t ↦ dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Real.exp (-t) * dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop
      (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul ht₀

/-- **The asymptotic line through a point** (p. 170): through every point `p` there is exactly one
line that is asymptotic to a given line, and also exactly one line that is asymptotic to the given
line with the opposite orientation. -/
theorem statement_existsUnique_asymptotic_line (g : PSL(2, ℝ)) (p : ℍ) :
    (∃! h : PSL(2, ℝ), geodesicLine h 0 = p ∧ Asymptotic (geodesicLine g) (geodesicLine h)) ∧
      ∃! h : PSL(2, ℝ), geodesicLine h 0 = p ∧
        Asymptotic (fun t ↦ geodesicLine g (-t)) (geodesicLine h) := by
  have h (k : PSL(2, ℝ)) : ∃! h : PSL(2, ℝ), geodesicLine h 0 = p ∧
      Asymptotic (geodesicLine k) (geodesicLine h) := by
    simp only [asymptotic_iff]
    exact existsUnique_geodesicLine_asymptotic k p
  refine ⟨h g, ?_⟩
  have h1 : (fun t ↦ geodesicLine g (-t)) = geodesicLine (g * pslS) :=
    funext fun t ↦ (geodesicLine_mul_pslS g t).symm
  rw [h1]
  exact h _

/-! ### Convergence to points of the ideal boundary -/

/-- **Exercise 5.3.23** (p. 169): let `u` be the end point in the unit circle of the line
`geodesicLine g`. The images in the disc of points `p i` converge to `u` if and only if their
distances to the point `γ 0` of the line tend to infinity and the angles at `γ 0` between the line
and the segments from `γ 0` to `p i` tend to `0`. -/
theorem exercise_5_3_23 {ι : Type*} {l : Filter ι} {p : ι → ℍ} (g : PSL(2, ℝ)) {u : ℂ}
    (hu : Tendsto (fun t ↦ discCoe (inversionIsometryEquiv (geodesicLine g t))) atTop (𝓝 u)) :
    (Tendsto (fun i ↦ dist (geodesicLine g 0) (p i)) l atTop ∧
      Tendsto (fun i ↦ geodesicAngle g (geodesicBetween (geodesicLine g 0) (p i))) l (𝓝 0)) ↔
      Tendsto (fun i ↦ discCoe (inversionIsometryEquiv (p i))) l (𝓝 u) := by
  have h0 : lineRay g 0 = geodesicLine g 0 := by rw [lineRay, NNReal.coe_zero]
  have h1 := tendsto_ideal_iff_interiorAngle (l := l) (z := p) g
  rw [h0] at h1
  rw [← h1, (Bordification.congr inversionIsometryEquiv).isEmbedding.tendsto_nhds_iff]
  have h2 := tendsto_ideal_iff_discCoe (l := l) (z := fun i ↦ inversionIsometryEquiv (p i))
    (ξ := idealBoundaryCongr inversionIsometryEquiv (rayEnd (isometry_lineRay g)))
  have h3 : discEnd (idealBoundaryCongr inversionIsometryEquiv (rayEnd (isometry_lineRay g))) = u :=
    tendsto_nhds_unique (tendsto_discCoe_ray
      (inversionIsometryEquiv.isometry.comp (isometry_lineRay g))) (tendsto_restrict_iff.2 hu)
  rw [h3] at h2
  exact h2

/-- **The hyperbolic plane with its ideal boundary** (pp. 168, 169): with the topology that is
defined by the metric, the union of the hyperbolic plane and the set of classes of asymptotic rays
is homeomorphic to the closed unit disc. The homeomorphism is the inclusion on the points of the
disc, and it maps the class of a ray to the limit of the ray. -/
theorem statement_ideal_boundary_disc :
    ∃ φ : Bordification (ScaledSpace 2 PoincareDisc) ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z, (φ (.point z) : ℂ) = discCoe z) ∧
      ∀ (γ : ℝ≥0 → ScaledSpace 2 PoincareDisc) (hγ : Isometry γ),
        Tendsto (fun t ↦ discCoe (γ t)) atTop (𝓝 (φ (.ideal (rayEnd hγ)) : ℂ)) :=
  ⟨closedBallHomeomorph, fun _ ↦ rfl, fun _ hγ ↦ tendsto_discCoe_ray hγ⟩

/-- **The ideal boundary in the upper half-plane** (p. 169) consists of the real line and one more
point: it is homeomorphic to the one-point compactification of `ℝ`. Points converge to `a : ℝ` if
they do so in `ℂ`, and they converge to the additional point if their absolute values tend to
infinity. -/
theorem statement_ideal_boundary_halfPlane :
    ∃ φ : OnePoint ℝ ≃ₜ IdealBoundary ℍ,
      (∀ (a : ℝ) (p : ℕ → ℍ), Tendsto (fun i ↦ Bordification.point (p i)) atTop
        (𝓝 (.ideal (φ a))) ↔ Tendsto (fun i ↦ (p i : ℂ)) atTop (𝓝 a)) ∧
      ∀ p : ℕ → ℍ, Tendsto (fun i ↦ Bordification.point (p i)) atTop (𝓝 (.ideal (φ ∞))) ↔
        Tendsto (fun i ↦ ‖(p i : ℂ)‖) atTop atTop :=
  ⟨onePointHomeomorph, fun a _ ↦ tendsto_ideal_iff_coe a, fun _ ↦ tendsto_ideal_iff_norm⟩

/-- **The angle at a point that tends to infinity** (p. 169): if the points `a i` tend to infinity,
then the angles at `a i` in the triangles with the fixed vertices `b` and `c` tend to `0`. -/
theorem statement_angle_tendsto_zero {ι : Type*} {l : Filter ι} {a : ι → ℍ} (b c : ℍ)
    (ha : Tendsto (fun i ↦ dist b (a i)) l atTop) :
    Tendsto (fun i ↦ interiorAngle (a i) b c) l (𝓝 0) := by
  have hb : Tendsto (fun i ↦ dist (a i) b) l atTop := by simpa only [dist_comm b] using ha
  have hc : Tendsto (fun i ↦ dist (a i) c) l atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) (tendsto_atTop_add_const_right l (-dist b c) hb)
    linarith [dist_triangle_right (a i) b c]
  have hs : Tendsto (fun i ↦ Real.sinh (dist (a i) b) * Real.sinh (dist (a i) c)) l atTop :=
    (tendsto_atTop_mono (fun i ↦ Real.self_le_sinh_iff.2 dist_nonneg) hb).atTop_mul_atTop₀
      (tendsto_atTop_mono (fun i ↦ Real.self_le_sinh_iff.2 dist_nonneg) hc)
  have h1 : Tendsto (fun i ↦ 1 - Real.cosh (dist b c) /
      (Real.sinh (dist (a i) b) * Real.sinh (dist (a i) c))) l (𝓝 1) := by
    simpa using (hs.const_div_atTop (Real.cosh (dist b c))).const_sub 1
  -- by the law of cosines the cosine of the angle tends to `1`
  have h2 : Tendsto (fun i ↦ Real.cos (interiorAngle (a i) b c)) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
      (.of_forall fun i ↦ Real.cos_le_one _)
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    have h3 := cosh_dist_eq (a i) b c
    have h4 : Real.sinh (dist (a i) b) * Real.sinh (dist (a i) c) ≤
        Real.cosh (dist (a i) b) * Real.cosh (dist (a i) c) :=
      mul_le_mul (Real.sinh_lt_cosh _).le (Real.sinh_lt_cosh _).le
        (Real.sinh_nonneg_iff.2 dist_nonneg) (Real.cosh_pos _).le
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hi]
    linarith
  have h3 := (Real.continuous_arccos.tendsto 1).comp h2
  rw [Real.arccos_one] at h3
  exact h3.congr fun i ↦ Real.arccos_cos (interiorAngle_nonneg _ _ _) (interiorAngle_le_pi _ _ _)

end MetricGeometry
