module

public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.HyperbolicPlane.Motions
public import TopComb.HyperbolicPlane.Trigonometry
public import TopComb.LengthSpaces.UpperBounds
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# The lines of the hyperbolic plane

The lines of the upper half-plane are the images of the unit-speed geodesics `geodesicLine g`,
`g ∈ PSL₂(ℝ)`. This file describes them as Euclidean curves, and shows that all geodesics and all
shortest paths are contained in them.

## Main results

* `range_geodesicLine_eq_vertical_or_circle`, `exists_range_geodesicLine_eq_vertical`,
  `exists_range_geodesicLine_eq_circle`: the lines are the vertical rays and the half circles with
  centre on the real axis.
* `exists_eqOn_geodesicLine`: every geodesic parametrized by arc length is part of a line.
* `geodesicLine_eq_of_eq`: a unit-speed geodesic line is determined by two values.
* `mem_geodesicSegment_iff_dist_add_dist`: the segment between two points.
* `exists_monotoneOn_of_eVariationOn_le`: **uniqueness of shortest paths** among all paths.
* `exists_perpendicular_disjoint`: for two lines that meet there is a perpendicular of the first
  line that does not meet the second one.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.2.
-/

public section

open Set Filter Metric TauCeti.UpperHalfPlane UpperHalfPlane TopComb.LengthSpaces
open Matrix.SpecialLinearGroup (rotation dilation)
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Lines as Euclidean curves -/

/-- The vertical ray through a point is a line. -/
theorem range_geodesicLine_toPoint (A : ℍ) :
    range (geodesicLine (toPoint A)) = {z : ℍ | z.re = A.re} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact re_geodesicLine_toPoint A t
  · intro h
    refine ⟨Real.log (z.im / A.im), UpperHalfPlane.ext (Complex.ext ?_ ?_)⟩
    · exact (re_geodesicLine_toPoint A _).trans h.symm
    · refine (im_geodesicLine_toPoint A _).trans ?_
      rw [Real.exp_log (div_pos z.im_pos A.im_pos), mul_div_cancel₀ _ A.im_ne_zero]
      rfl

/-- Every vertical ray is a line of the hyperbolic plane. -/
theorem exists_range_geodesicLine_eq_vertical (a : ℝ) :
    ∃ g : PSL(2, ℝ), range (geodesicLine g) = {z : ℍ | z.re = a} :=
  ⟨toPoint ⟨⟨a, 1⟩, one_pos⟩, range_geodesicLine_toPoint _⟩

private theorem range_eq_circle {P Q : ℍ} (h : P.re ≠ Q.re) :
    range (geodesicLine (geodesicBetween P Q)) =
      {z : ℍ | dist (z : ℂ) (circleCenter P Q) = dist (P : ℂ) (circleCenter P Q)} := by
  ext z
  rw [mem_range_geodesicLine_geodesicBetween_iff_of_re_ne h, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, mem_ofPred_eq, dist_eq_norm, dist_eq_norm]
  exact pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

/-- Every half circle with centre on the real axis is a line of the hyperbolic plane. -/
theorem exists_range_geodesicLine_eq_circle (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ g : PSL(2, ℝ), range (geodesicLine g) = {z : ℍ | dist (z : ℂ) a = R} := by
  let P : ℍ := ⟨⟨a - 3 / 5 * R, 4 / 5 * R⟩, by positivity⟩
  let Q : ℍ := ⟨⟨a + 3 / 5 * R, 4 / 5 * R⟩, by positivity⟩
  have hPQ : P.re ≠ Q.re := by
    change a - 3 / 5 * R ≠ a + 3 / 5 * R
    linarith
  have h1 : Complex.normSq ((P : ℂ) - a) = R ^ 2 := by
    simp only [P, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : Complex.normSq ((Q : ℂ) - a) = R ^ 2 := by
    simp only [Q, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  refine ⟨geodesicBetween P Q, ?_⟩
  have h3 : dist (P : ℂ) a = R := by
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [dist_eq_norm]
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 h1
  rw [range_eq_circle hPQ, circleCenter_eq_of_normSq_eq hPQ (h1.trans h2.symm), h3]

/-- **The lines of the hyperbolic plane** are vertical rays or half circles with centre on the real
axis. -/
theorem range_geodesicLine_eq_vertical_or_circle (g : PSL(2, ℝ)) :
    (∃ a : ℝ, range (geodesicLine g) = {z : ℍ | z.re = a}) ∨
      ∃ a R : ℝ, 0 < R ∧ range (geodesicLine g) = {z : ℍ | dist (z : ℂ) a = R} := by
  have hne : geodesicLine g 0 ≠ geodesicLine g 1 := fun h ↦
    zero_ne_one (geodesicLine_injective g h)
  by_cases h : (geodesicLine g 0).re = (geodesicLine g 1).re
  · refine .inl ⟨(geodesicLine g 0).re, ?_⟩
    rw [← range_geodesicLine_toPoint]
    refine range_geodesicLine_eq_of_mem hne ⟨0, rfl⟩ ⟨1, rfl⟩ ?_ ?_
    · rw [range_geodesicLine_toPoint]; rfl
    · rw [range_geodesicLine_toPoint]; exact h.symm
  · refine .inr ⟨circleCenter (geodesicLine g 0) (geodesicLine g 1), _, ?_,
      (range_geodesicLine_geodesicBetween_of_mem ⟨0, rfl⟩ ⟨1, rfl⟩ hne).symm.trans
        (range_eq_circle h)⟩
    refine dist_pos.2 fun h1 ↦ ?_
    have h2 := congrArg Complex.im h1
    rw [coe_im, Complex.ofReal_im] at h2
    exact im_ne_zero _ h2

/-! ### Geodesics -/

/-- A unit-speed geodesic line is determined by its values at two parameters. -/
theorem geodesicLine_eq_of_eq {g h : PSL(2, ℝ)} {s t : ℝ} (hst : s ≠ t)
    (hs : geodesicLine g s = geodesicLine h s) (ht : geodesicLine g t = geodesicLine h t) :
    g = h := by
  wlog hlt : s < t generalizing s t
  · exact this hst.symm ht hs (hst.symm.lt_of_le (not_lt.1 hlt))
  have h1 := geodesicBetween_geodesicLine_of_lt g hlt
  rw [hs, ht, geodesicBetween_geodesicLine_of_lt h hlt] at h1
  exact (mul_right_cancel h1).symm

/-- A curve that preserves distances on a set of parameters is part of a line. -/
theorem exists_eqOn_geodesicLine_of_isShortestOn {γ : ℝ → ℍ} {s : Set ℝ} (h : IsShortestOn γ s) :
    ∃ g : PSL(2, ℝ), EqOn γ (geodesicLine g) s := by
  let f : ℍ → ℍ := fun z ↦ γ (Real.log z.im)
  have hlog (t : ℝ) : Real.log (geodesicLine 1 t).im = t := by simp [geodesicLine_one_apply]
  have hf : ∀ x ∈ geodesicLine 1 '' s, ∀ y ∈ geodesicLine 1 '' s, dist (f x) (f y) = dist x y := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [f, hlog]
    rw [h u hu v hv, dist_geodesicLine]
  obtain ⟨g, hg | hg⟩ := exists_smul_or_smul_J_of_dist_eq hf
  · refine ⟨g, fun t ht ↦ ?_⟩
    have h1 := hg _ (mem_image_of_mem _ ht)
    simp only [f, hlog] at h1
    rw [h1, smul_geodesicLine, mul_one]
  · refine ⟨g, fun t ht ↦ ?_⟩
    have h1 := hg _ (mem_image_of_mem _ ht)
    simp only [f, hlog] at h1
    have h2 : J • geodesicLine 1 t = geodesicLine 1 t := by
      rw [← imaginaryAxisReflection_apply, imaginaryAxisReflection_apply_eq_self_iff]
      simp [geodesicLine_one_apply]
    rw [h1, h2, smul_geodesicLine, mul_one]

/-- Geodesics of the hyperbolic plane are shortest paths. -/
theorem isShortestOn_of_isLocalGeodesicOn {γ : ℝ → ℍ} {s : Set ℝ} (hs : s.OrdConnected)
    (h : IsLocalGeodesicOn γ s) : IsShortestOn γ s := by
  have key (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v) : dist (γ u) (γ v) = |u - v| := by
    have h1 : IsLocalGeodesicOn (fun t ↦ γ (t + u)) (Icc 0 (v - u)) := by
      intro t ht
      obtain ⟨ε, hε, h2⟩ := h (t + u) (hs.out hu hv ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine ⟨ε, hε, fun a ha b hb ↦ ?_⟩
      have h3 (c : ℝ) (hc : c ∈ Icc 0 (v - u) ∩ ball t ε) : c + u ∈ s ∩ ball (t + u) ε := by
        refine ⟨hs.out hu hv ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, ?_⟩
        rw [mem_ball, dist_add_right]
        exact hc.2
      rw [h2 _ (h3 a ha) _ (h3 b hb), add_sub_add_right_eq_sub]
    have h4 := IsCATSpace.isShortestOn_of_isLocalGeodesicOn (κ := -1) (sub_nonneg.2 huv)
      (by rw [Real.sqrt_eq_zero_of_nonpos (by norm_num), zero_mul]; exact Real.pi_pos) h1 0
      (left_mem_Icc.2 (sub_nonneg.2 huv)) (v - u) (right_mem_Icc.2 (sub_nonneg.2 huv))
    simp only [zero_add, sub_add_cancel, zero_sub, neg_sub] at h4
    exact h4
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u v hu hv huv
  · rw [dist_comm, abs_sub_comm]
    exact key v u hv hu hvu

/-- **The geodesics of the hyperbolic plane.** Every geodesic parametrized by arc length on an
interval is the restriction of a line `geodesicLine g`. -/
theorem exists_eqOn_geodesicLine {γ : ℝ → ℍ} {s : Set ℝ} (hs : s.OrdConnected)
    (h : IsLocalGeodesicOn γ s) : ∃ g : PSL(2, ℝ), EqOn γ (geodesicLine g) s :=
  exists_eqOn_geodesicLine_of_isShortestOn (isShortestOn_of_isLocalGeodesicOn hs h)

/-! ### Shortest paths -/

/-- A point with the same distances to two different points of a line as a point of the line is
equal to that point. -/
theorem eq_of_dist_eq_of_mem_range {g : PSL(2, ℝ)} {p q w z : ℍ} (hp : p ∈ range (geodesicLine g))
    (hq : q ∈ range (geodesicLine g)) (hw : w ∈ range (geodesicLine g)) (hpq : p ≠ q)
    (h1 : dist z p = dist w p) (h2 : dist z q = dist w q) : z = w := by
  rw [mem_range_geodesicLine_iff] at hp hq hw
  have hne : g⁻¹ • p ≠ g⁻¹ • q := fun h ↦ hpq (smul_left_cancel _ h)
  rcases eq_or_eq_J_smul_of_dist_eq (z := g⁻¹ • z) (w := g⁻¹ • w) hp hq hne
    (by rw [dist_smul, dist_smul, h1]) (by rw [dist_smul, dist_smul, h2]) with h | h
  · exact smul_left_cancel _ h
  · rw [← imaginaryAxisReflection_apply, (imaginaryAxisReflection_apply_eq_self_iff _).2 hw] at h
    exact smul_left_cancel _ h

theorem dist_left_geodesicLine_geodesicBetween (p q : ℍ) (t : ℝ) :
    dist p (geodesicLine (geodesicBetween p q) t) = |t| := by
  have h := dist_geodesicLine (geodesicBetween p q) 0 t
  rwa [geodesicLine_geodesicBetween_zero, zero_sub, abs_neg] at h

theorem dist_geodesicLine_geodesicBetween_right (p q : ℍ) (t : ℝ) :
    dist (geodesicLine (geodesicBetween p q) t) q = |t - dist p q| := by
  have h := dist_geodesicLine (geodesicBetween p q) t (dist p q)
  rwa [geodesicLine_geodesicBetween_dist] at h

/-- If the triangle inequality for `p`, `z`, `q` is an equality, then `z` is the point of the line
through `p` and `q` at the distance `d(p, z)` from `p`. -/
theorem eq_geodesicLine_of_dist_add_dist {p q z : ℍ} (h : dist p z + dist z q = dist p q) :
    z = geodesicLine (geodesicBetween p q) (dist p z) := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [dist_self, dist_comm z p] at h
    have h1 : dist p z = 0 := by linarith
    rw [h1, geodesicLine_geodesicBetween_zero, dist_eq_zero.1 h1]
  · refine eq_of_dist_eq_of_mem_range (mem_range_geodesicLine_geodesicBetween_left p q)
      (mem_range_geodesicLine_geodesicBetween_right p q) ⟨_, rfl⟩ hpq ?_ ?_
    · rw [dist_comm _ p, dist_comm _ p, dist_left_geodesicLine_geodesicBetween,
        abs_of_nonneg dist_nonneg]
    · rw [dist_geodesicLine_geodesicBetween_right,
        abs_of_nonpos (by linarith [dist_nonneg (x := z) (y := q)])]
      linarith

/-- The points of the segment between `p` and `q` are the points `z` with
`d(p, z) + d(z, q) = d(p, q)`. -/
theorem mem_geodesicSegment_iff_dist_add_dist {p q z : ℍ} :
    z ∈ geodesicSegment p q ↔ dist p z + dist z q = dist p q := by
  rw [mem_geodesicSegment_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [dist_left_geodesicLine_geodesicBetween, dist_geodesicLine_geodesicBetween_right,
      abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2])]
    ring
  · intro h
    exact ⟨dist p z, ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := q)]⟩,
      (eq_geodesicLine_of_dist_add_dist h).symm⟩

/-- **Shortest paths are unique.** A path of any kind from `p` to `q` whose length is at most
`d(p, q)` runs monotonically along the segment between `p` and `q`. -/
theorem exists_monotoneOn_of_eVariationOn_le {γ : ℝ → ℍ} {a b : ℝ}
    (h : eVariationOn γ (Icc a b) ≤ edist (γ a) (γ b)) :
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Icc a b) ∧ σ a = 0 ∧ σ b = dist (γ a) (γ b) ∧
      ∀ t ∈ Icc a b, γ t = geodesicLine (geodesicBetween (γ a) (γ b)) (σ t) := by
  -- The triangle inequality is an equality along the path.
  have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (γ a) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ b) ≤ dist (γ a) (γ b) := by
    have h1 := eVariationOn.Icc_add_Icc γ hs.1 hs.2 (mem_univ s)
    have h2 := eVariationOn.Icc_add_Icc γ hst ht.2 (mem_univ t)
    simp only [univ_inter] at h1 h2
    rw [← h1, ← h2, ← add_assoc] at h
    have h3 := (add_le_add (add_le_add
      (eVariationOn.edist_le γ (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1))
      (eVariationOn.edist_le γ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)))
      (eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2))).trans h
    rwa [edist_dist, edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg
      dist_nonneg, ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h3
  refine ⟨fun t ↦ dist (γ a) (γ t), fun s hs t ht hst ↦ ?_, dist_self _, rfl, fun t ht ↦ ?_⟩
  · have h1 := key s t hs ht hst
    have h2 := dist_triangle (γ a) (γ t) (γ b)
    have h3 := dist_nonneg (x := γ s) (y := γ t)
    change dist (γ a) (γ s) ≤ dist (γ a) (γ t)
    linarith
  · refine eq_geodesicLine_of_dist_add_dist (le_antisymm ?_ (dist_triangle _ _ _))
    have h1 := key t t ht ht le_rfl
    rwa [dist_self, add_zero] at h1

/-- The image of a continuous shortest path from `p` to `q` is the segment between `p` and `q`. -/
theorem image_eq_geodesicSegment_of_eVariationOn_le {γ : ℝ → ℍ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (h : eVariationOn γ (Icc a b) ≤ edist (γ a) (γ b)) :
    γ '' Icc a b = geodesicSegment (γ a) (γ b) := by
  obtain ⟨σ, hσ, h0, h1, h2⟩ := exists_monotoneOn_of_eVariationOn_le h
  have h3 (t : ℝ) (ht : t ∈ Icc a b) : σ t = dist (γ a) (γ t) := by
    have h4 : 0 ≤ σ t := h0 ▸ hσ (left_mem_Icc.2 hab) ht ht.1
    have h5 := dist_left_geodesicLine_geodesicBetween (γ a) (γ b) (σ t)
    rw [← h2 t ht, abs_of_nonneg h4] at h5
    exact h5.symm
  have hσc : ContinuousOn σ (Icc a b) :=
    ((continuous_const.dist continuous_id).comp_continuousOn hγ).congr h3
  rw [geodesicSegment_def]
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨σ t, ⟨h0 ▸ hσ (left_mem_Icc.2 hab) ht ht.1, h1 ▸ hσ ht (right_mem_Icc.2 hab) ht.2⟩,
      (h2 t ht).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab hσc (by rwa [h0, h1])
    exact ⟨t, ht, h2 t ht⟩

/-! ### Perpendiculars -/

/-- The line `rotation (π / 4)` is the unit half circle. -/
private theorem normSq_geodesicLine_rotation_pi_div_four (t : ℝ) :
    Complex.normSq (geodesicLine (↑(rotation (Real.pi / 4)) : PSL(2, ℝ)) t : ℂ) = 1 := by
  have h3 : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h6 := Real.exp_pos t
  rw [normSq_geodesicLine_rotation, Real.cos_pi_div_four, Real.sin_pi_div_four, h3]
  exact div_self (by positivity)

/-- **A perpendicular that misses a second line.** Let two different lines `g₁`, `g₂` meet at the
point `g₁(0) = g₂(0)`. Then there is a line `h` that is perpendicular to `g₁` at a point `g₁(s)` and
does not meet `g₂`. -/
theorem exists_perpendicular_disjoint {g₁ g₂ : PSL(2, ℝ)}
    (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0)
    (hne : range (geodesicLine g₁) ≠ range (geodesicLine g₂)) :
    ∃ (h : PSL(2, ℝ)) (s : ℝ), geodesicLine h 0 = geodesicLine g₁ s ∧
      geodesicAngle (g₁ * ↑(dilation s)) h = Real.pi / 2 ∧
      Disjoint (range (geodesicLine h)) (range (geodesicLine g₂)) := by
  have h1 : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, ← geodesicLine_zero, ← h0, geodesicLine_zero, inv_smul_smul]
  obtain ⟨θ, hθ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I h1
  have h2 (t : ℝ) : g₁⁻¹ • geodesicLine g₂ t = geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t := by
    rw [smul_geodesicLine, hθ]
  have hsc : Real.sin θ * Real.cos θ ≠ 0 := by
    intro h
    have h3 (t : ℝ) : geodesicLine g₂ t ∈ range (geodesicLine g₁) := by
      rw [mem_range_geodesicLine_iff, h2, (re_im_geodesicLine_rotation θ t).1, h, zero_mul,
        zero_div]
    exact hne (range_geodesicLine_eq_of_mem (fun h ↦ zero_ne_one (geodesicLine_injective g₂ h))
      (h3 0) (h3 1) ⟨0, rfl⟩ ⟨1, rfl⟩)
  have hs : 0 < Real.sin θ ^ 2 := by
    have := (mul_ne_zero_iff.1 hsc).1
    positivity
  have hc : 0 < Real.cos θ ^ 2 := by
    have := (mul_ne_zero_iff.1 hsc).2
    positivity
  let M : ℝ := Real.cos θ ^ 2 / Real.sin θ ^ 2 + Real.sin θ ^ 2 / Real.cos θ ^ 2
  have hM : 0 < M := by positivity
  have h4 (t : ℝ) :
      Complex.normSq (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t : ℂ) ≤ M := by
    have h5 := Real.exp_pos t
    rw [normSq_geodesicLine_rotation, div_le_iff₀ (cos_sq_add_sin_sq_mul_exp_sq_pos θ t)]
    have h6 : M * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * Real.exp t ^ 2) =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 * Real.exp t ^ 2 +
          (Real.cos θ ^ 2 / Real.sin θ ^ 2 * Real.cos θ ^ 2 +
            Real.sin θ ^ 2 / Real.cos θ ^ 2 * (Real.sin θ ^ 2 * Real.exp t ^ 2)) := by
      have hs' := (mul_ne_zero_iff.1 hsc).1
      have hc' := (mul_ne_zero_iff.1 hsc).2
      simp only [M]
      field_simp
      ring
    rw [h6]
    exact le_add_of_nonneg_right (by positivity)
  let s : ℝ := Real.log (M + 1) / 2
  have hs2 : Real.exp s ^ 2 = M + 1 := by
    rw [← Real.exp_nat_mul]
    simp only [s, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    exact Real.exp_log (by positivity)
  refine ⟨g₁ * ↑(dilation s) * ↑(rotation (Real.pi / 4)), s, ?_, ?_, ?_⟩
  · rw [geodesicLine_zero, mul_smul, pslMk_smul, rotation_smul_I, ← geodesicLine_zero,
      geodesicLine_mul_dilation, add_zero]
  · have h5 := geodesicAngle_mul (g₁ * ↑(dilation s)) 1 ↑(rotation (Real.pi / 4)) (by
      rw [geodesicLine_zero, geodesicLine_zero, one_smul, pslMk_smul, rotation_smul_I])
    rw [mul_one] at h5
    rw [h5, geodesicAngle_one_rotation (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]),
      abs_of_pos (by positivity)]
    ring
  · rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h5 := congrArg (g₁⁻¹ • ·) hv
    simp only [h2] at h5
    rw [mul_assoc, ← smul_geodesicLine, inv_smul_smul, ← smul_geodesicLine] at h5
    have h6 := h4 v
    rw [h5, pslMk_smul, coe_dilation_smul, Complex.normSq_mul,
      normSq_geodesicLine_rotation_pi_div_four, mul_one,
      Complex.normSq_ofReal, ← sq, hs2] at h6
    linarith

end TopComb.HyperbolicPlane
