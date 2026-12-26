module

public import TopComb.HyperbolicPlane.DiscMotions
public import TopComb.HyperbolicPlane.Lines
public import TopComb.HyperbolicPlane.PolarCoordinates
public import TopComb.HyperbolicPlane.Trigonometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment

/-!
# Chapter 5, Section 3: hyperbolic lines

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.2, pp. 167, 168. A
hyperbolic line in the upper half-plane `ℍ` is the image of a geodesic line `geodesicLine g`,
`g : PSL(2, ℝ)`, which is parametrized by arc length.
-/

@[expose] public section

open Set Matrix.SpecialLinearGroup TauCeti TauCeti.UpperHalfPlane TopComb TopComb.HyperbolicPlane
  TopComb.LengthSpaces TopComb.MetricConvergence
open _root_.UpperHalfPlane (geodesicSegment geodesicSegment_def)
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

noncomputable section

namespace MetricGeometry

/-! ### Shortest paths -/

private theorem setOf_dist_add_dist_eq_image {c : ℝ → ScaledSpace 2 PoincareDisc}
    (hc : Isometry c) {u v : ℝ} (huv : u ≤ v) :
    {z | dist (c u) z + dist z (c v) = dist (c u) (c v)} = c '' Icc u v := by
  ext z
  constructor
  · intro hz
    have hz' : dist (c u) z + dist z (c v) = dist (c u) (c v) := hz
    have hd : dist (c u) (c v) = v - u := by
      rw [hc.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
    have h0 : 0 ≤ dist (c u) z := dist_nonneg
    have h1 : 0 ≤ dist z (c v) := dist_nonneg
    refine ⟨u + dist (c u) z, ⟨by linarith, by linarith⟩, ?_⟩
    have h2 : dist (c u) (c (u + dist (c u) z)) = dist (c u) z := by
      rw [hc.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg h0]
    have h3 : dist (c (u + dist (c u) z)) (c v) = v - (u + dist (c u) z) := by
      rw [hc.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    let e := inversionIsometryEquiv.symm
    have h4 := eq_geodesicLine_of_dist_add_dist (p := e (c u)) (q := e (c v)) (z := e z) (by
      simpa only [e.dist_eq] using hz')
    have h5 := eq_geodesicLine_of_dist_add_dist (p := e (c u)) (q := e (c v))
      (z := e (c (u + dist (c u) z))) (by
        simp only [e.dist_eq]
        linarith)
    refine e.injective ?_
    rw [h4, h5, e.dist_eq, e.dist_eq, h2]
  · rintro ⟨w, hw, rfl⟩
    change dist (c u) (c w) + dist (c w) (c v) = dist (c u) (c v)
    rw [hc.dist_eq, hc.dist_eq, hc.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_sub_comm u w, abs_sub_comm w v, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 hw.1),
      abs_of_nonneg (sub_nonneg.2 hw.2), abs_of_nonneg (sub_nonneg.2 huv)]
    ring

private theorem image_geodesicPolar_eq_segment (ρ : ℝ) {u v : ℝ} (huv : u ≤ v) :
    discCoe '' ((fun d ↦ geodesicPolar d ρ) '' Icc u v) =
      segment ℝ (discCoe (geodesicPolar u ρ)) (discCoe (geodesicPolar v ρ)) := by
  have hmono : Monotone fun d : ℝ ↦ Real.tanh (d / 2) := fun x y h ↦
    Real.tanh_strictMono.monotone (by linarith)
  have hcont : Continuous fun d : ℝ ↦ Real.tanh (d / 2) := by fun_prop
  have h1 : (fun d : ℝ ↦ Real.tanh (d / 2)) '' Icc u v =
      Icc (Real.tanh (u / 2)) (Real.tanh (v / 2)) :=
    Subset.antisymm (image_subset_iff.2 fun d hd ↦ ⟨hmono hd.1, hmono hd.2⟩)
      (intermediate_value_Icc huv hcont.continuousOn)
  let f := (LinearMap.toSpanSingleton ℝ ℂ (Complex.exp (ρ * Complex.I))).toAffineMap
  have h2 (d : ℝ) : discCoe (geodesicPolar d ρ) = f (Real.tanh (d / 2)) := by
    rw [discCoe_geodesicPolar]
    exact (Complex.real_smul).symm
  rw [h2, h2, ← image_segment, segment_eq_Icc (hmono huv), ← h1, image_image, image_image]
  exact image_congr fun d _ ↦ h2 d

private theorem image_setOf_dist_add_dist_eq_segment {p q : ScaledSpace 2 PoincareDisc} {v : ℂ}
    (hv : ‖v‖ = 1) {s t : ℝ} (hp : discCoe p = s * v) (hq : discCoe q = t * v) :
    discCoe '' {z | dist p z + dist z q = dist p q} = segment ℝ (discCoe p) (discCoe q) := by
  have hv' : v = Complex.exp (v.arg * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v, hv, Complex.ofReal_one, one_mul]
  have key {p : ScaledSpace 2 PoincareDisc} {s : ℝ} (hp : discCoe p = s * v) :
      p = geodesicPolar (2 * Real.artanh s) v.arg := by
    have h1 := norm_discCoe_lt_one p
    rw [hp, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    refine discCoe_injective ?_
    rw [discCoe_geodesicPolar, mul_div_cancel_left₀ _ two_ne_zero, Real.tanh_artanh h1, ← hv', hp]
  rw [key hp, key hq]
  rcases le_total (2 * Real.artanh s) (2 * Real.artanh t) with h | h
  · rw [← image_geodesicPolar_eq_segment _ h,
      ← setOf_dist_add_dist_eq_image (isometry_geodesicPolar v.arg) h]
  · rw [segment_symm, ← image_geodesicPolar_eq_segment _ h,
      ← setOf_dist_add_dist_eq_image (isometry_geodesicPolar v.arg) h]
    congr 1
    ext z
    simp only [mem_ofPred_eq]
    rw [add_comm, dist_comm (geodesicPolar (2 * Real.artanh s) _) (geodesicPolar _ _),
      dist_comm _ z, dist_comm (geodesicPolar (2 * Real.artanh t) _) z]

private theorem image_symm_geodesicSegment (p q : ScaledSpace 2 PoincareDisc) :
    inversionIsometryEquiv '' geodesicSegment (inversionIsometryEquiv.symm p)
      (inversionIsometryEquiv.symm q) = {z | dist p z + dist z q = dist p q} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := mem_geodesicSegment_iff_dist_add_dist.1 hw
    rw [← inversionIsometryEquiv.dist_eq, ← inversionIsometryEquiv.dist_eq w,
      ← inversionIsometryEquiv.dist_eq (inversionIsometryEquiv.symm p)] at h1
    simpa only [IsometryEquiv.apply_symm_apply, mem_ofPred_eq] using h1
  · intro hz
    refine ⟨inversionIsometryEquiv.symm z, mem_geodesicSegment_iff_dist_add_dist.2 ?_,
      IsometryEquiv.apply_symm_apply _ _⟩
    simpa only [IsometryEquiv.dist_eq, mem_ofPred_eq] using hz

/-- **Lemma 5.3.19** (p. 167): let `p` and `q` be points of a diameter of the disc model. The
Euclidean segment between them is a shortest path, and it is the only one: every curve from `p` to
`q` whose length is not greater than the distance has this segment as its image. -/
theorem lemma_5_3_19 {p q : ScaledSpace 2 PoincareDisc} {v : ℂ} (hv : ‖v‖ = 1) {s t : ℝ}
    (hp : discCoe p = s * v) (hq : discCoe q = t * v) :
    (∃ γ : ℝ → ScaledSpace 2 PoincareDisc, γ 0 = p ∧ γ (dist p q) = q ∧
      IsShortestOn γ (Icc 0 (dist p q)) ∧
      discCoe '' (γ '' Icc 0 (dist p q)) = segment ℝ (discCoe p) (discCoe q)) ∧
    ∀ (γ : ℝ → ScaledSpace 2 PoincareDisc) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
      γ a = p → γ b = q → eVariationOn γ (Icc a b) ≤ edist p q →
      discCoe '' (γ '' Icc a b) = segment ℝ (discCoe p) (discCoe q) := by
  rw [← image_setOf_dist_add_dist_eq_segment hv hp hq, ← image_symm_geodesicSegment]
  constructor
  · refine ⟨inversionIsometryEquiv ∘ geodesicLine (geodesicBetween
      (inversionIsometryEquiv.symm p) (inversionIsometryEquiv.symm q)), ?_, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, geodesicLine_geodesicBetween_zero, IsometryEquiv.apply_symm_apply]
    · rw [Function.comp_apply, ← inversionIsometryEquiv.symm.dist_eq p q,
        geodesicLine_geodesicBetween_dist, IsometryEquiv.apply_symm_apply]
    · intro u _ v _
      rw [(inversionIsometryEquiv.isometry.comp (isometry_geodesicLine _)).dist_eq, Real.dist_eq]
    · rw [image_comp, geodesicSegment_def, IsometryEquiv.dist_eq]
  · rintro γ a b hab hγ rfl rfl h
    have h1 := image_eq_geodesicSegment_of_eVariationOn_le (γ := inversionIsometryEquiv.symm ∘ γ)
      hab (inversionIsometryEquiv.symm.continuous.comp_continuousOn hγ) (by
        simpa only [eVariationOn, Function.comp_apply, IsometryEquiv.edist_eq] using h)
    rw [Function.comp_apply, Function.comp_apply] at h1
    rw [← h1, image_comp, ← image_comp inversionIsometryEquiv,
      inversionIsometryEquiv.self_comp_symm, image_id]

/-- The segments of hyperbolic lines are the shortest paths (p. 167): a curve from `p` to `q` whose
length is not greater than the distance of `p` and `q` has the segment of the line through `p` and
`q` as its image. -/
theorem lemma_5_3_19_segment {γ : ℝ → ℍ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (h : eVariationOn γ (Icc a b) ≤ edist (γ a) (γ b)) :
    γ '' Icc a b = geodesicSegment (γ a) (γ b) :=
  image_eq_geodesicSegment_of_eVariationOn_le hab hγ h

/-! ### Lines -/

private theorem range_subset_of_mem {g h : PSL(2, ℝ)} {p q : ℍ} (hpq : p ≠ q)
    (hp : p ∈ range (geodesicLine g)) (hq : q ∈ range (geodesicLine g))
    (hp' : p ∈ range (geodesicLine h)) (hq' : q ∈ range (geodesicLine h)) :
    range (geodesicLine g) ⊆ range (geodesicLine h) := by
  obtain ⟨s₁, h1⟩ := id hp
  obtain ⟨s₂, h2⟩ := id hq
  obtain ⟨t₁, h3⟩ := id hp'
  obtain ⟨t₂, h4⟩ := id hq'
  have hd : |s₁ - s₂| = |t₁ - t₂| := by
    rw [← Real.dist_eq, ← Real.dist_eq, ← (isometry_geodesicLine g).dist_eq,
      ← (isometry_geodesicLine h).dist_eq, h1, h2, h3, h4]
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, e1, e2⟩ : ∃ t, |s - s₁| = |t - t₁| ∧ |s - s₂| = |t - t₂| := by
    rcases abs_eq_abs.1 hd with hd | hd
    · exact ⟨s - s₁ + t₁, by ring_nf, by congr 1; linarith⟩
    · exact ⟨s₁ - s + t₁, by rw [abs_sub_comm]; ring_nf, by rw [abs_sub_comm]; congr 1; linarith⟩
  refine ⟨t, (eq_of_dist_eq_of_mem_range hp' hq' (mem_range_self t) hpq ?_ ?_).symm⟩
  · rw [← h1, (isometry_geodesicLine g).dist_eq, Real.dist_eq, e1, h1, ← h3,
      (isometry_geodesicLine h).dist_eq, Real.dist_eq]
  · rw [← h2, (isometry_geodesicLine g).dist_eq, Real.dist_eq, e2, h2, ← h4,
      (isometry_geodesicLine h).dist_eq, Real.dist_eq]

/-- Two points and a line (p. 167): exactly one hyperbolic line passes through two distinct
points. -/
theorem lemma_5_3_19_line {p q : ℍ} (hpq : p ≠ q) :
    ∃! S : Set ℍ, (∃ g : PSL(2, ℝ), range (geodesicLine g) = S) ∧ p ∈ S ∧ q ∈ S := by
  have h1 : p ∈ range (geodesicLine (geodesicBetween p q)) :=
    ⟨0, geodesicLine_geodesicBetween_zero p q⟩
  have h2 : q ∈ range (geodesicLine (geodesicBetween p q)) :=
    ⟨dist p q, geodesicLine_geodesicBetween_dist p q⟩
  refine ⟨_, ⟨⟨_, rfl⟩, h1, h2⟩, ?_⟩
  rintro _ ⟨⟨g, rfl⟩, h3, h4⟩
  exact (range_subset_of_mem hpq h3 h4 h1 h2).antisymm (range_subset_of_mem hpq h1 h2 h3 h4)

/-- **Exercise 5.3.20** (p. 167): there are two distinct intersecting lines that do not intersect a
third line. In the upper half-plane the vertical ray `x = 0` and the half circle with centre `0` and
radius `1` have a common point, and both do not meet the vertical ray `x = 2`. -/
theorem exercise_5_3_20 :
    ∃ g₁ g₂ g₃ : PSL(2, ℝ), range (geodesicLine g₁) ≠ range (geodesicLine g₂) ∧
      (range (geodesicLine g₁) ∩ range (geodesicLine g₂)).Nonempty ∧
      Disjoint (range (geodesicLine g₁)) (range (geodesicLine g₃)) ∧
      Disjoint (range (geodesicLine g₂)) (range (geodesicLine g₃)) := by
  obtain ⟨g₁, h₁⟩ := exists_range_geodesicLine_eq_vertical 0
  obtain ⟨g₂, h₂⟩ := exists_range_geodesicLine_eq_circle 0 one_pos
  obtain ⟨g₃, h₃⟩ := exists_range_geodesicLine_eq_vertical 2
  refine ⟨g₁, g₂, g₃, ?_, ?_, ?_, ?_⟩
  · intro h
    have h4 : (⟨2 * Complex.I, by simp⟩ : ℍ) ∈ range (geodesicLine g₂) := by
      rw [← h, h₁]
      change (2 * Complex.I).re = 0
      simp
    rw [h₂] at h4
    have h5 : dist (2 * Complex.I) ((0 : ℝ) : ℂ) = 1 := h4
    norm_num at h5
  · refine ⟨UpperHalfPlane.I, ?_, ?_⟩
    · rw [h₁]
      exact UpperHalfPlane.I_re
    · rw [h₂]
      change dist ((UpperHalfPlane.I : ℍ) : ℂ) _ = 1
      simp
  · rw [h₁, h₃, Set.disjoint_left]
    intro z h h'
    have h1 : z.re = 0 := h
    have h2 : z.re = 2 := h'
    linarith
  · rw [h₂, h₃, Set.disjoint_left]
    intro z h h'
    have h1 : dist (z : ℂ) ((0 : ℝ) : ℂ) = 1 := h
    have h2 : z.re = 2 := h'
    have h3 := Complex.abs_re_le_norm (z : ℂ)
    rw [Complex.ofReal_zero, dist_zero_right] at h1
    rw [h1, UpperHalfPlane.coe_re, h2] at h3
    norm_num at h3

/-- **Exercise 5.3.21** (p. 168): for two distinct intersecting lines there is a line that is
perpendicular to the first line and does not intersect the second one. -/
theorem exercise_5_3_21 {g₁ g₂ : PSL(2, ℝ)}
    (hne : range (geodesicLine g₁) ≠ range (geodesicLine g₂))
    (h : (range (geodesicLine g₁) ∩ range (geodesicLine g₂)).Nonempty) :
    ∃ (g₃ : PSL(2, ℝ)) (s : ℝ), geodesicLine g₃ 0 = geodesicLine g₁ s ∧
      HasAngle (fun t ↦ geodesicLine g₁ (s + t)) (geodesicLine g₃) (Real.pi / 2) ∧
      Disjoint (range (geodesicLine g₃)) (range (geodesicLine g₂)) := by
  obtain ⟨_, ⟨s₁, rfl⟩, s₂, h2⟩ := h
  obtain ⟨g₃, s, h3, h4, h5⟩ := exists_perpendicular_disjoint
    (g₁ := g₁ * ↑(dilation s₁)) (g₂ := g₂ * ↑(dilation s₂))
    (by rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero, h2])
    (by rwa [range_geodesicLine_mul_dilation, range_geodesicLine_mul_dilation])
  rw [range_geodesicLine_mul_dilation] at h5
  rw [geodesicLine_mul_dilation] at h3
  refine ⟨g₃, s₁ + s, h3, ?_, h5⟩
  have h6 := hasAngle_geodesicLine (g₁ := g₁ * ↑(dilation s₁) * ↑(dilation s)) (g₂ := g₃) (by
    rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, h3])
  rw [h4] at h6
  convert h6 using 2 with t
  rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_assoc]

end MetricGeometry
