module

public import TopComb.MetricGluing.ConeAndCylinder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two surfaces that are not homogeneous

The double cone `x² + y² = z²` and the paraboloid `x² + y² = z` in `ℝ³`, with their intrinsic
metrics, are not homogeneous.

* Without the apex the double cone is not connected, but it remains connected without any other
  point (`not_isHomogeneous_doubleCone`).
* On the paraboloid the ball of radius `100` about the lowest point has diameter at most `154`, but
  the ball of the same radius about a point far up has diameter at least `180`, because there the
  meridians are almost straight (`not_isHomogeneous_paraboloid`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.3.3.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

/-! ### Rotations of a surface of revolution -/

section Revolution

variable {K : Set Space3}

/-- The surface `K` is invariant under the rotations about the `z`-axis. -/
private def IsRevolution (K : Set Space3) : Prop :=
  ∀ p ∈ K, ∀ w : ℂ, ‖w‖ = ‖p.fst‖ → point3 w p.snd ∈ K

/-- The rotation of the point `p` by the angle `θ`. -/
private def rotatePoint (hK : IsRevolution K) (p : K) (θ : ℝ) : K :=
  ⟨point3 (Complex.exp (Complex.I * θ) * p.1.fst) p.1.snd, hK p p.2 _ (by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])⟩

private theorem lipschitzWith_rotatePoint (hK : IsRevolution K) (p : K) :
    LipschitzWith (‖p.1.fst‖₊ + 1) (toIntrinsicSpace ∘ rotatePoint hK p) := by
  refine lipschitzWith_toIntrinsicSpace_comp (by positivity) (LipschitzWith.of_dist_le_mul
    fun s t => ?_)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Subtype.dist_eq, dist_space3_sq]
  simp only [rotatePoint, point3_fst, point3_snd, sub_self]
  rw [zero_pow two_ne_zero, add_zero, ← sub_mul, norm_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h : Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t) =
      Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  have h1 : ‖Complex.exp (Complex.I * t)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [h, norm_mul, h1, one_mul, mul_comm, Real.dist_eq]
  push_cast
  gcongr
  · linarith
  · rw [← Complex.ofReal_sub]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Two points of `K` with the same height and the same distance from the axis are joined by a
circle. -/
private theorem exists_rotatePoint_eq (hK : IsRevolution K) (p q : K) (h : ‖q.1.fst‖ = ‖p.1.fst‖)
    (h' : q.1.snd = p.1.snd) : ∃ θ : ℝ, |θ| ≤ Real.pi ∧ rotatePoint hK p θ = q := by
  refine ⟨(q.1.fst / p.1.fst).arg, Complex.abs_arg_le_pi _, Subtype.ext ?_⟩
  change point3 _ _ = q.1
  have h1 : Complex.exp (Complex.I * (q.1.fst / p.1.fst).arg) * p.1.fst = q.1.fst := by
    rcases eq_or_ne p.1.fst 0 with h0 | h0
    · rw [h0, mul_zero, eq_comm, ← norm_eq_zero, h, h0, norm_zero]
    · have h2 := Complex.norm_mul_exp_arg_mul_I (q.1.fst / p.1.fst)
      rw [norm_div, h, div_self (norm_ne_zero_iff.2 h0), Complex.ofReal_one, one_mul,
        mul_comm _ Complex.I] at h2
      rw [h2, div_mul_cancel₀ _ h0]
  rw [h1, ← h']
  rfl

private theorem intrinsicEDist_le_of_norm_eq (hK : IsRevolution K) (p q : K)
    (h : ‖q.1.fst‖ = ‖p.1.fst‖) (h' : q.1.snd = p.1.snd) :
    intrinsicEDist p q ≤ ENNReal.ofReal (4 * (‖p.1.fst‖ + 1)) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rotatePoint_eq hK p q h h'
  have h0 : rotatePoint hK p 0 = p := Subtype.ext (by
    simp only [rotatePoint, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rfl)
  have h1 := lipschitzWith_rotatePoint hK p 0 θ
  rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace, h0] at h1
  refine h1.trans ?_
  rw [edist_dist, ENNReal.ofReal_mul (by norm_num), mul_comm,
    show ((‖p.1.fst‖₊ + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖p.1.fst‖ + 1) by
      rw [← ENNReal.ofReal_coe_nnreal]; simp]
  gcongr
  rw [dist_zero_left, Real.norm_eq_abs]
  exact hθ.trans Real.pi_le_four

end Revolution

/-! ### The double cone -/

/-- The **double cone** `x² + y² = z²` in `ℝ³`. -/
def doubleCone : Set Space3 := {p | ‖p.fst‖ ^ 2 = p.snd ^ 2}

private theorem isRevolution_doubleCone : IsRevolution doubleCone := fun p hp w hw => by
  change ‖w‖ ^ 2 = p.snd ^ 2
  rw [hw]
  exact hp

private def doubleConeRay (q : doubleCone) (t : ℝ) : doubleCone :=
  ⟨t • q.1, by
    change ‖t • q.1.fst‖ ^ 2 = (t • q.1.snd) ^ 2
    have h : ‖q.1.fst‖ ^ 2 = q.1.snd ^ 2 := q.2
    rw [norm_smul, mul_pow, h, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_pow]⟩

private theorem continuous_doubleConeRay (q : doubleCone) :
    Continuous (toIntrinsicSpace ∘ doubleConeRay q) := by
  refine (lipschitzWith_toIntrinsicSpace_comp (C := ‖q.1‖₊ + 1) (by positivity)
    (LipschitzWith.of_dist_le_mul fun s t => ?_)).continuous
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖s • q.1 - t • q.1‖ ≤ _
  rw [← sub_smul, norm_smul, mul_comm, Real.dist_eq, Real.norm_eq_abs]
  push_cast
  gcongr
  linarith

/-- The apex of the double cone. -/
private def apex : doubleCone := ⟨0, by change ‖(0 : ℂ)‖ ^ 2 = (0 : ℝ) ^ 2; simp⟩

private theorem eq_apex_iff (q : doubleCone) : q = apex ↔ q.1.snd = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have h1 : ‖q.1.fst‖ ^ 2 = q.1.snd ^ 2 := q.2
    rw [h, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
    refine Subtype.ext ?_
    change point3 q.1.fst q.1.snd = point3 0 0
    rw [h, h1]

private theorem not_isPreconnected_compl_apex :
    ¬IsPreconnected ({toIntrinsicSpace apex}ᶜ : Set (IntrinsicSpace doubleCone)) := by
  intro h
  let φ : IntrinsicSpace doubleCone → ℝ := fun q => (toIntrinsicSpace.symm q).1.snd
  have hφ : Continuous φ := by
    have h1 : Continuous fun q : doubleCone => q.1.snd := by fun_prop
    exact h1.comp lipschitzWith_toIntrinsicSpace_symm.continuous
  have hcover : ({toIntrinsicSpace apex}ᶜ : Set (IntrinsicSpace doubleCone)) ⊆
      φ ⁻¹' Ioi 0 ∪ φ ⁻¹' Iio 0 := by
    intro q hq
    have h1 : φ q ≠ 0 := fun h0 =>
      hq (toIntrinsicSpace.symm.injective ((eq_apex_iff _).2 h0))
    exact h1.lt_or_gt.symm
  have hne (ε : ℝ) (hε : ε ≠ 0) : ∃ q : doubleCone, q.1.snd = ε :=
    ⟨⟨point3 ε ε, by
      change ‖(ε : ℂ)‖ ^ 2 = ε ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩, rfl⟩
  have hmem (q : doubleCone) (hq : q.1.snd ≠ 0) :
      toIntrinsicSpace q ∈ ({toIntrinsicSpace apex}ᶜ : Set (IntrinsicSpace doubleCone)) :=
    fun h => hq ((eq_apex_iff q).1 (toIntrinsicSpace.injective h))
  obtain ⟨q, hq⟩ := hne 1 one_ne_zero
  obtain ⟨q', hq'⟩ := hne (-1) (by norm_num)
  obtain ⟨z, -, h1, h2⟩ := h _ _ (isOpen_Ioi.preimage hφ) (isOpen_Iio.preimage hφ) hcover
    ⟨toIntrinsicSpace q, hmem q (by rw [hq]; norm_num), by
      change (0 : ℝ) < q.1.snd
      rw [hq]
      exact one_pos⟩
    ⟨toIntrinsicSpace q', hmem q' (by rw [hq']; norm_num), by
      change q'.1.snd < (0 : ℝ)
      rw [hq']
      norm_num⟩
  exact lt_asymm h1 h2

private theorem isPreconnected_compl_singleton (p : doubleCone) (hp : p ≠ apex) :
    IsPreconnected ({toIntrinsicSpace p}ᶜ : Set (IntrinsicSpace doubleCone)) := by
  -- The segment from the apex to a point `q` whose image does not contain `p`.
  have hray (q : doubleCone) (hq : ∀ t ∈ Icc (0 : ℝ) 1, doubleConeRay q t ≠ p) :
      ∃ T ⊆ ({toIntrinsicSpace p}ᶜ : Set (IntrinsicSpace doubleCone)),
        toIntrinsicSpace apex ∈ T ∧ toIntrinsicSpace q ∈ T ∧ IsPreconnected T := by
    refine ⟨(toIntrinsicSpace ∘ doubleConeRay q) '' Icc 0 1, ?_, ⟨0, by simp, ?_⟩,
      ⟨1, by simp, ?_⟩, isPreconnected_Icc.image _ (continuous_doubleConeRay q).continuousOn⟩
    · rintro _ ⟨t, ht, rfl⟩ h
      exact hq t ht (toIntrinsicSpace.injective h)
    · exact congrArg toIntrinsicSpace (Subtype.ext (zero_smul ℝ q.1))
    · exact congrArg toIntrinsicSpace (Subtype.ext (one_smul ℝ q.1))
  refine isPreconnected_of_forall (toIntrinsicSpace apex) fun q' hq' => ?_
  obtain ⟨q, rfl⟩ := toIntrinsicSpace.surjective q'
  have hqp : q ≠ p := fun h => hq' (congrArg toIntrinsicSpace h)
  by_cases hq : ∀ t ∈ Icc (0 : ℝ) 1, doubleConeRay q t ≠ p
  · exact hray q hq
  -- Otherwise first follow the circle through `q` to the opposite point.
  push Not at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hp (Subtype.ext (zero_smul ℝ q.1))
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hqp (Subtype.ext (one_smul ℝ q.1)).symm
  have hq0 : q.1.snd ≠ 0 := by
    intro h
    refine hp ((eq_apex_iff _).2 ?_)
    change t • q.1.snd = 0
    rw [h, smul_zero]
  have hw0 : q.1.fst ≠ 0 := by
    intro h
    have h1 : ‖q.1.fst‖ ^ 2 = q.1.snd ^ 2 := q.2
    rw [h, norm_zero, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at h1
    exact hq0 h1
  let q₂ : doubleCone := rotatePoint isRevolution_doubleCone q Real.pi
  have hq₂ : q₂.1.fst = -q.1.fst := by
    change Complex.exp (Complex.I * Real.pi) * q.1.fst = _
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I, neg_one_mul]
  obtain ⟨T, hT, h0, h1, hTc⟩ := hray q₂ fun s hs h => by
    have h2 : s • q₂.1.fst = t • q.1.fst := congrArg (fun x : doubleCone => x.1.fst) h
    have h3 : s • q.1.snd = t • q.1.snd := congrArg (fun x : doubleCone => x.1.snd) h
    have h4 : s = t := by simpa [hq0] using h3
    rw [hq₂, h4, smul_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h2
    simp [ht0, hw0] at h2
  let S := range (toIntrinsicSpace ∘ rotatePoint isRevolution_doubleCone q)
  have hS : IsPreconnected S :=
    isPreconnected_range (lipschitzWith_rotatePoint isRevolution_doubleCone q).continuous
  refine ⟨T ∪ S, union_subset hT ?_, .inl h0, .inr ⟨0, ?_⟩,
    hTc.union (toIntrinsicSpace q₂) h1 ⟨Real.pi, rfl⟩ hS⟩
  · rintro _ ⟨θ, rfl⟩ h
    have h2 : q.1.snd = t * q.1.snd :=
      congrArg (fun x : doubleCone => x.1.snd) (toIntrinsicSpace.injective h)
    exact ht1 (mul_right_cancel₀ hq0 (h2.symm.trans (one_mul _).symm))
  · refine congrArg toIntrinsicSpace (Subtype.ext ?_)
    change point3 (Complex.exp (Complex.I * (0 : ℝ)) * q.1.fst) q.1.snd = q.1
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rfl

/-- **The double cone `x² + y² = z²` is not homogeneous** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Example 3.3.3). -/
theorem not_isHomogeneous_doubleCone : ¬IsHomogeneous (IntrinsicSpace doubleCone) := by
  intro h
  let p : doubleCone := ⟨point3 1 1, by change ‖(1 : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2; simp⟩
  have hp : p ≠ apex := fun h => one_ne_zero ((eq_apex_iff p).1 h)
  obtain ⟨I, hI⟩ := h (toIntrinsicSpace p) (toIntrinsicSpace apex)
  refine not_isPreconnected_compl_apex ?_
  have h1 := (isPreconnected_compl_singleton p hp).image I I.continuous.continuousOn
  rwa [image_compl_eq I.bijective, image_singleton, hI] at h1

/-! ### The paraboloid -/

/-- The **paraboloid** `x² + y² = z` in `ℝ³`. -/
def paraboloid : Set Space3 := {p | ‖p.fst‖ ^ 2 = p.snd}

private theorem isRevolution_paraboloid : IsRevolution paraboloid := fun p hp w hw => by
  change ‖w‖ ^ 2 = p.snd
  rw [hw]
  exact hp

/-- The point of the paraboloid at distance `|r|` from the axis on the meridian of `e`. -/
private def meridian {e : ℂ} (he : ‖e‖ = 1) (r : ℝ) : paraboloid :=
  ⟨point3 (r * e) (r ^ 2), by
    change ‖(r : ℂ) * e‖ ^ 2 = r ^ 2
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩

/-- The distance along a meridian. -/
private theorem intrinsicEDist_meridian_le {e : ℂ} (he : ‖e‖ = 1) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : intrinsicEDist (meridian he r) (meridian he s) ≤
      ENNReal.ofReal (|r - s| + |r ^ 2 - s ^ 2|) := by
  wlog hrs : r ≤ s generalizing r s
  · rw [intrinsicEDist_comm, abs_sub_comm, abs_sub_comm (r ^ 2)]
    exact this hs hr (le_of_not_ge hrs)
  let m : ℝ → ℝ := fun t => t + t ^ 2
  have hle (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      dist (meridian he x) (meridian he y) ≤ dist (m x) (m y) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [Subtype.dist_eq, dist_space3_sq, Real.dist_eq, sq_abs]
    simp only [meridian, point3_fst, point3_snd, m]
    rw [← sub_mul, norm_mul, he, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have h1 : 0 ≤ (x - y) ^ 2 * (x + y) := by positivity
    nlinarith
  have hm : MonotoneOn m (Icc r s) := fun x hx y _ hxy => by
    have : 0 ≤ x := hr.trans hx.1
    simp only [m]
    gcongr
  have hc : ContinuousOn (meridian he) (Icc r s) := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    unfold point3
    fun_prop
  refine (intrinsicEDist_le_eVariationOn_Icc hrs hc).trans ?_
  have h1 : eVariationOn (meridian he) (Icc r s) ≤ eVariationOn m (Icc r s) := by
    refine iSup_le fun p => le_trans (Finset.sum_le_sum fun i _ => ?_)
      (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc r s } =>
        ∑ i ∈ Finset.range p.1, edist (m (p.2.1 (i + 1))) (m (p.2.1 i))) p)
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hle _ _ (hr.trans (p.2.2.2 _).1) (hr.trans (p.2.2.2 _).1))
  have h3 := hm.eVariationOn_eq (left_mem_Icc.2 hrs) (right_mem_Icc.2 hrs)
  rw [inter_self] at h3
  refine h1.trans (h3.trans_le ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr hrs 2
  rw [abs_sub_comm, abs_sub_comm (r ^ 2), abs_of_nonneg (sub_nonneg.2 hrs),
    abs_of_nonneg (sub_nonneg.2 h2)]
  simp only [m]
  linarith

/-- An upper bound for the distances on the paraboloid. -/
private theorem intrinsicEDist_paraboloid_le (p q : paraboloid) : intrinsicEDist p q ≤
    ENNReal.ofReal (|‖p.1.fst‖ - ‖q.1.fst‖| + |‖p.1.fst‖ ^ 2 - ‖q.1.fst‖ ^ 2|) +
      ENNReal.ofReal (4 * (‖q.1.fst‖ + 1)) := by
  obtain ⟨e, he, hpe⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ (‖p.1.fst‖ : ℂ) * e = p.1.fst :=
    ⟨Complex.exp (p.1.fst.arg * Complex.I), Complex.norm_exp_ofReal_mul_I _,
      Complex.norm_mul_exp_arg_mul_I _⟩
  have hp : meridian he ‖p.1.fst‖ = p := by
    refine Subtype.ext ?_
    change point3 _ _ = p.1
    rw [hpe, show ‖p.1.fst‖ ^ 2 = p.1.snd from p.2]
    rfl
  have h1 := intrinsicEDist_meridian_le he (norm_nonneg p.1.fst) (norm_nonneg q.1.fst)
  rw [hp] at h1
  refine (intrinsicEDist_triangle p (meridian he ‖q.1.fst‖) q).trans (add_le_add h1 ?_)
  rw [intrinsicEDist_comm]
  refine intrinsicEDist_le_of_norm_eq isRevolution_paraboloid q _ ?_ q.2
  change ‖(‖q.1.fst‖ : ℂ) * e‖ = _
  rw [norm_mul, he, mul_one, Complex.norm_real, norm_norm]

/-- The difference of the heights is at most the distance. -/
private theorem abs_sub_snd_le (p q : paraboloid) :
    ENNReal.ofReal |p.1.snd - q.1.snd| ≤ intrinsicEDist p q := by
  refine le_trans ?_ (edist_le_intrinsicEDist p q)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq ?_ dist_nonneg)
  rw [Subtype.dist_eq, dist_space3_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **The paraboloid `x² + y² = z` is not homogeneous** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Example 3.3.3). -/
theorem not_isHomogeneous_paraboloid : ¬IsHomogeneous (IntrinsicSpace paraboloid) := by
  intro h
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  let p := meridian h1 100
  let u := meridian h1 (100 + 0.45)
  let v := meridian h1 (100 - 0.45)
  let o := meridian h1 0
  have hpu : intrinsicEDist p u ≤ ENNReal.ofReal 100 := by
    refine (intrinsicEDist_meridian_le h1 (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    norm_num [abs_of_neg]
  have hpv : intrinsicEDist p v ≤ ENNReal.ofReal 100 := by
    refine (intrinsicEDist_meridian_le h1 (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    norm_num [abs_of_pos]
  have huv : ENNReal.ofReal 180 ≤ intrinsicEDist u v := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (abs_sub_snd_le u v)
    change 180 ≤ |((100 : ℝ) + 0.45) ^ 2 - (100 - 0.45) ^ 2|
    norm_num [abs_of_pos]
  obtain ⟨I, hI⟩ := h (toIntrinsicSpace p) (toIntrinsicSpace o)
  -- The images of `u` and `v` lie in the ball of radius `100` about the lowest point.
  have key (x : paraboloid) (hx : intrinsicEDist p x ≤ ENNReal.ofReal 100) :
      ∃ y : paraboloid, I (toIntrinsicSpace x) = toIntrinsicSpace y ∧ ‖y.1.fst‖ ≤ 10 := by
    obtain ⟨y, hy⟩ := toIntrinsicSpace.surjective (I (toIntrinsicSpace x))
    refine ⟨y, hy.symm, ?_⟩
    have h2 : intrinsicEDist o y = intrinsicEDist p x := by
      rw [← edist_toIntrinsicSpace, ← edist_toIntrinsicSpace, hy, ← hI, I.edist_eq]
    have h3 := (abs_sub_snd_le o y).trans (h2.trans_le hx)
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    have h4 : o.1.snd = 0 := zero_pow two_ne_zero
    have h5 : ‖y.1.fst‖ ^ 2 = y.1.snd := y.2
    rw [h4, zero_sub, abs_neg, ← h5, abs_of_nonneg (sq_nonneg _)] at h3
    nlinarith [norm_nonneg y.1.fst]
  obtain ⟨u', hu', hu⟩ := key u hpu
  obtain ⟨v', hv', hv⟩ := key v hpv
  have h2 : intrinsicEDist u' v' = intrinsicEDist u v := by
    rw [← edist_toIntrinsicSpace, ← edist_toIntrinsicSpace, ← hu', ← hv', I.edist_eq]
  have h3 := huv.trans (h2.symm.trans_le (intrinsicEDist_paraboloid_le u' v'))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hu0 := norm_nonneg u'.1.fst
  have hv0 := norm_nonneg v'.1.fst
  have h4 : |‖u'.1.fst‖ - ‖v'.1.fst‖| ≤ 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : |‖u'.1.fst‖ ^ 2 - ‖v'.1.fst‖ ^ 2| ≤ 100 :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  linarith

end TopComb.MetricGluing
