module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TopComb.MetricGluing.Overview

/-!
# Chapter 3, Section 1: a glued region of finite diameter

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 61: Exercise 3.1.8 and
Remark 3.1.9.

The region `cuspRegion` between the `x`-axis and the graph of `e⁻ˣ`, `x ≥ 0`, is glued along its two
infinite edges by `(x, 0) ∼ (x + 1, e⁻⁽ˣ⁺¹⁾)`. Remark 3.1.9 says that such examples arise in
hyperbolic geometry. Here is one way: the map `(x, y) ↦ y eˣ + i eˣ` sends the region onto the part
`{0 ≤ Re z ≤ 1, Im z ≥ 1}` of the upper half-plane, the end of an ideal polygon at the vertex `∞`,
and the gluing becomes the gluing of the two vertical sides by the isometry `z ↦ e z + 1`.

Both sets carry their intrinsic distances (`TopComb.MetricGluing.IntrinsicSpace`), and
`TopComb.MetricGluing.gluingEDist r` is the quotient semi-metric of the relation `r`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal UpperHalfPlane

namespace MetricGeometry

/-- The intrinsic distance of the ends of a Lipschitz path. -/
private theorem edist_toIntrinsicSpace_le {K : Type*} [EMetricSpace K] {γ : ℝ → K} {C : ℝ≥0}
    (h : LipschitzOnWith C γ (Icc 0 1)) :
    edist (toIntrinsicSpace (γ 0)) (toIntrinsicSpace (γ 1)) ≤ C := by
  rw [edist_toIntrinsicSpace]
  refine (intrinsicEDist_le_eVariationOn_Icc zero_le_one h.continuousOn).trans ?_
  refine (h.comp_eVariationOn_le (g := id) (mapsTo_id _)).trans ?_
  have h1 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = 1 := by
    have := (monotoneOn_id (s := Icc (0 : ℝ) 1)).eVariationOn_eq
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [inter_self] at this
    simp [this]
  rw [h1, mul_one]

/-- The common argument for the two gluings: from a point of the first edge one gets to the points
further out by the segments between the edges, which have the total length less than `1`. -/
private theorem gluingEDist_le_four {X : Type*} [PseudoEMetricSpace X] {r : X → X → Prop}
    {a b : ℝ → X} (hr : ∀ x, 0 ≤ x → r (a x) (b (x + 1)))
    (hab : ∀ x, 0 ≤ x → edist (b x) (a x) ≤ ENNReal.ofReal (exp (-x)))
    (haa : ∀ x y, 0 ≤ x → 0 ≤ y → edist (a x) (a y) ≤ ENNReal.ofReal |x - y|)
    (hX : ∀ p, ∃ x, 0 ≤ x ∧ edist p (a x) ≤ 1) (p q : X) : gluingEDist r p q ≤ 4 := by
  have step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
      gluingEDist r (a x) (a (x + m)) ≤ ENNReal.ofReal (1 - (1 / 2) ^ m) := by
    induction m with
    | zero => simp [gluingEDist_self]
    | succ m ih =>
      have hm : 0 ≤ x + m := by positivity
      have h1 : exp (-(x + m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        calc exp (-(x + m + 1)) ≤ exp (-1) ^ (m + 1) := by
              rw [← exp_nat_mul]
              exact exp_le_exp.2 (by push_cast; linarith)
          _ ≤ (1 / 2) ^ (m + 1) := by
              refine pow_le_pow_left₀ (exp_pos _).le ?_ _
              rw [exp_neg, one_div]
              exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
      have h2 : gluingEDist r (a (x + m)) (a (x + m + 1)) ≤
          ENNReal.ofReal ((1 / 2) ^ (m + 1)) := by
        rw [gluingEDist_congr_left (gluingEDist_eq_zero_of_rel (hr _ hm))]
        exact (gluingEDist_le_edist _ _ _).trans
          ((hab _ (by linarith)).trans (ENNReal.ofReal_le_ofReal h1))
      have h3 : (0 : ℝ) ≤ 1 - (1 / 2) ^ m :=
        sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
      push_cast
      rw [← add_assoc]
      refine (gluingEDist_triangle _ _ _ _).trans ((add_le_add ih h2).trans_eq ?_)
      rw [← ENNReal.ofReal_add h3 (by positivity)]
      congr 1
      ring
  have axis {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gluingEDist r (a x) (a y) ≤ 2 := by
    have h1 := Nat.floor_le (sub_nonneg.2 hxy)
    have h2 := Nat.lt_floor_add_one (y - x)
    have h3 : gluingEDist r (a x) (a (x + ⌊y - x⌋₊)) ≤ 1 := (step hx _).trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity)))
    have h4 : gluingEDist r (a (x + ⌊y - x⌋₊)) (a y) ≤ 1 :=
      (gluingEDist_le_edist _ _ _).trans ((haa _ _ (by positivity) (hx.trans hxy)).trans (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)))
    exact (gluingEDist_triangle _ _ _ _).trans ((add_le_add h3 h4).trans_eq one_add_one_eq_two)
  obtain ⟨x, hx, hpx⟩ := hX p
  obtain ⟨y, hy, hqy⟩ := hX q
  have hxy : gluingEDist r (a x) (a y) ≤ 2 := by
    rcases le_total x y with h | h
    · exact axis hx h
    · rw [gluingEDist_comm]; exact axis hy h
  calc gluingEDist r p q ≤ gluingEDist r p (a x) + (gluingEDist r (a x) (a y) +
        gluingEDist r (a y) q) :=
        (gluingEDist_triangle _ _ _ _).trans (add_le_add le_rfl (gluingEDist_triangle _ _ _ _))
    _ ≤ 1 + (2 + 1) := by
        refine add_le_add ((gluingEDist_le_edist _ _ _).trans hpx) (add_le_add hxy ?_)
        rw [gluingEDist_comm]
        exact (gluingEDist_le_edist _ _ _).trans hqy
    _ = 4 := by norm_num

/-! ### The region in the plane -/

/-- The region between the `x`-axis and the graph of `e⁻ˣ`, `x ≥ 0`. -/
def cuspRegion : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ exp (-p 0)}

/-- The point `(x, 0)` of the region is glued to `(x + 1, e⁻⁽ˣ⁺¹⁾)`. -/
def cuspRel (p q : cuspRegion) : Prop :=
  p.1 1 = 0 ∧ q.1 0 = p.1 0 + 1 ∧ q.1 1 = exp (-(p.1 0 + 1))

/-- The point `(x, y)` of the region. -/
noncomputable def cuspPoint (x y : ℝ) (h : 0 ≤ x ∧ 0 ≤ y ∧ y ≤ exp (-x)) : cuspRegion :=
  ⟨!₂[x, y], h⟩

private theorem dist_cuspPoint {x y x' y' : ℝ} (h h') :
    dist (cuspPoint x y h) (cuspPoint x' y' h') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp [cuspPoint, Real.dist_eq, sq_abs]

/-- The intrinsic distance of the ends of a segment in the region. -/
private theorem edist_segment {p q : cuspRegion} {C : ℝ} (hC : √((p.1 0 - q.1 0) ^ 2 +
      (p.1 1 - q.1 1) ^ 2) ≤ C)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + t • (q.1 - p.1) ∈ cuspRegion) :
    edist (toIntrinsicSpace p) (toIntrinsicSpace q) ≤ ENNReal.ofReal C := by
  classical
  let γ : ℝ → cuspRegion := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨_, h t ht⟩ else p
  have hγ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = ⟨_, h t ht⟩ := dite_eq_left ht
  have hd : dist p.1 q.1 ≤ C := by
    rw [EuclideanSpace.dist_eq]; simpa [Real.dist_eq, sq_abs] using hC
  have h0 : γ 0 = p := by rw [hγ (left_mem_Icc.2 zero_le_one)]; exact Subtype.ext (by simp)
  have h1 : γ 1 = q := by rw [hγ (right_mem_Icc.2 zero_le_one)]; exact Subtype.ext (by simp)
  have := edist_toIntrinsicSpace_le (γ := γ) (C := C.toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [hγ hs, hγ ht, Subtype.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
        Real.coe_toNNReal _ (dist_nonneg.trans hd), mul_comm, Real.dist_eq, Real.norm_eq_abs,
        ← dist_eq_norm, dist_comm q.1]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  rwa [h0, h1] at this

/-- **Exercise 3.1.8** (p. 61): the space that is obtained from the region `0 ≤ y ≤ e⁻ˣ`, `x ≥ 0`,
with its intrinsic distance, by gluing `(x, 0)` to `(x + 1, e⁻⁽ˣ⁺¹⁾)` for all `x ≥ 0`, has finite
diameter. The diameter is at most `4`. -/
theorem exercise_3_1_8 (p q : IntrinsicSpace cuspRegion) :
    edist (MetricQuotient.mk (fun p q => cuspRel (toIntrinsicSpace.symm p)
      (toIntrinsicSpace.symm q)) p) (.mk _ q) ≤ 4 := by
  let a : ℝ → cuspRegion := fun x =>
    cuspPoint (max x 0) 0 ⟨le_max_right _ _, le_rfl, (exp_pos _).le⟩
  let b : ℝ → cuspRegion := fun x =>
    cuspPoint (max x 0) (exp (-max x 0)) ⟨le_max_right _ _, (exp_pos _).le, le_rfl⟩
  refine gluingEDist_le_four (a := toIntrinsicSpace ∘ a) (b := toIntrinsicSpace ∘ b) ?_ ?_ ?_ ?_ p q
  · intro x hx
    simp [cuspRel, a, b, cuspPoint, hx, max_eq_left (add_nonneg hx zero_le_one)]
  · intro x hx
    refine edist_segment ?_ fun t ht => ?_
    · simp [a, b, cuspPoint, hx, sqrt_sq (exp_pos _).le]
    · have := exp_pos (-x)
      simp only [cuspRegion, a, b, cuspPoint, max_eq_left hx, mem_ofPred, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, sub_self, mul_zero, add_zero]
      exact ⟨hx, by nlinarith [ht.2], by nlinarith [ht.1]⟩
  · intro x y hx hy
    refine edist_segment ?_ fun t ht => ?_
    · simp [a, cuspPoint, hx, hy, sqrt_sq_eq_abs]
    · simp only [cuspRegion, a, cuspPoint, max_eq_left hx, max_eq_left hy, mem_ofPred,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, sub_self, mul_zero, add_zero]
      exact ⟨by nlinarith [ht.1, ht.2], le_rfl, (exp_pos _).le⟩
  · intro p
    obtain ⟨p, rfl⟩ := toIntrinsicSpace.surjective p
    obtain ⟨h0, h1, h2⟩ := p.2
    refine ⟨p.1 0, h0, ?_⟩
    rw [← ENNReal.ofReal_one]
    refine edist_segment ?_ fun t ht => ?_
    · simp only [a, cuspPoint, max_eq_left h0, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, sub_zero]
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq h1]
      exact h2.trans (exp_le_one_iff.2 (neg_nonpos.2 h0))
    · simp only [cuspRegion, a, cuspPoint, max_eq_left h0, mem_ofPred, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, sub_self, mul_zero, add_zero]
      exact ⟨h0, by nlinarith [ht.2], by nlinarith [ht.1]⟩

/-! ### The region in the hyperbolic plane -/

/-- The part `{0 ≤ Re z ≤ 1, Im z ≥ 1}` of the upper half-plane. -/
def cuspStrip : Set ℍ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ z.im}

/-- The isometry `z ↦ e z + 1` of the hyperbolic plane. -/
noncomputable def cuspIsometry (z : ℍ) : ℍ :=
  (1 : ℝ) +ᵥ ((⟨exp 1, exp_pos 1⟩ : {x : ℝ // 0 < x}) • z)

theorem coe_cuspIsometry (z : ℍ) : (cuspIsometry z : ℂ) = exp 1 * z + 1 := by
  simp [cuspIsometry, add_comm]

theorem isometry_cuspIsometry : Isometry cuspIsometry :=
  (UpperHalfPlane.isometry_real_vadd 1).comp (UpperHalfPlane.isometry_pos_mul _)

/-- The point `z` on the left side of the strip is glued to `e z + 1` on the right side. -/
def cuspStripRel (z w : cuspStrip) : Prop := z.1.re = 0 ∧ w.1 = cuspIsometry z.1

/-- The map `(x, y) ↦ y eˣ + i eˣ`. -/
noncomputable def toCuspStrip : cuspRegion ≃ₜ cuspStrip where
  toFun p := ⟨⟨⟨p.1 1 * exp (p.1 0), exp (p.1 0)⟩, exp_pos _⟩, by
    obtain ⟨h0, h1, h2⟩ := p.2
    refine ⟨mul_nonneg h1 (exp_pos _).le, ?_, one_le_exp h0⟩
    calc p.1 1 * exp (p.1 0) ≤ exp (-p.1 0) * exp (p.1 0) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]⟩
  invFun z := cuspPoint (log z.1.im) (z.1.re / z.1.im) ⟨log_nonneg z.2.2.2,
    div_nonneg z.2.1 z.1.im_pos.le, by
      rw [exp_neg, exp_log z.1.im_pos, ← one_div]
      exact div_le_div_of_nonneg_right z.2.2.1 z.1.im_pos.le⟩
  left_inv p := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact log_exp _
    · exact mul_div_cancel_right₀ _ (exp_pos _).ne'
  right_inv z := by
    refine Subtype.ext (UpperHalfPlane.ext (Complex.ext ?_ ?_))
    · change z.1.re / z.1.im * exp (log z.1.im) = z.1.re
      rw [exp_log z.1.im_pos, div_mul_cancel₀ _ z.1.im_pos.ne']
    · exact exp_log z.1.im_pos
  continuous_toFun := by
    refine Continuous.subtype_mk (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_) _
    have h (i : Fin 2) : Continuous fun p : cuspRegion => p.1 i :=
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h 1).mul (continuous_exp.comp (h 0))).prodMk (continuous_exp.comp (h 0)))
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h1 : Continuous fun z : cuspStrip => z.1.im :=
      UpperHalfPlane.continuous_im.comp continuous_subtype_val
    have h2 : Continuous fun z : cuspStrip => z.1.re :=
      UpperHalfPlane.continuous_re.comp continuous_subtype_val
    fin_cases i
    · exact h1.log fun z => z.1.im_pos.ne'
    · exact h2.div h1 fun z => z.1.im_pos.ne'

/-- The map `(x, y) ↦ y eˣ + i eˣ` carries the one relation to the other. -/
theorem cuspStripRel_iff (p q : cuspRegion) :
    cuspStripRel (toCuspStrip p) (toCuspStrip q) ↔ cuspRel p q := by
  have hre : (toCuspStrip p).1.re = p.1 1 * exp (p.1 0) := rfl
  have h1 : (toCuspStrip q).1 = cuspIsometry (toCuspStrip p).1 ↔
      q.1 1 * exp (q.1 0) = exp 1 * (p.1 1 * exp (p.1 0)) + 1 ∧
        exp (q.1 0) = exp 1 * exp (p.1 0) := by
    rw [UpperHalfPlane.ext_iff, coe_cuspIsometry, Complex.ext_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.one_re, Complex.one_im, add_zero]
    rfl
  rw [cuspStripRel, h1, hre, cuspRel, mul_eq_zero, or_iff_left (exp_pos _).ne']
  refine and_congr_right fun h0 => ?_
  rw [h0, zero_mul, mul_zero, zero_add, ← exp_add, exp_eq_exp, add_comm 1, and_comm]
  refine and_congr_right fun h2 => ?_
  rw [h2, exp_neg, ← mul_eq_one_iff_eq_inv₀ (exp_pos _).ne']

/-- The intrinsic distance of `u + i v` and `u' + i v` in the strip. -/
private theorem edist_horizontal {z w : cuspStrip} (him : z.1.im = w.1.im) {C : ℝ}
    (hC : |z.1.re - w.1.re| / z.1.im ≤ C) :
    edist (toIntrinsicSpace z) (toIntrinsicSpace w) ≤ ENNReal.ofReal C := by
  classical
  have hv := z.1.im_pos
  have hre {t : ℝ} : (((t * (w.1.re - z.1.re)) +ᵥ z.1 : ℍ)).re = t * (w.1.re - z.1.re) + z.1.re :=
    UpperHalfPlane.vadd_re _ _
  have him' {t : ℝ} : (((t * (w.1.re - z.1.re)) +ᵥ z.1 : ℍ)).im = z.1.im :=
    UpperHalfPlane.vadd_im _ _
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((t * (w.1.re - z.1.re)) +ᵥ z.1 : ℍ) ∈ cuspStrip := by
    obtain ⟨h1, h2, h3⟩ := z.2
    obtain ⟨h4, h5, -⟩ := w.2
    refine ⟨?_, ?_, h3.trans_eq him'.symm⟩ <;> rw [hre] <;> nlinarith [ht.1, ht.2]
  let γ : ℝ → cuspStrip := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨_, hmem t ht⟩ else z
  have hγ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = ⟨_, hmem t ht⟩ := dite_eq_left ht
  have hC0 : 0 ≤ C := (div_nonneg (abs_nonneg _) hv.le).trans hC
  have h0 : γ 0 = z := by rw [hγ (left_mem_Icc.2 zero_le_one)]; exact Subtype.ext (by simp)
  have h1 : γ 1 = w := by
    rw [hγ (right_mem_Icc.2 zero_le_one)]
    refine Subtype.ext (UpperHalfPlane.ext (Complex.ext ?_ (him'.trans him)))
    exact hre.trans (by rw [one_mul]; exact sub_add_cancel _ _)
  have := edist_toIntrinsicSpace_le (γ := γ) (C := C.toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [hγ hs, hγ ht, Subtype.dist_eq, Real.coe_toNNReal _ hC0]
      refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
      rw [him', him', sqrt_mul_self hv.le, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd,
        dist_add_right, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re,
        Real.dist_eq, ← sub_mul, abs_mul, mul_div_assoc, abs_sub_comm w.1.re, mul_comm,
        Real.dist_eq]
      exact mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  rwa [h0, h1] at this

/-- The intrinsic distance of `i eˣ` and `i eʸ` in the strip. -/
private theorem edist_vertical {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {z w : cuspStrip}
    (hz : z.1 = .mk ⟨0, exp x⟩ (exp_pos x)) (hw : w.1 = .mk ⟨0, exp y⟩ (exp_pos y)) :
    edist (toIntrinsicSpace z) (toIntrinsicSpace w) ≤ ENNReal.ofReal |x - y| := by
  classical
  let c : ℝ → ℝ := fun t => x + t * (y - x)
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      UpperHalfPlane.mk ⟨0, exp (c t)⟩ (exp_pos _) ∈ cuspStrip :=
    ⟨le_rfl, zero_le_one, one_le_exp (by simp only [c]; nlinarith [ht.1, ht.2])⟩
  let γ : ℝ → cuspStrip := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨_, hmem t ht⟩ else z
  have hγ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = ⟨_, hmem t ht⟩ := dite_eq_left ht
  have h0 : γ 0 = z := by
    rw [hγ (left_mem_Icc.2 zero_le_one)]
    exact Subtype.ext (hz ▸ by simp [c])
  have h1 : γ 1 = w := by
    rw [hγ (right_mem_Icc.2 zero_le_one)]
    exact Subtype.ext (hw ▸ by simp [c])
  have := edist_toIntrinsicSpace_le (γ := γ) (C := |x - y|.toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [hγ hs, hγ ht, Subtype.dist_eq, Real.coe_toNNReal _ (abs_nonneg _),
        (UpperHalfPlane.isometry_vertical_line 0).dist_eq, Real.dist_eq, Real.dist_eq, ← abs_mul,
        ← abs_neg]
      refine (congrArg _ ?_).le
      simp only [c]; ring)
  rwa [h0, h1] at this

/-- **Remark 3.1.9** (p. 61), in the following reading: the gluing of Exercise 3.1.8 arises in
hyperbolic geometry. The homeomorphism `(x, y) ↦ y eˣ + i eˣ` maps the region of Exercise 3.1.8 onto
the part `{0 ≤ Re z ≤ 1, Im z ≥ 1}` of the hyperbolic plane, whose two sides `Re z = 0` and
`Re z = 1` converge to each other at infinity. The relation of Exercise 3.1.8 goes to the relation
that glues the first side to the second one by the hyperbolic isometry `z ↦ e z + 1`. The space that
is obtained by the hyperbolic gluing has finite diameter, too. -/
theorem remark_3_1_9 : Isometry cuspIsometry ∧ (∀ z, (cuspIsometry z : ℂ) = exp 1 * z + 1) ∧
    (∀ p, ((toCuspStrip p).1 : ℂ) = ⟨p.1 1 * exp (p.1 0), exp (p.1 0)⟩) ∧
    (∀ p q, cuspRel p q ↔
      (toCuspStrip p).1.re = 0 ∧ (toCuspStrip q).1 = cuspIsometry (toCuspStrip p).1) ∧
    ∀ z w : IntrinsicSpace cuspStrip,
      edist (MetricQuotient.mk (fun z w => cuspStripRel (toIntrinsicSpace.symm z)
        (toIntrinsicSpace.symm w)) z) (.mk _ w) ≤ 4 := by
  refine ⟨isometry_cuspIsometry, coe_cuspIsometry, fun _ => rfl,
    fun p q => (cuspStripRel_iff p q).symm, fun z w => ?_⟩
  let a : ℝ → cuspStrip := fun x => ⟨.mk ⟨0, exp (max x 0)⟩ (exp_pos _),
    ⟨le_rfl, zero_le_one, one_le_exp (le_max_right _ _)⟩⟩
  let b : ℝ → cuspStrip := fun x => ⟨.mk ⟨1, exp (max x 0)⟩ (exp_pos _),
    ⟨zero_le_one, le_rfl, one_le_exp (le_max_right _ _)⟩⟩
  refine gluingEDist_le_four (a := toIntrinsicSpace ∘ a) (b := toIntrinsicSpace ∘ b) ?_ ?_ ?_ ?_ z w
  · intro x hx
    refine ⟨rfl, UpperHalfPlane.ext ?_⟩
    rw [coe_cuspIsometry]
    refine Complex.ext ?_ ?_
    · rw [Complex.add_re, Complex.re_ofReal_mul]
      change (1 : ℝ) = exp 1 * 0 + 1
      ring
    · rw [Complex.add_im, Complex.im_ofReal_mul]
      change exp (max (x + 1) 0) = exp 1 * exp (max x 0) + 0
      rw [max_eq_left hx, max_eq_left (by linarith), exp_add]
      ring
  · intro x hx
    refine edist_horizontal (z := b x) (w := a x) rfl ?_
    change |(1 : ℝ) - 0| / exp (max x 0) ≤ _
    rw [max_eq_left hx, sub_zero, abs_one, one_div, exp_neg]
  · intro x y hx hy
    refine edist_vertical hx hy ?_ ?_
    · simp [a, max_eq_left hx]
    · simp [a, max_eq_left hy]
  · intro z
    obtain ⟨z, rfl⟩ := toIntrinsicSpace.surjective z
    obtain ⟨h1, h2, h3⟩ := z.2
    refine ⟨log z.1.im, log_nonneg h3, ?_⟩
    rw [← ENNReal.ofReal_one]
    refine edist_horizontal ?_ ?_
    · change z.1.im = exp (max (log z.1.im) 0)
      rw [max_eq_left (log_nonneg h3), exp_log z.1.im_pos]
    · change |z.1.re - 0| / z.1.im ≤ 1
      rw [sub_zero, abs_of_nonneg h1, div_le_one z.1.im_pos]
      exact h2.trans h3

end MetricGeometry
