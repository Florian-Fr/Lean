module

public import TopComb.BrieskornFibres.FibreCohomology
public import TopComb.TransformationGroups.InvolutionOrder.OddBrieskornClass

@[expose] public section

/-!
# Sector maps of the Brieskorn fibre

Let `V` be the compact fibre of `f = ∑ xᵢ^{aᵢ}`, `aᵢ ≥ 2`, and let `σ_p` be the function
`TopComb.sectorFn`, which is positive exactly at the numbers with an argument between `0` and
`2π/p`. For `φ ∈ ℝ` let `Q_φ(x) = (σ_{aᵢ}(e^{iφ/aᵢ} xᵢ))ᵢ ∈ ℝ^ι`
(`TopComb.BrieskornFibres.sectorVec`).

* `TopComb.BrieskornFibres.re_pos_of_sectorVec_eq_zero`: a zero `x ∈ V` of `Q_φ` satisfies
  `f(x) > 0`, and `φ` is a multiple of `2π`.
* `TopComb.BrieskornFibres.lowMap`, `TopComb.BrieskornFibres.highMap`: there are maps
  `Q'`, `Q'' : V → ℝ^ι - 0` that agree on a neighbourhood of `∂V`; `Q'` is homotopic to `Q_π`, and
  `Q'' = Q_{3π}`. At each point both are of the form `Q_φ(x)`, `π ≤ φ ≤ 3π`.
* `TopComb.BrieskornFibres.sphereMap`: the map `J : ℝ^ι - 0 → V`, such that `Q_π ∘ J` is homotopic
  to the identity.
-/

noncomputable section

open Set Function Topology ContinuousMap

open scoped unitInterval Real

namespace TopComb.BrieskornFibres

/-! ### Maps to the punctured space -/

section Punctured

variable {ι : Type} {X : Type} [TopologicalSpace X]

variable (ι) in
/-- **The punctured space** `ℝ^ι - 0`. -/
abbrev Punct : Type := ↥({0}ᶜ : Set (EuclideanSpace ℝ ι))

variable [Fintype ι]

/-- **The homotopy along segments**: two maps to `ℝ^ι - 0` are homotopic if the segments between
their values do not contain `0`. -/
theorem homotopic_of_segment {f g : C(X, Punct ι)}
    (h : ∀ (x : X) (t : I), (1 - (t : ℝ)) • (f x).1 + (t : ℝ) • (g x).1 ≠ 0) : f.Homotopic g :=
  ⟨{  toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1, h _ _⟩
      continuous_toFun := by
        have h₁ : Continuous fun p : I × X => (f p.2).1 :=
          continuous_subtype_val.comp (f.continuous.comp continuous_snd)
        have h₂ : Continuous fun p : I × X => (g p.2).1 :=
          continuous_subtype_val.comp (g.continuous.comp continuous_snd)
        have h₃ : Continuous fun p : I × X => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact (((continuous_const.sub h₃).smul h₁).add (h₃.smul h₂)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }⟩

omit [Fintype ι] in
/-- Two vectors with `yᵢ zᵢ > 0` for all `i` with `yᵢ ≠ 0`, `y ≠ 0`: the segment between them does
not contain `0`. -/
theorem segment_ne_zero {y z : EuclideanSpace ℝ ι} (hy : y ≠ 0) (h : ∀ i, y i ≠ 0 → 0 < y i * z i)
    (t : I) : (1 - (t : ℝ)) • z + (t : ℝ) • y ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h'
    exact hy (PiLp.ext h')
  have h₁ : (1 - (t : ℝ)) * z i + t * y i = 0 :=
    congrArg (fun v : EuclideanSpace ℝ ι => v i) h0
  have h₂ : (1 - (t : ℝ)) * (y i * z i) + t * (y i) ^ 2 = 0 := by linear_combination y i * h₁
  have h₃ : 0 < (y i) ^ 2 := pow_pos_of_ne hi
  have h₄ := mul_nonneg (sub_nonneg.2 t.2.2) (h i hi).le
  have h₅ := mul_nonneg t.2.1 h₃.le
  rcases t.2.1.eq_or_lt with h₆ | h₆
  · rw [← h₆] at h₂
    have := h i hi
    linarith
  · have := mul_pos h₆ h₃
    linarith
where
  pow_pos_of_ne {x : ℝ} (hx : x ≠ 0) : 0 < x ^ 2 := (sq_nonneg x).lt_of_ne' (pow_ne_zero 2 hx)

end Punctured

/-! ### The sector maps -/

variable {ι : Type} [Fintype ι] {a : ι → ℕ}

variable (a) in
/-- **The vector** `Q_φ(x) = (σ_{aᵢ}(e^{iφ/aᵢ} xᵢ))ᵢ`. -/
def sectorVec (φ : ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => sectorFn (a i) (Complex.exp ((φ / a i : ℝ) * Complex.I) * x i)

omit [Fintype ι] in
theorem sectorVec_apply (φ : ℝ) (x : EuclideanSpace ℂ ι) (i : ι) : sectorVec a φ x i =
    sectorFn (a i) (Complex.exp ((φ / a i : ℝ) * Complex.I) * x i) := rfl

omit [Fintype ι] in
theorem continuous_sectorVec :
    Continuous fun p : ℝ × EuclideanSpace ℂ ι => sectorVec a p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_sectorFn _).comp ?_)
  have h : Continuous fun p : ℝ × EuclideanSpace ℂ ι => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_snd
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_fst.div_const _)).mul continuous_const)).mul h

/-- **The zeros of `Q_φ`**: if `Q_φ(x) = 0` and `x ≠ 0`, then `e^{iφ} f(x) > 0`. -/
theorem exp_mul_poly_of_sectorVec_eq_zero (ha : ∀ i, 2 ≤ a i) {φ : ℝ} {x : EuclideanSpace ℂ ι}
    (hx : x ≠ 0) (h : sectorVec a φ x = 0) :
    ∃ r : ℝ, 0 < r ∧ Complex.exp (φ * Complex.I) * poly a x = r := by
  have h₁ : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ Complex.exp (φ * Complex.I) * x i ^ a i = r ∧
      (r = 0 → x i = 0) := fun i => by
    obtain ⟨r, h₂, h₃, h₄⟩ := pow_of_sectorFn_eq_zero (ha i)
      ((sectorVec_apply φ x i).symm.trans (congrArg (fun v : EuclideanSpace ℝ ι => v i) h))
    have hi : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (two_pos.trans_le (ha i)).ne'
    refine ⟨r, h₂, ?_, fun h₅ => (mul_eq_zero.1 (h₄ h₅)).resolve_left (Complex.exp_ne_zero _)⟩
    rw [mul_pow, ← Complex.exp_nat_mul] at h₃
    rw [← h₃]
    congr 2
    push_cast
    field_simp
  choose r h₂ h₃ h₄ using h₁
  refine ⟨∑ i, r i, (Finset.sum_nonneg fun i _ => h₂ i).lt_of_ne' fun h₅ => hx ?_, ?_⟩
  · have h₆ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h₂ i).1 h₅
    exact PiLp.ext fun i => h₄ i (h₆ i (Finset.mem_univ i))
  · rw [poly, Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => h₃ i

/-- **The zeros of `Q_φ` on the fibre**: `f(x) > 0`, and `φ` is a multiple of `2π`. -/
theorem re_pos_of_sectorVec_eq_zero (ha : ∀ i, 2 ≤ a i) {φ : ℝ} (x : Fibre a)
    (h : sectorVec a φ x.val = 0) : 0 < (poly a x.val).re ∧ ∃ n : ℤ, φ = n * (2 * π) := by
  have : ∀ i, NeZero (a i) := fun i => ⟨(two_pos.trans_le (ha i)).ne'⟩
  obtain ⟨r, hr, h₁⟩ := exp_mul_poly_of_sectorVec_eq_zero ha x.mem_posSet.1 h
  have h₂ : poly a x.val = ((poly a x.val).re : ℂ) := Complex.ext rfl x.im_eq_zero
  set p : ℝ := (poly a x.val).re
  have h₃ : p = r := by
    have := congrArg norm h₁
    rwa [h₂, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg x.zero_le_re, Real.norm_of_nonneg hr.le] at this
  refine ⟨h₃ ▸ hr, ?_⟩
  have h₄ : Complex.exp (φ * Complex.I) = 1 := by
    rw [h₂, h₃] at h₁
    exact (mul_eq_right₀ (Complex.ofReal_ne_zero.2 hr.ne')).1 h₁
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h₄
  refine ⟨n, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_))⟩
  push_cast
  ring

/-- For `π ≤ φ ≤ 3π` a zero of `Q_φ` on the fibre has `φ = 2π`. -/
theorem eq_two_pi_of_sectorVec_eq_zero (ha : ∀ i, 2 ≤ a i) {φ : ℝ} (h₁ : π ≤ φ) (h₂ : φ ≤ 3 * π)
    (x : Fibre a) (h : sectorVec a φ x.val = 0) : φ = 2 * π := by
  obtain ⟨n, hn⟩ := (re_pos_of_sectorVec_eq_zero ha x h).2
  have hπ := Real.pi_pos
  rw [hn] at h₁ h₂ ⊢
  have h₃ : (0 : ℝ) < n := by nlinarith
  have h₄ : (n : ℝ) < 2 := by nlinarith
  have h₅ : (0 : ℤ) < n := by exact_mod_cast h₃
  have h₆ : n < (2 : ℤ) := by exact_mod_cast h₄
  have h₇ : n = 1 := by omega
  rw [h₇, Int.cast_one, one_mul]

/-! ### The two maps -/

variable (a) in
/-- **A lower bound** `d > 0` of `f` on the zeros of `Q_{2π}`. -/
theorem exists_lower_bound (ha : ∀ i, 2 ≤ a i) : ∃ d : ℝ, 0 < d ∧
    ∀ x : Fibre a, sectorVec a (2 * π) x.val = 0 → d ≤ (poly a x.val).re := by
  let Z : Set (Fibre a) := {x | sectorVec a (2 * π) x.val = 0}
  have hZ : IsClosed Z := isClosed_eq
    (continuous_sectorVec.comp (continuous_const.prodMk Fibre.continuous_val)) continuous_const
  have hc : Continuous fun x : Fibre a => (poly a x.val).re :=
    Complex.continuous_re.comp (continuous_poly.comp Fibre.continuous_val)
  rcases Z.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => absurd (show x ∈ Z from hx) (h ▸ notMem_empty x)⟩
  · obtain ⟨x, hx, hm⟩ := hZ.isCompact.exists_isMinOn h hc.continuousOn
    exact ⟨_, (re_pos_of_sectorVec_eq_zero ha x hx).1, fun y hy => hm hy⟩

variable (a) in
/-- The bound `d`. -/
def lowerBound (ha : ∀ i, 2 ≤ a i) : ℝ := (exists_lower_bound a ha).choose

theorem lowerBound_pos (ha : ∀ i, 2 ≤ a i) : 0 < lowerBound a ha :=
  (exists_lower_bound a ha).choose_spec.1

theorem lowerBound_le (ha : ∀ i, 2 ≤ a i) {x : Fibre a} (hx : sectorVec a (2 * π) x.val = 0) :
    lowerBound a ha ≤ (poly a x.val).re := (exists_lower_bound a ha).choose_spec.2 x hx

/-- **The function `χ`** on the fibre: `1` for `f ≤ d/3`, and `0` for `f ≥ 2d/3`. -/
def cutoff (ha : ∀ i, 2 ≤ a i) (x : Fibre a) : ℝ :=
  max 0 (min 1 (2 - 3 * (poly a x.val).re / lowerBound a ha))

theorem continuous_cutoff (ha : ∀ i, 2 ≤ a i) : Continuous (cutoff (a := a) ha) := by
  have hc : Continuous fun x : Fibre a => (poly a x.val).re :=
    Complex.continuous_re.comp (continuous_poly.comp Fibre.continuous_val)
  unfold cutoff
  fun_prop

theorem cutoff_mem (ha : ∀ i, 2 ≤ a i) (x : Fibre a) : 0 ≤ cutoff ha x ∧ cutoff ha x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_eq_one (ha : ∀ i, 2 ≤ a i) {x : Fibre a}
    (hx : 3 * (poly a x.val).re < lowerBound a ha) : cutoff ha x = 1 := by
  have hd := lowerBound_pos ha
  have h : 3 * (poly a x.val).re / lowerBound a ha < 1 := (div_lt_one hd).2 hx
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The vectors `Q_φ(x)` with `φ = π + 2π s χ(x)`, `0 ≤ s ≤ 1`, are not `0`. -/
theorem sectorVec_cutoff_ne_zero (ha : ∀ i, 2 ≤ a i) (s : I) (x : Fibre a) :
    sectorVec a (π + 2 * π * (s * cutoff ha x)) x.val ≠ 0 := by
  intro h
  have hπ := Real.pi_pos
  have hd := lowerBound_pos ha
  obtain ⟨h₁, h₂⟩ := cutoff_mem ha x
  have h₃ : 0 ≤ (s : ℝ) * cutoff ha x := mul_nonneg s.2.1 h₁
  have h₄ : (s : ℝ) * cutoff ha x ≤ 1 := (mul_le_of_le_one_left h₁ s.2.2).trans h₂
  have h₅ := eq_two_pi_of_sectorVec_eq_zero ha (by nlinarith) (by nlinarith) x h
  rw [h₅] at h
  have h₆ : (s : ℝ) * cutoff ha x = 1 / 2 := by
    have : 2 * π * ((s : ℝ) * cutoff ha x - 1 / 2) = 0 := by linear_combination h₅
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have h₇ : 1 / 2 ≤ cutoff ha x := by
    rw [← h₆]
    exact mul_le_of_le_one_left h₁ s.2.2
  have h₈ : 1 ≤ (poly a x.val).re / lowerBound a ha := (one_le_div hd).2 (lowerBound_le ha h)
  have h₉ : cutoff ha x = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [mul_div_assoc]
    linarith
  linarith

/-- The map `x ↦ Q_φ(x)`, `φ = π + 2π s χ(x)`. -/
def cutoffMap (ha : ∀ i, 2 ≤ a i) (s : I) : C(Fibre a, Punct ι) :=
  ⟨fun x => ⟨sectorVec a (π + 2 * π * (s * cutoff ha x)) x.val, sectorVec_cutoff_ne_zero ha s x⟩,
    (continuous_sectorVec.comp (((continuous_const.add (continuous_const.mul
      (continuous_const.mul (continuous_cutoff ha))))).prodMk Fibre.continuous_val)).subtype_mk _⟩

/-- **The map `Q'`**, `x ↦ Q_φ(x)`, `φ = π + 2π χ(x)`. -/
def lowMap (ha : ∀ i, 2 ≤ a i) : C(Fibre a, Punct ι) := cutoffMap ha 1

/-- **The map `Q_π`**. -/
def baseMap (ha : ∀ i, 2 ≤ a i) : C(Fibre a, Punct ι) := cutoffMap ha 0

theorem homotopic_lowMap (ha : ∀ i, 2 ≤ a i) : (baseMap (a := a) ha).Homotopic (lowMap ha) :=
  ⟨{  toFun := fun p => cutoffMap ha p.1 p.2
      continuous_toFun := (continuous_sectorVec.comp (((continuous_const.add (continuous_const.mul
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_cutoff ha).comp continuous_snd))))).prodMk
            (Fibre.continuous_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }⟩

theorem val_baseMap (ha : ∀ i, 2 ≤ a i) (x : Fibre a) :
    (baseMap ha x).1 = sectorVec a π x.val := by
  change sectorVec a (π + 2 * π * (((0 : I) : ℝ) * _)) x.val = _
  rw [Icc.coe_zero, zero_mul, mul_zero, add_zero]

theorem val_lowMap (ha : ∀ i, 2 ≤ a i) (x : Fibre a) :
    (lowMap ha x).1 = sectorVec a (π + 2 * π * cutoff ha x) x.val := by
  change sectorVec a (π + 2 * π * (((1 : I) : ℝ) * _)) x.val = _
  rw [Icc.coe_one, one_mul]

/-- **The map `Q'' = Q_{3π}`**. -/
def highMap (ha : ∀ i, 2 ≤ a i) : C(Fibre a, Punct ι) :=
  ⟨fun x => ⟨sectorVec a (3 * π) x.val, fun h => by
      have := eq_two_pi_of_sectorVec_eq_zero ha (by linarith [Real.pi_pos]) le_rfl x h
      linarith [Real.pi_pos]⟩,
    (continuous_sectorVec.comp (continuous_const.prodMk Fibre.continuous_val)).subtype_mk _⟩

/-- **`Q'` and `Q''` agree near the boundary.** -/
theorem lowMap_eq_highMap (ha : ∀ i, 2 ≤ a i) {x : Fibre a}
    (hx : 3 * (poly a x.val).re < lowerBound a ha) : lowMap ha x = highMap ha x := by
  refine Subtype.ext ((val_lowMap ha x).trans ?_)
  rw [cutoff_eq_one ha hx, mul_one]
  exact congrArg (fun φ => sectorVec a φ x.val) (by ring)

theorem exists_phase_lowMap (ha : ∀ i, 2 ≤ a i) (x : Fibre a) :
    ∃ φ, π ≤ φ ∧ φ ≤ 3 * π ∧ (lowMap ha x).1 = sectorVec a φ x.val := by
  obtain ⟨h₁, h₂⟩ := cutoff_mem ha x
  exact ⟨_, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], val_lowMap ha x⟩

variable [hz : ∀ i, NeZero (a i)]

/-- **`Q_{3π}` is `Q_π` after the map** `x ↦ (e^{2πi/aᵢ} xᵢ)`. -/
theorem highMap_eq (ha : ∀ i, 2 ≤ a i) (c : rootFamily a)
    (hc : ∀ i, c.1 i = Complex.exp ((2 * π / a i : ℝ) * Complex.I)) (x : Fibre a) :
    highMap ha x = baseMap ha (rootMap c x) := by
  refine Subtype.ext (Eq.trans ?_ (val_baseMap ha _).symm)
  refine PiLp.ext fun i => ?_
  change sectorFn _ (_ * x.val i) = sectorFn _ (_ * (c.1 i * x.val i))
  rw [hc, ← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-! ### The map of the punctured space to the fibre -/

variable (a) in
omit hz in
/-- **The points** `J(y) = (|yᵢ|)`, with the factor `e^{-2πi/aᵢ}` for `yᵢ < 0`. -/
def armVec (y : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => Complex.exp ((-(π / a i) : ℝ) * Complex.I) * sectorArm (a i) (y i)

omit [Fintype ι] hz in
theorem continuous_armVec : Continuous (armVec (ι := ι) a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_const.mul
    ((continuous_sectorArm _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))

omit hz in
theorem poly_armVec (ha : ∀ i, 2 ≤ a i) (y : EuclideanSpace ℝ ι) :
    poly a (armVec a y) = ((∑ i, |y i| ^ a i : ℝ) : ℂ) := by
  rw [poly, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (two_pos.trans_le (ha i)).ne'
  change (_ * _) ^ a i = _
  rw [mul_pow, sectorArm_pow (two_pos.trans_le (ha i)).ne', ← Complex.exp_nat_mul,
    show (a i : ℂ) * (((-(π / a i) : ℝ) : ℂ) * Complex.I) = -(π * Complex.I) by
      push_cast
      field_simp, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem armVec_mem_posSet (ha : ∀ i, 2 ≤ a i) {y : EuclideanSpace ℝ ι}
    (hy : y ≠ 0) : armVec a y ∈ (cone a).posSet := by
  have h := poly_armVec ha y
  have h₀ : 0 ≤ ∑ i, |y i| ^ a i := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) _
  refine ⟨fun h' => hy (PiLp.ext fun i => ?_), ?_, ?_⟩
  · have h₁ : (cone a).f (cone a).o = 0 := (cone a).f_o
    rw [← h'] at h₁
    have h₂ := Complex.ofReal_eq_zero.1 (h.symm.trans h₁)
    exact abs_eq_zero.1 (eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => pow_nonneg (abs_nonneg _) _).1 h₂ i (Finset.mem_univ i)))
  · exact (congrArg Complex.im h).trans (Complex.ofReal_im _)
  · exact h₀.trans_eq ((congrArg Complex.re h).trans (Complex.ofReal_re _)).symm

/-- **The map** `J : ℝ^ι - 0 → V`. -/
def sphereMap (ha : ∀ i, 2 ≤ a i) : C(Punct ι, Fibre a) :=
  toFibre.comp ⟨fun y => ⟨armVec a y.1, armVec_mem_posSet ha y.2⟩,
    (continuous_armVec.comp continuous_subtype_val).subtype_mk _⟩

/-- The coordinates of `Q_π(c · J(y))` are positive multiples of `σ_{aᵢ}(cᵢ |yᵢ| e^{± iπ/aᵢ})`. -/
theorem exists_baseMap_sphereMap (ha : ∀ i, 2 ≤ a i) (c : rootFamily a) (y : Punct ι) (i : ι) :
    ∃ r : ℝ, 0 < r ∧ (baseMap ha (rootMap c (sphereMap ha y))).1 i =
      r * sectorFn (a i) (c.1 i * sectorArm (a i) (y.1 i)) := by
  let u : ↥(cone a).posSet := ⟨armVec a y.1, armVec_mem_posSet ha y.2⟩
  refine ⟨(time a u.1) ^ ((a i : ℝ)⁻¹), Real.rpow_pos_of_pos (time_spec u.2).1 _, ?_⟩
  rw [val_baseMap, ← sectorFn_smul _ (Real.rpow_pos_of_pos (time_spec u.2).1 _).le]
  have key (E c s A : ℂ) (hE : E ≠ 0) : E * (c * (s * (E⁻¹ * A))) = s * (c * A) := by
    field_simp
  change sectorFn _ (_ * (c.1 i * (_ * (_ * _)))) = _
  congr 1
  rw [show ((-(π / a i) : ℝ) : ℂ) * Complex.I = -(((π / a i : ℝ) : ℂ) * Complex.I) by
    push_cast
    ring, Complex.exp_neg]
  exact key _ _ _ _ (Complex.exp_ne_zero _)

/-- **`Q_π ∘ J` is homotopic to the identity.** -/
theorem homotopic_baseMap_sphereMap (ha : ∀ i, 2 ≤ a i) :
    ((baseMap ha).comp (sphereMap ha)).Homotopic (ContinuousMap.id (Punct ι)) := by
  refine homotopic_of_segment fun y t => segment_ne_zero y.2 (fun i hi => ?_) t
  obtain ⟨r, hr, h⟩ := exists_baseMap_sphereMap ha 1 y i
  rw [rootMap_one] at h
  change 0 < y.1 i * (baseMap ha (sphereMap ha y)).1 i
  have h' : (baseMap ha (sphereMap ha y)).1 i =
      r * sectorFn (a i) ((1 : rootFamily a).1 i * sectorArm (a i) (y.1 i)) := h
  rw [h', show (1 : rootFamily a).1 i = 1 from rfl, one_mul, mul_left_comm]
  exact mul_pos hr (sectorFn_sectorArm (ha i) hi)

end TopComb.BrieskornFibres
