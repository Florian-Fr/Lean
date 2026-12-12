module

public import TopComb.MassPartition.MomentCurve.Curve
public import TopComb.Index.Dihedral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval measures along the moment curve: the reference `D₄`-map

A point `x` of `S^{c+e} ⊂ ℝ^{c+1} × ℝ^e` has a polynomial part `u ∈ ℝ^{c+1}` and a part
`v ∈ ℝ^e`; `refPoly c e x = ∑_{j ≤ c} u_j X^j` is the polynomial of `u`, whose sign along the
moment curve records the side of the hyperplane `u` (`p(t) = ⟪u, (1, t, …, t^c)⟫`). For
intervals `I_l = (a_l, b_l)` and a pair `x = (x₀, x₁)` the region `refRegion` of `I_l` with
sign pattern `β ∈ (ℤ/2)²` is the set of `t ∈ I_l` with `(-1)^{β_i} p_{x_i}(t) > 0` for both `i`,
and the reference map is
`refF x l β = |u₀| |u₁| (|refRegion| / |I_l| − 1/4)`, `refG x i = v_i`.
The factor `|u₀| |u₁|` makes it continuous where a polynomial part vanishes (`refF` vanishes
there), and the sign pattern of a polynomial does not depend on its positive multiples. This is
the test map of the normalized Lebesgue measures on the intervals `I_l` of the moment curve, as
in arXiv:1509.02959, Section 4, extended to `(ℝ^e)²` by the identity.

* `isD4Map_ref`: `(refF, refG)` is a `D₄`-map in the sense of `TopComb.Dihedral.IsD4Map`;
* `isShielded_ref`: on the diagonal, `walsh11 (refF x l) = |u|²` is nonnegative;
* `ref_not_mem_zeroSet_of_diag`: there are no zeros on the diagonal.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory Filter Topology
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-! ### Coordinates of `ℝ^{c+1} × ℝ^e` -/

/-- The index of the coordinate `j ≤ c` of the polynomial part. -/
def uIdx (c e : ℕ) (j : Fin (c + 1)) : Fin (c + e + 1) :=
  Fin.cast (by omega) (Fin.castAdd e j)

/-- The index of the coordinate `k < e` of the part `ℝ^e`. -/
def vIdx (c e : ℕ) (k : Fin e) : Fin (c + e + 1) :=
  Fin.cast (by omega) (Fin.natAdd (c + 1) k)

@[simp] theorem uIdx_val (j : Fin (c + 1)) : (uIdx c e j : ℕ) = j := rfl

@[simp] theorem vIdx_val (k : Fin e) : (vIdx c e k : ℕ) = c + 1 + k := rfl

theorem uIdx_zero : uIdx c e 0 = 0 := rfl

theorem sum_fin_split (f : Fin (c + e + 1) → ℝ) :
    ∑ i, f i = ∑ j, f (uIdx c e j) + ∑ k, f (vIdx c e k) := by
  rw [← (finCongr (show c + 1 + e = c + e + 1 by omega)).sum_comp, Fin.sum_univ_add]
  rfl

/-- The polynomial `∑_{j ≤ c} u_j X^j` of the polynomial part `u` of `x`. -/
def refPoly (c e : ℕ) (x : EuclideanSpace ℝ (Fin (c + e + 1))) : ℝ[X] :=
  ∑ j : Fin (c + 1), C (x (uIdx c e j)) * X ^ (j : ℕ)

theorem eval_refPoly (x : EuclideanSpace ℝ (Fin (c + e + 1))) (t : ℝ) :
    (refPoly c e x).eval t = ∑ j : Fin (c + 1), x (uIdx c e j) * t ^ (j : ℕ) := by
  simp [refPoly, eval_finsetSum]

theorem coeff_refPoly (x : EuclideanSpace ℝ (Fin (c + e + 1))) (j : Fin (c + 1)) :
    (refPoly c e x).coeff j = x (uIdx c e j) := by
  simp only [refPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have : (j : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
    simp [this]
  · simp

theorem coeff_refPoly_of_lt {x : EuclideanSpace ℝ (Fin (c + e + 1))} {j : ℕ} (hj : c < j) :
    (refPoly c e x).coeff j = 0 := by
  simp only [refPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : j ≠ i := by have := i.isLt; omega
  simp [this]

theorem natDegree_refPoly_le (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    (refPoly c e x).natDegree ≤ c :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj => coeff_refPoly_of_lt (by exact_mod_cast hj)

theorem refPoly_neg (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    refPoly c e (-x) = -refPoly c e x := by
  simp [refPoly, ← Finset.sum_neg_distrib]

theorem continuous_eval_refPoly (t : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin (c + e + 1)) => (refPoly c e x).eval t := by
  simp_rw [eval_refPoly]
  fun_prop

/-- The norm of the polynomial part. -/
def uNorm (c e : ℕ) (x : EuclideanSpace ℝ (Fin (c + e + 1))) : ℝ :=
  √(∑ j : Fin (c + 1), x (uIdx c e j) ^ 2)

theorem uNorm_nonneg (x : EuclideanSpace ℝ (Fin (c + e + 1))) : 0 ≤ uNorm c e x :=
  Real.sqrt_nonneg _

theorem uNorm_neg (x : EuclideanSpace ℝ (Fin (c + e + 1))) : uNorm c e (-x) = uNorm c e x := by
  simp [uNorm]

theorem continuous_uNorm : Continuous (uNorm c e) := by
  unfold uNorm
  fun_prop

theorem uNorm_sq_add (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    uNorm c e x ^ 2 + ∑ k : Fin e, x (vIdx c e k) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), uNorm,
    Real.sq_sqrt (by positivity), sum_fin_split]
  simp

theorem uNorm_le_one_of_mem_sphere {x : EuclideanSpace ℝ (Fin (c + e + 1))} (hx : ‖x‖ = 1) :
    uNorm c e x ≤ 1 := by
  have h := uNorm_sq_add (c := c) (e := e) x
  rw [hx] at h
  have : 0 ≤ ∑ k : Fin e, x (vIdx c e k) ^ 2 := by positivity
  nlinarith [uNorm_nonneg (c := c) (e := e) x]

theorem refPoly_ne_zero {x : EuclideanSpace ℝ (Fin (c + e + 1))} (hx : uNorm c e x ≠ 0) :
    refPoly c e x ≠ 0 := by
  intro h
  apply hx
  rw [uNorm, Real.sqrt_eq_zero (by positivity)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← coeff_refPoly, h, coeff_zero]
  ring

/-- With vanishing part `ℝ^e`, a point of the sphere has polynomial part of norm one. -/
theorem uNorm_eq_one {x : EuclideanSpace ℝ (Fin (c + e + 1))} (hx : ‖x‖ = 1)
    (hv : ∀ k, x (vIdx c e k) = 0) : uNorm c e x = 1 := by
  have h := uNorm_sq_add (c := c) (e := e) x
  simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    add_zero, hx, one_pow] at h
  nlinarith [uNorm_nonneg (c := c) (e := e) x]

/-! ### Regions of the intervals -/

/-- The points of the interval `(a_l, b_l)` where `(-1)^{β₀} P` and `(-1)^{β₁} Q` are
positive. -/
def refRegion (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (β : Fin 2 → ZMod 2) : Set ℝ :=
  {t | t ∈ Set.Ioo (a l) (b l) ∧ 0 < walshSign (β 0) * P.eval t ∧
    0 < walshSign (β 1) * Q.eval t}

theorem isOpen_refRegion (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (β : Fin 2 → ZMod 2) :
    IsOpen (refRegion a b P Q l β) := by
  have h1 : IsOpen {t : ℝ | 0 < walshSign (β 0) * P.eval t} :=
    isOpen_lt continuous_const (continuous_const.mul P.continuous)
  have h2 : IsOpen {t : ℝ | 0 < walshSign (β 1) * Q.eval t} :=
    isOpen_lt continuous_const (continuous_const.mul Q.continuous)
  exact isOpen_Ioo.inter (h1.inter h2)

theorem measurableSet_refRegion (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m)
    (β : Fin 2 → ZMod 2) : MeasurableSet (refRegion a b P Q l β) :=
  (isOpen_refRegion a b P Q l β).measurableSet

theorem walshSign_ne_zero (b : ZMod 2) : walshSign b ≠ 0 := by
  unfold walshSign; split_ifs <;> norm_num

theorem walshSign_of_ne {b b' : ZMod 2} (h : b ≠ b') : walshSign b' = -walshSign b := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 b with rfl | rfl <;> rcases h01 b' with rfl | rfl <;>
    simp_all [walshSign_zero, walshSign_one]

theorem disjoint_refRegion (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) {β γ : Fin 2 → ZMod 2}
    (h : β ≠ γ) : Disjoint (refRegion a b P Q l β) (refRegion a b P Q l γ) := by
  rw [Set.disjoint_left]
  rintro t ⟨-, h0, h1⟩ ⟨-, h0', h1'⟩
  have e0 : β 0 = γ 0 := by
    by_contra hne
    rw [walshSign_of_ne hne] at h0'
    nlinarith
  have e1 : β 1 = γ 1 := by
    by_contra hne
    rw [walshSign_of_ne hne] at h1'
    nlinarith
  exact h (funext fun i => by fin_cases i <;> assumption)

theorem isOpen_signSet (P Q : ℝ[X]) (β : Fin 2 → ZMod 2) :
    IsOpen {t : ℝ | 0 < walshSign (β 0) * P.eval t ∧ 0 < walshSign (β 1) * Q.eval t} :=
  (isOpen_lt continuous_const (continuous_const.mul P.continuous)).and
    (isOpen_lt continuous_const (continuous_const.mul Q.continuous))

/-- The sign pattern of a point that is not a root. -/
def signPattern (P Q : ℝ[X]) (t : ℝ) : Fin 2 → ZMod 2 :=
  ![if 0 < P.eval t then 0 else 1, if 0 < Q.eval t then 0 else 1]

theorem mem_refRegion_signPattern {a b : Fin m → ℝ} {P Q : ℝ[X]} {l : Fin m} {t : ℝ}
    (ht : t ∈ Set.Ioo (a l) (b l)) (hP : P.eval t ≠ 0) (hQ : Q.eval t ≠ 0) :
    t ∈ refRegion a b P Q l (signPattern P Q t) := by
  refine ⟨ht, ?_, ?_⟩ <;> simp only [signPattern, Matrix.cons_val_zero, Matrix.cons_val_one]
  · split_ifs with h
    · simpa [walshSign_zero] using h
    · simp only [walshSign_one]
      have := lt_of_le_of_ne (not_lt.mp h) hP
      linarith
  · split_ifs with h
    · simpa [walshSign_zero] using h
    · simp only [walshSign_one]
      have := lt_of_le_of_ne (not_lt.mp h) hQ
      linarith

/-- For nonzero polynomials, the regions of an interval fill it up to finitely many points. -/
theorem sum_measureReal_refRegion (a b : Fin m → ℝ) {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (l : Fin m) (hab : a l < b l) :
    ∑ β, volume.real (refRegion a b P Q l β) = b l - a l := by
  rw [← measureReal_iUnion_fintype (fun β γ h => disjoint_refRegion a b P Q l h)
    (measurableSet_refRegion a b P Q l) fun β => ((measure_mono (μ := volume)
      (s := refRegion a b P Q l β) (t := Set.Ioo (a l) (b l)) fun t ht => ht.1).trans_lt
      measure_Ioo_lt_top).ne]
  have hfin : ((P * Q).roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  have hnull : volume ((P * Q).roots.toFinset : Set ℝ) = 0 := hfin.measure_zero _
  have hae : (⋃ β, refRegion a b P Q l β) =ᵐ[volume] Set.Ioo (a l) (b l) := by
    rw [ae_eq_set]
    constructor
    · rw [show (⋃ β, refRegion a b P Q l β) \ Set.Ioo (a l) (b l) = ∅ by
        ext t
        simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and,
          not_not]
        rintro ⟨β, hβ⟩
        exact hβ.1]
      exact measure_empty
    · refine measure_mono_null (fun t ht => ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists] at ht
      simp only [Multiset.mem_toFinset, Finset.mem_coe]
      rw [mem_roots (mul_ne_zero hP hQ), IsRoot, eval_mul]
      by_contra h
      exact ht.2 _ (mem_refRegion_signPattern ht.1 (left_ne_zero_of_mul h)
        (right_ne_zero_of_mul h))
  rw [measureReal_congr hae, Real.volume_real_Ioo_of_le hab.le]

/-! ### The reference map -/

/-- The reference map on `U₂^{⊕m}`: the normalized measures of the four regions of the interval
`I_l`, minus `1/4`, scaled by `|u₀| |u₁|`. -/
def refF (c e : ℕ) (a b : Fin m → ℝ) (x : Pt (c + e)) (l : Fin m) (β : Fin 2 → ZMod 2) : ℝ :=
  uNorm c e (x 0) * uNorm c e (x 1) *
    (volume.real (refRegion a b (refPoly c e (x 0)) (refPoly c e (x 1)) l β) / (b l - a l) -
      1 / 4)

/-- The reference map on `(ℝ^e)²`: the parts `v₀`, `v₁`. -/
def refG (c e : ℕ) (x : Pt (c + e)) (i : Fin 2) (k : Fin e) : ℝ :=
  (x i : EuclideanSpace ℝ (Fin (c + e + 1))) (vIdx c e k)

theorem sum_refF (a b : Fin m → ℝ) (hab : ∀ l, a l < b l) (x : Pt (c + e)) (l : Fin m) :
    ∑ β, refF c e a b x l β = 0 := by
  simp only [refF, ← Finset.mul_sum]
  by_cases h : uNorm c e (x 0) * uNorm c e (x 1) = 0
  · rw [h, zero_mul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_measureReal_refRegion a b (refPoly_ne_zero (left_ne_zero_of_mul h))
      (refPoly_ne_zero (right_ne_zero_of_mul h)) l (hab l),
    div_self (sub_ne_zero.mpr (hab l).ne')]
  simp [Finset.card_univ]

/-- The integrand of the region measure. -/
def refIntegrand (c e : ℕ) (x : Pt (c + e)) (β : Fin 2 → ZMod 2) (t : ℝ) : ℝ :=
  uNorm c e (x 0) * uNorm c e (x 1) *
    Set.indicator {t | 0 < walshSign (β 0) * (refPoly c e (x 0)).eval t ∧
      0 < walshSign (β 1) * (refPoly c e (x 1)).eval t} 1 t

theorem integral_refIntegrand (a b : Fin m → ℝ) (x : Pt (c + e)) (l : Fin m)
    (β : Fin 2 → ZMod 2) :
    ∫ t in Set.Ioo (a l) (b l), refIntegrand c e x β t =
      uNorm c e (x 0) * uNorm c e (x 1) *
        volume.real (refRegion a b (refPoly c e (x 0)) (refPoly c e (x 1)) l β) := by
  have hS := (isOpen_signSet (refPoly c e (x 0)) (refPoly c e (x 1)) β).measurableSet
  unfold refIntegrand
  rw [integral_const_mul, integral_indicator_one hS,
    measureReal_restrict_apply hS]
  congr 2
  ext t
  simp only [refRegion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem continuous_refF (a b : Fin m → ℝ) (l : Fin m) (β : Fin 2 → ZMod 2) :
    Continuous fun x : Pt (c + e) => refF c e a b x l β := by
  have hval : ∀ i, Continuous fun x : Pt (c + e) =>
      (x i : EuclideanSpace ℝ (Fin (c + e + 1))) := fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  have hs : Continuous fun x : Pt (c + e) => uNorm c e (x 0) * uNorm c e (x 1) :=
    (continuous_uNorm.comp (hval 0)).mul (continuous_uNorm.comp (hval 1))
  have hint : Continuous fun x : Pt (c + e) =>
      ∫ t in Set.Ioo (a l) (b l), refIntegrand c e x β t := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      refine (Measurable.const_mul ?_ _).aestronglyMeasurable
      exact measurable_const.indicator (isOpen_signSet _ _ β).measurableSet
    · refine Eventually.of_forall fun x => Eventually.of_forall fun t => ?_
      have h0 := uNorm_le_one_of_mem_sphere (c := c) (e := e) (by simp : ‖(x 0 :
        EuclideanSpace ℝ (Fin (c + e + 1)))‖ = 1)
      have h1 := uNorm_le_one_of_mem_sphere (c := c) (e := e) (by simp : ‖(x 1 :
        EuclideanSpace ℝ (Fin (c + e + 1)))‖ = 1)
      have hn0 := uNorm_nonneg (c := c) (e := e) (x 0)
      have hn1 := uNorm_nonneg (c := c) (e := e) (x 1)
      rw [refIntegrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hn0 hn1)]
      have hind : |Set.indicator {t | 0 < walshSign (β 0) * (refPoly c e (x 0)).eval t ∧
          0 < walshSign (β 1) * (refPoly c e (x 1)).eval t} (1 : ℝ → ℝ) t| ≤ 1 := by
        rw [Set.indicator_apply]
        split_ifs <;> simp
      calc uNorm c e (x 0) * uNorm c e (x 1) * |_| ≤ 1 * 1 * 1 := by
            gcongr
        _ = 1 := by norm_num
    · exact (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable
    · by_cases h : uNorm c e (x₀ 0) * uNorm c e (x₀ 1) = 0
      · refine Eventually.of_forall fun t => ?_
        have hlim : Tendsto (fun x : Pt (c + e) => uNorm c e (x 0) * uNorm c e (x 1)) (𝓝 x₀)
            (𝓝 0) := h ▸ hs.continuousAt
        rw [ContinuousAt, refIntegrand, h, zero_mul]
        refine squeeze_zero_norm (fun x => ?_) hlim
        rw [refIntegrand, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (uNorm_nonneg _) (uNorm_nonneg _))]
        have : |Set.indicator {t | 0 < walshSign (β 0) * (refPoly c e (x 0)).eval t ∧
            0 < walshSign (β 1) * (refPoly c e (x 1)).eval t} (1 : ℝ → ℝ) t| ≤ 1 := by
          rw [Set.indicator_apply]
          split_ifs <;> simp
        nlinarith [mul_nonneg (uNorm_nonneg (c := c) (e := e) (x 0))
          (uNorm_nonneg (c := c) (e := e) (x 1)), abs_nonneg (Set.indicator {t | 0 < walshSign
            (β 0) * (refPoly c e (x 0)).eval t ∧ 0 < walshSign (β 1) *
              (refPoly c e (x 1)).eval t} (1 : ℝ → ℝ) t)]
      · set P := refPoly c e (x₀ 0)
        set Q := refPoly c e (x₀ 1)
        have hPQ : P * Q ≠ 0 := mul_ne_zero (refPoly_ne_zero (left_ne_zero_of_mul h))
          (refPoly_ne_zero (right_ne_zero_of_mul h))
        have hnull : volume ((P * Q).roots.toFinset : Set ℝ) = 0 :=
          (Finset.finite_toSet _).measure_zero _
        refine ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.mp hnull).mono fun t ht => ?_)
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPQ, IsRoot, eval_mul,
          mul_eq_zero, not_or] at ht
        have hev : ∀ i, (refPoly c e (x₀ i)).eval t ≠ 0 → ∀ᶠ x in 𝓝 x₀,
            (0 < walshSign (β i) * (refPoly c e (x i)).eval t ↔
              0 < walshSign (β i) * (refPoly c e (x₀ i)).eval t) := by
          intro i hi
          have hc : Continuous fun x : Pt (c + e) =>
              walshSign (β i) * (refPoly c e (x i)).eval t :=
            continuous_const.mul ((continuous_eval_refPoly t).comp (hval i))
          rcases lt_or_gt_of_ne (mul_ne_zero (walshSign_ne_zero (β i)) hi) with hneg | hpos
          · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
            exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hneg.le)
          · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
            exact iff_of_true hx hpos
        have hloc : (fun x : Pt (c + e) => refIntegrand c e x β t) =ᶠ[𝓝 x₀]
            fun x => uNorm c e (x 0) * uNorm c e (x 1) * refIntegrand c e x₀ β t /
              (uNorm c e (x₀ 0) * uNorm c e (x₀ 1)) := by
          filter_upwards [hev 0 ht.1, hev 1 ht.2] with x hx0 hx1
          simp only [refIntegrand]
          rw [mul_div_assoc, mul_div_cancel_left₀ _ h]
          congr 1
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx0, hx1]
        exact ((hs.continuousAt.mul continuousAt_const).div_const _).congr hloc.symm
  have : (fun x : Pt (c + e) => refF c e a b x l β) = fun x =>
      (∫ t in Set.Ioo (a l) (b l), refIntegrand c e x β t) / (b l - a l) -
        uNorm c e (x 0) * uNorm c e (x 1) / 4 := by
    funext x
    rw [integral_refIntegrand, refF]
    ring
  rw [this]
  exact (hint.div_const _).sub (hs.div_const _)

theorem walshSign_add_one (b : ZMod 2) : walshSign (b + 1) = -walshSign b := by
  rw [walshSign_add, walshSign_one]
  ring

theorem refRegion_neg_left (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (β : Fin 2 → ZMod 2) :
    refRegion a b (-P) Q l β = refRegion a b P Q l (β + Pi.single 0 1) := by
  ext t
  simp [refRegion, walshSign_add_one]

theorem refRegion_neg_right (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (β : Fin 2 → ZMod 2) :
    refRegion a b P (-Q) l β = refRegion a b P Q l (β + Pi.single 1 1) := by
  ext t
  simp [refRegion, walshSign_add_one]

theorem refRegion_swap (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (β : Fin 2 → ZMod 2) :
    refRegion a b Q P l β = refRegion a b P Q l (β ∘ Equiv.swap 0 1) := by
  ext t
  simp only [refRegion, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  tauto

theorem refF_negAt (a b : Fin m → ℝ) (x : Pt (c + e)) (i : Fin 2) (l : Fin m)
    (β : Fin 2 → ZMod 2) :
    refF c e a b (Function.update x i (-x i)) l β = refF c e a b x l (β + Pi.single i 1) := by
  fin_cases i
  · simp only [refF, Fin.zero_eta, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Fin.isValue]
    rw [show ((-x 0 : Examples.Sphere (c + e)) : EuclideanSpace ℝ (Fin (c + e + 1))) =
      -(x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) from rfl, uNorm_neg, refPoly_neg,
      refRegion_neg_left]
  · simp only [refF, Fin.mk_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Fin.isValue]
    rw [show ((-x 1 : Examples.Sphere (c + e)) : EuclideanSpace ℝ (Fin (c + e + 1))) =
      -(x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) from rfl, uNorm_neg, refPoly_neg,
      refRegion_neg_right]

theorem refF_swap (a b : Fin m → ℝ) (x : Pt (c + e)) (l : Fin m) (β : Fin 2 → ZMod 2) :
    refF c e a b (x ∘ Equiv.swap 0 1) l β = refF c e a b x l (β ∘ Equiv.swap 0 1) := by
  simp only [refF, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [refRegion_swap, mul_comm (uNorm c e _)]

theorem refG_negAt (x : Pt (c + e)) (i i' : Fin 2) (k : Fin e) :
    refG c e (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * refG c e x i' k := by
  rcases eq_or_ne i' i with rfl | h
  · simp only [refG, Function.update_self, ite_true]
    rw [show ((-x i' : Examples.Sphere (c + e)) : EuclideanSpace ℝ (Fin (c + e + 1))) =
      -(x i' : EuclideanSpace ℝ (Fin (c + e + 1))) from rfl]
    simp
  · simp [refG, h]

theorem refG_swap (x : Pt (c + e)) (i : Fin 2) (k : Fin e) :
    refG c e (x ∘ Equiv.swap 0 1) i k = refG c e x (Equiv.swap 0 1 i) k := rfl

/-- **The reference map is a `D₄`-map**: continuous, with coordinate sums zero, and equivariant
for the antipodal maps and the swap. -/
theorem isD4Map_ref (a b : Fin m → ℝ) (hab : ∀ l, a l < b l) :
    IsD4Map (refF c e a b) (refG c e) where
  continuous_F := continuous_pi fun l => continuous_pi fun β => continuous_refF a b l β
  continuous_G := continuous_pi fun i => continuous_pi fun k =>
    (EuclideanSpace.proj (vIdx c e k)).continuous.comp
      (continuous_subtype_val.comp (continuous_apply i))
  sum_eq_zero := sum_refF a b hab
  F_negAt := refF_negAt a b
  G_negAt := refG_negAt
  F_swap := refF_swap a b
  G_swap := refG_swap

/-- The Walsh coordinate `walsh11` in terms of the four values. -/
theorem walsh11_eq (y : (Fin 2 → ZMod 2) → ℝ) :
    walsh11 y = y ![0, 0] + y ![1, 1] - y ![0, 1] - y ![1, 0] := by
  rw [walsh11, walsh, ← (piFinTwoEquiv fun _ => ZMod 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply, Fin.isValue]
  have h : ∀ f : ZMod 2 → ℝ, ∑ b : ZMod 2, f b = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [h, Fin.cons_zero, Fin.cons_one, walshSign_zero, walshSign_one,
    show (1 : ZMod 2) + 1 = 0 from rfl, zero_add, add_zero]
  change 1 * y ![0, 0] + -1 * y ![0, 1] + (-1 * y ![1, 0] + 1 * y ![1, 1]) = _
  ring

theorem sum_pattern (y : (Fin 2 → ZMod 2) → ℝ) :
    ∑ β, y β = y ![0, 0] + y ![0, 1] + y ![1, 0] + y ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => ZMod 2).symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ f : ZMod 2 → ℝ, ∑ b : ZMod 2, f b = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [h, piFinTwoEquiv_symm_apply]
  change y ![0, 0] + y ![0, 1] + (y ![1, 0] + y ![1, 1]) = _
  ring

theorem refRegion_self_eq_empty (a b : Fin m → ℝ) (P : ℝ[X]) (l : Fin m) {β : Fin 2 → ZMod 2}
    (h : β 0 ≠ β 1) : refRegion a b P P l β = ∅ := by
  ext t
  simp only [refRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h0 h1
  rw [walshSign_of_ne h] at h1
  nlinarith

/-- On the diagonal the `walsh11`-coordinate is `|u|²` times the normalized measure of the
points of `I_l` off the roots. -/
theorem walsh11_refF_of_diag (a b : Fin m → ℝ) {x : Pt (c + e)} (hx : x 1 = x 0) (l : Fin m) :
    walsh11 (refF c e a b x l) = uNorm c e (x 0) ^ 2 *
      ((volume.real (refRegion a b (refPoly c e (x 0)) (refPoly c e (x 0)) l ![0, 0]) +
        volume.real (refRegion a b (refPoly c e (x 0)) (refPoly c e (x 0)) l ![1, 1])) /
          (b l - a l)) := by
  rw [walsh11_eq]
  simp only [refF, hx]
  rw [refRegion_self_eq_empty a b _ l (β := ![0, 1]) (by decide),
    refRegion_self_eq_empty a b _ l (β := ![1, 0]) (by decide)]
  simp only [Measure.real, measure_empty, ENNReal.toReal_zero, zero_div]
  ring

/-- **The sign shield** for the reference map. -/
theorem isShielded_ref (a b : Fin m → ℝ) (hab : ∀ l, a l < b l) :
    IsShielded (refF c e a b) := by
  intro x hx l
  rw [walsh11_refF_of_diag a b hx l]
  have := sub_pos.mpr (hab l)
  positivity

/-- The reference map has no zeros on the diagonal (for `m ≥ 1`): there, `walsh11 = |u|² = 1`. -/
theorem ref_not_mem_zeroSet_of_diag (a b : Fin m → ℝ) (hab : ∀ l, a l < b l) (hm : 0 < m)
    {x : Pt (c + e)} (hx : x 1 = x 0) : x ∉ zeroSet (refF c e a b) (refG c e) := by
  rintro ⟨hF, hG⟩
  set l : Fin m := ⟨0, hm⟩
  have hv : ∀ k, (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) (vIdx c e k) = 0 := fun k =>
    congrFun (congrFun hG 0) k
  have hu := uNorm_eq_one (c := c) (e := e) (by simp) hv
  have hw := walsh11_refF_of_diag a b hx l
  rw [hF] at hw
  have hsum := sum_measureReal_refRegion a b (refPoly_ne_zero (c := c) (e := e)
    (x := (x 0 : EuclideanSpace ℝ (Fin (c + e + 1)))) (by rw [hu]; norm_num))
    (refPoly_ne_zero (c := c) (e := e) (x := (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))))
      (by rw [hu]; norm_num)) l (hab l)
  rw [sum_pattern, refRegion_self_eq_empty a b _ l (β := ![0, 1]) (by decide),
    refRegion_self_eq_empty a b _ l (β := ![1, 0]) (by decide)] at hsum
  simp only [measureReal_empty, add_zero] at hsum
  rw [hu] at hw
  have hlen := sub_pos.mpr (hab l)
  simp only [Pi.zero_apply, walsh11_eq, sub_self, add_zero, one_pow, one_mul] at hw
  rw [show volume.real _ + volume.real _ = b l - a l by linarith, div_self hlen.ne'] at hw
  norm_num at hw

end TopComb.MassPartition
