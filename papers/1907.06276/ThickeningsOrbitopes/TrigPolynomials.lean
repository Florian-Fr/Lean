module

public import ThickeningsOrbitopes.BorsukUlam
public import TopComb.Riemannian.Jung.Euclidean
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Raked trigonometric polynomials and the symmetric moment curve

Corollaries 13, 14 and 15, Theorem 4 and Theorem 5 of arXiv:1907.06276, with the sharpness of
Theorem 5.

A point of `S¹` is given by an angle `t` (the point `TopComb.Rips.circlePoint t`), a set of points
by a set `X : Set ℝ` of angles, and its diameter is that of `circlePoint '' X` in the geodesic
circle `TopComb.Rips.GeoSphere 1` (circumference `2π`). Raked homogeneous trigonometric
polynomials of degree at most `2k − 1` are `rakedPoly k z`, of degree exactly `2k − 1` when
`RakedDegreeEq k z` (`ThickeningsOrbitopes.Defs`).

* `corollary_13`, `corollary_14`: from Theorem 1, a zero convex combination forces a nonpositive
  value.
* `theorem_5`: Theorem 5 of the library (`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`,
  proved there by a different argument, with products of linear forms); `theorem_5_sharp`: the
  vertices of a regular `(2k+1)`-gon, whose moment points sum to zero
  (`sum_symTrigMoment_polygon`).
* `corollary_15` and `theorem_4_pos` (the first part of Theorem 4): Theorem 5 for the closure of
  `X`, which has the same diameter, separation of the compact convex hull from the origin, and a
  small multiple of `cos((2k−1)t)` added to make the degree exactly `2k − 1`.
* `theorem_4_zero` (the second part of Theorem 4) and `theorem_4_zero_of_le` (the same for degree
  at most `2k − 1`): the regular `(2k+1)`-gon.
-/

noncomputable section

open Real Set
open TopComb TopComb.Rips TopComb.Circle

namespace ThickeningsOrbitopes

/-- If the origin is a convex combination of values of `F`, every linear functional is
nonpositive at one of them. -/
theorem exists_nonpos_of_zero_mem_convexHull {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {F : α → E} {X : Set α} (h : (0 : E) ∈ convexHull ℝ (F '' X)) :
    ∃ x ∈ X, ℓ (F x) ≤ 0 := by
  by_contra! hpos
  have hsub : F '' X ⊆ ℓ ⁻¹' Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hpos x hx
  have := convexHull_min hsub ((convex_Ioi 0).linear_preimage ℓ) h
  simp at this

/-- The functional `y ↦ ∑ zⱼ yⱼ` on `ℝⁿ`. -/
def coordFunctional {n : ℕ} (z : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun y := ∑ j, z j * y j
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum, mul_left_comm]

/-- **Corollary 13** of arXiv:1907.06276. For odd continuous functions `f₁, …, f_{2k+1}` on `S¹`
there is a subset `X ⊆ S¹` of diameter at most `2πk/(2k+1)` such that no function
`p = ∑ zⱼ fⱼ` is positive on `X`. -/
theorem corollary_13 (k : ℕ) (f : Fin (2 * k + 1) → C(GeoSphere 1, ℝ))
    (hf : ∀ i x, f i (-x) = -f i x) :
    ∃ X : Set (GeoSphere 1), X.Finite ∧ Metric.diam X ≤ 2 * π * k / (2 * k + 1) ∧
      ∀ z : Fin (2 * k + 1) → ℝ, ∃ x ∈ X, ∑ j, z j * f j x ≤ 0 := by
  let F : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k + 1))) :=
    ⟨fun x => WithLp.toLp 2 fun i => f i x,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (f i).continuous)⟩
  obtain ⟨X, hXf, hXd, h0⟩ := theorem_1 k F fun x => by
    ext i
    simp [F, hf]
  exact ⟨X, hXf, hXd, fun z => exists_nonpos_of_zero_mem_convexHull (coordFunctional z) h0⟩

/-- `(x₀ + i x₁)^d` for a point `x` of the circle. -/
def circlePow (d : ℕ) (x : GeoSphere 1) : ℂ :=
  ((x.toSphere.val 0 : ℂ) + (x.toSphere.val 1 : ℂ) * Complex.I) ^ d

theorem continuous_circlePow (d : ℕ) : Continuous (circlePow d) := by
  have h : Continuous fun x : GeoSphere 1 => (x.toSphere.val : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp (GeoSphere.homeomorph 1).continuous
  unfold circlePow
  fun_prop

theorem circlePow_neg {d : ℕ} (hd : Odd d) (x : GeoSphere 1) :
    circlePow d (-x) = -circlePow d x := by
  have h : (((-x).toSphere.val 0 : ℝ) : ℂ) + ((-x).toSphere.val 1 : ℂ) * Complex.I =
      -(((x.toSphere.val 0 : ℂ) + (x.toSphere.val 1 : ℂ) * Complex.I)) := by
    simp only [GeoSphere.toSphere_neg, coe_neg_sphere, PiLp.neg_apply, Complex.ofReal_neg]
    ring
  simp only [circlePow, h, hd.neg_pow]

theorem circlePow_circlePoint (d : ℕ) (t : ℝ) :
    circlePow d (GeoSphere.ofSphere (circlePoint t)) =
      ((Real.cos (d * t) : ℝ) : ℂ) + ((Real.sin (d * t) : ℝ) : ℂ) * Complex.I := by
  have h : (((circlePoint t).val 0 : ℝ) : ℂ) + (((circlePoint t).val 1 : ℝ) : ℂ) * Complex.I =
      Complex.cos t + Complex.sin t * Complex.I := by
    simp [circlePoint, Complex.ofReal_cos, Complex.ofReal_sin]
  change ((((circlePoint t).val 0 : ℝ) : ℂ) + (((circlePoint t).val 1 : ℝ) : ℂ) * Complex.I) ^ d
    = _
  rw [h, Complex.cos_add_sin_mul_I_pow]
  push_cast
  rfl

/-- **Corollary 14** of arXiv:1907.06276. For odd degrees `d₁, …, d_{2k+1}` and functions
`fᵢ = sin` or `fᵢ = cos`, there is a subset `X ⊆ S¹` of diameter at most `2πk/(2k+1)` such that
no polynomial `p(t) = ∑ zⱼ fⱼ(dⱼ t)` is positive on `X`. -/
theorem corollary_14 (k : ℕ) (d : Fin (2 * k + 1) → ℕ) (hd : ∀ i, Odd (d i))
    (f : Fin (2 * k + 1) → ℝ → ℝ) (hf : ∀ i, f i = Real.sin ∨ f i = Real.cos) :
    ∃ X : Set ℝ, X.Finite ∧
      Metric.diam (circlePoint '' X : Set (GeoSphere 1)) ≤ 2 * π * k / (2 * k + 1) ∧
      ∀ z : Fin (2 * k + 1) → ℝ, ∃ t ∈ X, ∑ j, z j * f j (d j * t) ≤ 0 := by
  classical
  let g : Fin (2 * k + 1) → C(GeoSphere 1, ℝ) := fun i =>
    if f i = Real.sin then ⟨fun x => (circlePow (d i) x).im,
      Complex.continuous_im.comp (continuous_circlePow (d i))⟩
    else ⟨fun x => (circlePow (d i) x).re, Complex.continuous_re.comp (continuous_circlePow (d i))⟩
  have hg_sin : ∀ i x, f i = Real.sin → g i x = (circlePow (d i) x).im := by
    intro i x h
    simp only [g]
    split_ifs
    rfl
  have hg_cos : ∀ i x, f i ≠ Real.sin → g i x = (circlePow (d i) x).re := by
    intro i x h
    simp only [g]
    split_ifs with h'
    · exact absurd h' h
    · rfl
  have hg_odd : ∀ i x, g i (-x) = -g i x := by
    intro i x
    by_cases h : f i = Real.sin
    · rw [hg_sin i _ h, hg_sin i _ h, circlePow_neg (hd i), Complex.neg_im]
    · rw [hg_cos i _ h, hg_cos i _ h, circlePow_neg (hd i), Complex.neg_re]
  have hg_val : ∀ i t, g i (GeoSphere.ofSphere (circlePoint t)) = f i (d i * t) := by
    intro i t
    rcases hf i with h | h
    · rw [hg_sin i _ h, circlePow_circlePoint, h]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]
      ring
    · have hne : f i ≠ Real.sin := by
        intro h'
        have := congrFun (h.symm.trans h') 0
        simp at this
      rw [hg_cos i _ hne, circlePow_circlePoint, h]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
  obtain ⟨Y, hYf, hYd, hY⟩ := corollary_13 k g hg_odd
  let ang : GeoSphere 1 → ℝ := Function.surjInv circlePoint_surjective
  have hang : ∀ y, GeoSphere.ofSphere (circlePoint (ang y)) = y :=
    fun y => Function.surjInv_eq circlePoint_surjective y
  have himage : (circlePoint '' (ang '' Y) : Set (GeoSphere 1)) = Y := by
    ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      change GeoSphere.ofSphere (circlePoint (ang y')) ∈ Y
      rw [hang]
      exact hy'
    · intro hy
      exact ⟨ang y, ⟨y, hy, rfl⟩, hang y⟩
  refine ⟨ang '' Y, hYf.image ang, by rw [himage]; exact hYd, fun z => ?_⟩
  obtain ⟨y, hy, hle⟩ := hY z
  refine ⟨ang y, mem_image_of_mem ang hy, ?_⟩
  simpa [← hg_val, hang] using hle

/-- **Theorem 5** of arXiv:1907.06276 (in the library, by a different argument). If
`X ⊆ S¹` has `diam(X) < 2πk/(2k+1)`, then `conv(sm_{2k}(X))` does not contain the origin. -/
theorem theorem_5 (k : ℕ) {X : Set ℝ}
    (hX : Metric.diam (circlePoint '' X : Set (GeoSphere 1)) < 2 * π * k / (2 * k + 1)) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ (symTrigMoment k '' X) :=
  zero_notMem_convexHull_symTrigMoment fun _ hs _ ht =>
    (dist_le_diam_geoSphere (X := (circlePoint '' X : Set (GeoSphere 1)))
      (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)).trans_lt hX

/-- The angles of the vertices of a regular `(2k+1)`-gon. -/
def polygonAngle (k : ℕ) (i : Fin (2 * k + 1)) : ℝ := 2 * π * i.val / ((2 * k + 1 : ℕ) : ℝ)

/-- The sums of `cos (m t)` and `sin (m t)` over the vertices of a regular `N`-gon vanish for
`0 < m < N`. -/
theorem sum_cos_sin_polygon {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    (∑ i : Fin N, Real.cos (m * (2 * π * i.val / N)) = 0) ∧
      ∑ i : Fin N, Real.sin (m * (2 * π * i.val / N)) = 0 := by
  have hN : N ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / N) with hζdef
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hx : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmN
  have hxN : (ζ ^ m) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : ∑ i ∈ Finset.range N, (ζ ^ m) ^ i = 0 := by
    rw [geom_sum_eq hx, hxN, sub_self, zero_div]
  have hterm : ∀ i : ℕ, (ζ ^ m) ^ i =
      Complex.exp (((m * (2 * π * i / N) : ℝ) : ℂ) * Complex.I) := by
    intro i
    rw [← pow_mul, hζdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simp only [hterm] at hsum
  constructor
  · have := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at this
    simpa only [Complex.exp_ofReal_mul_I_re] using this
  · have := congrArg Complex.im hsum
    rw [Complex.im_sum, Complex.zero_im] at this
    simpa only [Complex.exp_ofReal_mul_I_im] using this

/-- The moment points of the vertices of a regular `(2k+1)`-gon sum to zero. -/
theorem sum_symTrigMoment_polygon (k : ℕ) :
    ∑ i, symTrigMoment k (polygonAngle k i) = 0 := by
  ext j
  have hm0 : 0 < 2 * (j.val / 2) + 1 := by omega
  have hmN : 2 * (j.val / 2) + 1 < 2 * k + 1 := by have := j.isLt; omega
  obtain ⟨hc, hs⟩ := sum_cos_sin_polygon hm0 hmN
  simp only [symTrigMoment, polygonAngle, PiLp.zero_apply]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply]
  split_ifs
  · exact hc
  · exact hs

/-- The vertices of a regular `(2k+1)`-gon have diameter `2πk/(2k+1)`. -/
theorem diam_polygon (k : ℕ) :
    Metric.diam (circlePoint '' range (polygonAngle k) : Set (GeoSphere 1)) =
      2 * π * k / (2 * k + 1) := by
  have hN : ((2 * k + 1 : ℕ) : ℝ) = 2 * k + 1 := by push_cast; ring
  have hpt : ∀ i, circlePoint (polygonAngle k i) = samplePoint (2 * k + 1) i := fun _ => rfl
  have hdist : ∀ s t : Fin (2 * k + 1),
      dist (GeoSphere.ofSphere (samplePoint (2 * k + 1) s))
        (GeoSphere.ofSphere (samplePoint (2 * k + 1) t)) =
      2 * π * (min (s - t).val (t - s).val : ℕ) / ((2 * k + 1 : ℕ) : ℝ) :=
    fun s t => angle_samplePoint s t
  have hmin : ∀ s t : Fin (2 * k + 1), min (s - t).val (t - s).val ≤ k := by
    intro s t
    rcases eq_or_ne s t with rfl | hst
    · simp
    · have := val_sub_add_val_sub hst
      omega
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (two_pi_mul_div_nonneg k) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨t, rfl⟩, rfl⟩
    change dist (GeoSphere.ofSphere (circlePoint (polygonAngle k s)))
      (GeoSphere.ofSphere (circlePoint (polygonAngle k t))) ≤ _
    rw [hpt, hpt, hdist, hN]
    gcongr
    exact_mod_cast hmin s t
  · let s : Fin (2 * k + 1) := 0
    let t : Fin (2 * k + 1) := ⟨k, by omega⟩
    have hk : min (s - t).val (t - s).val = k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · simp [s, t, hk0]
      · have hst : s ≠ t := by
          intro h
          have := congrArg Fin.val h
          simp [s, t] at this
          omega
        have h1 := val_sub_add_val_sub hst
        have h2 : (t - s).val = k := by simp [s, t]
        omega
    have := dist_le_diam_geoSphere
      (X := (circlePoint '' range (polygonAngle k) : Set (GeoSphere 1)))
      (mem_image_of_mem _ (mem_range_self s)) (mem_image_of_mem _ (mem_range_self t))
    change dist (GeoSphere.ofSphere (circlePoint (polygonAngle k s)))
      (GeoSphere.ofSphere (circlePoint (polygonAngle k t))) ≤ _ at this
    rwa [hpt, hpt, hdist, hk, hN] at this

/-- The origin is the centroid of the moment points of the vertices of a regular `(2k+1)`-gon. -/
theorem zero_mem_convexHull_polygon (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∈
      convexHull ℝ (symTrigMoment k '' range (polygonAngle k)) := by
  have hsum := sum_symTrigMoment_polygon k
  have hN : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h := (convex_convexHull ℝ (symTrigMoment k '' range (polygonAngle k))).sum_mem
    (t := Finset.univ) (w := fun _ => 1 / ((2 * k + 1 : ℕ) : ℝ))
    (z := fun i => symTrigMoment k (polygonAngle k i)) (fun _ _ => by positivity)
    (by simp [Finset.card_univ]; field_simp)
    (fun i _ => subset_convexHull ℝ _ ⟨_, mem_range_self i, rfl⟩)
  rwa [← Finset.smul_sum, hsum, smul_zero] at h

/-- **Sharpness of Theorem 5**: the vertices of a regular `(2k+1)`-gon form a set of diameter
`2πk/(2k+1)` whose moment points have the origin in their convex hull. -/
theorem theorem_5_sharp (k : ℕ) :
    ∃ X : Set ℝ, X.Finite ∧
      Metric.diam (circlePoint '' X : Set (GeoSphere 1)) = 2 * π * k / (2 * k + 1) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * k))) ∈ convexHull ℝ (symTrigMoment k '' X) :=
  ⟨range (polygonAngle k), finite_range _, diam_polygon k, zero_mem_convexHull_polygon k⟩

/-- The coordinates of `sm_{2k}(t)` are at most one in absolute value. -/
theorem abs_symTrigMoment_le_one (k : ℕ) (t : ℝ) (i : Fin (2 * k)) :
    |symTrigMoment k t i| ≤ 1 := by
  simp only [symTrigMoment]
  split_ifs
  · exact abs_cos_le_one _
  · exact abs_sin_le_one _

/-- **Corollary 15** of arXiv:1907.06276. Given a subset `X ⊆ S¹` of diameter less than
`2πk/(2k+1)`, there exists a raked homogeneous trigonometric polynomial of degree `2k − 1` that is
positive on all of the points in `X`. -/
theorem corollary_15 (k : ℕ) {X : Set ℝ}
    (hX : Metric.diam (circlePoint '' X : Set (GeoSphere 1)) < 2 * π * k / (2 * k + 1)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * k)), RakedDegreeEq k z ∧ ∀ t ∈ X, 0 < rakedPoly k z t := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd hX (by simpa using Metric.diam_nonneg)
  set A : Set (GeoSphere 1) := circlePoint '' X with hA
  set B := closure A
  have hB : Metric.diam B < 2 * π * k / (2 * k + 1) := by rwa [Metric.diam_closure]
  set K := symMomentGeo k '' B
  have hKc : IsCompact K := isClosed_closure.isCompact.image (symMomentGeo k).continuous
  have h0K : (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ K :=
    zero_notMem_convexHull_symMomentGeo k hB
  obtain ⟨f, u, v, hfu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ K) (Jung.isCompact_convexHull_of_isCompact hKc) (convex_singleton 0)
    isClosed_singleton (disjoint_singleton_right.mpr h0K)
  have hv0 : v < 0 := by simpa using hv 0 rfl
  set z₀ : EuclideanSpace ℝ (Fin (2 * k)) := -(InnerProductSpace.toDual ℝ _).symm f
  have hz₀ : ∀ a ∈ K, -u < inner ℝ z₀ a := by
    intro a ha
    have := hfu a (subset_convexHull ℝ K ha)
    simp only [z₀, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simpa using neg_lt_neg this
  let i₀ : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
  set ε : ℝ := if z₀ i₀ = 0 then -u / 2 else 0
  have hε0 : 0 ≤ ε := by
    simp only [ε]
    split_ifs <;> linarith
  have hεu : ε < -u := by
    simp only [ε]
    split_ifs <;> linarith
  refine ⟨z₀ + ε • EuclideanSpace.single i₀ 1, ⟨i₀, by simp [i₀]; omega, ?_⟩, fun t ht => ?_⟩
  · have hzi : (z₀ + ε • EuclideanSpace.single i₀ (1 : ℝ)) i₀ = z₀ i₀ + ε := by simp
    rw [hzi]
    by_cases h : z₀ i₀ = 0
    · have hε : ε = -u / 2 := by simp [ε, h]
      rw [h, hε]
      linarith
    · have hε : ε = 0 := by simp [ε, h]
      rwa [hε, add_zero]
  · have hmem : symTrigMoment k t ∈ K := by
      refine ⟨GeoSphere.ofSphere (circlePoint t), subset_closure (mem_image_of_mem _ ht), ?_⟩
      exact symMomentGeo_circlePoint k t
    have h1 := hz₀ _ hmem
    have h2 := abs_symTrigMoment_le_one k t i₀
    have h3 : -ε ≤ ε * symTrigMoment k t i₀ := by
      have := neg_abs_le (symTrigMoment k t i₀)
      nlinarith [abs_nonneg (symTrigMoment k t i₀)]
    simp only [rakedPoly, TopComb.CircleThickening.rakedPoly, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, RCLike.conj_to_real]
    linarith

/-- **Theorem 4** of arXiv:1907.06276, first part. Let `X ⊆ S¹` with `diam(X) < 2πk/(2k+1)`.
Then there is a raked homogeneous trigonometric polynomial of degree `2k − 1` that is positive on
`X`. -/
theorem theorem_4_pos (k : ℕ) {X : Set ℝ}
    (hX : Metric.diam (circlePoint '' X : Set (GeoSphere 1)) < 2 * π * k / (2 * k + 1)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * k)), RakedDegreeEq k z ∧ ∀ t ∈ X, 0 < rakedPoly k z t :=
  corollary_15 k hX

/-- **Theorem 4** of arXiv:1907.06276, second part, for degree at most `2k − 1`: the vertices of a
regular `(2k+1)`-gon form a set `X ⊆ S¹` of diameter `2πk/(2k+1)` on which no raked homogeneous
trigonometric polynomial of degree at most `2k − 1` is positive. -/
theorem theorem_4_zero_of_le (k : ℕ) :
    ∃ X : Set ℝ, X.Finite ∧
      Metric.diam (circlePoint '' X : Set (GeoSphere 1)) = 2 * π * k / (2 * k + 1) ∧
      ∀ z : EuclideanSpace ℝ (Fin (2 * k)), ∃ t ∈ X, rakedPoly k z t ≤ 0 := by
  obtain ⟨X, hXf, hXd, h0⟩ := theorem_5_sharp k
  exact ⟨X, hXf, hXd, fun z =>
    exists_nonpos_of_zero_mem_convexHull (innerₛₗ ℝ z) h0⟩

/-- **Theorem 4** of arXiv:1907.06276, second part. There is a set `X ⊆ S¹` of diameter
`2πk/(2k+1)` such that no raked homogeneous trigonometric polynomial of degree `2k − 1` is
positive on `X`. -/
theorem theorem_4_zero (k : ℕ) :
    ∃ X : Set ℝ, X.Finite ∧
      Metric.diam (circlePoint '' X : Set (GeoSphere 1)) = 2 * π * k / (2 * k + 1) ∧
      ∀ z : EuclideanSpace ℝ (Fin (2 * k)), RakedDegreeEq k z → ∃ t ∈ X, rakedPoly k z t ≤ 0 := by
  obtain ⟨X, hXf, hXd, h⟩ := theorem_4_zero_of_le k
  exact ⟨X, hXf, hXd, fun z _ => h z⟩

end ThickeningsOrbitopes
