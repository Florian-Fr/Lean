module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.AlmostSphericalSections.BanachMazurBodies
public import TopComb.AlmostSphericalSections.GaussianMaps
public import TopComb.AlmostSphericalSections.SphereSections

/-!
# Chapter 14: Almost spherical sections of convex bodies

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4, pp. 344–346.

A symmetric convex body `K` is a convex compact set with interior points that is symmetric about the
origin, `TopComb.IsSymmetricBody K`. Its norm is `gauge K`, and `f_K` is the restriction of the norm
to the sphere `S^(n-1)`. The section of `K` by a linear subspace `L` is the set `(↑) ⁻¹' K` in `L`.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb

open scoped NNReal Pointwise

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {K K₁ K₂ K₃ : Set (EuclideanSpace ℝ (Fin n))}

/-- **Bodies and norms** (p. 344). The gauge of a symmetric convex body `K` in `ℝⁿ` is a norm with
the unit ball `K`. Conversely the unit ball of a norm `p` on `ℝⁿ` is a symmetric convex body whose
gauge is `p`. -/
theorem page_344_norm :
    (IsSymmetricBody K →
      (∀ x y, gauge K (x + y) ≤ gauge K x + gauge K y) ∧
        (∀ (t : ℝ) (x), gauge K (t • x) = |t| * gauge K x) ∧ (∀ x, gauge K x = 0 ↔ x = 0) ∧
          K = {x | gauge K x ≤ 1}) ∧
      ∀ p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)), (∀ x, p x = 0 → x = 0) →
        IsSymmetricBody {x | p x ≤ 1} ∧ gauge {x | p x ≤ 1} = p := by
  refine ⟨fun hK => ⟨hK.gauge_add_le, hK.gauge_smul, fun x => hK.gauge_eq_zero_iff,
    Set.ext fun x => hK.mem_iff_gauge_le_one⟩, fun p hp =>
      ⟨isSymmetricBody_unitBall hp, funext (gauge_unitBall p)⟩⟩

/-- **Observation 14.4.3** (p. 345). Let `K` be a symmetric convex body in `ℝⁿ` that contains the
ball of radius `R > 0` around the origin. Then `‖x‖_K ≤ ‖x‖ / R` for all `x`, and the function
`x ↦ ‖x‖_K` has the Lipschitz constant `1 / R`. -/
theorem observation_14_4_3 (hK : IsSymmetricBody K) {R : ℝ≥0} (hR : 0 < R)
    (h : closedBall 0 (R : ℝ) ⊆ K) :
    (∀ x, gauge K x ≤ ‖x‖ / R) ∧ LipschitzWith R⁻¹ (gauge K) := by
  refine ⟨fun x => ?_, hK.convex.lipschitzWith_gauge hR (ball_subset_closedBall.trans h)⟩
  rw [le_div_iff₀ (by exact_mod_cast hR), mul_comm]
  exact (hK.closedBall_subset_iff (by exact_mod_cast hR)).1 h x

/-- The two inequalities of Lemma 14.3.1 in the form in which they are used. -/
private theorem half_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) :
    1 / 2 ≤ P.real {x | f x ≤ med P f} ∧ 1 / 2 ≤ P.real {x | med P f ≤ f x} := by
  obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
  have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := med P f)))
  have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := med P f)) hf)
  rw [probReal_univ] at h3 h4
  have h5 : {x | f x < med P f}ᶜ = {x | med P f ≤ f x} := by ext x; simp
  have h6 : {x | med P f < f x}ᶜ = {x | f x ≤ med P f} := by ext x; simp
  rw [h5] at h3
  rw [h6] at h4
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 14.4.4** (p. 345). Let `K` be a symmetric convex body in `ℝⁿ`, `n ≥ 1`, that
contains the unit ball, and let `m = med(f_K)`. Then `K` has a `2`-almost spherical section of
dimension at least `n m² / (144 log (60 / m)) - 1`. -/
theorem proposition_14_4_4 (hn : 1 ≤ n) (hK : IsSymmetricBody K) (h : closedBall 0 1 ⊆ K) {m : ℝ}
    (hm : m = med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) fun x => gauge K x) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      n * m ^ 2 / (144 * Real.log (60 / m)) - 1 ≤ finrank ℝ L ∧
        IsAlmostSpherical 2 ((↑) ⁻¹' K : Set L) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (f := fun x => gauge K x) (hK.continuous_gauge.comp continuous_subtype_val).measurable
  have h3 := hK.exists_section_ge_median_sq_div_log h h1 h2
  rwa [finrank_euclideanSpace_fin, ← hm] at h3

/-- **Theorem 14.4.5** (p. 345). Let `K` be a symmetric convex body in `ℝⁿ`, `n ≥ 1`, that contains
the unit ball, and let `m = med(f_K)`. Then `K` has a `2`-almost spherical section of dimension at
least `β n m²`, where `β = 1 / 7000`, and of dimension at least `1`. -/
theorem theorem_14_4_5 (hn : 1 ≤ n) (hK : IsSymmetricBody K) (h : closedBall 0 1 ⊆ K) {m : ℝ}
    (hm : m = med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) fun x => gauge K x) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      1 / 7000 * n * m ^ 2 ≤ finrank ℝ L ∧ 1 ≤ finrank ℝ L ∧
        IsAlmostSpherical 2 ((↑) ⁻¹' K : Set L) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (f := fun x => gauge K x) (hK.continuous_gauge.comp continuous_subtype_val).measurable
  obtain ⟨L, hL, h3⟩ := hK.exists_section_ge_median_sq h h1 h2
  rw [finrank_euclideanSpace_fin, ← hm] at hL
  exact ⟨L, by linarith, h3⟩

/-- **The claim in the proof of Theorem 14.4.5** (pp. 345–346). Let `N` be a `1/5`-net on the sphere
`S^(n-1)` and `K` a symmetric convex body such that `7/8 a ≤ ‖y‖_K ≤ a` for all `y ∈ N`. Then
`5/8 a ≤ ‖x‖_K ≤ 5/4 a` for all `x ∈ S^(n-1)`. -/
theorem page_346_net (hK : IsSymmetricBody K) {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hN : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 5) {a : ℝ}
    (h : ∀ y ∈ N, 7 / 8 * a ≤ gauge K y ∧ gauge K y ≤ a) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) : 5 / 8 * a ≤ gauge K x ∧ gauge K x ≤ 5 / 4 * a := by
  have h1 := seminorm_le_of_net hK.seminorm (by norm_num) hN (fun y hy => (h y hy).2) hx
  have h2 := le_seminorm_of_net hK.seminorm (by norm_num) hN (fun y hy => (h y hy).2)
    (fun y hy => (h y hy).1) hx
  rw [show a / (1 - 1 / 5) = 5 / 4 * a by ring] at h1 h2
  exact ⟨le_trans (le_of_eq (by ring)) h2, h1⟩

/-- **The Gaussian form of Theorem 14.4.5** (pp. 334–335 and 353). Let `K` be a symmetric convex
body in `ℝⁿ` with `‖x‖_K ≤ b ‖x‖`, let `M` be the mean of `‖x‖_K` with respect to the standard
Gaussian measure on `ℝⁿ`, and let `0 < ε ≤ 1`. If `k log (17 / ε) + log 2 < ε² M² / (128 b²)`, then
`K` has a `(1 + ε)`-almost ellipsoidal section of dimension `k`. -/
theorem page_353_gaussian_sections (hK : IsSymmetricBody K) {b : ℝ} (hb : 0 < b)
    (h : ∀ x, gauge K x ≤ b * ‖x‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : k * Real.log (17 / ε) + Real.log 2 <
      ε ^ 2 * (∫ x, gauge K x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 / (128 * b ^ 2)) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
      IsAlmostEllipsoidal (1 + ε) ((↑) ⁻¹' K : Set L) :=
  hK.exists_isAlmostEllipsoidal_section hb h hε hε1 hk

/-- **The Banach–Mazur distance** (p. 346). For symmetric convex bodies in `ℝⁿ`, `n ≥ 1`, let
`d(K₁, K₂)` be the infimum of the numbers `t > 0` with `T(K₁) ⊆ K₂ ⊆ t T(K₁)` for an invertible
linear map `T`. The infimum is attained. -/
theorem page_346_banach_mazur (hn : 1 ≤ n) (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    {t : ℝ} (ht : 0 < t) :
    bodyDist K₁ K₂ ≤ t ↔ ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      T '' K₁ ⊆ K₂ ∧ K₂ ⊆ t • (T '' K₁) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact h₁.bodyDist_le_iff h₂ rfl ht

/-- **The logarithm of the Banach–Mazur distance is a metric** (p. 346) on the classes of linearly
equivalent symmetric convex bodies in `ℝⁿ`, `n ≥ 1`. -/
theorem page_346_metric (hn : 1 ≤ n) (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂)
    (h₃ : IsSymmetricBody K₃) :
    0 ≤ Real.log (bodyDist K₁ K₂) ∧
      (Real.log (bodyDist K₁ K₂) = 0 ↔
        ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), T '' K₁ = K₂) ∧
      Real.log (bodyDist K₁ K₂) = Real.log (bodyDist K₂ K₁) ∧
      Real.log (bodyDist K₁ K₃) ≤ Real.log (bodyDist K₁ K₂) + Real.log (bodyDist K₂ K₃) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h12 := h₁.one_le_bodyDist h₂ rfl
  have h23 := h₂.one_le_bodyDist h₃ rfl
  have h13 := h₁.one_le_bodyDist h₃ rfl
  refine ⟨Real.log_nonneg h12, ?_, by rw [h₁.bodyDist_comm h₂ rfl], ?_⟩
  · rw [← h₁.bodyDist_eq_one_iff h₂ rfl]
    refine ⟨fun h => ?_, fun h => by rw [h, Real.log_one]⟩
    exact Real.eq_one_of_pos_of_log_eq_zero (by linarith) h
  · rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (h₁.bodyDist_triangle h₂ h₃ rfl rfl)

/-- **Bounds for the Banach–Mazur distance** (p. 346). For symmetric convex bodies in `ℝⁿ`, `n ≥ 1`,
the distance from the ball is at most `√n`, and the distance of any two of them is at most `n`. A
body is `t`-almost ellipsoidal if and only if its distance from the ball is at most `t`. -/
theorem page_346_bounds (hn : 1 ≤ n) (h₁ : IsSymmetricBody K₁) (h₂ : IsSymmetricBody K₂) :
    bodyDist K₁ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ √n ∧ bodyDist K₁ K₂ ≤ n ∧
      ∀ t : ℝ, 0 < t → (IsAlmostEllipsoidal t K₁ ↔
        bodyDist K₁ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ t) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h3 := h₁.bodyDist_closedBall_le
  have h4 := h₁.bodyDist_le_finrank h₂ rfl
  rw [finrank_euclideanSpace_fin] at h3 h4
  exact ⟨h3, h4, fun t ht => h₁.isAlmostEllipsoidal_iff_bodyDist_le ht⟩

end LecturesOnDiscreteGeometry
