module

public import Mathlib.Analysis.Asymptotics.Defs
public import TopComb.MetricCoverings.ArcwiseIsometries
public import TopComb.RiemannianMetrics.AlmostEuclidean
public import TopComb.RiemannianMetrics.EuclideanCoordinates
public import TopComb.RiemannianMetrics.NormalSections
public import TopComb.RiemannianMetrics.SphericalRegions
public import TopComb.RiemannianMetrics.TangentDevelopable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace

/-!
# Chapter 5, Section 1: embedded surfaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1.4, pp. 143–145.

The metric that is induced by a map `r` from a planar region into `ℝ³` has the scalar products
`⟪dr V, dr W⟫`; its coefficients are `coeffE 𝓘(ℝ, V) r`, `coeffF 𝓘(ℝ, V) r`, `coeffG 𝓘(ℝ, V) r`. In
part 2 of Exercise 5.1.8 the smooth curve has length at most `L + ε`, as in the hint of the book.
-/

public section

open Asymptotics Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthStructures TopComb.MetricCoverings TopComb.RiemannianMetrics
open scoped ContDiff ENNReal Manifold Topology

namespace MetricGeometry

/-- The three-dimensional Euclidean space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Exercise 5.1.8**, part 1 (p. 144): let `n` be the unit normal of the surface `r(Ω)` at `r(p)`.
For `q` close to `p`, the plane through `r(p)` and `r(q)` that contains the normal intersects the
surface near `r(p)` in a smooth curve `t ↦ r(c_q(t))` from `r(p)` to `r(q)`, and its length
`ρ(p, q)` satisfies `ρ(p, q) - |r(p) r(q)| = o(|r(p) r(q)|)`. -/
theorem exercise_5_1_8_1 {r : ℝ × ℝ → ℝ³} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hr : ContDiffOn ℝ ∞ r Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hinj : Function.Injective (fderiv ℝ r p))
    {n : ℝ³} (hn : ‖n‖ = 1) (hnr : ∀ u, inner ℝ n (fderiv ℝ r p u) = 0) :
    ∃ W ∈ 𝓝 p, W ⊆ Ω ∧ InjOn r W ∧ ∃ c : ℝ × ℝ → ℝ → ℝ × ℝ,
      (∀ᶠ q in 𝓝 p, c q 0 = p ∧ c q 1 = q ∧ ContDiffOn ℝ ∞ (c q) (Icc 0 1) ∧
        MapsTo (c q) (Icc 0 1) W ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ W,
          (∃ b : ℝ, r z = r p + t • (r q - r p) + b • n) ↔ z = c q t) ∧
      (fun q ↦ (eVariationOn (r ∘ c q) (Icc 0 1)).toReal - dist (r p) (r q)) =o[𝓝 p]
        fun q ↦ dist (r p) (r q) := by
  obtain ⟨W, hW, hWΩ, hWr, c, hc, hlen⟩ := exists_normalSection (by simp) hΩ
    (by exact_mod_cast le_top) hr hp hinj hn hnr
  refine ⟨W, hW, hWΩ, hWr, c, hc, isLittleO_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [hc, hlen ε hε] with q hq hq'
  have h1 : edist (r p) (r q) ≤ eVariationOn (r ∘ c q) (Icc 0 1) := by
    have := eVariationOn.edist_le (r ∘ c q) (s := Icc 0 1) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    simpa [hq.1, hq.2.1] using this
  have h2 : dist (r p) (r q) ≤ (eVariationOn (r ∘ c q) (Icc 0 1)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono (hq'.trans_lt ENNReal.ofReal_lt_top).ne h1
  have h3 : (eVariationOn (r ∘ c q) (Icc 0 1)).toReal ≤ (1 + ε) * dist (r p) (r q) := by
    rw [dist_comm, dist_eq_norm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hq'
  rw [Real.norm_of_nonneg (sub_nonneg.2 h2), Real.norm_of_nonneg dist_nonneg]
  linarith

section Induced

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  {r : Ω → ℝ³}

/-- **Exercise 5.1.8**, part 2 (p. 144): let `Ω` carry the metric that is induced by `r`. For every
continuous curve in the surface of finite length `L` and every `ε > 0` there is a `C¹` curve with
the same endpoints whose length is at most `L + ε`. -/
theorem exercise_5_1_8_2 (hr : ContMDiff I 𝓘(ℝ, ℝ³) 1 r)
    (hΩ : ∀ x (v : TangentSpace I x), ‖mvfderiv I r x v‖ = ‖v‖) {c : ℝ → Ω}
    (hc : ContinuousOn c (Icc 0 1)) {L : ℝ≥0∞} (hL : eVariationOn (r ∘ c) (Icc 0 1) = L)
    (hL' : L ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ γ : ℝ → Ω, γ 0 = c 0 ∧ γ 1 = c 1 ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      eVariationOn (r ∘ γ) (Icc 0 1) ≤ L + ε := by
  have hiso := isArcwiseIsometry_of_norm_mvfderiv_eq hr hΩ
  have h1 : edist (c 0) (c 1) < L + ε := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hL' hε)
    rw [← hL, hiso c 0 1 hc]
    exact eVariationOn.edist_le c (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [IsRiemannianManifold.out (I := I)] at h1
  obtain ⟨γ, h0, h1', hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt h1
  refine ⟨γ, h0, h1', hγ, ?_⟩
  rw [hiso γ 0 1 hγ.continuousOn]
  exact (eVariationOn_le_pathELength hγ).trans hlen.le

/-- **The conclusion of Exercise 5.1.8** (p. 144): the Riemannian distance `d` of the induced metric
is the intrinsic distance `d_I` that is given by the Euclidean lengths of all continuous curves in
the surface, and both lengths of every continuous curve agree. -/
theorem exercise_5_1_8_distance (hr : ContMDiff I 𝓘(ℝ, ℝ³) 1 r)
    (hΩ : ∀ x (v : TangentSpace I x), ‖mvfderiv I r x v‖ = ‖v‖) :
    IsArcwiseIsometry r ∧
      ∀ x y : Ω, edist x y = ((ofMetric ℝ³).comap r).pathEDist x y := by
  have hiso := isArcwiseIsometry_of_norm_mvfderiv_eq hr hΩ
  have : IsLengthSpace Ω := isLengthSpace I
  exact ⟨hiso, hiso.edist_eq_pathEDist_comap⟩

end Induced

/-- **Exercise 5.1.9** (p. 144): the maps `ϕ(u, v) = (u, v, 0)` and `ψ(u, v) = (sin u, cos u, v)`
are injective on the unit square and induce the same metric, with `E = G = 1` and `F = 0`. -/
theorem exercise_5_1_9 :
    let ϕ : ℝ × ℝ → ℝ³ := fun z ↦ !₂[z.1, z.2, 0]
    let ψ : ℝ × ℝ → ℝ³ := fun z ↦ !₂[Real.sin z.1, Real.cos z.1, z.2]
    InjOn ϕ (Icc 0 1 ×ˢ Icc 0 1) ∧ InjOn ψ (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z, coeffE 𝓘(ℝ, ℝ³) ϕ z = 1 ∧ coeffF 𝓘(ℝ, ℝ³) ϕ z = 0 ∧ coeffG 𝓘(ℝ, ℝ³) ϕ z = 1) ∧
      ∀ z, coeffE 𝓘(ℝ, ℝ³) ψ z = 1 ∧ coeffF 𝓘(ℝ, ℝ³) ψ z = 0 ∧ coeffG 𝓘(ℝ, ℝ³) ψ z = 1 := by
  intro ϕ ψ
  refine ⟨fun z _ w _ h ↦ ?_, fun z hz w hw h ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact Prod.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)
  · refine Prod.ext (Real.injOn_sin ?_ ?_ (congrFun (congrArg WithLp.ofLp h) 0))
      (congrFun (congrArg WithLp.ofLp h) 2)
    · exact ⟨by linarith [hz.1.1, Real.pi_gt_three], by linarith [hz.1.2, Real.pi_gt_three]⟩
    · exact ⟨by linarith [hw.1.1, Real.pi_gt_three], by linarith [hw.1.2, Real.pi_gt_three]⟩
  · have hd : ContDiff ℝ ∞ ϕ := contDiff_euclidean.2 fun i ↦ by
      fin_cases i
      exacts [contDiff_fst, contDiff_snd, contDiff_const]
    have h := coeffs_vectorSpace (z := z) (hd.differentiable (by simp) z)
      (hasDerivAt_vec3 (hasDerivAt_id' z.1) (hasDerivAt_const _ z.2) (hasDerivAt_const _ 0))
      (hasDerivAt_vec3 (hasDerivAt_const _ z.1) (hasDerivAt_id' z.2) (hasDerivAt_const _ 0))
    rw [h.1, h.2.1, h.2.2]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp
  · have hd : ContDiff ℝ ∞ ψ := contDiff_euclidean.2 fun i ↦ by
      fin_cases i
      exacts [Real.contDiff_sin.comp contDiff_fst, Real.contDiff_cos.comp contDiff_fst,
        contDiff_snd]
    have h := coeffs_vectorSpace (z := z) (hd.differentiable (by simp) z)
      (hasDerivAt_vec3 (Real.hasDerivAt_sin z.1) (Real.hasDerivAt_cos z.1)
        (hasDerivAt_const _ z.2))
      (hasDerivAt_vec3 (hasDerivAt_const _ (Real.sin z.1)) (hasDerivAt_const _ (Real.cos z.1))
        (hasDerivAt_id' z.2))
    rw [h.1, h.2.1, h.2.2]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination Real.sin_sq_add_cos_sq z.1

/-- **Exercise 5.1.10** (p. 144): let `γ` be a curve parametrized by arc length with nonvanishing
curvature, and `ϕ(u, v) = γ(u) + v γ'(u)`. Every point `(u₀, v₀)` with `v₀ ≠ 0` has a neighbourhood
that, with the metric induced by `ϕ`, is isometric to a planar region: there is a diffeomorphism `e`
onto an open subset of the plane that preserves the scalar products of tangent vectors. -/
theorem exercise_5_1_10 {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ u, ‖deriv γ u‖ = 1)
    (h2 : ∀ u, deriv (deriv γ) u ≠ 0) (u₀ : ℝ) {v₀ : ℝ} (hv : v₀ ≠ 0) :
    let ϕ : ℝ × ℝ → ℝ³ := fun w ↦ γ w.1 + w.2 • deriv γ w.1
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ, (u₀, v₀) ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ z ∈ e.source, Function.Injective (fderiv ℝ ϕ z) ∧
        ∀ a b : ℝ × ℝ, (inner ℝ (fderiv ℝ e z a) (fderiv ℝ e z b) : ℝ) =
          inner ℝ (fderiv ℝ ϕ z a) (fderiv ℝ ϕ z b) :=
  exists_planar_coordinates_of_tangent_developable hγ h1 (h2 u₀) hv

/-- **Exercise 5.1.11** (p. 145): let `r` be an embedding of a nonempty planar region `Ω` whose
image belongs to a sphere. Then `Ω` with the metric induced by `r` is not isometric to a planar
region: no smooth map `f` from `Ω` to the plane preserves the scalar products of tangent vectors. -/
theorem exercise_5_1_11 {r : ℝ × ℝ → ℝ³} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hr : ContDiffOn ℝ ∞ r Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ r x)) {c : ℝ³} {R : ℝ}
    (hR : MapsTo r Ω (sphere c R)) :
    ¬∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ f Ω ∧ ∀ x ∈ Ω, ∀ a b,
      (inner ℝ (fderiv ℝ f x a) (fderiv ℝ f x b) : ℝ) =
        inner ℝ (fderiv ℝ r x a) (fderiv ℝ r x b) := by
  rintro ⟨f, hf, h⟩
  exact not_forall_inner_fderiv_eq_of_norm_eq (by simp) (by simp) (by simp) hΩ hne
    (hr.of_le ENat.LEInfty.out) (hf.of_le ENat.LEInfty.out) hinj
    (fun x hx ↦ mem_sphere_iff_norm.1 (hR hx)) h

end MetricGeometry
