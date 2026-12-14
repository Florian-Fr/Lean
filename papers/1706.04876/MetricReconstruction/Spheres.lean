module

public import MetricReconstruction.Basic
public import TopComb.MetricThickening.Barycenter

@[expose] public section

/-!
# Vietoris–Rips thickenings of spheres at small scales: Proposition 5.3 of arXiv:1706.04876

Let `S` be the unit sphere of a finite-dimensional real inner product space `E` of positive
dimension, with the geodesic (angular) metric (`TopComb.Discontinuity.AngSphere E`); for
`E = ℝ^{n+1}` this is `S^n`. For a law `μ = Σ λᵢ δ_{xᵢ}` on `S`, `f(μ) = Σ λᵢ xᵢ ∈ E`
(`sphereMean`), and `π` is the radial projection. Proposition 5.3 says that `πf` is a homotopy
equivalence from `VR^m(S; r)` to `S`, with homotopy inverse the Dirac embedding, for `0 < r`
below the regular-simplex angle.

This file treats `0 < r ≤ π/2`, for both conventions. The spherical Jung bound gives `f(μ) ≠ 0`
(`TopComb.MetricThickening.barycenter_ne_zero`), and `πf` is continuous. If the support of `μ`
has angular diameter `ρ ≤ π/2`, then `⟨f(μ), xⱼ⟩ ≥ cos ρ ≥ cos ρ · ‖f(μ)‖` for every support
point `xⱼ`, so `πf(μ)` is within angle `ρ` of every support point (`dist_normalize_sphereMean_le`).
Hence `{x₀, …, x_k, πf(μ)}` is a simplex and the linear homotopy
`(1 − t)μ + t δ_{πf(μ)}` stays in the thickening.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector `Σ λᵢ xᵢ ∈ E` of a law `Σ λᵢ δ_{xᵢ}` on the unit sphere of `E` (the map `f` of
Section 5 of arXiv:1706.04876). -/
def sphereMean (μ : FiniteProbability (AngSphere E)) : E :=
  μ.weights.sum fun x t => t • (x : E)

theorem inner_sphereMean (v : E) (μ : FiniteProbability (AngSphere E)) :
    inner ℝ v (sphereMean μ) = μ.linearExt fun x : AngSphere E => inner ℝ v (x : E) := by
  simp [sphereMean, FiniteProbability.linearExt, Finsupp.sum, inner_sum, real_inner_smul_right]

theorem norm_sphereMean_le (μ : FiniteProbability (AngSphere E)) : ‖sphereMean μ‖ ≤ 1 := by
  unfold sphereMean Finsupp.sum
  refine (norm_sum_le _ _).trans ?_
  have h := μ.total
  rw [Finsupp.sum] at h
  refine (Finset.sum_le_sum fun x _ => ?_).trans_eq h
  rw [norm_smul, AngSphere.coe_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg x)]

/-- If the support of a law on the sphere has angular diameter at most `ρ ≤ π/2` and its mean is
nonzero, the radial projection of the mean is within angle `ρ` of every support point. -/
theorem dist_normalize_sphereMean_le (μ : FiniteProbability (AngSphere E)) {ρ : ℝ}
    (hρ : ρ ≤ π / 2) (hμ : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ ρ)
    (hm : sphereMean μ ≠ 0) {x : AngSphere E} (hx : x ∈ μ.weights.support) :
    dist x (AngSphere.normalize (sphereMean μ) hm) ≤ ρ := by
  set m := sphereMean μ
  have hρ0 : 0 ≤ ρ := (dist_nonneg).trans (hμ x hx x hx)
  have hcos0 : 0 ≤ cos ρ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hρ⟩
  have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  -- `⟨x, m⟩ ≥ cos ρ`
  have hinner : cos ρ ≤ inner ℝ (x : E) m := by
    rw [inner_sphereMean]
    calc cos ρ = μ.linearExt fun _ => cos ρ := (FiniteProbability.linearExt_const _ _).symm
      _ ≤ μ.linearExt fun y : AngSphere E => inner ℝ (x : E) (y : E) := by
        refine FiniteProbability.linearExt_mono _ fun y hy => ?_
        have hxy := hμ x hx y hy
        rw [AngSphere.dist_eq_angle] at hxy
        have h := cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
          (by linarith [pi_pos]) hxy
        rwa [InnerProductGeometry.cos_angle, AngSphere.coe_norm, AngSphere.coe_norm, mul_one,
          div_one] at h
  have hcos : cos ρ ≤ cos (InnerProductGeometry.angle (x : E) m) := by
    rw [InnerProductGeometry.cos_angle, AngSphere.coe_norm, one_mul, le_div_iff₀ hmpos]
    calc cos ρ * ‖m‖ ≤ cos ρ * 1 := mul_le_mul_of_nonneg_left (norm_sphereMean_le μ) hcos0
      _ ≤ inner ℝ (x : E) m := by rw [mul_one]; exact hinner
  rw [AngSphere.dist_eq_angle, AngSphere.coe_normalize,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hmpos)]
  have h := arccos_le_arccos hcos
  rwa [arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _),
    arccos_cos hρ0 (by linarith [pi_pos])] at h

variable [FiniteDimensional ℝ E]
open scoped ContinuousMap

omit [FiniteDimensional ℝ E] in
/-- `π/2` lies below the regular-simplex angle `arccos(−1/dim E)`. -/
theorem half_pi_lt_arccos (hdim : 0 < Module.finrank ℝ E) :
    π / 2 < arccos (-1 / (Module.finrank ℝ E : ℝ)) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  rw [← arccos_zero]
  refine strictAntiOn_arccos ⟨?_, ?_⟩ ⟨by norm_num, by norm_num⟩ ?_
  · rw [le_div_iff₀ (by linarith)]; linarith
  · exact (div_neg_of_neg_of_pos (by norm_num) (by linarith)).le.trans (by norm_num)
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

section Generic

variable (K : PreAbstractSimplicialComplex (AngSphere E)) {r : ℝ}
  (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r)

/-- A law of `K^m` as a law of `VR^m_≤(S; r)`, when the faces of `K` have diameter at most `r`. -/
def toMetricThickening (μ : ComplexThickening K) : MetricThickening (AngSphere E) r :=
  ⟨μ.1, hK _ μ.2⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_toMetricThickening : Continuous (toMetricThickening K hK) :=
  (Isometry.of_dist_eq fun _ _ => rfl : Isometry (toMetricThickening K hK)).continuous

include hK in
theorem sphereMean_ne_zero (hdim : 0 < Module.finrank ℝ E)
    (hr : r < arccos (-1 / (Module.finrank ℝ E : ℝ))) (μ : ComplexThickening K) :
    sphereMean μ.1 ≠ 0 :=
  MetricThickening.barycenter_ne_zero hdim hr (toMetricThickening K hK μ)

/-- The map `πf : K^m → S`, `μ ↦ f(μ)/‖f(μ)‖`. -/
def sphereProjection (hdim : 0 < Module.finrank ℝ E)
    (hr : r < arccos (-1 / (Module.finrank ℝ E : ℝ))) : C(ComplexThickening K, AngSphere E) :=
  (MetricThickening.normalizedBarycenter hdim hr).comp
    ⟨toMetricThickening K hK, continuous_toMetricThickening K hK⟩

theorem sphereProjection_apply (hdim : 0 < Module.finrank ℝ E)
    (hr : r < arccos (-1 / (Module.finrank ℝ E : ℝ))) (μ : ComplexThickening K) :
    sphereProjection K hK hdim hr μ =
      AngSphere.normalize (sphereMean μ.1) (sphereMean_ne_zero K hK hdim hr μ) := rfl

open scoped Classical in
/-- `πf` is a homotopy equivalence with homotopy inverse the Dirac embedding, when every simplex
`σ` of `K` together with the point `πf(μ)` of a law `μ` supported on `σ` is a simplex. -/
def sphereHomotopyEquiv (hdim : 0 < Module.finrank ℝ E) (hr0 : 0 ≤ r)
    (hr : r < arccos (-1 / (Module.finrank ℝ E : ℝ))) (hsing : ∀ x : AngSphere E, {x} ∈ K)
    (hstar : ∀ μ : ComplexThickening K,
      μ.1.weights.support ∪ {sphereProjection K hK hdim hr μ} ∈ K) :
    ComplexThickening K ≃ₕ AngSphere E := by
  classical
  exact retractionHomotopyEquiv K hsing (sphereProjection K hK hdim hr)
    (fun x => MetricThickening.normalizedBarycenter_dirac hdim hr hr0 x) hstar

end Generic

omit [FiniteDimensional ℝ E] in
/-- A finite set together with a point within distance `ρ` of all its points has diameter at most
`ρ` when the set does. -/
theorem dist_le_of_mem_union_singleton [DecidableEq (AngSphere E)] {s : Finset (AngSphere E)}
    {z : AngSphere E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ ρ)
    (hz : ∀ x ∈ s, dist x z ≤ ρ) : ∀ x ∈ s ∪ {z}, ∀ y ∈ s ∪ {z}, dist x y ≤ ρ :=
  forall_mem_union_singleton (R := fun a b => dist a b ≤ ρ) (fun a b h => by rwa [dist_comm])
    (by rw [dist_self]; exact hρ) hs hz

/-- **Proposition 5.3** of arXiv:1706.04876 for `0 < r ≤ π/2`, convention `≤`: the map
`πf : VR^m_≤(S; r) → S` is a homotopy equivalence, with homotopy inverse the Dirac embedding. -/
theorem proposition_5_3_le (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ hm : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) hm) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr0.le) x := by
  classical
  have hK : ∀ σ ∈ vietorisRipsLe (AngSphere E) r, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r :=
    fun _ hσ => hσ.2
  have hr' := hr.trans_lt (half_pi_lt_arccos hdim)
  refine ⟨sphereHomotopyEquiv _ hK hdim hr0.le hr' (singleton_mem_vietorisRipsLe hr0.le)
    (fun μ => ?_), fun μ => ⟨_, sphereProjection_apply _ hK hdim hr' μ⟩, fun _ => rfl⟩
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, ?_⟩
  refine dist_le_of_mem_union_singleton hr0.le μ.2.2 (fun x hx => ?_)
  rw [sphereProjection_apply]
  exact dist_normalize_sphereMean_le μ.1 hr μ.2.2 _ hx

/-- **Proposition 5.3** of arXiv:1706.04876 for `0 < r ≤ π/2`, convention `<`: the map
`πf : VR^m_<(S; r) → S` is a homotopy equivalence, with homotopy inverse the Dirac embedding. -/
theorem proposition_5_3_lt (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLt (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ hm : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) hm) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr0) x := by
  classical
  have hK : ∀ σ ∈ vietorisRipsLt (AngSphere E) r, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r :=
    fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ
  have hr' := hr.trans_lt (half_pi_lt_arccos hdim)
  refine ⟨sphereHomotopyEquiv _ hK hdim hr0.le hr' (singleton_mem_vietorisRipsLt hr0)
    (fun μ => ?_), fun μ => ⟨_, sphereProjection_apply _ hK hdim hr' μ⟩, fun _ => rfl⟩
  obtain ⟨ρ, hρr, hρs⟩ := exists_lt_forall_dist_le μ.1.support_nonempty μ.2.2
  obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (hρs x₀ hx₀ x₀ hx₀)
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
  refine lt_of_le_of_lt (dist_le_of_mem_union_singleton hρ0 hρs (fun x hx => ?_) x hx y hy) hρr
  rw [sphereProjection_apply]
  exact dist_normalize_sphereMean_le μ.1 (hρr.le.trans hr) hρs _ hx

section Chordal

/-! ### The chordal metric

`Metric.sphere (0 : E) 1` carries the chordal (Euclidean) metric. The chordal distance of two
points at angle `θ` is `2 sin(θ/2)`, so `VR(S; c)` for the chordal metric has the faces of
`VR(S; 2 arcsin(c/2))` for the geodesic metric, and the identity is bi-Lipschitz
(`AngSphere.chord_le_angle`, `AngSphere.angle_le_mul_chord`). -/

omit [FiniteDimensional ℝ E]

/-- The chordal distance is `2 sin(θ/2)` for the angle `θ`, and `θ/2` lies in `[−π/2, π/2]`. -/
theorem half_angle_mem_Icc (x y : Metric.sphere (0 : E) 1) :
    dist (AngSphere.ofSphere x) (AngSphere.ofSphere y) / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
  have h0 := dist_nonneg (x := AngSphere.ofSphere x) (y := AngSphere.ofSphere y)
  have hp := AngSphere.dist_le_pi (AngSphere.ofSphere x) (AngSphere.ofSphere y)
  constructor <;> linarith [pi_pos]

theorem chord_eq (x y : Metric.sphere (0 : E) 1) :
    dist x y = 2 * sin (dist (AngSphere.ofSphere x) (AngSphere.ofSphere y) / 2) :=
  AngSphere.chord_eq_two_mul_sin x y

theorem arcsin_half_mem_Icc (c : ℝ) : arcsin (c / 2) ∈ Set.Icc (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩

/-- For `0 ≤ c ≤ 2`, a chordal distance is at most `c` exactly when the angle is at most
`2 arcsin(c/2)`. -/
theorem chord_le_iff {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) (x y : Metric.sphere (0 : E) 1) :
    dist x y ≤ c ↔ dist (AngSphere.ofSphere x) (AngSphere.ofSphere y) ≤ 2 * arcsin (c / 2) := by
  have hs : sin (arcsin (c / 2)) = c / 2 := sin_arcsin (by linarith) (by linarith)
  have h := strictMonoOn_sin.le_iff_le (half_angle_mem_Icc x y) (arcsin_half_mem_Icc c)
  rw [chord_eq, hs] at *
  constructor
  · intro hxy; have := h.mp (by linarith); linarith
  · intro hxy; have := h.mpr (by linarith); linarith

/-- For `0 ≤ c ≤ 2`, a chordal distance is less than `c` exactly when the angle is less than
`2 arcsin(c/2)`. -/
theorem chord_lt_iff {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) (x y : Metric.sphere (0 : E) 1) :
    dist x y < c ↔ dist (AngSphere.ofSphere x) (AngSphere.ofSphere y) < 2 * arcsin (c / 2) := by
  have hs : sin (arcsin (c / 2)) = c / 2 := sin_arcsin (by linarith) (by linarith)
  have h := strictMonoOn_sin.lt_iff_lt (half_angle_mem_Icc x y) (arcsin_half_mem_Icc c)
  rw [chord_eq, hs] at *
  constructor
  · intro hxy; have := h.mp (by linarith); linarith
  · intro hxy; have := h.mpr (by linarith); linarith

/-- For `0 < c ≤ √2`, the geodesic scale `2 arcsin(c/2)` lies in `(0, π/2]`. -/
theorem arcsin_scale_mem {c : ℝ} (hc0 : 0 < c) (hc : c ≤ √2) :
    0 < 2 * arcsin (c / 2) ∧ 2 * arcsin (c / 2) ≤ π / 2 := by
  refine ⟨by have := arcsin_pos.mpr (half_pos hc0); linarith, ?_⟩
  have h2 : √2 / 2 ≤ 1 := by
    rw [div_le_one two_pos, sqrt_le_left two_pos.le]; norm_num
  have : arcsin (c / 2) ≤ π / 4 := by
    rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_four]
    linarith
  linarith

open scoped Classical in
/-- The identity of the sphere induces a homeomorphism between the thickenings of a complex `K`
for the chordal metric and a complex `L` for the geodesic metric with the same faces. -/
def chordAngleHomeomorph {K : PreAbstractSimplicialComplex (Metric.sphere (0 : E) 1)}
    {L : PreAbstractSimplicialComplex (AngSphere E)}
    (hKL : ∀ σ ∈ K, σ.image AngSphere.ofSphere ∈ L)
    (hLK : ∀ τ ∈ L, τ.image AngSphere.toSphere ∈ K) :
    ComplexThickening K ≃ₜ ComplexThickening L where
  toFun := ComplexThickening.map AngSphere.ofSphere hKL
  invFun := ComplexThickening.map AngSphere.toSphere hLK
  left_inv μ := Subtype.ext (by
    change FiniteProbability.map _ (FiniteProbability.map _ μ.1) = μ.1
    rw [FiniteProbability.map_map]
    exact FiniteProbability.map_id _)
  right_inv μ := Subtype.ext (by
    change FiniteProbability.map _ (FiniteProbability.map _ μ.1) = μ.1
    rw [FiniteProbability.map_map]
    exact FiniteProbability.map_id _)
  continuous_toFun := (ComplexThickening.lipschitzWith_map (c := ⟨π / 2, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y => AngSphere.angle_le_mul_chord x y) hKL).continuous
  continuous_invFun := (ComplexThickening.lipschitzWith_map (c := 1)
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]; exact AngSphere.chord_le_angle x y) hLK).continuous

open scoped Classical in
/-- The homotopy equivalence of a chordal thickening with the sphere obtained from a geodesic one
through `chordAngleHomeomorph`, and the description of its two maps. -/
theorem exists_chord_homotopyEquiv {K : PreAbstractSimplicialComplex (Metric.sphere (0 : E) 1)}
    {L : PreAbstractSimplicialComplex (AngSphere E)}
    (hKL : ∀ σ ∈ K, σ.image AngSphere.ofSphere ∈ L)
    (hLK : ∀ τ ∈ L, τ.image AngSphere.toSphere ∈ K)
    (hsK : ∀ x, ({x} : Finset _) ∈ K) (hsL : ∀ x, ({x} : Finset _) ∈ L)
    (e₀ : ComplexThickening L ≃ₕ AngSphere E)
    (h₁ : ∀ μ, ∃ hm : sphereMean μ.1 ≠ 0, e₀.toFun μ = AngSphere.normalize (sphereMean μ.1) hm)
    (h₂ : ∀ x, e₀.invFun x = ComplexThickening.diracMap hsL x) :
    ∃ e : ComplexThickening K ≃ₕ Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap hsK x := by
  classical
  refine ⟨((chordAngleHomeomorph hKL hLK).toHomotopyEquiv.trans e₀).trans
    AngSphere.homeomorph.toHomotopyEquiv, fun μ => ?_, fun x => ?_⟩
  · obtain ⟨hm, h⟩ := h₁ (chordAngleHomeomorph hKL hLK μ)
    refine ⟨hm, ?_⟩
    change AngSphere.toSphere (e₀.toFun (chordAngleHomeomorph hKL hLK μ)) = _
    rw [h]
    rfl
  · apply Subtype.ext
    change FiniteProbability.map AngSphere.toSphere (e₀.invFun (AngSphere.ofSphere x)).1 = _
    rw [h₂]
    exact FiniteProbability.map_dirac _ _

end Chordal

/-- **Proposition 5.3** of arXiv:1706.04876 for the chordal metric and `0 < c ≤ √2`, convention
`≤`: the map `πf : VR^m_≤(S; c) → S` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
theorem proposition_5_3_chordal_le (hdim : 0 < Module.finrank ℝ E) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ √2) :
    ∃ e : ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hc0.le) x := by
  classical
  have hc2 : c ≤ 2 := hc.trans (by rw [sqrt_le_left two_pos.le]; norm_num)
  obtain ⟨hr0, hr⟩ := arcsin_scale_mem hc0 hc
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_le (E := E) hdim hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

/-- **Proposition 5.3** of arXiv:1706.04876 for the chordal metric and `0 < c ≤ √2`, convention
`<`: the map `πf : VR^m_<(S; c) → S` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
theorem proposition_5_3_chordal_lt (hdim : 0 < Module.finrank ℝ E) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ √2) :
    ∃ e : ComplexThickening (vietorisRipsLt (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hc0) x := by
  classical
  have hc2 : c ≤ 2 := hc.trans (by rw [sqrt_le_left two_pos.le]; norm_num)
  obtain ⟨hr0, hr⟩ := arcsin_scale_mem hc0 hc
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_lt (E := E) hdim hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

end MetricReconstruction
