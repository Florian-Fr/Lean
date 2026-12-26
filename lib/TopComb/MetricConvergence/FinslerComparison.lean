module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TopComb.MetricConvergence.LipschitzDistance

/-!
# Lipschitz convergence of Finsler and Riemannian metrics

For a function `F` on the tangent bundle of a manifold `M`, for instance a Finsler structure or the
norm of a Riemannian metric, `finslerEDist I F x y` is the infimum of the integrals of `F(γ'(t))`
over the continuously differentiable curves `γ` from `x` to `y`. It is Mathlib's
`Manifold.riemannianEDist` for the extended norms `F` on the tangent spaces.

## Main results

* `finslerEDist_le_mul`: `F ≤ c G` implies the same inequality for the distances.
* `tendsto_lipschitzEDist_of_finsler`: if the quotients `F i (v) / F (v)` converge to one, uniformly
  in the tangent vector `v`, then the metric spaces with the distances of `F i` converge to the one
  with the distance of `F` in the sense of the Lipschitz distance.
* `tendsto_lipschitzEDist_of_surfaces`: the intrinsic metrics of a continuously differentiable
  family of immersed surfaces are continuous for the Lipschitz distance.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TopComb.MetricConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The infimum of the integrals of `F(γ'(t))` over the continuously differentiable curves `γ` from
`x` to `y`. -/
noncomputable def finslerEDist (F : ∀ x : M, TangentSpace I x → ℝ≥0∞) (x y : M) : ℝ≥0∞ :=
  letI (x : M) : ENorm (TangentSpace I x) := ⟨F x⟩
  Manifold.riemannianEDist I x y

theorem finslerEDist_def {F : ∀ x : M, TangentSpace I x → ℝ≥0∞} {x y : M} :
    finslerEDist I F x y = ⨅ (γ : Path x y) (_ : ContMDiff (𝓡∂ 1) I 1 γ),
      ∫⁻ t, F (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
  rw [finslerEDist, Manifold.riemannianEDist_def]
  rfl

theorem finslerEDist_le_mul {F G : ∀ x : M, TangentSpace I x → ℝ≥0∞} {c : ℝ≥0}
    (hc : c ≠ 0) (h : ∀ x v, F x v ≤ c * G x v) (x y : M) :
    finslerEDist I F x y ≤ c * finslerEDist I G x y := by
  rw [finslerEDist_def, finslerEDist_def,
    ENNReal.mul_iInf_of_ne (by simpa using hc) ENNReal.coe_ne_top]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hc) ENNReal.coe_ne_top]
  refine le_iInf fun hγ ↦ (iInf₂_le γ hγ).trans ?_
  rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact MeasureTheory.lintegral_mono fun t ↦ h _ _

section Convergence

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)] {Y : Type*}
  [MetricSpace Y]

/-- **Convergence of Finsler metrics.** Let the spaces `X i` and `Y` be copies of `M` with the
distances of `F i` and of `F`. If for every `c > 1` there are eventually the inequalities
`F i (v) ≤ c F(v)` and `F(v) ≤ c F i (v)` for all tangent vectors `v`, then `X i` converges to `Y`
for the Lipschitz distance. -/
theorem tendsto_lipschitzEDist_of_finsler {F : ι → ∀ x : M, TangentSpace I x → ℝ≥0∞}
    {G : ∀ x : M, TangentSpace I x → ℝ≥0∞} (e : ∀ i, X i ≃ M) (e' : Y ≃ M)
    (he : ∀ i x y, edist x y = finslerEDist I (F i) (e i x) (e i y))
    (he' : ∀ x y, edist x y = finslerEDist I G (e' x) (e' y))
    (h : ∀ c : ℝ≥0, 1 < c → ∀ᶠ i in l, ∀ x v, F i x v ≤ c * G x v ∧ G x v ≤ c * F i x v) :
    Tendsto (fun i ↦ lipschitzEDist (X i) Y) l (𝓝 0) := by
  refine tendsto_lipschitzEDist_iff.2 fun r hr ↦ ?_
  let c : ℝ≥0 := ⟨Real.exp r, (Real.exp_pos r).le⟩
  have hc : 1 < c := by
    rw [← NNReal.coe_lt_coe]
    exact Real.one_lt_exp_iff.2 hr
  filter_upwards [h c hc] with i hi
  let g : X i ≃ Y := (e i).trans e'.symm
  have hg (x : X i) : e' (g x) = e i x := e'.apply_symm_apply _
  have h1 : LipschitzWith c g := fun x x' ↦ by
    rw [he i, he', hg, hg]
    exact finslerEDist_le_mul (one_pos.trans hc).ne' (fun x v ↦ (hi x v).2) _ _
  have h2 : ∀ x x', edist x x' ≤ c * edist (g x) (g x') := fun x x' ↦ by
    rw [he i, he', hg, hg]
    exact finslerEDist_le_mul (one_pos.trans hc).ne' (fun x v ↦ (hi x v).1) _ _
  have h3 : LipschitzWith c g.symm := fun y y' ↦ by
    simpa using h2 (g.symm y) (g.symm y')
  refine ⟨⟨g, h1.continuous, h3.continuous⟩, fun x x' ↦ ⟨h1.dist_le_mul x x', ?_⟩⟩
  have h4 := h3.dist_le_mul (g x) (g x')
  rwa [g.symm_apply_apply, g.symm_apply_apply] at h4

/-- The hypothesis of `tendsto_lipschitzEDist_of_finsler` for functions with values in `[0, ∞)`: the
quotients `F i (v) / G(v)` converge to one, uniformly in the nonzero tangent vector `v`. -/
theorem eventually_le_mul_of_quotient {F : ι → ∀ x : M, TangentSpace I x → ℝ}
    {G : ∀ x : M, TangentSpace I x → ℝ} (hF : ∀ i x, F i x 0 = 0) (hG0 : ∀ x, G x 0 = 0)
    (hG : ∀ x v, v ≠ 0 → 0 < G x v)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ x v, v ≠ 0 → |F i x v / G x v - 1| < ε) (c : ℝ≥0) (hc : 1 < c) :
    ∀ᶠ i in l, ∀ x v, ENNReal.ofReal (F i x v) ≤ c * ENNReal.ofReal (G x v) ∧
      ENNReal.ofReal (G x v) ≤ c * ENNReal.ofReal (F i x v) := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by positivity
  filter_upwards [h ((c - 1) / c) (div_pos (sub_pos.2 hc') hc0)] with i hi x v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hF, hG0]
  have hpos := hG x v hv
  obtain ⟨h1, h2⟩ := abs_lt.1 (hi x v hv)
  have h3 : (c - 1 : ℝ) / c = 1 - 1 / c := by field_simp
  rw [h3] at h1 h2
  have h4 : 1 / (c : ℝ) * G x v < F i x v := by
    rw [← lt_div_iff₀ hpos]
    linarith
  have h5 : F i x v < c * G x v := by
    rw [← div_lt_iff₀ hpos]
    have : 2 - 1 / (c : ℝ) ≤ c := by
      rw [sub_le_iff_le_add, ← sub_nonneg]
      have : (c : ℝ) + 1 / c - 2 = (c - 1) ^ 2 / c := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul hc0.le]
  refine ⟨ENNReal.ofReal_le_ofReal h5.le, ENNReal.ofReal_le_ofReal ?_⟩
  have h6 := mul_lt_mul_of_pos_left h4 hc0
  rw [← mul_assoc, mul_one_div_cancel hc0.ne', one_mul] at h6
  exact h6.le

end Convergence

/-! ### Families of parametrized surfaces -/

section Surfaces

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- For a continuous family of derivatives that are injective at the parameter `t₀`, the norms of
`L t x v` and `L t₀ x v` are comparable with constants close to one, uniformly for `x` in a compact
set and all `v`. -/
theorem eventually_norm_le_mul_norm {P : Type*} [TopologicalSpace P] {t₀ : P} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {L : P → E → E →L[ℝ] E'}
    (hL : ContinuousOn (fun p : P × E ↦ L p.1 p.2) (univ ×ˢ U))
    (hinj : ∀ x ∈ K, Function.Injective (L t₀ x)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ v, ‖L t x v‖ ≤ c * ‖L t₀ x v‖ ∧ ‖L t₀ x v‖ ≤ c * ‖L t x v‖ := by
  have hcont (x : E) (hx : x ∈ U) : ContinuousAt (fun p : P × E ↦ L p.1 p.2) (t₀, x) :=
    hL.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩)
  have hcont0 : ContinuousOn (L t₀) U := fun x hx ↦
    ((hcont x hx).comp (f := fun x ↦ (t₀, x)) (by fun_prop)).continuousWithinAt
  -- a lower bound for the derivatives at `t₀`
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ x ∈ K, ∀ v, m * ‖v‖ ≤ ‖L t₀ x v‖ := by
    have hS : IsCompact (K ×ˢ sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
    have hf : ContinuousOn (fun p : E × E ↦ ‖L t₀ p.1 p.2‖) (K ×ˢ sphere (0 : E) 1) :=
      ((hcont0.comp continuousOn_fst fun p hp ↦
        hKU (mem_prod.1 hp).1).clm_apply continuousOn_snd).norm
    have hpos : ∀ p ∈ K ×ˢ sphere (0 : E) 1, 0 < ‖L t₀ p.1 p.2‖ := fun p hp ↦ by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have h1 : p.2 = 0 := hinj p.1 hp.1 (by rw [h0, map_zero])
      have h2 : ‖p.2‖ = 1 := by simpa using hp.2
      simp [h1] at h2
    obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ p ∈ K ×ˢ sphere (0 : E) 1, m ≤ ‖L t₀ p.1 p.2‖ := by
      rcases (K ×ˢ sphere (0 : E) 1).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun p hp ↦ absurd (h ▸ hp) (notMem_empty p)⟩
      · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h hf
        exact ⟨_, hpos p hp, fun q hq ↦ hmin hq⟩
    refine ⟨m, hm, fun x hx v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hmle (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hv'.ne']⟩
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at h1
    rwa [inv_mul_eq_div, le_div_iff₀ hv'] at h1
  have hc0 : 0 < c := by linarith
  set δ := m * ((c - 1) / c) with hδ
  have hδ0 : 0 < δ := mul_pos hm (div_pos (by linarith) hc0)
  have hclose : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ‖L t x - L t₀ x‖ < δ := by
    refine hK.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have h1 : ContinuousAt (fun p : P × E ↦ ‖L p.1 p.2 - L t₀ p.2‖) (t₀, x) :=
      ((hcont x (hKU hx)).sub (((hcont0.continuousAt (hU.mem_nhds (hKU hx)))).comp
        (f := Prod.snd) (x := (t₀, x)) continuousAt_snd)).norm
    refine h1.eventually_lt_const ?_
    simpa using hδ0
  filter_upwards [hclose] with t ht x hx v
  have h1 : ‖L t x v - L t₀ x v‖ ≤ (c - 1) / c * ‖L t₀ x v‖ :=
    calc ‖L t x v - L t₀ x v‖ = ‖(L t x - L t₀ x) v‖ := rfl
      _ ≤ δ * ‖v‖ := ((L t x - L t₀ x).le_opNorm v).trans (by gcongr; exact (ht x hx).le)
      _ = (c - 1) / c * (m * ‖v‖) := by rw [hδ]; ring
      _ ≤ (c - 1) / c * ‖L t₀ x v‖ :=
        mul_le_mul_of_nonneg_left (hle x hx v) (div_nonneg (by linarith) hc0.le)
  have h2 := abs_le.1 (abs_norm_sub_norm_le (L t x v) (L t₀ x v))
  have hn := norm_nonneg (L t₀ x v)
  have h3 : (c - 1) / c * ‖L t₀ x v‖ = ‖L t₀ x v‖ - ‖L t₀ x v‖ / c := by field_simp
  rw [h3] at h1
  constructor
  · have h4 : 2 - 1 / c ≤ c := by
      have : c + 1 / c - 2 = (c - 1) ^ 2 / c := by
        field_simp
        ring
      have h5 : 0 ≤ (c - 1) ^ 2 / c := by positivity
      linarith
    calc ‖L t x v‖ ≤ (2 - 1 / c) * ‖L t₀ x v‖ := by
          have : (2 - 1 / c) * ‖L t₀ x v‖ = 2 * ‖L t₀ x v‖ - ‖L t₀ x v‖ / c := by ring
          linarith [h2.2]
      _ ≤ c * ‖L t₀ x v‖ := by gcongr
  · have h4 : ‖L t₀ x v‖ / c ≤ ‖L t x v‖ := by linarith [h2.1]
    rwa [div_le_iff₀ hc0, mul_comm] at h4

/-- **Families of parametrized surfaces.** Let `f t`, `t ∈ ℝ`, be maps of an open set `U` of a
finite-dimensional normed space to a normed space such that `f t x` is continuously differentiable
in `(t, x)`, and let `Ω` be an open set that is contained in a compact subset `K` of `U` such that
the derivative of `f 0` is injective at the points of `K`. Let `X t` be `Ω` with the intrinsic
metric of the surface parametrized by `f t`: the infimum of the lengths of the images under `f t` of
curves in `Ω`. Then `X t` converges to `X 0` for the Lipschitz distance. -/
theorem tendsto_lipschitzEDist_of_surfaces {Ω : TopologicalSpace.Opens E} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hΩK : (Ω : Set E) ⊆ K) (hKU : K ⊆ U) {f : ℝ → E → E'}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ f p.1 p.2) (univ ×ˢ U))
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ (f 0) x)) {X : ℝ → Type*}
    [∀ t, MetricSpace (X t)] (e : ∀ t, X t ≃ Ω)
    (he : ∀ t x y, edist x y = finslerEDist 𝓘(ℝ, E)
      (fun (x : Ω) v ↦ ‖mvfderiv 𝓘(ℝ, E) (fun x : Ω ↦ f t x) x v‖ₑ) (e t x) (e t y)) :
    Tendsto (fun t ↦ lipschitzEDist (X t) (X 0)) (𝓝 0) (𝓝 0) := by
  have hdiff (t : ℝ) (x : E) (hx : x ∈ U) : DifferentiableAt ℝ (f t) x := by
    have h1 := (hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds
      (show (t, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))).differentiableAt one_ne_zero
    exact h1.comp x (f := fun x ↦ (t, x)) (by fun_prop)
  have hfd (t : ℝ) (x : E) (hx : x ∈ U) : fderiv ℝ (f t) x =
      (fderiv ℝ (fun p : ℝ × E ↦ f p.1 p.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h1 := ((hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds
      (show (t, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have hcont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2) (univ ×ˢ U) := by
    have h1 := (hf.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hU) le_rfl).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
    exact h1.congr fun p hp ↦ hfd p.1 p.2 hp.2
  refine tendsto_lipschitzEDist_of_finsler e (e 0) he (he 0) fun c hc ↦ ?_
  filter_upwards [eventually_norm_le_mul_norm (t₀ := 0)
    (L := fun t x ↦ fderiv ℝ (f t) x) hK hU hKU hcont hinj (c := c)
    (by exact_mod_cast hc)] with t ht x v
  have hmf (s : ℝ) : mvfderiv 𝓘(ℝ, E) (fun x : Ω ↦ f s x) x v =
      fderiv ℝ (f s) x (mvfderiv 𝓘(ℝ, E) ((↑) : Ω → E) x v) := by
    have h1 := (hdiff s x (hKU (hΩK x.2))).hasFDerivAt.hasMFDerivAt
    have h2 := (contMDiff_subtype_val (U := Ω) (I := 𝓘(ℝ, E)) (n := 1)).mdifferentiable
      one_ne_zero x
    exact congrArg (fun T : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E' ↦ T v)
      (h1.comp x h2.hasMFDerivAt).mfderiv
  simp only [hmf]
  have h1 := ht x (hΩK x.2) (mvfderiv 𝓘(ℝ, E) ((↑) : Ω → E) x v)
  have key {a b : E'} (h : ‖a‖ ≤ c * ‖b‖) : ‖a‖ₑ ≤ c * ‖b‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  exact ⟨key h1.1, key h1.2⟩

end Surfaces

end TopComb.MetricConvergence
