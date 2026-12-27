module

public import TopComb.MassPartition.FourHyperplanes.FrameCoordinates
public import TopComb.MassPartition.StandardGaussian

/-!
# Equipartitions of small perturbations of the standard Gaussian measure

Let `h` be a bounded measurable function on `ℝ^d` and let `μ_ε` have the density
`(1 + ε h(x)) exp(-‖x‖²/2)`. If `μ_ε` has an equipartition by `d` hyperplanes for a sequence of
`ε > 0` tending to zero, then there is an orthonormal basis `q` such that
`∫ ∏_{i ∈ I} sign ⟪qᵢ, x⟫ · h(x) exp(-‖x‖²/2) dx = 0` for all `I` with `|I| ≥ 3`
(`exists_orthonormalBasis_of_tendsto_zero`). So if no orthonormal basis has this property, then
`μ_ε` has no equipartition by `d` hyperplanes for all sufficiently small `ε > 0`
(`eventually_not_isEquipartitionK_perturbation`). This is the perturbation argument of Section 2 of
arXiv:2608.23312, for all dimensions.

Proof. By compactness the hyperplanes converge along a subsequence. The limit has the Walsh
coefficients of an equipartition of the Gaussian measure, so its offsets are zero and its normals
are orthonormal (`eq_zero_and_orthogonal_of_integral_signProd`). In the coordinates of
`FrameCoordinates` the hyperplanes are given by a parameter `z` that tends to zero. The equations
for one and two hyperplanes give `‖z‖ = O(ε)`. The first-order term of the Gaussian integral
vanishes for `|I| ≥ 3`, so the equation for `I` divided by `ε` gives the claim in the limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TopComb.MassPartition

variable {d k : ℕ}

/-! ### Equipartitions of the Gaussian measure -/

/-- Integrals with respect to the standard Gaussian measure are, up to a positive constant,
integrals against `exp(-‖x‖²/2)`. -/
theorem exists_integral_stdGaussian_eq (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : E d → ℝ,
      ∫ x, f x ∂stdGaussian (E d) = c * ∫ x, f x * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
  refine ⟨(2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2), by positivity, fun f => ?_⟩
  rw [TauCeti.Probability.stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => by simp),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity),
    show -‖x‖ ^ 2 / 2 = -(1 / 2) * ‖x‖ ^ 2 by ring]
  ring

theorem integrable_signProd (μ : Measure (E d)) [IsFiniteMeasure μ] (I : Finset (Fin k))
    (u : Fin k → E d) (a : Fin k → ℝ) : Integrable (signProd I u a) μ :=
  Integrable.of_bound (measurable_signProd I u a).aestronglyMeasurable 1
    (ae_of_all _ (norm_signProd_le_one I u a))

/-- **Hyperplanes with vanishing Gaussian Walsh coefficients.** If the Walsh coefficients of the
Gaussian measure at all sets of one or two hyperplanes vanish, then the hyperplanes pass through
the origin and have pairwise orthogonal nonzero normals (arXiv:2608.23312, Section 2). The
assumption admits hyperplanes at infinity, with `uᵢ = 0` and `aᵢ ≠ 0`. -/
theorem eq_zero_and_orthogonal_of_integral_signProd {u : Fin k → E d} {a : Fin k → ℝ}
    (hne : ∀ i, u i ≠ 0 ∨ a i ≠ 0)
    (h : ∀ I : Finset (Fin k), I.Nonempty → I.card ≤ 2 →
      ∫ x, signProd I u a x * Real.exp (-(1 / 2) * ‖x‖ ^ 2) = 0) :
    a = 0 ∧ (∀ i, u i ≠ 0) ∧ ∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0 := by
  obtain ⟨c, hc, hγ⟩ := exists_integral_stdGaussian_eq d
  have h' : ∀ I : Finset (Fin k), I.Nonempty → I.card ≤ 2 →
      ∫ x, signProd I u a x ∂stdGaussian (E d) = 0 := fun I h1 h2 => by
    rw [hγ, h I h1 h2, mul_zero]
  have hu : ∀ i, u i ≠ 0 := by
    intro i hi
    have hai : a i ≠ 0 := (hne i).resolve_left (by simpa using hi)
    have h0 := h' {i} (by simp) (by simp)
    simp only [signProd, Finset.prod_singleton, hi, inner_zero_left, integral_const,
      probReal_univ, one_smul, zero_sub, Real.sign_eq_zero_iff, neg_eq_zero] at h0
    exact hai h0
  have hae : ∀ᵐ x ∂stdGaussian (E d), ∀ i, inner ℝ (u i) x ≠ a i :=
    ae_all_iff.mpr fun i => measure_mono_null (fun y hy => by simpa using hy)
      (stdGaussian_hyperplane_null (hu i) (a i))
  have ha : a = 0 := by
    funext i
    refine (stdGaussian_halfspace_eq_half_iff (hu i) (a i)).mp ?_
    have hmeas : MeasurableSet {x : E d | a i < inner ℝ (u i) x} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← integral_indicator_one hmeas]
    have : ∫ x, {x : E d | a i < inner ℝ (u i) x}.indicator 1 x ∂stdGaussian (E d) =
        ∫ x, (1 / 2 + 1 / 2 * signProd {i} u a x) ∂stdGaussian (E d) := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only [signProd, Finset.prod_singleton]
      rcases lt_or_gt_of_ne (hx i) with hlt | hgt
      · rw [indicator_of_notMem (by simpa using hlt.le), Real.sign_of_neg (sub_neg.mpr hlt)]
        norm_num
      · rw [indicator_of_mem (by simpa using hgt), Real.sign_of_pos (sub_pos.mpr hgt)]
        norm_num
    rw [this, integral_add (integrable_const _) ((integrable_signProd _ _ _ _).const_mul _),
      integral_const_mul, h' {i} (by simp) (by simp)]
    simp
  refine ⟨ha, hu, fun i j hij => ?_⟩
  subst ha
  refine (stdGaussian_quadrant_eq_quarter_iff (hu i) (hu j)).mp ?_
  have hmeas : MeasurableSet {x : E d | 0 < inner ℝ (u i) x ∧ 0 < inner ℝ (u j) x} :=
    (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun x : E d => inner ℝ (u i) x)).inter
      (measurableSet_lt measurable_const (by fun_prop : Measurable fun x : E d => inner ℝ (u j) x))
  rw [← integral_indicator_one hmeas]
  have : ∫ x, {x : E d | 0 < inner ℝ (u i) x ∧ 0 < inner ℝ (u j) x}.indicator 1 x
      ∂stdGaussian (E d) = ∫ x, (1 / 4 + 1 / 4 * (signProd {i} u 0 x + (signProd {j} u 0 x +
        signProd {i, j} u 0 x))) ∂stdGaussian (E d) := by
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    have hi := hx i
    have hj := hx j
    simp only [signProd_zero_right, Finset.prod_singleton, Finset.prod_pair hij, Pi.zero_apply]
      at hi hj ⊢
    rcases lt_or_gt_of_ne hi with h1 | h1 <;> rcases lt_or_gt_of_ne hj with h2 | h2
    · rw [indicator_of_notMem (fun hx : _ ∧ _ => h1.not_gt hx.1),
        Real.sign_of_neg h1, Real.sign_of_neg h2]
      norm_num
    · rw [indicator_of_notMem (fun hx : _ ∧ _ => h1.not_gt hx.1),
        Real.sign_of_neg h1, Real.sign_of_pos h2]
      norm_num
    · rw [indicator_of_notMem (fun hx : _ ∧ _ => h2.not_gt hx.2),
        Real.sign_of_pos h1, Real.sign_of_neg h2]
      norm_num
    · rw [indicator_of_mem
        (show x ∈ {x : E d | 0 < inner ℝ (u i) x ∧ 0 < inner ℝ (u j) x} from ⟨h1, h2⟩),
        Real.sign_of_pos h1, Real.sign_of_pos h2]
      norm_num
  have hint : ∀ I, Integrable (fun x => signProd I u 0 x) (stdGaussian (E d)) :=
    fun I => integrable_signProd (stdGaussian (E d)) I u 0
  have hint' : Integrable (fun x => signProd {j} u 0 x + signProd {i, j} u 0 x)
      (stdGaussian (E d)) := (hint _).add (hint _)
  have hint2 : Integrable (fun x => 1 / 4 * (signProd {i} u 0 x + (signProd {j} u 0 x +
      signProd {i, j} u 0 x))) (stdGaussian (E d)) := ((hint _).add hint').const_mul _
  rw [this, integral_add (integrable_const _) hint2,
    integral_const_mul, integral_add (hint _) hint', integral_add (hint _) (hint _),
    h' {i} (by simp) (by simp), h' {j} (by simp) (by simp),
    h' {i, j} (by simp) Finset.card_le_two]
  simp

/-! ### Compactness -/

/-- The tuples of normalized hyperplanes `(uᵢ, aᵢ)`, `‖uᵢ‖² + aᵢ² = 1`, together with an
orthonormal frame form a compact set. -/
theorem isCompact_hyperplanes_frames (d : ℕ) :
    IsCompact {p : (Fin d → E d × ℝ) × (Fin d → E d) |
      (∀ i, ‖(p.1 i).1‖ ^ 2 + (p.1 i).2 ^ 2 = 1) ∧ Orthonormal ℝ p.2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [orthonormal_iff_ite, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop)
        continuous_const)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff]
    refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hp.2.1 i).le)
    have := hp.1 i
    refine max_le ?_ (abs_le_one_iff_mul_self_le_one.mpr ?_)
    · nlinarith [norm_nonneg (p.1 i).1, sq_nonneg (p.1 i).2]
    · nlinarith [sq_nonneg ‖(p.1 i).1‖]

/-- An orthonormal family with a lower triangular matrix and nonnegative diagonal in an orthonormal
basis is equal to this basis. -/
theorem eq_of_orthonormal_of_lowerTriangular {q : OrthonormalBasis (Fin d) ℝ (E d)}
    {u : Fin d → E d} (hu : Orthonormal ℝ u) (hlow : ∀ i j, i < j → inner ℝ (q j) (u i) = 0)
    (hpos : ∀ i, 0 ≤ inner ℝ (q i) (u i)) : ∀ i, u i = q i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h1 : u i = inner ℝ (q i) (u i) • q i := by
      conv_lhs => rw [← q.sum_repr' (u i)]
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      rcases lt_or_gt_of_ne hj with hji | hij
      · rw [← ih j hji, hu.2 hj, zero_smul]
      · rw [hlow i j hij, zero_smul]
    have h2 : inner ℝ (q i) (u i) = 1 := by
      have h3 := hu.1 i
      rw [h1, norm_smul, q.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hpos i)] at h3
      exact h3
    rw [h1, h2, one_smul]

/-! ### The perturbation argument -/

/-- The asymptotic step: if hyperplanes in triangular position with respect to orthonormal bases
have parameters tending to zero and satisfy the perturbed Walsh equations, then the Walsh
coefficients of the perturbation at sets of at least three hyperplanes tend to zero. -/
theorem tendsto_integral_perturbation {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {z : ℕ → (E d →L[ℝ] E d) × E d} (hz : Tendsto z atTop (𝓝 0))
    {q : OrthonormalBasis (Fin d) ℝ (E d)} (hlow : ∀ᶠ n in atTop, z n ∈ strictLower q)
    {J : Finset (Fin d) → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hJ : ∀ I n, |J I n| ≤ C)
    (heq : ∀ᶠ n in atTop, ∀ I : Finset (Fin d), I.Nonempty →
      ∫ w, signProd I q 0 w * Real.exp (-(1 / 2) * ‖w + affineEval w (z n)‖ ^ 2) =
        -(ε n * J I n)) {I : Finset (Fin d)} (hI : 3 ≤ I.card) :
    Tendsto (J I) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_le_of_abs_signDeriv_le q
  -- the parameter is of the order of `ε`
  have hsize : ∀ᶠ n in atTop, ‖z n‖ ≤ 2 * K * C * ε n := by
    have hη : (0 : ℝ) < 1 / (2 * K) := by positivity
    have hev : ∀ᶠ y : (E d →L[ℝ] E d) × E d in 𝓝 0, ∀ I : Finset (Fin d), I.Nonempty →
        |(∫ w, signProd I q 0 w * Real.exp (-(1 / 2) * ‖w + affineEval w y‖ ^ 2)) -
          signDeriv q I y| ≤ 1 / (2 * K) * ‖y‖ := by
      refine eventually_all.mpr fun I => ?_
      by_cases hI : I.Nonempty
      · filter_upwards [eventually_abs_integral_signProd_sub_le q hI hη] with y hy _ using hy
      · exact .of_forall fun y h => absurd h hI
    filter_upwards [hz.eventually hev, hlow, heq] with n h1 h2 h3
    have h4 : ‖z n‖ ≤ K * (ε n * C + 1 / (2 * K) * ‖z n‖) := by
      refine hbound _ h2 _ (by have := (hε n).le; positivity) fun I hI _ => ?_
      have h5 := h1 I hI
      rw [h3 I hI] at h5
      have h6 : |ε n * J I n| ≤ ε n * C := by
        rw [abs_mul, abs_of_pos (hε n)]
        exact mul_le_mul_of_nonneg_left (hJ I n) (hε n).le
      have h7 := abs_le.mp h5
      have h8 := abs_le.mp h6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 : K * (ε n * C + 1 / (2 * K) * ‖z n‖) = K * C * ε n + ‖z n‖ / 2 := by
      field_simp
    linarith
  -- the equation for `I` has no first-order term
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have hη : 0 < δ / (2 * (2 * K * C + 1)) := by positivity
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hz.eventually
    (eventually_abs_integral_signProd_sub_le q hne hη)).and (hsize.and heq))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn.le
  rw [h3 I hne, signDeriv_eq_zero q hI, zero_apply, sub_zero, abs_neg, abs_mul,
    abs_of_pos (hε n)] at h1
  have h4 : ε n * |J I n| ≤ ε n * (δ / 2) := by
    calc ε n * |J I n| ≤ δ / (2 * (2 * K * C + 1)) * ‖z n‖ := h1
      _ ≤ δ / (2 * (2 * K * C + 1)) * ((2 * K * C + 1) * ε n) := by
          gcongr
          exact h2.trans (by nlinarith [hε n])
      _ = ε n * (δ / 2) := by field_simp
  have h5 := le_of_mul_le_mul_left h4 (hε n)
  rw [Real.dist_eq, sub_zero]
  linarith

theorem integrable_mul_exp_of_abs_le {h : E d → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) : Integrable fun x : E d => h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2) :=
  integrable_mul_exp_of_le_norm_pow (by norm_num) hh 0 (by simpa using hC)

/-- **Limits of equipartitions of perturbed Gaussian measures.** Let `h` be bounded and measurable
and let `εₙ > 0` tend to zero. If for every `n` there are `d` hyperplanes for which all Walsh
coefficients of the density `(1 + εₙ h(x)) exp(-‖x‖²/2)` vanish, then there is an orthonormal basis
`q` for which the Walsh coefficients of `h(x) exp(-‖x‖²/2)` at all sets of at least three of the
hyperplanes `⟪qᵢ, x⟫ = 0` vanish (arXiv:2608.23312, Section 2). -/
theorem exists_orthonormalBasis_of_tendsto_zero {h : E d → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    {u : ℕ → Fin d → E d} {a : ℕ → Fin d → ℝ} (hu : ∀ n i, u n i ≠ 0)
    (hW : ∀ n (I : Finset (Fin d)), I.Nonempty →
      ∫ x, signProd I (u n) (a n) x *
        ((1 + ε n * h x) * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) = 0) :
    ∃ q : OrthonormalBasis (Fin d) ℝ (E d), ∀ I : Finset (Fin d), 3 ≤ I.card →
      ∫ x, signProd I q 0 x * (h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) = 0 := by
  have hcard : Module.finrank ℝ (E d) = Fintype.card (Fin d) := by simp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hexp := integrable_exp_neg_mul_norm_sq (V := E d) (b := 1 / 2) (by norm_num)
  have hhexp := integrable_mul_exp_of_abs_le hh hC
  -- normalize the hyperplanes
  let r : ℕ → Fin d → ℝ := fun n i => (√(‖u n i‖ ^ 2 + a n i ^ 2))⁻¹
  have hr0 : ∀ n i, 0 < ‖u n i‖ ^ 2 + a n i ^ 2 := fun n i => by
    have := norm_pos_iff.mpr (hu n i)
    positivity
  have hr : ∀ n i, 0 < r n i := fun n i => inv_pos.mpr (Real.sqrt_pos.mpr (hr0 n i))
  let v : ℕ → Fin d → E d := fun n i => r n i • u n i
  let c : ℕ → Fin d → ℝ := fun n i => r n i * a n i
  have hvc : ∀ n i, ‖v n i‖ ^ 2 + c n i ^ 2 = 1 := fun n i => by
    have h1 : r n i ^ 2 = (‖u n i‖ ^ 2 + a n i ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (hr0 n i).le]
    simp only [v, c, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← mul_add, h1, inv_mul_cancel₀ (hr0 n i).ne']
  have hW' : ∀ n (I : Finset (Fin d)), I.Nonempty →
      ∫ x, signProd I (v n) (c n) x * Real.exp (-(1 / 2) * ‖x‖ ^ 2) =
        -(ε n * ∫ x, signProd I (v n) (c n) x * (h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2))) := by
    intro n I hI
    have h0 := hW n I hI
    rw [← signProd_smul I (u n) (a n) (hr n)] at h0
    have hb : ∀ {g : E d → ℝ}, Integrable g → Integrable fun x => signProd I (v n) (c n) x * g x :=
      fun hg => hg.bdd_mul (measurable_signProd _ _ _).aestronglyMeasurable
        (ae_of_all _ (norm_signProd_le_one _ _ _))
    rw [eq_neg_iff_add_eq_zero, ← integral_const_mul, ← integral_add (hb hexp)
      ((hb hhexp).const_mul _), ← h0]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [v, c]; ring)
  -- Gram–Schmidt frames and a convergent subsequence
  let b : ℕ → OrthonormalBasis (Fin d) ℝ (E d) := fun n =>
    InnerProductSpace.gramSchmidtOrthonormalBasis hcard (v n)
  have hblow : ∀ n i j, i < j → inner ℝ (b n j) (v n i) = 0 := fun n i j hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard (v n) hij
  have hbdiag : ∀ n i, 0 ≤ inner ℝ (b n i) (v n i) := fun n i =>
    inner_gramSchmidtOrthonormalBasis_self_nonneg hcard (v n) i
  obtain ⟨p, ⟨hp1, hp2⟩, φ, hφ, hlim⟩ := (isCompact_hyperplanes_frames d).tendsto_subseq
    (x := fun n => ((fun i => (v n i, c n i)), fun i => b n i))
    fun n => ⟨hvc n, (b n).orthonormal⟩
  obtain ⟨q, hq⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (v := p.2)
    (s := univ) (hp2.comp _ Subtype.val_injective)
  have hbq : ∀ i, Tendsto (fun n => b (φ n) i) atTop (𝓝 (q i)) := fun i => by
    rw [hq i trivial]
    exact tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) i
  have hvc' : ∀ i, Tendsto (fun n => (v (φ n) i, c (φ n) i)) atTop (𝓝 (p.1 i)) :=
    fun i => tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hlim) i
  have hv : ∀ i, Tendsto (fun n => v (φ n) i) atTop (𝓝 (p.1 i).1) := fun i =>
    (continuous_fst.tendsto _).comp (hvc' i)
  have hc : ∀ i, Tendsto (fun n => c (φ n) i) atTop (𝓝 (p.1 i).2) := fun i =>
    (continuous_snd.tendsto _).comp (hvc' i)
  have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  have hne : ∀ i, (p.1 i).1 ≠ 0 ∨ (p.1 i).2 ≠ 0 := fun i => by
    by_contra! h0
    have := hp1 i
    simp [h0.1, h0.2] at this
  -- bounds for the integrals of `h`
  let J : Finset (Fin d) → ℕ → ℝ := fun I n =>
    ∫ x, signProd I (v (φ n)) (c (φ n)) x * (h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2))
  have hJ : ∀ I n, |J I n| ≤ ∫ x : E d, C * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    intro I n
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hexp.const_mul C) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 := norm_signProd_le_one I (v (φ n)) (c (φ n)) x
    have h2 : ‖h x‖ ≤ C := hC x
    calc ‖signProd I (v (φ n)) (c (φ n)) x‖ * (‖h x‖ * Real.exp (-(1 / 2) * ‖x‖ ^ 2))
        ≤ 1 * (C * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by gcongr
      _ = _ := one_mul _
  have hJ0 : 0 ≤ ∫ x : E d, C * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := (abs_nonneg _).trans (hJ ∅ 0)
  -- the limit is a Gaussian equipartition
  have hlimW : ∀ I : Finset (Fin d), I.Nonempty →
      ∫ x, signProd I (fun i => (p.1 i).1) (fun i => (p.1 i).2) x *
        Real.exp (-(1 / 2) * ‖x‖ ^ 2) = 0 := by
    intro I hI
    refine tendsto_nhds_unique (tendsto_integral_signProd_mul I (tendsto_pi_nhds.mpr hv)
      (tendsto_pi_nhds.mpr hc) hne (gn := fun _ x => Real.exp (-(1 / 2) * ‖x‖ ^ 2))
      (fun _ => hexp.aestronglyMeasurable) hexp
      (fun _ x => (abs_of_nonneg (Real.exp_nonneg _)).le) fun _ => tendsto_const_nhds) ?_
    simp_rw [hW' _ I hI]
    have : Tendsto (fun n => ε (φ n) * J I n) atTop (𝓝 0) :=
      hεφ.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨_, fun n => hJ I n⟩)
    have h1 := this.neg
    rw [neg_zero] at h1
    exact h1
  obtain ⟨hp0, -, hporth⟩ := eq_zero_and_orthogonal_of_integral_signProd hne
    fun I hI _ => hlimW I hI
  have hpu : Orthonormal ℝ fun i => (p.1 i).1 := by
    refine ⟨fun i => ?_, fun i j hij => hporth i j hij⟩
    have h1 := hp1 i
    rw [show (p.1 i).2 = 0 from congrFun hp0 i] at h1
    have h2 : ‖(p.1 i).1‖ ^ 2 = 1 := by simpa using h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hinner : ∀ i j, Tendsto (fun n => inner ℝ (b (φ n) j) (v (φ n) i)) atTop
      (𝓝 (inner ℝ (q j) (p.1 i).1)) := fun i j => (hbq j).inner (hv i)
  have hpq : ∀ i, (p.1 i).1 = q i := eq_of_orthonormal_of_lowerTriangular hpu
    (fun i j hij => tendsto_nhds_unique (hinner i j) (by simp [hblow _ i j hij]))
    fun i => ge_of_tendsto' (hinner i i) fun n => hbdiag _ i
  -- the parameters of the hyperplanes tend to zero
  have hinner' : ∀ i j, Tendsto (fun n => inner ℝ (v (φ n) i) (b (φ n) j)) atTop
      (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) i j)) := fun i j => by
    have h1 := (hv i).inner (𝕜 := ℝ) (hbq j)
    rwa [hpq i, q.inner_eq_ite, ← Matrix.one_apply] at h1
  have hT : Tendsto (fun n => frameMatrix (b (φ n)) (v (φ n))) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h1 := (hinner' i j).div (hinner' i i) (by simp)
    rwa [Matrix.one_apply_eq, div_one] at h1
  have hoff : Tendsto (fun n => frameOffset (b (φ n)) (v (φ n)) (c (φ n))) atTop (𝓝 0) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto (0 : Fin d → ℝ)).comp
      (tendsto_pi_nhds.mpr fun i => ?_)
    have h1 := (hc i).div (hinner' i i) (by simp)
    rwa [show (p.1 i).2 = 0 from congrFun hp0 i, zero_div] at h1
  have hpos : ∀ᶠ n in atTop, ∀ i, 0 < inner ℝ (b (φ n) i) (v (φ n) i) := by
    refine eventually_all.mpr fun i => ?_
    have h1 := hinner' i i
    rw [Matrix.one_apply_eq] at h1
    filter_upwards [h1.eventually (lt_mem_nhds zero_lt_one)] with n hn
    rwa [real_inner_comm]
  refine ⟨q, fun I hI => ?_⟩
  have hJlim : Tendsto (J I) atTop (𝓝 0) := by
    refine tendsto_integral_perturbation (fun n => hε (φ n)) (tendsto_frameParam hT hoff)
      (q := EuclideanSpace.basisFun (Fin d) ℝ) ?_ hJ0 hJ ?_ hI
    · filter_upwards [hpos] with n hn
      exact frameParam_mem_strictLower (hblow _) hn _
    · filter_upwards [hpos] with n hn I hI
      rw [← integral_signProd_mul_exp_eq (hblow _) hn, hW' _ I hI]
  refine tendsto_nhds_unique ?_ hJlim
  have h1 := tendsto_integral_signProd_mul I (tendsto_pi_nhds.mpr hv) (tendsto_pi_nhds.mpr hc) hne
    (gn := fun _ x => h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) (fun _ => hhexp.aestronglyMeasurable)
    hhexp.abs (fun _ x => le_rfl) fun _ => tendsto_const_nhds
  simpa only [funext hpq, show (fun i => (p.1 i).2) = 0 from hp0] using h1

/-- **Perturbed Gaussian measures without equipartitions.** Let `h` be a bounded measurable function
on `ℝ^d` such that for every orthonormal basis `q` the integral of
`∏_{i ∈ I} sign ⟪qᵢ, x⟫ · h(x) exp(-‖x‖²/2)` is nonzero for some set `I` of at least three indices.
Then for all sufficiently small `ε > 0` the measure with density `(1 + ε h(x)) exp(-‖x‖²/2)` has no
equipartition by `d` affine hyperplanes (arXiv:2608.23312, Section 2). -/
theorem eventually_not_isEquipartitionK_perturbation {h : E d → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C)
    (hno : ∀ q : OrthonormalBasis (Fin d) ℝ (E d), ∃ I : Finset (Fin d), 3 ≤ I.card ∧
      ∫ x, signProd I q 0 x * (h x * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (u : Fin d → E d) (a : Fin d → ℝ),
      ¬ IsEquipartitionK (volume.withDensity fun x =>
        ENNReal.ofReal ((1 + ε * h x) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))) u a := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_contra hcon
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε * C ≤ 1 ∧ ∃ (u : Fin d → E d) (a : Fin d → ℝ),
      IsEquipartitionK (volume.withDensity fun x =>
        ENNReal.ofReal ((1 + ε * h x) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))) u a := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C ≤ 1 := by
      have h3 : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => ε * C) (𝓝 0) (𝓝 (0 * C)) :=
          (continuous_mul_const C).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h3.eventually_le_const zero_lt_one
    refine ((not_eventually.mp hcon).and_eventually (h1.and h2)).mono fun ε hε => ?_
    obtain ⟨h3, h4, h5⟩ := hε
    push Not at h3
    exact ⟨h4, h5, h3⟩
  obtain ⟨ε, hε0, hε⟩ := exists_seq_forall_of_frequently hfreq
  choose hpos hle u a hua using hε
  obtain ⟨q, hq⟩ := exists_orthonormalBasis_of_tendsto_zero hh hC hpos
    (hε0.mono_right nhdsWithin_le_nhds) (fun n => (hua n).1) (a := a) (by
      intro n I hI
      set f : E d → ℝ := fun x => (1 + ε n * h x) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) with hf
      have hfm : Measurable f := by fun_prop
      have hf0 : ∀ x, 0 ≤ f x := fun x => by
        have h1 := abs_le.mp (hC x)
        have h2 : -(ε n * C) ≤ ε n * h x := by nlinarith [hpos n]
        exact mul_nonneg (by linarith [hle n]) (Real.exp_nonneg _)
      have hfi : Integrable f := by
        refine integrable_mul_exp_of_abs_le (C := 1 + ε n * C) (by fun_prop) fun x => ?_
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_pos (hpos n)]
        have := mul_le_mul_of_nonneg_left (hC x) (hpos n).le
        linarith
      have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) :=
        isFiniteMeasure_withDensity_ofReal hfi.2
      have hmass := isMass_of_absolutelyContinuous
        (withDensity_absolutelyContinuous volume fun x => ENNReal.ofReal (f x))
      have h1 := (isEquipartitionK_iff_integral_signProd (hua n).1
        fun i => hmass.2 _ ((hua n).1 i) _).mp (hua n) I hI
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => by simp)] at h1
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (hf0 x), mul_comm])
  obtain ⟨I, hI, hne⟩ := hno q
  exact hne (hq I hI)

end TopComb.MassPartition
