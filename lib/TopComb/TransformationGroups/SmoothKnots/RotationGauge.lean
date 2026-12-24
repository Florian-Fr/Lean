module

public import TopComb.TransformationGroups.SmoothKnots.PairGauge
public import TopComb.TransformationGroups.SmoothKnots.PairTransport

/-!
# Equivariant maps of `ℂⁿ × N` over a rotation of the orbit space

Let `Q_y : ℂⁿ → ℂⁿ`, `y ∈ N`, be a continuous family of equivariant maps that induce on the orbit
space `ℝ₊ × ℂ` the maps `(p₀, w) ↦ (p₀, c(y) w)`, `|c(y)| = 1`. The function `c` has a square root
`f : N → S¹`, and `Q` can be changed near `0 × N` to the family `z ↦ f(y) z` (compare G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 336).

* `TopComb.contMDiff_of_sq`: continuous square roots of smooth functions without zeros are smooth;
* `TopComb.exists_eq_complexMul_near_zero`: the change of `Q`.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology Filter

open scoped ContDiff Manifold ComplexConjugate InnerProductSpace

namespace TopComb

section Root

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Continuous square roots of smooth functions** with values in `S¹` are smooth. -/
theorem contMDiff_of_sq {f : N → ℂ} (hf : Continuous f) (hf1 : ∀ y, ‖f y‖ = 1)
    (h : ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y ↦ f y ^ 2) : ContMDiff J 𝓘(ℝ, ℂ) ∞ f := by
  intro y₀
  have h0 : ∀ y, f y * conj (f y) = 1 := fun y ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf1]
    simp
  let d : N → ℂ := fun y ↦ 1 + f y ^ 2 * conj (f y₀ ^ 2)
  have hd : ContMDiff J 𝓘(ℝ, ℂ) ∞ d := by
    have h1 : ContDiff ℝ ∞ fun a : ℂ ↦ 1 + a * conj (f y₀ ^ 2) := by fun_prop
    exact h1.contMDiff.comp h
  -- `f(y)/f(y₀)` has a positive real part near `y₀`.
  have hre : ∀ᶠ y in 𝓝 y₀, 0 < (f y * conj (f y₀)).re := by
    have h1 : Continuous fun y ↦ (f y * conj (f y₀)).re :=
      Complex.continuous_re.comp (hf.mul continuous_const)
    refine h1.continuousAt.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [h0]
    exact one_pos
  have hdf : ∀ y, d y = (2 * (f y * conj (f y₀)).re : ℝ) * (f y * conj (f y₀)) := fun y ↦ by
    have h1 := Complex.add_conj (f y * conj (f y₀))
    push_cast at h1 ⊢
    rw [← h1]
    change 1 + f y ^ 2 * conj (f y₀ ^ 2) = _
    simp only [map_mul, map_pow, Complex.conj_conj]
    linear_combination (-(f y₀ * conj (f y₀))) * h0 y - h0 y₀
  have hd0 : d y₀ ≠ 0 := by
    rw [hdf, h0]
    norm_num
  have h2 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun y ↦ f y₀ * ((‖d y‖⁻¹ : ℝ) • d y)) y₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun a : ℂ ↦ f y₀ * ((‖a‖⁻¹ : ℝ) • a)) (d y₀) :=
      contDiffAt_const.mul
        (((contDiffAt_norm ℝ hd0).inv (norm_ne_zero_iff.2 hd0)).smul contDiffAt_id)
    exact ContMDiffAt.comp (f := d) y₀ h1.contMDiffAt (hd y₀)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hre] with y hy
  have h3 : ‖f y * conj (f y₀)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hf1, hf1, one_mul]
  have h4 : ‖d y‖ = 2 * (f y * conj (f y₀)).re := by
    rw [hdf, norm_mul, h3, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h5 : ((2 * (f y * conj (f y₀)).re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  rw [h4, hdf, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ h5]
  linear_combination (-f y) * h0 y₀

end Root

/-! ### The change near the zero section -/

variable {n : ℕ}

/-- The pair `(e₀, 0)`. -/
def unitPair (hn : 2 ≤ n) : FramePair n := (sigmaE0 hn, 0)

theorem gramTheta_unitPair (hn : 2 ≤ n) : gramTheta (unitPair hn) = (0, 1) := by
  have h1 : pairGram (unitPair hn) = (1, 1) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [unitPair, pairGram_fst, pairGram_snd_re, pairGram_snd_im]
  rw [gramTheta, h1]
  simp

/-- The coefficient of the pairs in the line of `e₀`. -/
def unitCoeff (hn : 2 ≤ n) (z : FramePair n) : ℂ := ⟨⟪sigmaE0 hn, z.1⟫_ℝ, ⟪sigmaE0 hn, z.2⟫_ℝ⟩

theorem continuous_unitCoeff (hn : 2 ≤ n) : Continuous (unitCoeff hn) := by
  have h : Continuous fun z : FramePair n ↦ (⟪sigmaE0 hn, z.1⟫_ℝ, ⟪sigmaE0 hn, z.2⟫_ℝ) := by
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- **The pairs fixed by `O(n - 1)`** are the complex multiples of `(e₀, 0)`. -/
theorem complexMul_unitCoeff (hn : 2 ≤ n) {z : FramePair n}
    (h : ∀ g ∈ orthogonalStabilizer n 1, g • z = z) :
    complexMul (unitCoeff hn z) (unitPair hn) = z := by
  have h1 := eq_of_forall_orthogonalStabilizer_one hn (v := z.1) fun g hg ↦
    congrArg Prod.fst (h g hg)
  have h2 := eq_of_forall_orthogonalStabilizer_one hn (v := z.2) fun g hg ↦
    congrArg Prod.snd (h g hg)
  rw [complexMul_eq]
  refine Prod.ext ?_ ?_
  · change ⟪sigmaE0 hn, z.1⟫_ℝ • sigmaE0 hn - ⟪sigmaE0 hn, z.2⟫_ℝ • 0 = z.1
    rw [smul_zero, sub_zero, ← h1]
  · change ⟪sigmaE0 hn, z.2⟫_ℝ • sigmaE0 hn + ⟪sigmaE0 hn, z.1⟫_ℝ • 0 = z.2
    rw [smul_zero, add_zero, ← h2]

theorem smul_unitPair (hn : 2 ≤ n) {g : orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ orthogonalStabilizer n 1) : g • unitPair hn = unitPair hn :=
  Prod.ext ((mem_orthogonalStabilizer_one_iff hn).1 hg) (smul_zero g)

variable {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]

/-- **Change of an equivariant family near the zero section.** Let `Q_y : ℂⁿ → ℂⁿ` be a continuous
family of equivariant maps over `(p₀, w) ↦ (p₀, c(y) w)`, with `|c(y)| = 1`. There are a smooth
function `f : N → S¹` and a continuous family `W` of equivariant maps over the same maps such that
`W_y(z) = f(y) z` for `‖θ(z)‖ ≤ 1` and `W_y(z) = Q_y(z)` for `‖θ(z)‖ ≥ 2`. -/
theorem exists_eq_complexMul_near_zero [PreconnectedSpace N] (hn : 2 ≤ n) {c : N → ℂ}
    (hc : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ c) (hc1 : ∀ y, ‖c y‖ = 1) {Q : FramePair n × N → FramePair n}
    (hQ : Continuous Q)
    (hQs : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, Q (g • z, y) = g • Q (z, y))
    (hQθ : ∀ z y, gramTheta (Q (z, y)) = ((gramTheta z).1, c y * (gramTheta z).2)) :
    ∃ (f : N → ℂ) (W : FramePair n × N → FramePair n), ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ y, ‖f y‖ = 1) ∧ Continuous W ∧
      (∀ (g : orthogonalGroup (Fin n) ℝ) z y, W (g • z, y) = g • W (z, y)) ∧
      (∀ z y, gramTheta (W (z, y)) = ((gramTheta z).1, c y * (gramTheta z).2)) ∧
      (∀ z y, ‖gramTheta z‖ ≤ 1 → W (z, y) = complexMul (f y) z) ∧
      ∀ z y, 2 ≤ ‖gramTheta z‖ → W (z, y) = Q (z, y) := by
  -- The square root of `c`.
  let f : N → ℂ := fun y ↦ unitCoeff hn (Q (unitPair hn, y))
  have hfQ : ∀ y, complexMul (f y) (unitPair hn) = Q (unitPair hn, y) := fun y ↦
    complexMul_unitCoeff hn fun g hg ↦ by rw [← hQs, smul_unitPair hn hg]
  have hfc : ∀ y, f y ^ 2 = c y := fun y ↦ by
    have h1 := hQθ (unitPair hn) y
    rw [← hfQ, gramTheta_complexMul, gramTheta_unitPair] at h1
    simpa using congrArg Prod.snd h1
  have hf1 : ∀ y, ‖f y‖ = 1 := fun y ↦ by
    have h1 : ‖f y‖ ^ 2 = 1 := by rw [← norm_pow, hfc, hc1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hfcont : Continuous f := (continuous_unitCoeff hn).comp (hQ.comp (by fun_prop))
  have hfs : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ f := by
    refine contMDiff_of_sq hfcont hf1 ?_
    simpa only [hfc] using hc
  have hff : ∀ y, f y * conj (f y) = 1 := fun y ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf1]
    simp
  have hns : ∀ y, Complex.normSq (f y) = 1 := fun y ↦ by
    rw [Complex.normSq_eq_norm_sq, hf1, one_pow]
  have hmul : Continuous fun p : ℂ × FramePair n ↦ complexMul p.1 p.2 :=
    contDiff_complexMul.continuous
  -- The gauge.
  let V : FramePair n × N → FramePair n := fun q ↦ complexMul (conj (f q.2)) (Q q)
  have hV : IsPairGauge V := by
    have hVc : Continuous V := hmul.comp
      ((Complex.continuous_conj.comp (hfcont.comp continuous_snd)).prodMk hQ)
    have hVs : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, V (g • z, y) = g • V (z, y) := fun g z y ↦ by
      change complexMul _ (Q (g • z, y)) = _
      rw [hQs, complexMul_smul]
    have hVθ : ∀ z y, gramTheta (V (z, y)) = gramTheta z := fun z y ↦ by
      change gramTheta (complexMul (conj (f y)) (Q (z, y))) = _
      rw [gramTheta_complexMul, hQθ, Complex.normSq_conj, hns, ← hfc]
      refine Prod.ext (by simp) ?_
      change conj (f y) ^ 2 * (f y ^ 2 * (gramTheta z).2) = _
      linear_combination ((f y * conj (f y) + 1) * (gramTheta z).2) * hff y
    refine ⟨hVc, hVs, hVθ, fun z y hz ↦ ?_⟩
    -- The dependent pairs are the transforms of the multiples of `(e₀, 0)`.
    let F : ℂ → ℂ := fun s ↦ unitCoeff hn (V (complexMul s (unitPair hn), y))
    have hFV : ∀ s, complexMul (F s) (unitPair hn) = V (complexMul s (unitPair hn), y) :=
      fun s ↦ complexMul_unitCoeff hn fun g hg ↦ by
        rw [← hVs, ← complexMul_smul, smul_unitPair hn hg]
    have hF2 : ∀ s, F s ^ 2 = s ^ 2 := fun s ↦ by
      have h1 := hVθ (complexMul s (unitPair hn)) y
      rw [← hFV, gramTheta_complexMul, gramTheta_complexMul, gramTheta_unitPair] at h1
      simpa using congrArg Prod.snd h1
    have hFc : Continuous F := (continuous_unitCoeff hn).comp (hVc.comp
      ((hmul.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const))
    have hF1 : F 1 = 1 := by
      change unitCoeff hn (V (complexMul 1 (unitPair hn), y)) = 1
      rw [complexMul_one]
      change unitCoeff hn (complexMul (conj (f y)) (Q (unitPair hn, y))) = 1
      rw [← hfQ, complexMul_complexMul, mul_comm, hff, complexMul_one]
      refine Complex.ext ?_ ?_
      · exact inner_sigmaE0_self hn
      · exact inner_zero_right _
    have hF : ∀ s, s ≠ 0 → F s = s := by
      have hpre : IsPreconnected {s : ℂ | s ≠ 0} :=
        (isConnected_compl_singleton_of_one_lt_rank (by
          rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0 : ℂ)).isPreconnected
      have hdisc : IsDiscrete ({1, -1} : Set ℂ) := (toFinite _).isDiscrete
      have hmaps : MapsTo (fun s ↦ F s / s) {s : ℂ | s ≠ 0} {1, -1} := fun s hs ↦ by
        have h1 : (F s / s) ^ 2 = 1 := by
          rw [div_pow, hF2, div_self (pow_ne_zero 2 hs)]
        exact eq_or_eq_neg_of_sq_eq_sq _ 1 (by rw [h1, one_pow])
      obtain ⟨t, -, ht⟩ := hpre.eqOn_const_of_mapsTo hdisc
        (hFc.continuousOn.div continuousOn_id fun s hs ↦ hs) hmaps ⟨1, Or.inl rfl⟩
      intro s hs
      have h1 : F s / s = t := ht hs
      have h2 : F 1 / 1 = t := ht (one_ne_zero : (1 : ℂ) ≠ 0)
      rw [hF1, div_one] at h2
      rw [← h2, div_eq_one_iff_eq hs] at h1
      exact h1
    obtain ⟨s, hs⟩ := IsSquare.exists_sq (gramTheta z).2 (IsAlgClosed.isSquare _)
    obtain ⟨g, rfl⟩ := (gramTheta_eq_iff (M := z) (M' := complexMul s (unitPair hn))).1 (by
      rw [gramTheta_complexMul, gramTheta_unitPair]
      exact Prod.ext (by simp [hz]) (by simp [hs]))
    rw [hVs, ← hFV]
    by_cases h0 : s = 0
    · have h1 : F s = s := by
        rw [h0]
        have h2 := hF2 0
        rwa [zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at h2
      rw [h1]
    · rw [hF s h0]
  obtain ⟨W, hW, hW1, hW2⟩ := hV.exists_eq_near_zero hn
  refine ⟨f, fun q ↦ complexMul (f q.2) (W q), hfs, hf1,
    hmul.comp ((hfcont.comp continuous_snd).prodMk hW.continuous), fun g z y ↦ ?_, fun z y ↦ ?_,
    fun z y h ↦ ?_, fun z y h ↦ ?_⟩
  · beta_reduce
    rw [hW.map_smul, complexMul_smul]
  · beta_reduce
    rw [gramTheta_complexMul, hW.gramTheta_eq, hns, hfc]
    simp
  · beta_reduce
    rw [hW1 z y h]
  · beta_reduce
    rw [hW2 z y h]
    change complexMul (f y) (complexMul (conj (f y)) (Q (z, y))) = _
    rw [complexMul_complexMul, hff, complexMul_one]

end TopComb
