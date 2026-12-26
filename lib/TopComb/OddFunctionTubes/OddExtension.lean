module

public import TopComb.OddFunctionTubes.Transversality
public import TopComb.TransformationGroups.InvolutionOrder.OddFunction

/-!
# Transverse odd extensions of odd functions on spheres

Let `S` be diffeomorphic to `Sⁿ` with an involution `T` that is the end of a smooth involution `J`
of `ℝⁿ⁺¹`, and let `f` be a smooth real function on `S` that is regular at its zeros, with `f ∘ T =
-f`. Then `f` is the end of a smooth function `F` on `ℝⁿ⁺¹` with `F ∘ J = -F` that is regular at its
zeros outside of the fixed set of `J`, and transverse on the fixed set in the sense of
`TopComb.OddFunctionTubes.IsOddTransverse`
(`TopComb.OddFunctionTubes.exists_isOddTransverse_extension`). There is no condition on the
dimension of the fixed set. The set of the critical points of `F` on the fixed set is compact.
-/

public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.OddFunctionTubes

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Euc n) S]

/-- **Transverse odd extensions of odd functions.** Let `f` be a smooth real function on `S ≅ Sⁿ`
that is regular at its zeros, and `T` a map with `f ∘ T = -f` that is the end of a smooth involution
`J` of `ℝⁿ⁺¹`. Then `f` is the end of a smooth function `F` on `ℝⁿ⁺¹` with `F ∘ J = -F` that is
transverse on the fixed set of `J`; all zeros of `F` that are critical points lie on the fixed set
and in a ball. -/
theorem exists_isOddTransverse_extension (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {f : S → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) {T : S → S} (hT : ∀ s, f (T s) = -f s)
    {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {R : ℝ}
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) :
    ∃ (F : Euc (n + 1) → ℝ) (ρ : ℝ), 0 < ρ ∧ R < ρ ∧ IsOddTransverse J F ∧
      (∀ z, F z = 0 → fderiv ℝ F z = 0 → J z = z ∧ ‖z‖ < ρ) ∧
      ∀ s, ∀ r ≥ ρ, F (r • (h s : Euc (n + 1))) = f s := by
  obtain ⟨c', hc', hcs', -⟩ := exists_cone_function h (γ := fun s => (f s : ℂ))
    (Complex.ofRealCLM.contDiff.contMDiff.comp hf)
  let c : Euc (n + 1) → ℝ := fun z => (c' z).re
  have hc : ∀ s, ∀ r : ℝ, 0 < r → c (r • (h s : Euc (n + 1))) = f s := fun s r hr => by
    simp only [c, hc' s r hr, Complex.ofReal_re]
  have hcs : ∀ z ≠ 0, ContDiffAt ℝ ∞ c z := fun z hz =>
    Complex.reCLM.contDiff.contDiffAt.comp z (hcs' z hz)
  let R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hRR' : R < R' := (le_max_left R 0).trans_lt (lt_add_one _)
  have hpol : ∀ z : Euc (n + 1), 0 < ‖z‖ → ∃ s, z = ‖z‖ • (h s : Euc (n + 1)) :=
    fun z hz => exists_eq_norm_smul h.toEquiv hz
  have hJn : ∀ z : Euc (n + 1), R' ≤ ‖z‖ → ‖J z‖ = ‖z‖ ∧ c (J z) = -c z := fun z hz => by
    have h0 : 0 < ‖z‖ := hR'.trans_le hz
    obtain ⟨s, hs⟩ := hpol z h0
    have h1 : J z = ‖z‖ • (h (T s) : Euc (n + 1)) := by
      rw [← hJT s _ (hRR'.trans_le hz), ← hs]
    refine ⟨by rw [h1, norm_smul_usph h0.le], ?_⟩
    rw [h1, hc _ _ h0, hT, ← hc s _ h0, ← hs]
  -- the cone near infinity
  let u : ContDiffBump (0 : Euc (n + 1)) := ⟨R', R' + 1, hR', by linarith⟩
  let c₁ : Euc (n + 1) → ℝ := fun z => (1 - u z) * c z
  have hc₁ : ContDiff ℝ ∞ c₁ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : ‖z‖ < R'
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      have : u w = 1 := u.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt hw))
      simp [c₁, this]
    · exact (contDiffAt_const.sub u.contDiffAt).mul
        (hcs z (norm_pos_iff.1 (hR'.trans_le (not_lt.1 hz))))
  have hc₁' : ∀ z, R' + 1 ≤ ‖z‖ → c₁ z = c z := fun z hz => by
    have : u z = 0 := u.zero_of_le_dist (by rwa [dist_zero_right])
    simp [c₁, this]
  let f₀ : Euc (n + 1) → ℝ := fun z => (c₁ z - c₁ (J z)) / 2
  have hf₀ : ContDiff ℝ ∞ f₀ := (hc₁.sub (hc₁.comp hJ)).div_const 2
  have hf₀J : ∀ z, f₀ (J z) = -f₀ z := fun z => by
    simp only [f₀, hi z]
    ring
  have hf₀c : ∀ z, R' + 1 ≤ ‖z‖ → f₀ z = c z := fun z hz => by
    obtain ⟨h1, h2⟩ := hJn z (by linarith)
    simp only [f₀]
    rw [hc₁' z hz, hc₁' _ (by rwa [h1]), h2]
    ring
  -- the region of the perturbation
  let v : ContDiffBump (0 : Euc (n + 1)) := ⟨R' + 1, R' + 2, by linarith, by linarith⟩
  let χ : Euc (n + 1) → ℝ := fun z => v z + v (J z)
  have hv0 : ∀ z : Euc (n + 1), v z = 0 → R' + 2 ≤ ‖z‖ := fun z hz => by
    by_contra! h1
    exact (v.pos_of_mem_ball (mem_ball_zero_iff.2 h1)).ne' hz
  have hχz : ∀ z : Euc (n + 1), R' + 2 ≤ ‖z‖ → χ z = 0 := fun z hz => by
    have h1 : v z = 0 := v.zero_of_le_dist (by rwa [dist_zero_right])
    have h2 : v (J z) = 0 := v.zero_of_le_dist (by
      rw [dist_zero_right, (hJn z (by linarith)).1]
      exact hz)
    simp [χ, h1, h2]
  have hreg : ∀ z, χ z = 0 → f₀ z = 0 → fderiv ℝ f₀ z ≠ 0 := fun z hz h0 hd => by
    have h1 : R' + 2 ≤ ‖z‖ := hv0 z (le_antisymm (by
      have := v.nonneg (x := J z)
      have h2 : v z + v (J z) = 0 := hz
      linarith) v.nonneg)
    have h2 : 0 < ‖z‖ := by linarith
    obtain ⟨s, hs⟩ := hpol z h2
    let ψ : S → Euc (n + 1) := fun x => ‖z‖ • (h x : Euc (n + 1))
    have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ∞ ψ :=
      ((contDiff_const_smul ‖z‖).contMDiff (n := ∞)).comp
        ((contMDiff_coe_sphere (n := n)).comp h.contMDiff)
    have h3 : f₀ ∘ ψ = f := funext fun x => by
      change f₀ (‖z‖ • (h x : Euc (n + 1))) = f x
      rw [hf₀c _ (by rw [norm_smul_usph h2.le]; linarith), hc x _ h2]
    have hzs : ψ s = z := hs.symm
    refine hfr s ?_ ?_
    · rw [← h3, Function.comp_apply, hzs, h0]
    · have h4 := mfderiv_comp s (hf₀.contMDiff.mdifferentiable (by simp) (ψ s))
        ((hψ s).mdifferentiableAt (by simp))
      rw [h3, mfderiv_eq_fderiv, hzs, hd] at h4
      rw [h4]
      exact ContinuousLinearMap.zero_comp _
  obtain ⟨F, hF, hFr, hFf⟩ := exists_isOddTransverse hJ hi hf₀ hf₀J
    (v.contDiff.add (v.contDiff.comp hJ)) (χ := χ) (fun z => by simp only [χ, hi z]; ring)
    (fun z => add_nonneg v.nonneg v.nonneg) hreg
  refine ⟨F, R' + 2, by linarith, by linarith, hF, fun z hz hd => ?_, fun s r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := hFr z hz hd
    exact ⟨h1, not_le.1 fun h3 => h2 (hχz z h3)⟩
  · have h0 : 0 < r := by linarith
    have h1 : ‖r • (h s : Euc (n + 1))‖ = r := norm_smul_usph h0.le _
    rw [hFf _ (hχz _ (by rwa [h1])), hf₀c _ (by rw [h1]; linarith), hc s r h0]

omit [TopologicalSpace S] [ChartedSpace (Euc n) S] in
/-- A map that is a cone near infinity is homogeneous of degree one there. -/
theorem map_smul_of_end (h : S ≃ USph n) {T : S → S} {J : Euc (n + 1) → Euc (n + 1)} {R : ℝ}
    (hR : 0 ≤ R)
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1)))
    (z : Euc (n + 1)) (hz : R < ‖z‖) (t : ℝ) (ht : 1 ≤ t) : J (t • z) = t • J z := by
  obtain ⟨s, hs⟩ := exists_eq_norm_smul h (hR.trans_lt hz)
  have h1 : R < t * ‖z‖ := by nlinarith
  have h2 : J (t • z) = (t * ‖z‖) • (h (T s) : Euc (n + 1)) := by
    conv_lhs => rw [hs, smul_smul, hJT s _ h1]
  have h3 : J z = ‖z‖ • (h (T s) : Euc (n + 1)) := by
    conv_lhs => rw [hs, hJT s _ hz]
  rw [h2, h3, smul_smul]

/-- The set of the critical points on the fixed set is compact if it is bounded. -/
theorem isCompact_fixedCritical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E → E} {f : E → ℝ} (h : IsOddTransverse J f) {ρ : ℝ}
    (hb : ∀ z, f z = 0 → fderiv ℝ f z = 0 → J z = z ∧ ‖z‖ < ρ) :
    IsCompact (fixedCritical J f) := by
  refine (isCompact_closedBall (0 : E) ρ).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_eq h.contDiff_invol.continuous continuous_id).inter
      (isClosed_eq (h.contDiff.continuous_fderiv (by simp)) continuous_const)
  · have h1 := h.odd z
    rw [hz.1] at h1
    exact mem_closedBall_zero_iff.2 (hb z (by linarith) hz.2).2.le

end TopComb.OddFunctionTubes
