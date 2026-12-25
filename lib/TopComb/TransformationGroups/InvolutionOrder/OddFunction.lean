module

public import TopComb.TransformationGroups.InvolutionOrder.OddFilling
public import TopComb.TransformationGroups.InvolutionOrder.OddTransversality

/-!
# Half spaces of odd functions on spheres at infinity

Let `S` be diffeomorphic to `Sⁿ`, `n = 2m + 1`, with a smooth involution `T` whose fixed set has
dimension less than `(n - 1) / 2`, and let `f` be a smooth real function on `S` that is regular at
its zeros, with `f ∘ T = -f`. If `T` is the end of a smooth involution `J` of `ℝⁿ⁺¹`, then `f` is
the end of a smooth function `F` on `ℝⁿ⁺¹` that is regular at its zeros, with `F ∘ J = -F`
(`TopComb.exists_odd_extension`). So `TopComb.subsingleton_half_of_involution` applies: a linear
form of the pairing of `{f ≥ 0}` and `{f ≤ 0}` cannot be positive on all `(x, T^* x)`, `x ≠ 0`,
unless `Ȟᵐ({f ≥ 0}; ℚ) = 0` (`TopComb.subsingleton_half_of_end`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Euc n) S]

omit [TopologicalSpace S] [ChartedSpace (Euc n) S] in
/-- **Polar coordinates**: the points of `ℝⁿ⁺¹ ∖ 0` have the form `r h(s)`, `r > 0`. -/
theorem exists_eq_norm_smul (h : S ≃ USph n) {z : Euc (n + 1)} (hz : 0 < ‖z‖) :
    ∃ s, z = ‖z‖ • (h s : Euc (n + 1)) := by
  refine ⟨h.symm ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne'])⟩, ?_⟩
  rw [h.apply_symm_apply]
  exact (smul_inv_smul₀ hz.ne' z).symm

/-- **The projection to the sphere**: a smooth map `p : ℝⁿ⁺¹ ∖ 0 → S`, `p(r h(s)) = s`, whose
derivative at `z` has the kernel `ℝ z`. -/
theorem exists_cone_projection (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) [Nonempty S] :
    ∃ p : Euc (n + 1) → S, (∀ s, ∀ r : ℝ, 0 < r → p (r • (h s : Euc (n + 1))) = s) ∧
      (∀ z ≠ 0, ContMDiffAt 𝓘(ℝ, Euc (n + 1)) (𝓡 n) ∞ p z) ∧
      ∀ z ≠ 0, ∀ v, mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡 n) p z v = 0 → v ∈ Submodule.span ℝ {z} := by
  classical
  let U : TopologicalSpace.Opens (Euc (n + 1)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let N : Euc (n + 1) → Euc (n + 1) := fun w => ‖w‖⁻¹ • w
  have hU : ∀ z : U, N z ∈ sphere (0 : Euc (n + 1)) 1 := fun z => by
    have hz : (z : Euc (n + 1)) ≠ 0 := z.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  let d : U → USph n := Set.codRestrict _ _ hU
  have hN : ∀ z ≠ 0, ContDiffAt ℝ ∞ N z := fun z hz =>
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  have hd : ContMDiff 𝓘(ℝ, Euc (n + 1)) (𝓡 n) ∞ d :=
    ContMDiff.codRestrict_sphere (fun z =>
      (contMDiffAt_subtype_iff (f := N)).2 (hN _ z.2).contMDiffAt) hU
  let p : Euc (n + 1) → S := fun z =>
    if hz : z ∈ U then h.symm (d ⟨z, hz⟩) else Classical.arbitrary S
  have hp : ∀ z (hz : z ∈ U), p z = h.symm (d ⟨z, hz⟩) := fun z hz => dite_eq_left hz
  have hps : ∀ z ≠ 0, ContMDiffAt 𝓘(ℝ, Euc (n + 1)) (𝓡 n) ∞ p z := fun z hz => by
    have hz' : z ∈ U := hz
    refine (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz'⟩)).1 ?_
    exact ((h.symm.contMDiff.comp hd) _).congr_of_eventuallyEq (.of_forall fun w => hp w w.2)
  refine ⟨p, fun s r hr => ?_, hps, fun z hz v hv => ?_⟩
  · have h1 : ‖r • (h s : Euc (n + 1))‖ = r := norm_smul_usph hr.le _
    have hz : r • (h s : Euc (n + 1)) ∈ U := fun h2 => by
      rw [mem_singleton_iff.1 h2, norm_zero] at h1
      exact hr.ne h1
    have h2 : d ⟨r • (h s : Euc (n + 1)), hz⟩ = h s := Subtype.ext (by
      change ‖r • (h s : Euc (n + 1))‖⁻¹ • r • (h s : Euc (n + 1)) = _
      rw [h1, inv_smul_smul₀ hr.ne'])
    rw [hp _ hz, h2]
    exact h.symm_apply_apply s
  · -- the map `N` factors through `p`
    let ψ : S → Euc (n + 1) := fun x => (h x : Euc (n + 1))
    have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ∞ ψ := (contMDiff_coe_sphere (n := n)).comp
      h.contMDiff
    have h1 : ψ ∘ p =ᶠ[𝓝 z] N := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      change (h (p w) : Euc (n + 1)) = N w
      rw [hp w hw]
      exact congrArg Subtype.val (h.apply_symm_apply _)
    have h2 := mfderiv_comp_apply z ((hψ (p z)).mdifferentiableAt (by simp))
      ((hps z hz).mdifferentiableAt (by simp)) v
    rw [hv, map_zero, h1.mfderiv_eq, mfderiv_eq_fderiv] at h2
    have h3 : (fun w => ‖w‖ • N w) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact smul_inv_smul₀ (norm_ne_zero_iff.2 hw) w
    have h4 := ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt (by simp)).hasFDerivAt.smul
      ((hN z hz).differentiableAt (by simp)).hasFDerivAt
    have h5 := DFunLike.congr_fun ((h4.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id z)) v
    have h6 : ‖z‖ • (fderiv ℝ N z v) + (fderiv ℝ (fun w : Euc (n + 1) => ‖w‖) z v) • N z = v := h5
    have h2' : fderiv ℝ N z v = 0 := h2
    rw [h2', smul_zero, zero_add] at h6
    rw [← h6]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))

/-- **The dimension of the fixed set of an involution of `ℝⁿ⁺¹`** that has the end `T`: it is
at most `d + 1` at all points if the fixed set of `T` has dimension `d` at one point. -/
theorem finrank_fixedSpace_le_of_end (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {T : S → S}
    (hT : ContMDiff (𝓡 n) (𝓡 n) ∞ T) {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) {R : ℝ}
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) {x : S}
    (hx : T x = x) {d : ℕ} {b : Fin d → TangentSpace (𝓡 n) x} (hb : IsFixedFrame (𝓡 n) T x b)
    {z : Euc (n + 1)} (hz : J z = z) : finrank ℝ (fixedSpace J z) ≤ d + 1 := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨p, hp, hps, hker⟩ := exists_cone_projection h
  let r := max R 0 + 1
  have hr : 0 < r := by positivity
  have hrR : R < r := (le_max_left R 0).trans_lt (lt_add_one _)
  obtain ⟨y, hy1, hy, hpy⟩ : ∃ y : Euc (n + 1), ‖y‖ = r ∧ J y = y ∧ p y = x :=
    ⟨r • (h x : Euc (n + 1)), norm_smul_usph hr.le _, (hJT x r hrR).trans (by rw [hx]),
      hp x r hr⟩
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy1 ▸ hr)
  rw [finrank_fixedSpace_eq hJ hi (isPreconnected_fixed_euclidean hi hJ.continuous) hy hz]
  -- `p ∘ J = T ∘ p` near `y`
  have h1 : p ∘ J =ᶠ[𝓝 y] T ∘ p := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show max R 0 < ‖y‖ from hy1 ▸ lt_add_one _)] with w hw
    have hw0 : 0 < ‖w‖ := (le_max_right R 0).trans_lt hw
    obtain ⟨s, hs⟩ := exists_eq_norm_smul h.toEquiv hw0
    have hs' : w = ‖w‖ • (h s : Euc (n + 1)) := hs
    rw [Function.comp_apply, Function.comp_apply, hs', hJT s _ ((le_max_left R 0).trans_lt hw),
      hp _ _ hw0, hp _ _ hw0]
  subst hpy
  let D : Euc (n + 1) →L[ℝ] Euc n := mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡 n) p y
  have hpd := (hps y hy0).mdifferentiableAt (by simp)
  have h2 : ∀ v, D (fderiv ℝ J y v) = mfderiv (𝓡 n) (𝓡 n) T (p y) (D v) := fun v => by
    have hpd' : MDifferentiableAt 𝓘(ℝ, Euc (n + 1)) (𝓡 n) p (J y) := by rwa [hy]
    have h3 := mfderiv_comp_apply y hpd' (hJ.contMDiff.mdifferentiable (by simp) y) v
    have h4 := mfderiv_comp_apply y (hT.mdifferentiable (by simp) (p y)) hpd v
    rw [h1.mfderiv_eq] at h3
    have h5 := h3.symm.trans h4
    rw [mfderiv_eq_fderiv] at h5
    have h6 : mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡 n) p (J y) = D := by rw [hy]
    rw [h6] at h5
    exact h5
  -- the kernel and the image of the derivative of `p`
  let W := fixedSpace J y
  let q : W →ₗ[ℝ] Euc n := (D : Euc (n + 1) →ₗ[ℝ] Euc n).domRestrict W
  have hq := q.finrank_range_add_finrank_ker
  have hrange : finrank ℝ q.range ≤ d := by
    have h7 : q.range ≤ (Submodule.span ℝ (range b) : Submodule ℝ (Euc n)) := by
      rintro _ ⟨w, rfl⟩
      refine (hb.2 _).2 ((h2 w).symm.trans ?_)
      exact congrArg D w.2
    refine (Submodule.finrank_mono h7).trans ?_
    exact (finrank_range_le_card (R := ℝ) (M := Euc n) b).trans_eq (Fintype.card_fin d)
  have hkernel : finrank ℝ q.ker ≤ 1 := by
    have h8 : q.ker.map W.subtype ≤ Submodule.span ℝ {y} := by
      rintro _ ⟨w, hw, rfl⟩
      exact hker y hy0 (w : Euc (n + 1)) hw
    rw [← Submodule.finrank_map_subtype_eq]
    exact (Submodule.finrank_mono h8).trans ((finrank_span_le_card ({y} : Set _)).trans
      (by simp))
  change finrank ℝ W ≤ d + 1
  omega

/-- **Odd extensions of odd functions.** Let `f` be a smooth real function on `S ≅ Sⁿ` that is
regular at its zeros, and `T` a map with `f ∘ T = -f` that is the end of a smooth involution `J` of
`ℝⁿ⁺¹`, whose fixed set has dimension less than `(n + 1) / 2`. Then `f` is the end of a smooth
function `F` on `ℝⁿ⁺¹` that is regular at its zeros, with `F ∘ J = -F`. -/
theorem exists_odd_extension (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {f : S → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) {T : S → S} (hT : ∀ s, f (T s) = -f s)
    {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {R : ℝ}
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1)))
    (hdim : ∀ x, J x = x → 2 * finrank ℝ (fixedSpace J x) < n + 1) :
    ∃ (F : Euc (n + 1) → ℝ) (ρ : ℝ), 0 < ρ ∧ R < ρ ∧ ContDiff ℝ ∞ F ∧
      (∀ z, F z = 0 → fderiv ℝ F z ≠ 0) ∧ (∀ z, F (J z) = -F z) ∧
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
  obtain ⟨F, hF, hFJ, hFr, hFf⟩ := exists_odd_regular hJ hi hf₀ hf₀J
    (v.contDiff.add (v.contDiff.comp hJ)) (χ := χ) (fun z => by simp only [χ, hi z]; ring)
    (fun z => add_nonneg v.nonneg v.nonneg)
    (fun x hx => by rw [finrank_euclideanSpace_fin]; exact hdim x hx) hreg
  refine ⟨F, R' + 2, by linarith, by linarith, hF, hFr, hFJ, fun s r hr => ?_⟩
  have h0 : 0 < r := by linarith
  have h1 : ‖r • (h s : Euc (n + 1))‖ = r := norm_smul_usph h0.le _
  rw [hFf _ (hχz _ (by rwa [h1])), hf₀c _ (by rw [h1]; linarith), hc s r h0]

/-- **Half spaces of odd functions on spheres at infinity.** Let `h : S ≅ Sⁿ`, `n = 2m + 1`, be a
diffeomorphism, `T` a smooth map of `S` that is the end of a smooth involution `J` of `ℝⁿ⁺¹`, and
let the fixed set of `T` have dimension `d < m` at one point. Let `f` be a smooth real function on
`S` that is regular at its zeros, with `f ∘ T = -f`. If a linear form of the pairing
`(x, y) ↦ δ(x ∪ y)` of `{f ≥ 0}` and `{f ≤ 0}` is positive on `(x, T^* x)` for all `x ≠ 0`, then
`Ȟᵐ({f ≥ 0}; ℚ) = 0`. -/
theorem subsingleton_half_of_end [T2Space S] [CompactSpace S] {m : ℕ} (hn : n = 2 * m + 1)
    (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {f : S → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) (T : C(S, S))
    (hTs : ContMDiff (𝓡 n) (𝓡 n) ∞ T) (hT : ∀ s, f (T s) = -f s)
    {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hJT : ∃ R : ℝ, ∀ s, ∀ r > R,
      J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) {x : S}
    (hx : T x = x) {d : ℕ} (hd : d < m) {b : Fin d → TangentSpace (𝓡 n) x}
    (hb : IsFixedFrame (𝓡 n) T x b) (ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ)
    (hev : ∀ x ≠ 0, 0 < ev (closedPairing ℚ m (isClosed_upperHalf hf.continuous)
      (isClosed_lowerHalf hf.continuous) (upperHalf_union_lowerHalf f) x
        (pullClass ℚ m (mapsToMap T (mapsTo_lowerHalf hT)) x))) :
    Subsingleton (FieldCohomology ℚ m (upperHalf f)) := by
  obtain ⟨R, hR⟩ := hJT
  obtain ⟨F, ρ, hρ, hRρ, hF, hFr, hFJ, hFf⟩ := exists_odd_extension h hf hfr hT hJ hi hR
    fun z hz => by
      have := finrank_fixedSpace_le_of_end h hTs hJ hi hR hx hb hz
      omega
  exact subsingleton_half_of_involution hn h hf hfr hF hFr hρ hFf hJ.continuous hi hFJ T
    (fun s r hr => hR s r (hRρ.trans_le hr)) hT ev hev

end TopComb
