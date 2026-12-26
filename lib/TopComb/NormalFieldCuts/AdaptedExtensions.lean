module

public import TopComb.NormalFieldCuts.BoundaryCollars
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Adapted functions with a given end

Let `W` be a compact manifold with boundary `M` and with a smooth involution, `ξ₁` a normal field on
`W` that extends a normal field `ξ` on `M` without zeros on the fixed set, and `g` a function on `M`
adapted to `ξ` and regular at its zeros. By `TopComb.NormalFieldCuts.exists_isAdapted_extension`
there is a function on `W` adapted to `ξ₁` which is the pull-back of `g` near the boundary, and
whose critical zeros are exactly the zeros of `ξ₁` on the fixed set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold TauCeti

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ W] [CompactSpace W] [T2Space W] [FiniteDimensional ℝ E]
  {T : W → W} {τ : M → M} {i : M → W} {c : ClosedCollar W M}
  {ξ : ∀ y : M, TangentSpace J y} {ξ₁ : ∀ x : W, TangentSpace I x}

/-- **Functions adapted to an extension of a normal field, with a given end.** The function `f` is
adapted to `ξ₁` and equal to `g ∘ proj` on the collar `{dist ≤ δ}`. The zeros of `ξ₁` on the fixed
set lie outside of this collar; they are exactly the critical zeros of `f`, and near them
`f = ⟨h, k⟩` for a pair `h`, `k` for the field `ξ₁`. -/
theorem exists_isAdapted_extension (hc : IsSmoothCollar I J T τ i c)
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) (hξ : IsNormalField I T ξ₁)
    (hrel : ∀ y, τ y = y → mfderiv J I i y (ξ y) = ξ₁ (i y)) (h0 : ∀ y, τ y = y → ξ y ≠ 0)
    {g : M → ℝ} (hg : IsAdapted J τ ξ g) (hr : HasRegularZeros J g)
    {E₀ H₀ N : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] [TopologicalSpace N]
    [ChartedSpace H₀ N] [IsManifold I₀ ∞ N] [SecondCountableTopology N] {e : N → W}
    (he : ContMDiff I₀ I ∞ e) (her : range e = {x | 0 < c.dist x}) :
    ∃ (f : W → ℝ) (n : ℕ) (h k : W → EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ ∧ δ < c.size ∧
      IsAdapted I T ξ₁ f ∧ (∀ x, c.dist x ≤ δ → f x = g (c.proj x)) ∧
      (∀ x, (f x = 0 ∧ mvfderiv I f x = 0) ↔ x ∈ zeroSet I T ξ₁) ∧
      (∀ x ∈ zeroSet I T ξ₁, δ < c.dist x) ∧ IsOddPair I T ξ₁ h k ∧
      ∀ y ∈ zeroSet I T ξ₁, ∀ᶠ x in 𝓝 y, f x = inner ℝ (h x) (k x) := by
  obtain ⟨n, h, k, P⟩ := exists_isOddPair hT hsm hξ
  obtain ⟨δ, hδ, hδc, hpos⟩ := hc.exists_pos hsm.continuous hξ hrel h0 hg
  let g' : W → ℝ := g ∘ c.proj
  have hg' : ∀ x, c.dist x < c.size → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g' x := fun x hx =>
    (hg.contMDiff _).comp x (hc.contMDiffAt_proj hx)
  have hd := c.continuous_dist
  -- the two cut-off functions; `lam = 1` for `dist ≤ δ / 3`, and `mu = 0` only for `dist ≤ δ / 4`
  let lam : W → ℝ := fun x => Real.smoothTransition (2 - 3 * c.dist x / δ)
  let q : ℝ → ℝ := fun t => Real.smoothTransition (t - δ / 4)
  let mu : W → ℝ := q ∘ c.dist
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hmu : ContMDiff I 𝓘(ℝ, ℝ) ∞ mu := hq.contMDiff.comp hc.contMDiff_dist
  have hlam : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul contDiff_id).div_const δ)) : ContDiff ℝ ∞ fun t : ℝ =>
        Real.smoothTransition (2 - 3 * t / δ)).contMDiff.comp hc.contMDiff_dist
  have hlamT : ∀ x, lam (T x) = lam x := fun x => by simp only [lam, hc.dist_invol]
  have hmuT : ∀ x, mu (T x) = mu x := fun x => congrArg q (hc.dist_invol x)
  have hlam1 : ∀ x, c.dist x ≤ δ / 3 → lam x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      have : 3 * c.dist x / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
      linarith)
  have hlam0 : ∀ x, 2 * δ / 3 ≤ c.dist x → lam x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 2 ≤ 3 * c.dist x / δ := (le_div_iff₀ hδ).2 (by linarith)
      linarith)
  have hmu0 : ∀ x, mu x = 0 ↔ c.dist x ≤ δ / 4 := fun x =>
    Real.smoothTransition.zero_iff_nonpos.trans sub_nonpos
  -- the function before the last perturbation
  let f₀ : W → ℝ := fun x => inner ℝ (h x) (k x)
  have hf₀ : IsAdapted I T ξ₁ f₀ := P.isAdapted hξ
  let f₁ : W → ℝ := fun x => f₀ x + lam x * (g' x - f₀ x)
  have hfar : ∀ x, 2 * δ / 3 < c.dist x → f₁ =ᶠ[𝓝 x] f₀ := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hx] with z hz
    change f₀ z + lam z * _ = f₀ z
    rw [hlam0 z hz.le, zero_mul, add_zero]
  have hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := fun x => by
    rcases lt_or_ge (c.dist x) c.size with hx | hx
    · exact (hf₀.contMDiff x).add ((hlam x).mul ((hg' x hx).sub (hf₀.contMDiff x)))
    · exact (hf₀.contMDiff x).congr_of_eventuallyEq (hfar x (by linarith))
  obtain ⟨a, ha⟩ := exists_regular_perturbation he hf₁ (K := fun x => (mu x * ‖k x‖ ^ 2) • k x)
    ((hmu.mul ((contDiff_norm_sq ℝ).contMDiff.comp P.contMDiff_snd)).smul P.contMDiff_snd)
  let h' : W → EuclideanSpace ℝ (Fin n) := fun x => h x + (mu x * ‖k x‖ ^ 2) • a
  have P' : IsOddPair I T ξ₁ h' k := P.perturb hmu hmuT a
  let f₂ : W → ℝ := fun x => inner ℝ (h' x) (k x)
  have hf₂ : IsAdapted I T ξ₁ f₂ := P'.isAdapted hξ
  let f : W → ℝ := fun x => f₂ x + lam x * (g' x - f₀ x)
  have hf₂' : ∀ x, f₂ x = f₀ x + inner ℝ ((mu x * ‖k x‖ ^ 2) • k x) a := fun x => by
    change inner ℝ (h x + (mu x * ‖k x‖ ^ 2) • a) (k x) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm a]
  have hff₁ : f = fun x => f₁ x + inner ℝ ((mu x * ‖k x‖ ^ 2) • k x) a := funext fun x => by
    change f₂ x + lam x * (g' x - f₀ x) = f₀ x + lam x * (g' x - f₀ x) + _
    rw [hf₂']
    ring
  have hfar' : ∀ x, 2 * δ / 3 < c.dist x → f =ᶠ[𝓝 x] f₂ := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hx] with z hz
    change f₂ z + lam z * _ = f₂ z
    rw [hlam0 z hz.le, zero_mul, add_zero]
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := fun x => by
    rcases lt_or_ge (c.dist x) c.size with hx | hx
    · exact (hf₂.contMDiff x).add ((hlam x).mul ((hg' x hx).sub (hf₀.contMDiff x)))
    · exact (hf₂.contMDiff x).congr_of_eventuallyEq (hfar' x (by linarith))
  have hfix : ∀ x, T x = x → ∀ p : W → ℝ, p (T x) = -p x → p x = 0 := fun x hx p hp => by
    rw [hx] at hp
    linarith
  -- the derivative on the fixed set
  have hodd : ∀ x, f (T x) = -f x := fun x => by
    change f₂ (T x) + lam (T x) * (g' (T x) - f₀ (T x)) = -(f₂ x + lam x * (g' x - f₀ x))
    rw [hf₂.odd, hf₀.odd, hlamT]
    rcases lt_or_ge (c.dist x) c.size with hx | hx
    · have h1 : g' (T x) = -g' x := by
        change g (c.proj (T x)) = _
        rw [hc.proj_invol x hx, hg.odd]
        rfl
      rw [h1]
      ring
    · rw [hlam0 x (by linarith)]
      ring
  have hposf : ∀ x, T x = x → ξ₁ x ≠ 0 → 0 < mvfderiv I f x (ξ₁ x) := fun x hx hξx => by
    rcases lt_or_ge (c.dist x) δ with h1 | h1
    · have hx' := h1.trans hδc
      have h2 : g' x - f₀ x = 0 := by
        have h3 : g' (T x) = -g' x := by
          change g (c.proj (T x)) = _
          rw [hc.proj_invol x hx', hg.odd]
          rfl
        rw [hfix x hx g' h3, hfix x hx f₀ (hf₀.odd x), sub_zero]
      have d₂ := (hf₂.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
      have d₀ := (hf₀.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
      have dg := (hg' x hx').mdifferentiableAt (n := ∞) (by simp)
      have dl := (hlam x).mdifferentiableAt (n := ∞) (by simp)
      have h4 : mvfderiv I f x = mvfderiv I f₂ x + (lam x • (mvfderiv I g' x - mvfderiv I f₀ x) +
          (g' x - f₀ x) • mvfderiv I lam x) := by
        have h12 := mvfderiv_fun_add d₂ (dl.mul (dg.sub d₀))
        have h13 := mvfderiv_fun_mul dl (dg.sub d₀)
        have h14 := mvfderiv_fun_sub dg d₀
        exact h12.trans (congrArg _ (h13.trans (congrArg (fun L => lam x • L + _) h14)))
      have h5 : mvfderiv I f₂ x (ξ₁ x) = mvfderiv I f₀ x (ξ₁ x) := by
        rw [P'.mvfderiv_inner hx, P.mvfderiv_inner hx, P'.fst_eq x hx, P.fst_eq x hx]
      have h6 := hf₀.pos x hx hξx
      have h7 := hpos x hx h1
      have h8 : mvfderiv I f x (ξ₁ x) = mvfderiv I f₀ x (ξ₁ x) +
          lam x * (mvfderiv I g' x (ξ₁ x) - mvfderiv I f₀ x (ξ₁ x)) := by
        rw [h4, h2, zero_smul, add_zero]
        exact congrArg (· + lam x * (mvfderiv I g' x (ξ₁ x) - mvfderiv I f₀ x (ξ₁ x))) h5
      have h9 : 0 ≤ lam x := Real.smoothTransition.nonneg _
      have h10 : lam x ≤ 1 := Real.smoothTransition.le_one _
      have h11 : (0 : ℝ) < mvfderiv I g' x (ξ₁ x) := h7
      rw [h8]
      rcases h9.eq_or_lt with h12 | h12
      · rw [← h12]
        linarith
      · nlinarith [mul_pos h12 h11, mul_nonneg (sub_nonneg.2 h10) h6.le]
    · rw [(hfar' x (by linarith)).mvfderiv_eq]
      exact hf₂.pos x hx hξx
  have hA : IsAdapted I T ξ₁ f := ⟨hfs, hodd, hposf⟩
  have hY : ∀ x ∈ zeroSet I T ξ₁, δ ≤ c.dist x := fun x hx => not_lt.1 fun h1 => by
    have h2 := hpos x hx.1 h1
    rw [hx.2, map_zero] at h2
    exact lt_irrefl _ h2
  have hend : ∀ x, c.dist x ≤ δ / 4 → f x = g' x := fun x hx => by
    change f₂ x + lam x * (g' x - f₀ x) = g' x
    rw [hf₂', (hmu0 x).2 hx, hlam1 x (by linarith), zero_mul, zero_smul, inner_zero_left]
    ring
  refine ⟨f, n, h', k, δ / 4, by linarith, by linarith, hA, hend, fun x => ⟨fun ⟨h1, h2⟩ => ?_,
    fun hx => ?_⟩, fun x hx => by linarith [hY x hx], P', fun y hy =>
      hfar' y (by linarith [hY y hy])⟩
  · have h3 : T x = x := by
      by_contra h4
      have h5 : k x ≠ 0 := fun h6 => h4 (P.snd_eq_zero x h6)
      by_cases h6 : mu x = 0
      · -- near `x` the function is `g'` plus a term with the factor `mu`
        have h7 := (hmu0 x).1 h6
        have h8 : f =ᶠ[𝓝 x] fun z => g' z + mu z * inner ℝ (‖k z‖ ^ 2 • k z) a := by
          filter_upwards [(isOpen_lt hd continuous_const).mem_nhds
            (show c.dist x < δ / 3 by linarith)] with z hz
          change f₂ z + lam z * (g' z - f₀ z) = _
          rw [hf₂', hlam1 z hz.le, mul_smul, real_inner_smul_left]
          ring
        have hdx : c.dist x < c.size := by linarith
        have dR : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => inner ℝ (‖k z‖ ^ 2 • k z) a) x :=
          (((contDiff_id.inner ℝ contDiff_const).contMDiff.comp
            (((contDiff_norm_sq ℝ).contMDiff.comp P.contMDiff_snd).smul P.contMDiff_snd)) x
              ).mdifferentiableAt (n := ∞) (by simp)
        have dm := (hmu x).mdifferentiableAt (n := ∞) (by simp)
        have h9 : mvfderiv I mu x = 0 := by
          have h10 : deriv q (c.dist x) = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun t =>
            (show q (c.dist x) = 0 from h6).trans_le (Real.smoothTransition.nonneg _))
          have h11 := mvfderiv_scalar_comp (I := I)
            ((hc.contMDiff_dist x).mdifferentiableAt (n := ∞) (by simp))
            (hq.differentiable (by simp) (c.dist x))
          rw [h10, zero_smul] at h11
          exact h11
        have h12 : mvfderiv I f x = mvfderiv I g' x := by
          have h13 := mvfderiv_fun_add ((hg' x hdx).mdifferentiableAt (n := ∞) (by simp))
            (dm.mul dR)
          have h14 := mvfderiv_fun_mul dm dR
          rw [h6, h9, zero_smul, smul_zero, add_zero] at h14
          exact h8.mvfderiv_eq.trans (h13.trans ((congrArg _ h14).trans (add_zero _)))
        refine hc.mvfderiv_comp_proj_ne_zero hg.contMDiff hr hdx ?_ (h12.symm.trans h2)
        exact (hend x h7).symm.trans h1
      · have h7 : δ / 4 < c.dist x := not_le.1 fun h8 => h6 ((hmu0 x).2 h8)
        refine ha x (her ▸ show 0 < c.dist x by linarith)
          (smul_ne_zero (mul_ne_zero h6 (pow_ne_zero 2 (norm_ne_zero_iff.2 h5))) h5)
          ((congrFun hff₁ x).symm.trans h1) ?_
        rwa [← hff₁]
    refine ⟨h3, by_contra fun h4 => ?_⟩
    have h5 := hposf x h3 h4
    rw [h2] at h5
    exact lt_irrefl _ h5
  · refine ⟨hfix x hx.1 f (hodd x), ?_⟩
    rw [(hfar' x (by linarith [hY x hx])).mvfderiv_eq]
    exact P'.mvfderiv_eq_zero hx

end TopComb.NormalFieldCuts
