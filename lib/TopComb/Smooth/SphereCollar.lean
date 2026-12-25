module

public import TopComb.Smooth.CollarFunction
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Collars of cylinders and discs from boundary defining functions

* `TopComb.sphNormalize`, `TopComb.contMDiffAt_sphNormalize`: the smooth map `y ↦ y / |y|` onto the
  unit sphere;
* `TopComb.exists_sphereCollar`: a smooth function `w(x, s)` on `Sⁿ × [0, 1]` that vanishes for
  `s = 0` and is at least `c s` has a smooth collar function `S(x, τ)`, so that `w(x, S(x, τ))`
  depends only on `τ` near the boundary. For a function `w` that is invariant under an action, the
  map `(x, τ) ↦ (x, S(x, τ))` gives an invariant collar. Polar coordinates give the same for the
  disc.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module TopComb.Whitney

open scoped Manifold ContDiff

namespace TopComb

variable {n : ℕ}

private theorem fact_finrank (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The map `y ↦ y / |y|` onto the unit sphere, with an arbitrary value at `0`. -/
def sphNormalize (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_sphNormalize {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    (sphNormalize n y : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
  rw [sphNormalize, dite_eq_right hy]

theorem norm_smul_sphNormalize {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ‖y‖ • (sphNormalize n y : EuclideanSpace ℝ (Fin (n + 1))) = y := by
  rw [coe_sphNormalize hy, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

theorem sphNormalize_smul {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphNormalize n (t • (x : EuclideanSpace ℝ (Fin (n + 1)))) = x := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h0 : t • (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
    smul_ne_zero ht.ne' (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
  refine Subtype.ext ?_
  rw [coe_sphNormalize h0, norm_smul, hx, mul_one, Real.norm_of_nonneg ht.le, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]

theorem sphNormalize_coe (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphNormalize n (x : EuclideanSpace ℝ (Fin (n + 1))) = x := by
  simpa using sphNormalize_smul one_pos x

/-- **The map `y ↦ y / |y|` is smooth** away from `0`. -/
theorem contMDiffAt_sphNormalize {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (sphNormalize n) y := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 ?_
  have h1 : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      fun x : U => ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
        (x : EuclideanSpace ℝ (Fin (n + 1))) := fun x =>
    (contMDiffAt_subtype_iff (U := U)
      (f := fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖⁻¹ • x)).2
      (((contDiffAt_norm ℝ x.2).inv (norm_ne_zero_iff.2 x.2)).smul contDiffAt_id).contMDiffAt
  have h2 := (h1.codRestrict_sphere (n := n) fun x => by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)]) ⟨y, hy⟩
  exact h2.congr_of_eventuallyEq (.of_forall fun x => Subtype.ext (coe_sphNormalize x.2))

/-- An even smooth function with values in `[0, 1]` that is `r²` for small `r`. -/
theorem exists_even_sq : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ r, κ (-r) = κ r) ∧
    (∀ r, κ r ∈ Icc (0 : ℝ) 1) ∧ ∀ r, r ^ 2 ≤ 1 / 2 → κ r = r ^ 2 := by
  refine ⟨fun r => r ^ 2 * (1 - Real.smoothTransition (2 * r ^ 2 - 1)), ?_, fun r => by
    simp only [neg_sq], fun r => ⟨mul_nonneg (sq_nonneg r)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)), ?_⟩, fun r hr => ?_⟩
  · exact (contDiff_id.pow 2).mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)))
  · have h1 := Real.smoothTransition.nonneg (2 * r ^ 2 - 1)
    beta_reduce
    rcases le_total (r ^ 2) 1 with h | h
    · nlinarith [mul_nonneg (sq_nonneg r) h1]
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- **Collars of `Sⁿ × [0, 1]` from boundary defining functions.** Let `w` be a smooth function on
`Sⁿ × [0, 1]` with `w(x, 0) = 0` and `w(x, s) ≥ c s`, where `c > 0`. Then there are a smooth
function `S(x, τ)` and `ε, δ > 0` such that

* `S(x, τ) = 0` for `τ ≤ 0`, `S(x, τ) = τ` for `τ ≥ ε₀`, and `S(x, ·)` has a positive derivative
  for `τ > 0`;
* `S(x, τ) < δ` and `w(x, S(x, τ)) = exp(-1/τ)²` for `0 < τ < ε`;
* `w(x, s)` is injective in `s` for `0 < s < δ`. -/
theorem exists_sphereCollar {w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ → ℝ}
    (hw : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w (univ ×ˢ Icc 0 1))
    (h0 : ∀ x, w (x, 0) = 0) {c : ℝ} (hc : 0 < c) (hcw : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, c * s ≤ w (x, s))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (S : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ → ℝ) (ε δ : ℝ),
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ S ∧ 0 < ε ∧ ε < ε₀ ∧ 0 < δ ∧ δ < 1 ∧ ∀ x,
      (∀ t ≤ 0, S (x, t) = 0) ∧ (∀ t, ε₀ ≤ t → S (x, t) = t) ∧
      (∀ t, 0 < t → ∃ d, 0 < d ∧ HasDerivAt (fun t => S (x, t)) d t) ∧
      (∀ t, 0 < t → t < ε → S (x, t) < δ ∧ w (x, S (x, t)) = expNegInvGlue t ^ 2) ∧
      ∀ s s', 0 < s → s < δ → 0 < s' → s' < δ → w (x, s) = w (x, s') → s = s' := by
  obtain ⟨κ, hκ, hκe, hκI, hκs⟩ := exists_even_sq
  let χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => Real.smoothTransition (2 * ‖y‖ ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  let V : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p => χ p.2 * w (sphNormalize n p.2, κ p.1)
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.2 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 p, ‖q.2‖ ^ 2 < 1 / 2 :=
        (continuous_snd.norm.pow 2).continuousAt.eventually_lt_const (by
          rw [Pi.pow_apply, hp]; norm_num)
      filter_upwards [h1] with q hq
      simp only [V, χ, Real.smoothTransition.zero_of_nonpos
        (show 2 * ‖q.2‖ ^ 2 - 1 ≤ 0 by linarith), zero_mul]
    · refine (hχ.comp contDiff_snd).contDiffAt.mul (contMDiffAt_iff_contDiffAt.1 ?_)
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => (sphNormalize n p.2, κ p.1)) p :=
        ((contMDiffAt_sphNormalize hp).comp p contDiff_snd.contMDiff.contMDiffAt).prodMk
          (hκ.comp contDiff_fst).contMDiff.contMDiffAt
      exact (hw _ ⟨mem_univ _, hκI _⟩).comp_of_eq (t := univ ×ˢ Icc 0 1) (s := univ) h1
        (fun q _ => ⟨mem_univ _, hκI _⟩) rfl |>.contMDiffAt univ_mem
  have hVe : IsEvenX V := fun r y => by simp only [V, hκe]
  have hκ0 : κ 0 = 0 := by rw [hκs 0 (by norm_num)]; norm_num
  have hV0 : ∀ y, V (0, y) = 0 := fun y => by simp only [V, hκ0, h0, mul_zero]
  have hVs : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : ℝ),
      V (r, x) = w (x, κ r) := fun x r => by
    have hx : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    simp only [V, χ, hx, sphNormalize_coe]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  have hVq : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, 0 < evenQuot V (0, y) := by
    intro y hy
    refine hc.trans_le (ge_of_tendsto (x := 𝓝[≠] (0 : ℝ)) (f := fun r => evenQuot V (r, y))
      (((contDiff_evenQuot hV).continuous.comp (Continuous.prodMk_left y)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds) ?_)
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 < 1 / 2 :=
      (continuous_pow 2).continuousAt.eventually_lt_const (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with r hr hr'
    have h2 := evenQuot_spec hV hVe (r, y)
    rw [hV0, zero_add, hVs ⟨y, hy⟩ r, smul_eq_mul, hκs r hr'.le] at h2
    have h3 := hcw ⟨y, hy⟩ (r ^ 2) ⟨sq_nonneg r, by linarith⟩
    rw [h2, mul_comm] at h3
    exact le_of_mul_le_mul_left h3 (sq_pos_of_ne_zero hr)
  obtain ⟨S, ε, δ, hε, hε', hδ, h⟩ := exists_collarFunction (isCompact_sphere _ _) hV hVe hV0 hVq
    hε₀
  -- Small values of the collar function.
  have hSc : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ => S (p.1, p.2) := fun p =>
    ((h p.1 p.1.2).1 p.2).contMDiffAt.comp p
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ =>
        ((p.1 : EuclideanSpace ℝ (Fin (n + 1))), p.2))
      (((contMDiff_coe_sphere (n := n)).contMDiffAt.comp p contMDiffAt_fst).prodMk_space
        contMDiffAt_snd)
  obtain ⟨U₁, U₂, -, hU₂, hU₁, h0U, hU⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_lt hSc.continuous
      (continuous_const (y := min δ (1 / 2)))) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      change S (x, 0) < _
      rw [(h x x.2).2.1 0 le_rfl]
      exact lt_min hδ (by norm_num))
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0U rfl)
  have hsmall : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ), 0 < t → t < ε₁ →
      S (x, t) < min δ (1 / 2) := fun x t ht ht' => hU (a := (x, t)) ⟨hU₁ (mem_univ x), hε₁' (by
    rwa [mem_ball_zero_iff, Real.norm_of_nonneg ht.le])⟩
  have hsq : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : ℝ), 0 ≤ s → s ≤ 1 / 2 →
      V (√s, x) = w (x, s) := fun x s hs hs' => by
    rw [hVs, hκs _ (by rwa [Real.sq_sqrt hs]), Real.sq_sqrt hs]
  refine ⟨_, min ε ε₁, min δ (1 / 2), hSc, lt_min hε hε₁, (min_le_left _ _).trans_lt hε',
    lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun x => ?_⟩
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := h x x.2
  refine ⟨h1, h2, h3, fun t ht ht' => ?_, fun s s' hs hs' ht ht' he => ?_⟩
  · have ht₁ := lt_min_iff.1 ht'
    have h6 := hsmall x t ht ht₁.2
    refine ⟨h6, ?_⟩
    have h7 : 0 ≤ S (x, t) := by
      have hm : MonotoneOn (fun t => S (x, t)) (Ici 0) := monotoneOn_of_deriv_nonneg
        (convex_Ici 0) (hSc.continuous.comp (Continuous.prodMk_right x)).continuousOn
        (fun t ht => by
          rw [interior_Ici] at ht
          obtain ⟨d, -, hd⟩ := h3 t ht
          exact hd.differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Ici] at ht
          obtain ⟨d, hd, hd'⟩ := h3 t ht
          exact hd'.deriv ▸ hd.le
      exact (h1 0 le_rfl).symm.trans_le (hm self_mem_Ici (mem_Ici.2 ht.le) ht.le)
    rw [← hsq x _ h7 (h6.trans_le (min_le_right _ _)).le]
    exact (h4 t ht ht₁.1).2
  · have hs₁ := lt_min_iff.1 hs'
    have ht₁ := lt_min_iff.1 ht'
    exact h5 s s' hs hs₁.1 ht ht₁.1 (by rw [hsq x s hs.le hs₁.2.le, hsq x s' ht.le ht₁.2.le, he])

end TopComb
