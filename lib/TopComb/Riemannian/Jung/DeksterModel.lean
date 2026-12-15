module

public import TopComb.Riemannian.Jung.DeksterPos
public import TopComb.Riemannian.Jung.ModelHinge

/-!
# Dekster's Jung theorem on Riemannian manifolds, spherical and hyperbolic forms

Theorem 7.1 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), after B. V. Dekster,
for a compact Riemannian manifold `M` of dimension `n` with sectional curvatures at most `κ`, and
a compact set `A ⊆ M` with `diam A < ρ(M)` (`TopComb.convexityRadius`):

* for `κ < 0`, `diam A ≥ (2/√(-κ)) arsinh(√((n+1)/(2n)) sinh(√(-κ) R(A)))`
  (`TopComb.Jung.dekster_jung_neg`);
* for `κ > 0` and `R(A) ≤ π/(2√κ)`, `diam A ≥ (2/√κ) arcsin(√((n+1)/(2n)) sin(√κ R(A)))`
  (`TopComb.Jung.dekster_jung_pos_arcsin`).

The proof is that of `TopComb.Jung.dekster_jung_nonpos` and `TopComb.Jung.dekster_jung_pos`, with
the hinge comparison against the model space of curvature `κ`
(`TopComb.Jung.exists_modelCurve_of_hinge`, `TopComb.Jung.arccos_modelCos_le`,
`TopComb.Jung.arcosh_modelCos_le`) and the spherical and hyperbolic laws of cosines
(`TopComb.Jung.two_mul_arcsin_le_arccos_modelCos`,
`TopComb.Jung.two_mul_arsinh_le_arcosh_modelCos`). For `n = 0` the constant
`√((n+1)/(2n))` is `0` in Lean and both bounds read `diam A ≥ 0`.

## Main results

* `TopComb.Jung.exists_hinge_of_finite`: the hinge at a circumcenter of a finite set.
* `TopComb.Jung.dekster_jung_neg`: the hyperbolic form, `κ < 0`.
* `TopComb.Jung.dekster_jung_pos_arcsin`: the spherical form, `κ > 0`.
-/

@[expose] public section

open Bundle Set Metric Filter Module Real
open scoped ContDiff Manifold Topology InnerProductSpace ENNReal

noncomputable section

namespace TopComb.Jung

open TauCeti TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **The hinge at a circumcenter.** Under `K ≤ κ`, let `c` be a circumcenter of a finite set `A`
with circumradius `R > 0`, and `B(c, s)` geodesically convex with `R < s` (and `s ≤ π/√κ` if
`κ > 0`). Then there are `u, v ∈ T_c M` with `‖u‖ = ‖v‖ = R`, `n ⟪u, v⟫ ≤ -R²`, and either
`2R ≤ diam A`, or a curve from `u` to `v` in `T_c M \ {0}` of model speed at most `diam A`. -/
theorem exists_hinge_of_finite [CompactSpace M] {κ : ℝ} (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : A.Finite) (hne : A.Nonempty) {c : M} (hc : IsCircumcenter A c) {s : ℝ}
    (hRs : radiusAt A c < s) (hsκ : 0 < κ → s ≤ π / √κ) (hconv : GeodesicallyConvex (ball c s)) :
    ∃ u v : TangentSpace I c, ‖u‖ = radiusAt A c ∧ ‖v‖ = radiusAt A c ∧
      (finrank ℝ E : ℝ) * ⟪u, v⟫_ℝ ≤ -radiusAt A c ^ 2 ∧
      (2 * radiusAt A c ≤ diam A ∨
        ∃ (w : ℝ → TangentSpace I c) (w' : ℝ → ℝ →L[ℝ] TangentSpace I c), w 0 = u ∧ w 1 = v ∧
          ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt w (w' t) t ∧ w t ≠ 0 ∧
            modelNormSq κ (w t) (w' t 1) ≤ diam A ^ 2) := by
  set R := radiusAt A c
  have hexp (x : M) : expDomain I M x = univ := expDomain_eq_univ_of_compactSpace x
  have hs : 0 < s := (radiusAt_nonneg A c).trans_lt hRs
  have hbound : ∀ v : TangentSpace I c, ‖v‖ < s →
      0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2) := by
    intro v hv hpos
    have hκ : 0 < κ := pos_of_mul_pos_left hpos (sq_nonneg _)
    have hsq : 0 < √κ := sqrt_pos.2 hκ
    have hv0 : 0 < ‖v‖ := by
      rcases (norm_nonneg v).eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    rw [sqrt_mul hκ.le, sqrt_sq (norm_nonneg v), one_lt_div (by positivity)]
    calc √κ * ‖v‖ < √κ * s := mul_lt_mul_of_pos_left hv hsq
      _ ≤ √κ * (π / √κ) := mul_le_mul_of_nonneg_left (hsκ hκ) hsq.le
      _ = π := by field_simp
  have hU : IsNormalDomain I M c (ball 0 s) :=
    isNormalDomain_ball_of_geodesicallyConvex hs (hexp c) hconv fun v hv ↦
      injective_mfderiv_riemannianExp hK (by rw [hexp c]; trivial) (hbound v hv)
  have himage : riemannianExp I M c '' ball 0 s = ball c s :=
    hU.image_riemannianExp_ball_eq_ball subset_rfl
  have h0 := zero_mem_convexHull_of_isCircumcenter hA hne hc (hexp c)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_finrank_mul_inner_le_of_zero_mem_convexHull
    (fun v (hv : v ∈ {v : TangentSpace I c | riemannianExp I M c v ∈ A ∧
      dist (riemannianExp I M c v) c = radiusAt A c ∧ ‖v‖ = radiusAt A c}) ↦ hv.2.2) h0
  have hfin : finrank ℝ (TangentSpace I c) = finrank ℝ E := rfl
  rw [hfin] at huv
  refine ⟨u, v, hu.2.2, hv.2.2, huv, ?_⟩
  set a := riemannianExp I M c u
  set b := riemannianExp I M c v
  have hball (w : TangentSpace I c) (hw : ‖w‖ = R) : w ∈ ball (0 : TangentSpace I c) s := by
    rw [mem_ball, dist_zero_right, hw]; exact hRs
  have haB : a ∈ ball c s := by rw [mem_ball, hu.2.1]; exact hRs
  have hbB : b ∈ ball c s := by rw [mem_ball, hv.2.1]; exact hRs
  obtain ⟨w, hwb, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp a) b
  have hseg := isMetricSegment_riemannianExp_smul (I := I) (p := a) (v := w) (by rw [hwb, hwn])
  rw [hwb] at hseg
  have hab : dist a b ≤ diam A := dist_le_diam_of_mem hA.isBounded hu.1 hv.1
  by_cases hthrough : ∃ t ∈ Icc (0 : ℝ) 1, riemannianExp I M a (t • w) = c
  · -- the geodesic passes through `c`: then `d(a, b) = 2R`
    left
    obtain ⟨t, ht, htc⟩ := hthrough
    have h1 : dist a c = t * dist a b := by
      have := hseg.dist_source ⟨t, ht⟩; simpa [htc] using this
    have h2 : dist c b = |t - 1| * dist a b := by
      have := hseg.dist_eq ⟨t, ht⟩ 1; simpa [htc, hwb] using this
    rw [abs_of_nonpos (by linarith [ht.2])] at h2
    have hac : dist a c = R := hu.2.1
    have hcb : dist c b = R := by rw [dist_comm]; exact hv.2.1
    linarith
  push Not at hthrough
  right
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v' ∈ ball (0 : TangentSpace I c) s, v' ≠ 0 ∧
      riemannianExp I M c v' = riemannianExp I M a (t • w) := by
    intro t ht
    have hmem : riemannianExp I M a (t • w) ∈ riemannianExp I M c '' ball 0 s := by
      rw [himage]; exact hconv.mem haB hbB hseg ⟨t, ht⟩
    obtain ⟨v', hv', hv'e⟩ := hmem
    refine ⟨v', hv', fun h0' ↦ hthrough t ht ?_, hv'e⟩
    rw [← hv'e, h0', riemannianExp_zero]
  obtain ⟨γ, γ', hγ0, hγ1, hγ⟩ := exists_modelCurve_of_hinge hK hU (hexp c)
    (fun v' hv' ↦ hbound v' (by simpa using hv')) (hexp a) w hD (hball u hu.2.2) rfl
    (hball v hv.2.2) hwb.symm
  refine ⟨γ, γ', hγ0, hγ1, fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.1, ?_⟩⟩
  refine (hγ t ht).2.2.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [hwn]; exact hab

/-- **Dekster's Jung theorem, `κ < 0`** (Theorem 7.1 of arXiv:2309.16648 for `κ < 0`). Let `M` be
a compact Riemannian manifold of dimension `n` with sectional curvatures `≤ κ`, `κ < 0`, and
`A ⊆ M` compact with `diam A < ρ(M)`. Then
`diam A ≥ (2/√(-κ)) arsinh(√((n+1)/(2n)) sinh(√(-κ) R(A)))`. -/
theorem dekster_jung_neg [CompactSpace M] {κ : ℝ} (hκ : κ < 0) (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M) :
    2 / √(-κ) * arsinh (√((finrank ℝ E + 1) / (2 * finrank ℝ E)) *
      sinh (√(-κ) * circumradius A)) ≤ diam A := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set α := √((n + 1) / (2 * n))
  have hk : 0 < √(-κ) := sqrt_pos.2 (neg_pos.2 hκ)
  have hα0 : 0 ≤ α := sqrt_nonneg _
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hn0
  · have : α = 0 := by simp [α, n, hn0]
    rw [this, zero_mul, arsinh_zero, mul_zero]; exact diam_nonneg
  have hn : 1 ≤ n := by simp only [n]; exact_mod_cast hn0
  set f : ℝ → ℝ := fun r ↦ 2 / √(-κ) * arsinh (α * sinh (√(-κ) * r))
  have hfmono : Monotone f := by
    intro r r' hrr'
    simp only [f]
    gcongr
    exact sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hrr' hk.le)
  rcases (circumradius_nonneg A).eq_or_lt with hR0 | hR0
  · rw [← hR0, mul_zero, sinh_zero, mul_zero, arsinh_zero, mul_zero]; exact diam_nonneg
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp [circumradius, radiusAt] at hR0
  have : Nonempty M := hne.to_subtype.map Subtype.val
  obtain ⟨s, -, hds, hsρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hdiam
  have hds' : diam A < s := (ENNReal.ofReal_lt_ofReal_iff'.1 hds).1
  have hs : 0 < s := diam_nonneg.trans_lt hds'
  -- the finite case
  have hfin : ∀ A' ⊆ A, A'.Finite → A'.Nonempty → f (circumradius A') ≤ diam A := by
    intro A' hA'A hA'f hne'
    obtain ⟨c, hc⟩ := exists_isCircumcenter (X := M) hA'f.isBounded
    have hdiam' : diam A' ≤ diam A := diam_mono hA'A hA.isBounded
    have hRc : radiusAt A' c < s := by
      rw [hc]; exact (circumradius_le_diam hA'f.isBounded hne').trans hdiam' |>.trans_lt hds'
    rw [← hc]
    rcases (radiusAt_nonneg A' c).eq_or_lt with hR' | hR'
    · rw [← hR']; simp only [f, mul_zero, sinh_zero, arsinh_zero]; exact diam_nonneg
    obtain ⟨u, v, hu, hv, huv, h⟩ := exists_hinge_of_finite hK hA'f hne' hc hRc
      (fun h ↦ absurd h (not_lt.2 hκ.le)) (geodesicallyConvex_ball_of_lt_convexityRadius hs hsρ c)
    refine le_trans ?_ hdiam'
    rcases h with h | ⟨γ, γ', hγ0, hγ1, hγ⟩
    · -- `f(R) ≤ 2R`
      have h1 : arsinh (α * sinh (√(-κ) * radiusAt A' c)) ≤ √(-κ) * radiusAt A' c := by
        calc arsinh (α * sinh (√(-κ) * radiusAt A' c))
            ≤ arsinh (sinh (√(-κ) * radiusAt A' c)) := by
              refine arsinh_le_arsinh.2 ?_
              have hα1 : α ≤ 1 := by
                rw [sqrt_le_one, div_le_one (by positivity)]; linarith
              have : 0 ≤ sinh (√(-κ) * radiusAt A' c) := sinh_nonneg_iff.2 (by positivity)
              nlinarith
          _ = √(-κ) * radiusAt A' c := arsinh_sinh _
      calc f (radiusAt A' c) ≤ 2 / √(-κ) * (√(-κ) * radiusAt A' c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * radiusAt A' c := by field_simp
        _ ≤ diam A' := h
    · have h1 := arcosh_modelCos_le hκ diam_nonneg (fun t ht ↦ (hγ t ht).1)
        (fun t ht ↦ (hγ t ht).2.1) (fun t ht ↦ (hγ t ht).2.2)
      rw [hγ0, hγ1] at h1
      have h2 := two_mul_arsinh_le_arcosh_modelCos hκ hR' hn hu hv huv
      have h3 : 2 * arsinh (α * sinh (√(-κ) * radiusAt A' c)) ≤ √(-κ) * diam A' := h2.trans h1
      simp only [f]
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      linarith
  have hr : ∀ r, 0 ≤ r → r < circumradius A → f r ≤ diam A := by
    intro r hr0 hrR
    obtain ⟨A', hA'A, hA'f, hrA'⟩ := exists_finite_lt_circumradius hA.isBounded hrR
    have hne' : A'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp [circumradius, radiusAt] at hrA'
      linarith
    exact (hfmono hrA'.le).trans (hfin A' hA'A hA'f hne')
  have hcont : Continuous f := continuous_const.mul (continuous_arsinh.comp
    (continuous_const.mul (continuous_sinh.comp (continuous_const.mul continuous_id))))
  have hlim : Tendsto f (𝓝[<] circumradius A) (𝓝 (f (circumradius A))) :=
    (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hR0] with r hr'
  exact hr r hr'.1.le hr'.2

/-- **Dekster's Jung theorem, `κ > 0`** (Theorem 7.1 of arXiv:2309.16648 for `κ > 0`). Let `M` be
a compact Riemannian manifold of dimension `n` with sectional curvatures `≤ κ`, `κ > 0`, and
`A ⊆ M` compact with `diam A < ρ(M)` and `R(A) ≤ π/(2√κ)`. Then
`diam A ≥ (2/√κ) arcsin(√((n+1)/(2n)) sin(√κ R(A)))`. -/
theorem dekster_jung_pos_arcsin [CompactSpace M] {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {A : Set M} (hA : IsCompact A)
    (hdiam : ENNReal.ofReal (diam A) < convexityRadius M) (hR : circumradius A ≤ π / (2 * √κ)) :
    2 / √κ * arcsin (√((finrank ℝ E + 1) / (2 * finrank ℝ E)) *
      sin (√κ * circumradius A)) ≤ diam A := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set α := √((n + 1) / (2 * n))
  have hk : 0 < √κ := sqrt_pos.2 hκ
  have hα0 : 0 ≤ α := sqrt_nonneg _
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hn0
  · have : α = 0 := by simp [α, n, hn0]
    rw [this, zero_mul, arcsin_zero, mul_zero]; exact diam_nonneg
  have hn : 1 ≤ n := by simp only [n]; exact_mod_cast hn0
  have hα1 : α ≤ 1 := by
    rw [sqrt_le_one, div_le_one (by positivity)]; linarith
  set f : ℝ → ℝ := fun r ↦ 2 / √κ * arcsin (α * sin (√κ * r))
  have hRπ : π / (2 * √κ) < π / √κ := div_lt_div_of_pos_left pi_pos hk (by linarith)
  have hπ2 (r : ℝ) (hr : r ≤ π / (2 * √κ)) : √κ * r ≤ π / 2 := by
    calc √κ * r ≤ √κ * (π / (2 * √κ)) := mul_le_mul_of_nonneg_left hr hk.le
      _ = π / 2 := by field_simp
  have hfmono : ∀ r r', 0 ≤ r → r ≤ r' → r' ≤ π / (2 * √κ) → f r ≤ f r' := by
    intro r r' hr hrr' hr'
    simp only [f]
    gcongr
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (hπ2 r' hr')
      (mul_le_mul_of_nonneg_left hrr' hk.le)
  rcases (circumradius_nonneg A).eq_or_lt with hR0 | hR0
  · rw [← hR0, mul_zero, sin_zero, mul_zero, arcsin_zero, mul_zero]; exact diam_nonneg
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp [circumradius, radiusAt] at hR0
  have : Nonempty M := hne.to_subtype.map Subtype.val
  obtain ⟨s₀, -, hds, hsρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hdiam
  have hds' : diam A < s₀ := (ENNReal.ofReal_lt_ofReal_iff'.1 hds).1
  set s := min s₀ (π / √κ)
  have hs : 0 < s := lt_min (diam_nonneg.trans_lt hds') (by positivity)
  have hsρ' : ENNReal.ofReal s < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hsρ
  -- the finite case
  have hfin : ∀ A' ⊆ A, A'.Finite → A'.Nonempty → f (circumradius A') ≤ diam A := by
    intro A' hA'A hA'f hne'
    obtain ⟨c, hc⟩ := exists_isCircumcenter (X := M) hA'f.isBounded
    have hdiam' : diam A' ≤ diam A := diam_mono hA'A hA.isBounded
    have hR' : circumradius A' ≤ circumradius A := circumradius_mono hA'A hA.isBounded
    have hRc : radiusAt A' c < s := by
      rw [hc]
      exact lt_min ((circumradius_le_diam hA'f.isBounded hne').trans hdiam' |>.trans_lt hds')
        ((hR'.trans hR).trans_lt hRπ)
    have hRc2 : √κ * radiusAt A' c ≤ π / 2 := hπ2 _ (by rw [hc]; exact hR'.trans hR)
    rw [← hc]
    rcases (radiusAt_nonneg A' c).eq_or_lt with hR'0 | hR'0
    · rw [← hR'0]; simp only [f, mul_zero, sin_zero, arcsin_zero]; exact diam_nonneg
    obtain ⟨u, v, hu, hv, huv, h⟩ := exists_hinge_of_finite hK hA'f hne' hc hRc
      (fun _ ↦ min_le_right _ _) (geodesicallyConvex_ball_of_lt_convexityRadius hs hsρ' c)
    refine le_trans ?_ hdiam'
    rcases h with h | ⟨γ, γ', hγ0, hγ1, hγ⟩
    · -- `f(R) ≤ 2R`
      have h1 : arcsin (α * sin (√κ * radiusAt A' c)) ≤ √κ * radiusAt A' c := by
        calc arcsin (α * sin (√κ * radiusAt A' c))
            ≤ arcsin (sin (√κ * radiusAt A' c)) := by
              refine arcsin_le_arcsin ?_
              have : 0 ≤ sin (√κ * radiusAt A' c) :=
                sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
              nlinarith
          _ = √κ * radiusAt A' c :=
              arcsin_sin (by nlinarith [pi_pos, mul_pos hk hR'0]) hRc2
      calc f (radiusAt A' c) ≤ 2 / √κ * (√κ * radiusAt A' c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * radiusAt A' c := by field_simp
        _ ≤ diam A' := h
    · have h1 := arccos_modelCos_le hκ diam_nonneg (fun t ht ↦ (hγ t ht).1)
        (fun t ht ↦ (hγ t ht).2.1) (fun t ht ↦ (hγ t ht).2.2)
      rw [hγ0, hγ1] at h1
      have h2 := two_mul_arcsin_le_arccos_modelCos hκ hR'0 (by linarith [pi_pos]) hn hu hv huv
      have h3 : 2 * arcsin (α * sin (√κ * radiusAt A' c)) ≤ √κ * diam A' := h2.trans h1
      simp only [f]
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      linarith
  have hr : ∀ r, 0 ≤ r → r < circumradius A → f r ≤ diam A := by
    intro r hr0 hrR
    obtain ⟨A', hA'A, hA'f, hrA'⟩ := exists_finite_lt_circumradius hA.isBounded hrR
    have hne' : A'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp [circumradius, radiusAt] at hrA'
      linarith
    have hR' : circumradius A' ≤ circumradius A := circumradius_mono hA'A hA.isBounded
    exact (hfmono r _ hr0 hrA'.le (hR'.trans hR)).trans (hfin A' hA'A hA'f hne')
  have hlim : Tendsto f (𝓝[<] circumradius A) (𝓝 (f (circumradius A))) :=
    ((by fun_prop : Continuous f).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hR0] with r hr'
  exact hr r hr'.1.le hr'.2

end TopComb.Jung
