module

public import TopComb.Riemannian.Jung.Dekster
public import TopComb.Riemannian.Jung.SphereModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dekster's Jung theorem on Riemannian manifolds, positive curvature bound

Theorem 7.1 of arXiv:2309.16648 for sectional curvature `K ≤ κ` with `κ > 0`, in its chord form

`2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²`, that is `diam A ≥ (2/√κ) √((n+1)/(2n)) sin(√κ R(A))`,

for compact `A` with `diam A < ρ(M)` and `R(A) ≤ π/(2√κ)`. The printed form
`diam A ≥ (2/√κ) arcsin(√((n+1)/(2n)) sin(√κ R(A)))` is stronger; the proof of Lemma 7.3 of the
paper only uses the chord form, which it derives from the printed one with `sin x ≤ x`.

The proof is that of `TopComb.Jung.dekster_jung_nonpos`, with the hinge comparison taken through
the orthographic map `ψ(v) = (sin(√κ ‖v‖)/(√κ ‖v‖)) v` (`TopComb.Jung.orthoMap`), whose differential
is dominated by that of `exp_c` (Rauch), and which is the homothety of ratio
`sin(√κ R)/(√κ R)` on the sphere `‖v‖ = R`. If the geodesic between the two farthest points passes
through `c`, they are at distance `2R` and the bound follows from `sin x ≤ x`.

## Main results

* `TopComb.Jung.dekster_jung_pos`: the chord form of Theorem 7.1 for `κ > 0`.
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

theorem curvatureSine_mul_sq_one {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    curvatureSine (κ * r ^ 2) 1 = sincRatio κ r := by
  have hsq : √(κ * r ^ 2) = √κ * r := by
    rw [sqrt_mul hκ.le, sqrt_sq hr.le]
  rw [curvatureSine_of_pos (by positivity), hsq, mul_one, sincRatio]

/-- Under `K ≤ κ` with `κ > 0`, the circumradius `R` of a finite nonempty set `A` with circumcenter
`c` satisfies `2 (n + 1) sin²(√κ R) ≤ n κ diam(A)²`, provided some geodesically convex ball
`B(c, s)` has `R < s ≤ π/√κ`. -/
theorem dekster_jung_pos_of_finite [CompactSpace M] {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {A : Set M} (hA : A.Finite) (hne : A.Nonempty) {c : M}
    (hc : IsCircumcenter A c) {s : ℝ} (hRs : radiusAt A c < s) (hsκ : s ≤ π / √κ)
    (hconv : GeodesicallyConvex (ball c s)) :
    2 * (finrank ℝ E + 1) * sin (√κ * radiusAt A c) ^ 2 ≤ finrank ℝ E * κ * diam A ^ 2 := by
  set R := radiusAt A c
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hexp (x : M) : expDomain I M x = univ := expDomain_eq_univ_of_compactSpace x
  have hs : 0 < s := (radiusAt_nonneg A c).trans_lt hRs
  have hsq : 0 < √κ := sqrt_pos.2 hκ
  have hbound : ∀ v : TangentSpace I c, ‖v‖ < s →
      0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2) := by
    intro v hv hpos
    have hv0 : 0 < ‖v‖ := by
      rcases (norm_nonneg v).eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    rw [sqrt_mul hκ.le, sqrt_sq (norm_nonneg v), one_lt_div (by positivity)]
    calc √κ * ‖v‖ < √κ * s := mul_lt_mul_of_pos_left hv hsq
      _ ≤ √κ * (π / √κ) := mul_le_mul_of_nonneg_left hsκ hsq.le
      _ = π := by field_simp
  have hU : IsNormalDomain I M c (ball 0 s) :=
    isNormalDomain_ball_of_geodesicallyConvex hs (hexp c) hconv fun v hv ↦
      injective_mfderiv_riemannianExp hK (by rw [hexp c]; trivial) (hbound v hv)
  have himage : riemannianExp I M c '' ball 0 s = ball c s :=
    hU.image_riemannianExp_ball_eq_ball subset_rfl
  rcases (radiusAt_nonneg A c).eq_or_lt with hR0 | hR0
  · have hR : R = 0 := hR0.symm
    rw [hR, mul_zero, sin_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; positivity
  have h0 := zero_mem_convexHull_of_isCircumcenter hA hne hc (hexp c)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_finrank_mul_inner_le_of_zero_mem_convexHull
    (fun v (hv : v ∈ {v : TangentSpace I c | riemannianExp I M c v ∈ A ∧
      dist (riemannianExp I M c v) c = radiusAt A c ∧ ‖v‖ = radiusAt A c}) ↦ hv.2.2) h0
  have hfin : finrank ℝ (TangentSpace I c) = finrank ℝ E := rfl
  rw [hfin] at huv
  have hkey := two_mul_finrank_succ_mul_sq_le_of_inner_le hu.2.2 hv.2.2 huv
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
  have hRκ : √κ * R ≤ π := by
    calc √κ * R ≤ √κ * s := mul_le_mul_of_nonneg_left hRs.le hsq.le
      _ ≤ √κ * (π / √κ) := mul_le_mul_of_nonneg_left hsκ hsq.le
      _ = π := by field_simp
  have hsin0 : 0 ≤ sin (√κ * R) := sin_nonneg_of_nonneg_of_le_pi (by positivity) hRκ
  by_cases hthrough : ∃ t ∈ Icc (0 : ℝ) 1, riemannianExp I M a (t • w) = c
  · -- the geodesic passes through `c`: then `d(a, b) = 2R`
    obtain ⟨t, ht, htc⟩ := hthrough
    have h1 : dist a c = t * dist a b := by
      have := hseg.dist_source ⟨t, ht⟩; simpa [htc] using this
    have h2 : dist c b = |t - 1| * dist a b := by
      have := hseg.dist_eq ⟨t, ht⟩ 1; simpa [htc, hwb] using this
    rw [abs_of_nonpos (by linarith [ht.2])] at h2
    have hac : dist a c = R := hu.2.1
    have hcb : dist c b = R := by rw [dist_comm]; exact hv.2.1
    have hd : dist a b = 2 * R := by linarith
    have hn1 : 1 ≤ n := by
      have : 0 < finrank ℝ (TangentSpace I c) :=
        Module.finrank_pos_iff_exists_ne_zero.2 ⟨u, fun h ↦ by
          have := hu.2.2; rw [h, norm_zero] at this; exact hR0.ne this⟩
      have h' : (1 : ℝ) ≤ (finrank ℝ (TangentSpace I c) : ℝ) := by exact_mod_cast this
      exact h'
    have hsinR : sin (√κ * R) ≤ √κ * R := sin_le (by positivity)
    have h4 : sin (√κ * R) ^ 2 ≤ κ * R ^ 2 := by
      calc sin (√κ * R) ^ 2 ≤ (√κ * R) ^ 2 := pow_le_pow_left₀ hsin0 hsinR 2
        _ = κ * R ^ 2 := by rw [mul_pow, sq_sqrt hκ.le]
    have h5 : (2 * R) ^ 2 ≤ diam A ^ 2 := pow_le_pow_left₀ (by positivity) (hd ▸ hab) 2
    calc 2 * (n + 1) * sin (√κ * R) ^ 2 ≤ 2 * (n + 1) * (κ * R ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ n * κ * (2 * R) ^ 2 := by nlinarith [mul_pos hκ (pow_pos hR0 2)]
      _ ≤ n * κ * diam A ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
  push Not at hthrough
  -- the hinge comparison through the orthographic map
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v' ∈ ball (0 : TangentSpace I c) s \ {0},
      riemannianExp I M c v' = riemannianExp I M a (t • w) := by
    intro t ht
    have hmem : riemannianExp I M a (t • w) ∈ riemannianExp I M c '' ball 0 s := by
      rw [himage]; exact hconv.mem haB hbB hseg ⟨t, ht⟩
    obtain ⟨v', hv', hv'e⟩ := hmem
    refine ⟨v', ⟨hv', fun h0' ↦ hthrough t ht ?_⟩, hv'e⟩
    rw [← hv'e, Set.mem_singleton_iff.1 h0', riemannianExp_zero]
  have hderiv : ∀ v' ∈ ball (0 : TangentSpace I c) s \ {0}, ∃ D : TangentSpace I c →L[ℝ]
      TangentSpace I c, HasFDerivAt (orthoMap κ) D v' ∧ ∀ z, ‖D z‖ ≤
        ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v' z‖ := by
    intro v' hv'
    have hv'0 : v' ≠ 0 := hv'.2
    have hv's : ‖v'‖ < s := by simpa using hv'.1
    obtain ⟨D, hDd, hDle⟩ := exists_hasFDerivAt_orthoMap hκ hv'0
    refine ⟨D, hDd, fun z ↦ ?_⟩
    have hmodel := model_le_norm_sq_mfderiv_riemannianExp hK (by rw [hexp c]; trivial)
      (hbound v' hv's) hv'0 z
    rw [curvatureSine_mul_sq_one hκ (norm_pos_iff.2 hv'0)] at hmodel
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((hDle z).trans hmodel)
  choose! Dψ hDψ hDψle using hderiv
  have hhinge := norm_sub_le_of_hinge hU (orthoMap κ) Dψ sdiff_subset
    hDψ hDψle (hexp a) w hD (hball u hu.2.2) rfl
    (hball v hv.2.2) hwb.symm
  rw [orthoMap_sub_orthoMap hv.2.2 hu.2.2, norm_smul, Real.norm_eq_abs, hwn] at hhinge
  have hratio : sincRatio κ R * R = sin (√κ * R) / √κ := by
    have hRne : R ≠ 0 := hR0.ne'
    rw [sincRatio]; field_simp
  have hratio0 : 0 ≤ sincRatio κ R := by rw [sincRatio]; positivity
  rw [abs_of_nonneg hratio0] at hhinge
  -- `2 (n + 1) (h R)² ≤ n (h ‖u - v‖)² ≤ n d(a, b)²`
  have h6 : (sincRatio κ R * ‖v - u‖) ^ 2 ≤ diam A ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hhinge.trans hab) 2
  rw [norm_sub_rev] at h6
  have h7 : 2 * (n + 1) * (sincRatio κ R * R) ^ 2 ≤ n * (sincRatio κ R * ‖u - v‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (sincRatio κ R)]
  rw [hratio, div_pow, sq_sqrt hκ.le] at h7
  have h8 : 2 * (n + 1) * sin (√κ * R) ^ 2 ≤ κ * (n * (sincRatio κ R * ‖u - v‖) ^ 2) := by
    rw [mul_div_assoc', div_le_iff₀ hκ] at h7
    linarith
  have h9 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hn0 hκ.le)
  linarith

/-- **Dekster's Jung theorem, `κ > 0`, chord form** (Theorem 7.1 of arXiv:2309.16648 for `κ > 0`,
weakened by `sin x ≤ x` as in the proof of Lemma 7.3). Let `M` be a compact Riemannian manifold of
dimension `n` with sectional curvatures `≤ κ`, `κ > 0`, and `A ⊆ M` compact with `diam A < ρ(M)`
and `R(A) ≤ π/(2√κ)`. Then `2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²`. -/
theorem dekster_jung_pos [CompactSpace M] {κ : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M)
    (hR : circumradius A ≤ π / (2 * √κ)) :
    2 * (finrank ℝ E + 1) * sin (√κ * circumradius A) ^ 2 ≤ finrank ℝ E * κ * diam A ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsq : 0 < √κ := sqrt_pos.2 hκ
  rcases (circumradius_nonneg A).eq_or_lt with hR0 | hR0
  · rw [← hR0, mul_zero, sin_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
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
  have hRπ : π / (2 * √κ) < π / √κ := by
    exact div_lt_div_of_pos_left pi_pos hsq (by linarith)
  -- monotonicity of `r ↦ sin(√κ r)` on `[0, π/(2√κ)]`
  have hmono : ∀ r r', 0 ≤ r → r ≤ r' → r' ≤ π / (2 * √κ) →
      sin (√κ * r) ^ 2 ≤ sin (√κ * r') ^ 2 := by
    intro r r' hr hrr' hr'
    have h1 : √κ * r' ≤ π / 2 := by
      calc √κ * r' ≤ √κ * (π / (2 * √κ)) := mul_le_mul_of_nonneg_left hr' hsq.le
        _ = π / 2 := by field_simp
    have h0 : 0 ≤ sin (√κ * r) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    exact pow_le_pow_left₀ h0 (sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) h1
      (mul_le_mul_of_nonneg_left hrr' hsq.le)) 2
  have hr : ∀ r, 0 ≤ r → r < circumradius A →
      2 * (n + 1) * sin (√κ * r) ^ 2 ≤ n * κ * diam A ^ 2 := by
    intro r hr0 hrR
    obtain ⟨A', hA'A, hA'f, hrA'⟩ := exists_finite_lt_circumradius hA.isBounded hrR
    have hne' : A'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp [circumradius, radiusAt] at hrA'
      linarith
    obtain ⟨c, hc⟩ := exists_isCircumcenter (X := M) hA'f.isBounded
    have hdiam' : diam A' ≤ diam A := diam_mono hA'A hA.isBounded
    have hR' : circumradius A' ≤ circumradius A := circumradius_mono hA'A hA.isBounded
    have hRc : radiusAt A' c < s := by
      rw [hc]
      exact lt_min ((circumradius_le_diam hA'f.isBounded hne').trans hdiam' |>.trans_lt hds')
        ((hR'.trans hR).trans_lt hRπ)
    have h := dekster_jung_pos_of_finite hκ hK hA'f hne' hc hRc (min_le_right _ _)
      (geodesicallyConvex_ball_of_lt_convexityRadius hs hsρ' c)
    rw [hc] at h
    have h1 := hmono r (circumradius A') hr0 hrA'.le (hR'.trans hR)
    have h2 : diam A' ^ 2 ≤ diam A ^ 2 := pow_le_pow_left₀ diam_nonneg hdiam' 2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hn hκ.le)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (n + 1))
    linarith
  have hlim : Tendsto (fun r : ℝ ↦ 2 * (n + 1) * sin (√κ * r) ^ 2) (𝓝[<] circumradius A)
      (𝓝 (2 * (n + 1) * sin (√κ * circumradius A) ^ 2)) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ 2 * (n + 1) * sin (√κ * r) ^ 2).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hR0] with r hr'
  exact hr r hr'.1.le hr'.2

end TopComb.Jung
