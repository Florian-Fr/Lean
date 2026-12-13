module

public import TopComb.Riemannian.Jung.Hinge
public import TopComb.Riemannian.Jung.FirstVariation
public import TopComb.Riemannian.Jung.Rauch
public import TopComb.Riemannian.ConvexContractible
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Dekster's Jung theorem on Riemannian manifolds

Theorem 7.1 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), after B. V. Dekster,
for a compact Riemannian manifold `M` of dimension `n` and a compact set `A ⊆ M` with
`diam A < ρ(M)` (`TopComb.convexityRadius`).

The proof, for a finite set `A` with circumcenter `c` and circumradius `R`, and `R < s` with
`B(c, s)` geodesically convex:

1. `B(0, s) ⊆ T_c M` is a normal domain (`TopComb.Jung.isNormalDomain_ball_of_unique`): geodesic
   convexity gives unique minimizers and the curvature bound excludes conjugate points.
2. The minimizing initial vectors of the geodesics from `c` to the farthest points of `A` have `0`
   in their convex hull (`TopComb.Jung.zero_mem_convexHull_of_isCircumcenter`), so by Jung's lemma
   two of them, `u` and `v`, satisfy `n ⟪u, v⟫ ≤ -R²`.
3. The geodesic from `a = exp_c u` to `b = exp_c v` stays in `B(c, s)`, so the hinge comparison
   bounds `d(a, b)` from below by the model distance between `u` and `v`.

A compact `A` is approximated by its finite subsets (`TopComb.exists_finite_lt_circumradius`).

This file treats sectional curvature `K ≤ 0`, where the model is Euclidean and the hinge comparison
is `‖u - v‖ ≤ d(a, b)`.

## Main results

* `TopComb.Jung.isNormalDomain_ball_of_geodesicallyConvex`: a geodesically convex ball without
  conjugate points is a normal ball.
* `TopComb.Jung.dekster_jung_nonpos`: `2 (n + 1) R(A)² ≤ n diam(A)²` when `K ≤ 0`.
* `TopComb.Jung.dekster_jung_nonpos_sqrt`: the printed form `diam A ≥ 2 R(A) √((n + 1)/(2n))`.
-/

@[expose] public section

open Bundle Set Metric Filter Module
open scoped ContDiff Manifold Topology InnerProductSpace ENNReal

noncomputable section

namespace TopComb.Jung

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Convex balls are normal balls.** If the ball `B(c, s)` is geodesically convex and `d(exp_c)`
is injective on `B(0, s)`, then `B(0, s)` is a normal domain at `c`. -/
theorem isNormalDomain_ball_of_geodesicallyConvex {c : M} {s : ℝ} (hs : 0 < s)
    (hexp : expDomain I M c = univ) (hconv : GeodesicallyConvex (ball c s))
    (hinj : ∀ v : TangentSpace I c, ‖v‖ < s →
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v)) :
    IsNormalDomain I M c (ball 0 s) := by
  refine isNormalDomain_ball_of_unique hs hexp (fun v w hvw hv hw hvs ↦ ?_) hinj
  have hx : riemannianExp I M c v ∈ ball c s := by
    rw [mem_ball, dist_comm, ← hv]; exact hvs
  exact hconv.eq_of_riemannianExp_eq (mem_ball_self hs) hx rfl hv hvw.symm (by rw [hw, hvw])

/-- Under `K ≤ 0`, the circumradius `R` of a finite nonempty set `A` with circumcenter `c` satisfies
`2 (n + 1) R² ≤ n diam(A)²`, provided some geodesically convex ball `B(c, s)` has `R < s`. -/
theorem dekster_jung_nonpos_of_finite [CompactSpace M] (hK : SectionalCurvatureLE I M 0)
    {A : Set M} (hA : A.Finite) (hne : A.Nonempty) {c : M} (hc : IsCircumcenter A c) {s : ℝ}
    (hRs : radiusAt A c < s) (hconv : GeodesicallyConvex (ball c s)) :
    2 * (finrank ℝ E + 1) * radiusAt A c ^ 2 ≤ finrank ℝ E * diam A ^ 2 := by
  set R := radiusAt A c
  have hexp (x : M) : expDomain I M x = univ := expDomain_eq_univ_of_compactSpace x
  have hs : 0 < s := (radiusAt_nonneg A c).trans_lt hRs
  have hU : IsNormalDomain I M c (ball 0 s) :=
    isNormalDomain_ball_of_geodesicallyConvex hs (hexp c) hconv fun v _ ↦
      injective_mfderiv_riemannianExp hK (by rw [hexp c]; trivial) (by simp)
  have hflat : ∀ v ∈ ball (0 : TangentSpace I c) s, ∀ z,
      ‖z‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v z‖ := fun v _ z ↦
    norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos (by rw [hexp c]; trivial)
      (fun _ _ u w huw ↦ hK _ u w huw) z
  have himage : riemannianExp I M c '' ball 0 s = ball c s :=
    hU.image_riemannianExp_ball_eq_ball subset_rfl
  have h0 := zero_mem_convexHull_of_isCircumcenter hA hne hc (hexp c)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_finrank_mul_inner_le_of_zero_mem_convexHull
    (fun v (hv : v ∈ {v : TangentSpace I c | riemannianExp I M c v ∈ A ∧
      dist (riemannianExp I M c v) c = radiusAt A c ∧ ‖v‖ = radiusAt A c}) ↦ hv.2.2) h0
  have hfin : finrank ℝ (TangentSpace I c) = finrank ℝ E := rfl
  rw [hfin] at huv
  have hkey := two_mul_finrank_succ_mul_sq_le_of_inner_le hu.2.2 hv.2.2 huv
  -- the hinge comparison: `‖u - v‖ ≤ d(a, b)`
  set a := riemannianExp I M c u
  set b := riemannianExp I M c v
  have hball (w : TangentSpace I c) (hw : ‖w‖ = R) : w ∈ ball (0 : TangentSpace I c) s := by
    rw [mem_ball, dist_zero_right, hw]; exact hRs
  have haB : a ∈ ball c s := by rw [mem_ball, hu.2.1]; exact hRs
  have hbB : b ∈ ball c s := by rw [mem_ball, hv.2.1]; exact hRs
  obtain ⟨w, hwb, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp a) b
  have hseg := isMetricSegment_riemannianExp_smul (I := I) (p := a) (v := w) (by rw [hwb, hwn])
  rw [hwb] at hseg
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M a (t • w) ∈ riemannianExp I M c '' ball 0 s := fun t ht ↦ by
    rw [himage]; exact hconv.mem haB hbB hseg ⟨t, ht⟩
  have hhinge := norm_sub_le_of_hinge_id hU hflat (hexp a) w hσ (hball u hu.2.2) rfl
    (hball v hv.2.2) hwb.symm
  have hab : dist a b ≤ diam A := dist_le_diam_of_mem hA.isBounded hu.1 hv.1
  rw [norm_sub_rev, hwn] at hhinge
  have h1 : ‖u - v‖ ^ 2 ≤ diam A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hhinge.trans hab) 2
  have h2 : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  nlinarith

/-- **Dekster's Jung theorem, `K ≤ 0`** (Theorem 7.1 of arXiv:2309.16648, the case `κ ≤ 0` read
with the Euclidean model). Let `M` be a compact Riemannian manifold of dimension `n` with sectional
curvatures `≤ 0`, and `A ⊆ M` compact with `diam A < ρ(M)`. Then
`2 (n + 1) R(A)² ≤ n diam(A)²`. -/
theorem dekster_jung_nonpos [CompactSpace M] (hK : SectionalCurvatureLE I M 0) {A : Set M}
    (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M) :
    2 * (finrank ℝ E + 1) * circumradius A ^ 2 ≤ finrank ℝ E * diam A ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases (circumradius_nonneg A).eq_or_lt with hR | hR
  · rw [← hR]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp [circumradius, radiusAt] at hR
  have : Nonempty M := hne.to_subtype.map Subtype.val
  obtain ⟨s, -, hds, hsρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hdiam
  have hds' : diam A < s := (ENNReal.ofReal_lt_ofReal_iff'.1 hds).1
  have hs : 0 < s := diam_nonneg.trans_lt hds'
  -- every `0 ≤ r < R(A)` satisfies `2 (n + 1) r² ≤ n diam(A)²`
  have hr : ∀ r, 0 ≤ r → r < circumradius A → 2 * (n + 1) * r ^ 2 ≤ n * diam A ^ 2 := by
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
    have hRc : radiusAt A' c ≤ diam A := by
      rw [hc]; exact (circumradius_le_diam hA'f.isBounded hne').trans hdiam'
    have h := dekster_jung_nonpos_of_finite hK hA'f hne' hc (hRc.trans_lt hds')
      (geodesicallyConvex_ball_of_lt_convexityRadius hs hsρ c)
    rw [hc] at h
    have h1 : r ^ 2 ≤ circumradius A' ^ 2 := pow_le_pow_left₀ hr0 hrA'.le 2
    have h2 : diam A' ^ 2 ≤ diam A ^ 2 := pow_le_pow_left₀ diam_nonneg hdiam' 2
    nlinarith
  have hlim : Tendsto (fun r : ℝ ↦ 2 * (n + 1) * r ^ 2) (𝓝[<] circumradius A)
      (𝓝 (2 * (n + 1) * circumradius A ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr'
  exact hr r hr'.1.le hr'.2

/-- **Dekster's Jung theorem, `K ≤ 0`**, in the printed form `diam A ≥ 2 R(A) √((n + 1)/(2n))`
(for `n ≥ 1`). -/
theorem dekster_jung_nonpos_sqrt [CompactSpace M] (hK : SectionalCurvatureLE I M 0) {A : Set M}
    (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M)
    (hn : 0 < finrank ℝ E) :
    2 * circumradius A * √((finrank ℝ E + 1) / (2 * finrank ℝ E)) ≤ diam A := by
  have h := dekster_jung_nonpos hK hA hdiam
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn' : 0 < n := Nat.cast_pos.2 hn
  have hR := circumradius_nonneg A
  rw [← Real.sqrt_sq diam_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * circumradius A),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end TopComb.Jung
