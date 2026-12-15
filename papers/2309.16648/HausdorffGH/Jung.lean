module

public import HausdorffGH.Riemannian
public import TopComb.Riemannian.Jung.DeksterPos
public import TopComb.Riemannian.Jung.DeksterModel
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Jung's theorem on manifolds: Theorem 7.1, Definition 7.2, Lemmas 7.3 and 7.4, Theorem 4

Section 7 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), for a connected closed
Riemannian manifold `M` of dimension `n` whose sectional curvatures are at most `κ`
(`TopComb.SectionalCurvatureLE`).

**Theorem 7.1** (Dekster's extension of Jung's theorem): for compact `A ⊆ M` with
`diam A < ρ(M)` (and `diam A < 2π/(3√κ)` if `κ > 0`) a circumcenter exists, and
`diam A ≥ (2/√(-κ)) sinh⁻¹(√((n+1)/(2n)) sinh(√(-κ) R(A)))` for `κ < 0` (`theorem_7_1_neg`),
`diam A ≥ 2 R(A) √((n+1)/(2n))` for `κ = 0` (`theorem_7_1_zero`), and
`diam A ≥ (2/√κ) sin⁻¹(√((n+1)/(2n)) sin(√κ R(A)))` for `κ > 0` and `R(A) ∈ [0, π/(2√κ)]`
(`theorem_7_1_pos`). The bounds are `TopComb.Jung.dekster_jung_neg`,
`TopComb.Jung.dekster_jung_nonpos_sqrt` and `TopComb.Jung.dekster_jung_pos_arcsin`; the
circumcenter is `TopComb.exists_isCircumcenter`. The three statements hold for every `n`; for
`n = 0` the constant `√((n+1)/(2n))` is `0` in Lean and the bounds read `diam A ≥ 0`.

**Definition 7.2.** `α(n, κ) = √((n+1)/(2n))` for `κ ≤ 0`, and
`α(n, κ) = √((n+1)/(2n)) · sin(π/2 √(κ/(κ+1))) / (π/2 √(κ/(κ+1)))` for `κ > 0` (`jungAlpha`). The
scale `τ` is `ρ(M)` for `κ ≤ 0` and `min (ρ(M), π/(2√(κ+1)))` for `κ > 0` (`jungScale`). The
remarks after Definition 7.2 are `jungAlpha_le_one`, `sqrt_two_div_pi_le_jungAlpha`,
`antitone_jungAlpha` and `tendsto_jungAlpha_zero`.

**Lemma 7.3** (`lemma_7_3`) follows from Dekster's Jung theorem (Theorem 7.1,
`TopComb.Jung.dekster_jung_nonpos_sqrt` and `TopComb.Jung.dekster_jung_pos`), as printed: for
`κ > 0` through `sin x ≤ x` (already built into the chord form proved in the library) and the
monotonicity of `sin x / x`.

**Lemma 7.4** (`lemma_7_4`): `VR(X; r) ⊆ Č(X; r/(2α))` for `0 < r < τ` and `n ≥ 1`.

**Theorem 4** (`theorem_4`) follows the printed chain
`VR(M; ε) → VR(Y; δ + ε) → VR(X; a) ⊆ Č(X; a/(2α)) ⊆ VR(X; a/α) → VR(Y; r + a/α) ⊆ VR(M; r + a/α)`
with `a = r + δ + ε`. As for Theorem 1 (b), Hausmann's theorem is replaced by the Čech bypass
`HausdorffGH.map_vietorisRipsInclusion_ne_zero`. It is stated for `n ≥ 1` in real numbers, for
every real `τ' ≤ τ` (for instance `τ' = τ` when `ρ(M)` is finite).
-/

@[expose] public section

open Metric ENNReal AbstractSimplicialComplex CategoryTheory Limits AlgebraicTopology Module
  TopComb Real Filter Set
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)
open scoped ContDiff Manifold Topology
open Bundle

namespace HausdorffGH

/-! ### Definition 7.2 -/

/-- The argument `π/2 · √(κ/(κ+1))` of the sine in Definition 7.2. -/
noncomputable def jungAngle (κ : ℝ) : ℝ := π / 2 * √(κ / (κ + 1))

/-- **Definition 7.2 of arXiv:2309.16648**: the constant `α(n, κ)`. -/
noncomputable def jungAlpha (n : ℕ) (κ : ℝ) : ℝ :=
  if κ ≤ 0 then √((n + 1) / (2 * n))
  else √((n + 1) / (2 * n)) * (sin (jungAngle κ) / jungAngle κ)

/-- The scale `τ` of Lemmas 7.3, 7.4 and Theorem 4: `ρ(M)` if `κ ≤ 0`, and
`min (ρ(M), π/(2√(κ+1)))` if `κ > 0`. -/
noncomputable def jungScale (κ : ℝ) (ρ : ℝ≥0∞) : ℝ≥0∞ :=
  if κ ≤ 0 then ρ else min ρ (ENNReal.ofReal (π / (2 * √(κ + 1))))

lemma jungScale_le (κ : ℝ) (ρ : ℝ≥0∞) : jungScale κ ρ ≤ ρ := by
  unfold jungScale; split_ifs <;> simp

lemma jungAngle_pos {κ : ℝ} (hκ : 0 < κ) : 0 < jungAngle κ := by
  unfold jungAngle; have : 0 < κ / (κ + 1) := by positivity
  positivity

lemma jungAngle_le {κ : ℝ} (hκ : 0 < κ) : jungAngle κ ≤ π / 2 := by
  unfold jungAngle
  have h1 : √(κ / (κ + 1)) ≤ 1 := by
    rw [sqrt_le_one]; rw [div_le_one (by positivity)]; linarith
  nlinarith [pi_pos, sqrt_nonneg (κ / (κ + 1))]

/-- `x sin y ≤ y sin x` for `0 ≤ x ≤ y ≤ π`: `sin x / x` is antitone on `(0, π]`. -/
lemma mul_sin_le_mul_sin {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    x * sin y ≤ y * sin x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  have hy0 : 0 < y := hx'.trans_le hxy
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show y ∈ Icc 0 π from ⟨hy0.le, hy⟩)
    (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy)
    (show 0 ≤ x / y by positivity) (show 1 - x / y + x / y = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at h
  rw [div_mul_cancel₀ _ hy0.ne'] at h
  have := mul_le_mul_of_nonneg_left h hy0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hy0.ne'] at this
  linarith

lemma sqrt_ratio_le_one {n : ℕ} (hn : 1 ≤ n) : √(((n : ℝ) + 1) / (2 * n)) ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sqrt_le_one, div_le_one (by positivity)]; linarith

lemma sin_div_jungAngle_mem {κ : ℝ} (hκ : 0 < κ) :
    2 / π ≤ sin (jungAngle κ) / jungAngle κ ∧ sin (jungAngle κ) / jungAngle κ ≤ 1 := by
  have h0 := jungAngle_pos hκ
  constructor
  · rw [le_div_iff₀ h0]; exact mul_le_sin h0.le (jungAngle_le hκ)
  · rw [div_le_one h0]; exact sin_le h0.le

/-- Remark after Definition 7.2: `α(n, κ) ≤ 1` for `n ≥ 1`. -/
theorem jungAlpha_le_one {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) : jungAlpha n κ ≤ 1 := by
  unfold jungAlpha
  split_ifs with hκ
  · exact sqrt_ratio_le_one hn
  · obtain ⟨h1, h2⟩ := sin_div_jungAngle_mem (not_le.1 hκ)
    calc _ ≤ 1 * 1 := mul_le_mul (sqrt_ratio_le_one hn) h2
            (by linarith [div_pos two_pos pi_pos]) zero_le_one
      _ = 1 := one_mul 1

/-- Remark after Definition 7.2: `√2/π ≤ α(n, κ)` for `n ≥ 1`. -/
theorem sqrt_two_div_pi_le_jungAlpha {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) :
    √2 / π ≤ jungAlpha n κ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : 1 / √2 ≤ √(((n : ℝ) + 1) / (2 * n)) := by
    rw [one_div, ← sqrt_inv]
    exact sqrt_le_sqrt (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hs2 : 0 < √2 := by positivity
  have hkey : √2 / π = 1 / √2 * (2 / π) := by
    field_simp; rw [sq_sqrt zero_le_two]
  unfold jungAlpha
  split_ifs with hκ
  · refine le_trans ?_ hhalf
    rw [hkey]
    calc 1 / √2 * (2 / π) ≤ 1 / √2 * 1 := by
          gcongr; rw [div_le_one pi_pos]; linarith [two_le_pi]
      _ = 1 / √2 := mul_one _
  · obtain ⟨h1, -⟩ := sin_div_jungAngle_mem (not_le.1 hκ)
    rw [hkey]
    exact mul_le_mul hhalf h1 (by positivity) (sqrt_nonneg _)

lemma jungAlpha_pos {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) : 0 < jungAlpha n κ :=
  lt_of_lt_of_le (by positivity) (sqrt_two_div_pi_le_jungAlpha hn κ)

lemma jungAngle_mono {κ κ' : ℝ} (hκ : 0 < κ) (hκκ' : κ ≤ κ') : jungAngle κ ≤ jungAngle κ' := by
  unfold jungAngle
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Remark after Definition 7.2: `α(n, κ)` is antitone in `κ`. -/
theorem antitone_jungAlpha (n : ℕ) : Antitone (jungAlpha n) := by
  intro κ κ' hκκ'
  set c := √(((n : ℝ) + 1) / (2 * n))
  have hc : 0 ≤ c := sqrt_nonneg _
  by_cases h' : κ' ≤ 0
  · have h : κ ≤ 0 := hκκ'.trans h'
    simp only [jungAlpha, h, h', ↓reduceIte, le_refl]
  have hκ' := not_le.1 h'
  by_cases h : κ ≤ 0
  · obtain ⟨-, hs⟩ := sin_div_jungAngle_mem hκ'
    simp only [jungAlpha, h, h', ↓reduceIte, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left hs hc).trans_eq (mul_one c)
  have hκ := not_le.1 h
  simp only [jungAlpha, h, h', ↓reduceIte]
  have ha := jungAngle_pos hκ
  have ha' := jungAngle_pos hκ'
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [div_le_div_iff₀ ha' ha]
  have := mul_sin_le_mul_sin ha.le (jungAngle_mono hκ hκκ')
    ((jungAngle_le hκ').trans (by linarith [pi_pos]))
  linarith

/-- Remark after Definition 7.2: `α(n, κ) → √((n+1)/(2n))` as `κ → 0`, so `α(n, ·)` is
continuous at `0`. -/
theorem tendsto_jungAlpha_zero (n : ℕ) :
    Tendsto (jungAlpha n) (𝓝 0) (𝓝 (√(((n : ℝ) + 1) / (2 * n)))) := by
  set c := √(((n : ℝ) + 1) / (2 * n))
  rw [← nhdsLE_sup_nhdsGT, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    simp [jungAlpha, show κ ≤ 0 from hκ, c]
  · have hang : ContinuousAt jungAngle 0 := by
      unfold jungAngle
      exact continuousAt_const.mul
        ((continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)).sqrt)
    have h0 : jungAngle 0 = 0 := by simp [jungAngle]
    have hlim : Tendsto (fun κ ↦ c * sinc (jungAngle κ)) (𝓝 0) (𝓝 (c * sinc 0)) :=
      tendsto_const_nhds.mul ((continuous_sinc.tendsto _).comp
        (by have := hang.tendsto; rwa [h0] at this))
    rw [sinc_zero, mul_one] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ' : ¬ κ ≤ 0 := not_le.2 hκ
    simp only [jungAlpha, hκ', ↓reduceIte, c, sinc_of_ne_zero (jungAngle_pos hκ).ne']

/-! ### Theorem 7.1, Lemmas 7.3 and 7.4 -/

section Riemannian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- **Theorem 7.1 of arXiv:2309.16648, `κ < 0`** (Dekster). If `M` is connected with sectional
curvatures at most `κ < 0` and `A ⊆ M` is compact with `diam A < ρ(M)`, then `A` has a circumcenter
and `diam A ≥ (2/√(-κ)) sinh⁻¹(√((n+1)/(2n)) sinh(√(-κ) R(A)))`. -/
theorem theorem_7_1_neg [ConnectedSpace M] {κ : ℝ} (hκ : κ < 0) (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M) :
    (∃ c, IsCircumcenter A c) ∧
      2 / √(-κ) * arsinh (√((finrank ℝ E + 1) / (2 * finrank ℝ E)) *
        sinh (√(-κ) * circumradius A)) ≤ diam A :=
  ⟨exists_isCircumcenter hA.isBounded, Jung.dekster_jung_neg hκ hK hA hdiam⟩

/-- **Theorem 7.1 of arXiv:2309.16648, `κ = 0`** (Dekster). If `M` is connected with sectional
curvatures at most `0` and `A ⊆ M` is compact with `diam A < ρ(M)`, then `A` has a circumcenter
and `diam A ≥ 2 R(A) √((n+1)/(2n))`. -/
theorem theorem_7_1_zero [ConnectedSpace M] (hK : SectionalCurvatureLE I M 0) {A : Set M}
    (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M) :
    (∃ c, IsCircumcenter A c) ∧
      2 * circumradius A * √((finrank ℝ E + 1) / (2 * finrank ℝ E)) ≤ diam A := by
  refine ⟨exists_isCircumcenter hA.isBounded, ?_⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · simp [hn, diam_nonneg]
  exact Jung.dekster_jung_nonpos_sqrt hK hA hdiam hn

/-- **Theorem 7.1 of arXiv:2309.16648, `κ > 0`** (Dekster). If `M` is connected with sectional
curvatures at most `κ > 0` and `A ⊆ M` is compact with `diam A < min (ρ(M), 2π/(3√κ))` and
`R(A) ∈ [0, π/(2√κ)]`, then `A` has a circumcenter and
`diam A ≥ (2/√κ) sin⁻¹(√((n+1)/(2n)) sin(√κ R(A)))`. -/
theorem theorem_7_1_pos [ConnectedSpace M] {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {A : Set M} (hA : IsCompact A)
    (hdiam : ENNReal.ofReal (diam A) <
      min (convexityRadius M) (ENNReal.ofReal (2 * π / (3 * √κ))))
    (hR : circumradius A ≤ π / (2 * √κ)) :
    (∃ c, IsCircumcenter A c) ∧
      2 / √κ * arcsin (√((finrank ℝ E + 1) / (2 * finrank ℝ E)) *
        sin (√κ * circumradius A)) ≤ diam A :=
  ⟨exists_isCircumcenter hA.isBounded,
    Jung.dekster_jung_pos_arcsin hκ hK hA (hdiam.trans_le (min_le_left _ _)) hR⟩

/-- **Lemma 7.3 of arXiv:2309.16648.** If the sectional curvatures of `M` are at most `κ` and
`A ⊆ M` is compact with `diam A < τ`, then `A` has a circumcenter and
`diam A ≥ 2 α(n, κ) R(A)`. -/
theorem lemma_7_3 [Nonempty M] {κ : ℝ} (hK : SectionalCurvatureLE I M κ) {A : Set M}
    (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < jungScale κ (convexityRadius M)) :
    (∃ c, IsCircumcenter A c) ∧
      2 * jungAlpha (finrank ℝ E) κ * circumradius A ≤ diam A := by
  refine ⟨exists_isCircumcenter hA.isBounded, ?_⟩
  set n := finrank ℝ E
  have hR := circumradius_nonneg A
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [jungAlpha, hn, diam_nonneg]
  have hρ : ENNReal.ofReal (diam A) < convexityRadius M :=
    hdiam.trans_le (jungScale_le _ _)
  by_cases hκ : κ ≤ 0
  · have h := Jung.dekster_jung_nonpos_sqrt (hK.mono hκ) hA hρ hn
    simp only [jungAlpha, hκ, ↓reduceIte]
    linarith
  have hκ' := not_le.1 hκ
  have hτ : diam A < π / (2 * √(κ + 1)) := by
    simp only [jungScale, hκ, ↓reduceIte, lt_min_iff] at hdiam
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hdiam.2
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [circumradius, radiusAt]
  have hRd := circumradius_le_diam hA.isBounded hne
  have hsq : 0 < √κ := sqrt_pos.2 hκ'
  have hsq1 : √κ < √(κ + 1) := sqrt_lt_sqrt hκ'.le (by linarith)
  have hRπ : circumradius A ≤ π / (2 * √κ) := by
    refine (hRd.trans hτ.le).trans (div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_)
    linarith
  have hD := Jung.dekster_jung_pos hκ' hK hA hρ hRπ
  -- `sin(√κ R) ≥ (sin y₀ / y₀) √κ R` with `y₀ = π/2 √(κ/(κ+1))`
  set y₀ := jungAngle κ
  set x := √κ * circumradius A
  have hy₀ := jungAngle_pos hκ'
  have hxy : x ≤ y₀ := by
    have : y₀ = √κ * (π / (2 * √(κ + 1))) := by
      simp only [y₀, jungAngle]; rw [sqrt_div hκ'.le]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (hRd.trans hτ.le) hsq.le
  have hmono := mul_sin_le_mul_sin (by positivity) hxy ((jungAngle_le hκ').trans
    (by linarith [pi_pos]))
  set q := sin y₀ / y₀
  have hq : 0 ≤ q := (sin_div_jungAngle_mem hκ').1.trans' (by positivity)
  have hsx : q * x ≤ sin x := by
    simp only [q]; rw [div_mul_eq_mul_div, div_le_iff₀ hy₀]; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq2 : (q * x) ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ (by positivity) hsx 2
  -- `(2 α R)² ≤ diam²`
  have hα : jungAlpha n κ = √((n + 1) / (2 * n)) * q := by
    simp only [jungAlpha, hκ, ↓reduceIte, q, y₀]
  have hsquare : (2 * jungAlpha n κ * circumradius A) ^ 2 ≤ diam A ^ 2 := by
    rw [hα, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hx2 : x ^ 2 = κ * circumradius A ^ 2 := by
      simp only [x]; rw [mul_pow, sq_sqrt hκ'.le]
    rw [mul_pow, hx2] at hsq2
    rw [← sub_nonneg]
    have h1 : 2 * (n + 1) * (q ^ 2 * (κ * circumradius A ^ 2)) ≤ n * κ * diam A ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans hD
    have h2 : 2 ^ 2 * ((n + 1) / (2 * n) * q ^ 2) * circumradius A ^ 2 =
        (2 * (n + 1) * (q ^ 2 * (κ * circumradius A ^ 2))) / (n * κ) := by
      field_simp
    rw [h2, sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hα0 : 0 ≤ jungAlpha n κ := by rw [hα]; positivity
  exact (pow_le_pow_iff_left₀ (by positivity) diam_nonneg two_ne_zero).1 hsquare

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompactSpace M] in
/-- A finite nonempty set whose points are pairwise at distance `< r` has diameter `< r`. -/
lemma diam_lt_of_finite {S : Set M} (hS : S.Finite) (hne : S.Nonempty) {r : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < r) : diam S < r := by
  obtain ⟨p, hp, hmax⟩ := (hS.prod hS).isCompact.exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact (diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ hmax (mk_mem_prod hx hy)).trans_lt
    (h _ hp.1 _ hp.2)

/-- **Lemma 7.4 of arXiv:2309.16648.** If the sectional curvatures of `M` (of dimension `n ≥ 1`)
are at most `κ`, `X ⊆ M` and `0 < r < τ`, then `VR(X; r) ⊆ Č(X; r/(2α(n, κ)))`. -/
theorem lemma_7_4 [Nonempty M] {κ : ℝ} (hK : SectionalCurvatureLE I M κ)
    (hn : 1 ≤ finrank ℝ E) (X : Set M) {r : ℝ} (hr : 0 < r)
    (hrτ : ENNReal.ofReal r < jungScale κ (convexityRadius M)) :
    vietorisRipsComplex X r hr ≤
      cechComplex X (r / (2 * jungAlpha (finrank ℝ E) κ)) (by
        have := jungAlpha_pos hn κ; positivity) := by
  rintro σ ⟨hσ, hd⟩
  have hα := jungAlpha_pos hn κ
  set A : Set M := (↑) '' (σ : Set X)
  have hAf : A.Finite := (σ.finite_toSet.image _)
  have hdA : diam A < r := diam_lt_of_finite hAf (by
      obtain ⟨x, hx⟩ := hσ; exact ⟨x, x, hx, rfl⟩) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa [Subtype.dist_eq] using hd x hx y hy)
  obtain ⟨⟨c, hc⟩, h73⟩ := lemma_7_3 I hK hAf.isCompact
    (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hdA.le) hrτ)
  refine ⟨hσ, c, fun x hx ↦ ?_⟩
  have h1 : dist (x : M) c ≤ radiusAt A c := dist_le_radiusAt hAf.isBounded ⟨x, hx, rfl⟩ c
  rw [hc] at h1
  rw [dist_comm, lt_div_iff₀ (by positivity)]
  nlinarith

/-! ### Theorem 4 -/

variable [ConnectedSpace M]

include I in
/-- **The core of Theorem 4**, in real numbers. Let `0 < α ≤ 1`, `a = r + δ + ε` with
`VR(X; a) ⊆ Č(X; a/(2α))` (Lemma 7.4). If `2 d_GH(X, Y) < r`, `2 d_H(Y, M) < δ`, `ε > 0` and
`r + a/α < ρ(M)`, then the balls of radius `a/(2α)` around `X` cover `M`. -/
lemma forall_exists_dist_lt_of_jung (X Y : Set M) {α r δ ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hε : 0 < ε) (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r)
    (hδ : 2 * hausdorffEDist Y Set.univ < ENNReal.ofReal δ)
    (hVC : ∀ ha : 0 < r + (δ + ε), vietorisRipsComplex X (r + (δ + ε)) ha ≤
      cechComplex X ((r + (δ + ε)) / (2 * α)) (by positivity))
    (hρ : ENNReal.ofReal (r + (r + (δ + ε)) / α) < convexityRadius M) :
    ∀ z : M, ∃ x ∈ X, dist z x < (r + (δ + ε)) / (2 * α) := by
  classical
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hcon
  set n := finrank ℝ E
  set a := r + (δ + ε)
  have ha : 0 < a := by positivity
  set ν := a / α - a
  have haα : a ≤ a / α := le_div_self ha.le hα hα1
  have hν : 0 ≤ ν := sub_nonneg.2 haα
  -- Lemma 4.3: `f : VR(M; ε) → VR(Y; δ + ε)`, with `ν'' = 2r + ν`.
  obtain ⟨f, hf⟩ := lemma_4_3 Y hδ hε (ν := 2 * r + ν) (by positivity)
  -- Lemma 4.1 with `ε' = δ + ε` and `ν`.
  obtain ⟨h, g, hgh⟩ := lemma_4_1 (X := ↥X) (Y := ↥Y) hr (ε := δ + ε) (ν := ν)
    (by positivity) hν
  have e3 := hmap_eq_of_areContiguous n hf
  have e1 := hmap_eq_of_areContiguous n hgh
  -- The inclusion `VR(X; a) ⊆ VR(X; a + ν) = VR(X; a/α)` factors through `Č(X; a/(2α))`.
  set t := a / (2 * α)
  have ht : 0 < t := by positivity
  have h2t : 2 * t ≤ a + ν := by
    simp only [t, ν]; rw [add_sub_cancel]; rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) hα]; nlinarith
  have hfac : vietorisRipsInclusion (↥X) (r₁ := a) (r₂ := a + ν) ha (by positivity)
      (by linarith) =
      (SimplicialMap.inclusion ((cechComplex_le_vietorisRipsComplex X t ht).trans
        (vietorisRipsComplex_mono (↥X) _ (by positivity) h2t))).comp
        (SimplicialMap.inclusion (hVC ha)) :=
    DFunLike.coe_injective (funext fun _ ↦ by simp [vietorisRipsInclusion])
  have hle : ENNReal.ofReal t < convexityRadius M := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hρ
    have : t ≤ a / α := by
      simp only [t]; rw [div_le_div_iff_of_pos_left ha (by positivity) hα]; linarith
    linarith
  have hCX := isZero_Hz2_cechComplex I X ht hle (z := z) (fun x hx ↦ hz x hx)
  have hzeroX : hmap n (vietorisRipsInclusion (↥X) (r₁ := a) (r₂ := a + ν) ha (by positivity)
      (by linarith)) = 0 := by
    rw [hfac, hmap_comp, hCX.eq_of_tgt (hmap n _) 0, zero_comp]
  -- The inclusion `VR(Y; δ + ε) ⊆ VR(Y; δ + ε + 2r + ν)` is zero on `Hₙ`.
  have hsplit : vietorisRipsInclusion (↥Y) (r₁ := δ + ε) (r₂ := δ + ε + (2 * r + ν))
      (by positivity) (by positivity) (by linarith) =
      (vietorisRipsInclusion (↥Y) (r₁ := 2 * r + (δ + ε) + ν)
        (r₂ := δ + ε + (2 * r + ν)) (by positivity) (by positivity) (by linarith)).comp
      (vietorisRipsInclusion (↥Y) (r₁ := δ + ε) (r₂ := 2 * r + (δ + ε) + ν)
        (by positivity) (by positivity) (by linarith)) :=
    DFunLike.coe_injective (funext fun _ ↦ by simp [vietorisRipsInclusion])
  have hzeroY : hmap n (vietorisRipsInclusion (↥Y) (r₁ := δ + ε)
      (r₂ := δ + ε + (2 * r + ν)) (by positivity) (by positivity) (by linarith)) = 0 := by
    rw [hsplit, hmap_comp, ← e1, hmap_comp, hmap_comp, hzeroX]
    simp only [comp_zero, zero_comp]
  -- Hence `VR(M; ε) ⊆ VR(M; r + a/α)` is zero on `Hₙ`, contradicting the Čech bypass.
  rw [hmap_comp, hmap_comp, hzeroY] at e3
  simp only [comp_zero, zero_comp] at e3
  exact map_vietorisRipsInclusion_ne_zero I hε _ _
    ((ENNReal.ofReal_le_ofReal (by simp only [ν, a]; linarith)).trans_lt hρ) e3.symm

/-- **Theorem 4 of arXiv:2309.16648.** Let `M` be a connected closed Riemannian manifold of
dimension `n ≥ 1` whose sectional curvatures are at most `κ`, let `α = α(n, κ)`, and let `τ` be a
real number with `τ ≤ ρ(M)` if `κ ≤ 0` and `τ ≤ min (ρ(M), π/(2√(κ+1)))` if `κ > 0`. For nonempty
`X, Y ⊆ M`,
`d_GH(X, Y) ≥ min {α d_H(X, M) - d_H(Y, M), (α τ - 2 d_H(Y, M)) / (2α + 2)}`. -/
theorem theorem_4 {κ : ℝ} (hK : SectionalCurvatureLE I M κ) (hn : 1 ≤ finrank ℝ E)
    {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) {τ : ℝ}
    (hτ : ENNReal.ofReal τ ≤ jungScale κ (convexityRadius M)) :
    min (jungAlpha (finrank ℝ E) κ * hausdorffDist X Set.univ - hausdorffDist Y Set.univ)
        ((jungAlpha (finrank ℝ E) κ * τ - 2 * hausdorffDist Y Set.univ) /
          (2 * jungAlpha (finrank ℝ E) κ + 2)) ≤
      (correspondenceEGHDist X Y).toReal := by
  set α := jungAlpha (finrank ℝ E) κ
  have hα := jungAlpha_pos hn κ
  have hα1 := jungAlpha_le_one hn κ
  set D := hausdorffDist X Set.univ
  set d := hausdorffDist Y Set.univ
  set G := correspondenceEGHDist X Y
  set g := G.toReal
  have hg : G = ENNReal.ofReal g := (ofReal_toReal (correspondenceEGHDist_ne_top' hX hY)).symm
  have hg0 : 0 ≤ g := toReal_nonneg
  have hd : hausdorffEDist Y Set.univ = ENNReal.ofReal d :=
    (ofReal_toReal (hausdorffEDist_univ_ne_top' hY)).symm
  have hd0 : 0 ≤ d := hausdorffDist_nonneg
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  rw [lt_div_iff₀ (by positivity)] at h2
  set s₁ := α * D - d - g
  set s₂ := α * τ - 2 * d - g * (2 * α + 2)
  have hs₁ : 0 < s₁ := by simp only [s₁]; linarith
  have hs₂ : 0 < s₂ := by simp only [s₂]; linarith
  set η := min s₁ s₂ / 8
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ s₁ / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hη₂ : η ≤ s₂ / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set r := 2 * g + η
  set a := r + (2 * d + η + η)
  have ha : 0 < a := by positivity
  have hkey : α * r + a < α * τ := by
    simp only [a, r]; nlinarith
  have hrτ : r + a / α < τ := by
    rw [← sub_pos] at hkey ⊢
    have : τ - (r + a / α) = (α * τ - (α * r + a)) / α := by
      rw [eq_div_iff hα.ne', sub_mul, add_mul, div_mul_cancel₀ _ hα.ne']; ring
    rw [this]; positivity
  have hτpos : 0 < τ := by
    have : 0 < r + a / α := by positivity
    linarith
  have haα : a ≤ a / α := le_div_self ha.le hα hα1
  have hτρ : ENNReal.ofReal τ ≤ convexityRadius M := hτ.trans (jungScale_le _ _)
  have hcover := forall_exists_dist_lt_of_jung I X Y (r := r) (δ := 2 * d + η) (ε := η) hα hα1
    hη
    (show 2 * G < _ by
      rw [hg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    (show 2 * hausdorffEDist Y Set.univ < _ by
      rw [hd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    (fun ha' ↦ lemma_7_4 I hK hn X ha' (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hτpos).2 (by linarith)) hτ))
    (((ENNReal.ofReal_lt_ofReal_iff hτpos).2 hrτ).trans_le hτρ)
  have hDle : D ≤ a / (2 * α) := by
    refine hausdorffDist_le_of_mem_dist (by positivity)
      (fun x hx ↦ ⟨x, Set.mem_univ x, by simp; positivity⟩) (fun z _ ↦ ?_)
    obtain ⟨x, hx, hzx⟩ := hcover z
    exact ⟨x, hx, hzx.le⟩
  rw [le_div_iff₀ (by positivity)] at hDle
  simp only [a, r, s₁] at hDle hη₁
  nlinarith

end Riemannian

end HausdorffGH
