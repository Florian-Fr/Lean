module

public import MetricReconstruction.LatschevSpecialCase

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Uniform circumradius slack at hemisphere scales

Dekster's spherical Jung inequality and concavity of sine give a radius
comparison with a factor strictly less than one. The factor can be chosen
uniformly for all compact sets below a common hemisphere diameter bound.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace MetricReconstruction

private theorem div_mul_sin_le_sin {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b)
    (hb : 0 < b) (hbπ : b ≤ π) : (t / b) * sin b ≤ sin t := by
  have ha : 0 ≤ t / b := div_nonneg ht hb.le
  have ha' : t / b ≤ 1 := (div_le_one hb).mpr htb
  have h : (t / b) • sin b + (1 - t / b) • sin 0 ≤
      sin ((t / b) • b + (1 - t / b) • (0 : ℝ)) :=
    strictConcaveOn_sin_Icc.concaveOn.2
      ⟨hb.le, hbπ⟩ ⟨le_rfl, pi_pos.le⟩ ha (sub_nonneg.mpr ha') (by ring)
  simpa only [smul_eq_mul, sin_zero, mul_zero, add_zero, div_mul_cancel₀ _ hb.ne'] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Compact nonempty subsets of diameter below the convexity radius and bounded
by a hemisphere-scale diameter `d` have a uniform circumradius-to-diameter
factor strictly less than one. -/
theorem exists_uniform_circumradius_factor_of_le_hemisphereDiameter
    {κ d : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hd : 0 ≤ d) (hdκ : √κ * d ≤ π / 2) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ {A : Set M}, IsCompact A → A.Nonempty →
      ENNReal.ofReal (diam A) < convexityRadius M → diam A ≤ d →
      circumradius A ≤ q * diam A := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn0 | hn
  · have : Subsingleton E := Module.finrank_zero_iff.1 hn0
    have hK0 : SectionalCurvatureLE I M 0 := fun _ u _ huv ↦
      (huv.ne_zero 0 (Subsingleton.elim (α := E) u 0)).elim
    refine ⟨1 / 2, by constructor <;> norm_num, fun {A} hA _ hρ _ => ?_⟩
    have h := dekster_jung_nonpos hK0 hA hρ
    rw [hn0] at h
    push_cast at h
    nlinarith [circumradius_nonneg A, diam_nonneg (s := A), sq_nonneg (circumradius A)]
  let n : ℝ := Module.finrank ℝ E
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  let α := √((n + 1) / (2 * n))
  let B := √κ * d
  have hk : 0 < √κ := sqrt_pos.2 hκ
  have hB : 0 ≤ B := mul_nonneg hk.le hd
  have hαsq : α ^ 2 = (n + 1) / (2 * n) := sq_sqrt (by positivity)
  have hα : √2 / 2 < α := by
    apply (sq_lt_sq₀ (by positivity : 0 ≤ √2 / 2) (sqrt_nonneg _)).mp
    rw [hαsq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * n)).2
    linarith
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [sqrt_le_one, div_le_one (by positivity)]
    linarith
  have hc : √2 / 2 ≤ cos (B / 2) := by
    rw [← cos_pi_div_four]
    exact antitoneOn_cos ⟨by positivity, by linarith [show B ≤ π / 2 from hdκ, pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ (by dsimp [B]; linarith)
  have hcpos : 0 < cos (B / 2) := (by positivity : 0 < √2 / 2).trans_le hc
  let C := 2 * α * cos (B / 2)
  have hC : 1 < C := by
    calc
      (1 : ℝ) = 2 * (√2 / 2) * (√2 / 2) := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (√2 / 2) * cos (B / 2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ < C := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hα (by norm_num)) hcpos
  have hC0 := zero_lt_one.trans hC
  let q := 1 / C
  refine ⟨q, ⟨div_pos one_pos hC0, (div_lt_one hC0).2 hC⟩, fun {A} hA hne hρ hAd => ?_⟩
  have hR := circumradius_le_diam hA.isBounded hne
  have hD : 0 ≤ diam A := diam_nonneg
  by_cases hD0 : diam A = 0
  · simpa only [hD0, mul_zero] using hR
  let b := √κ * diam A
  let t := √κ * circumradius A
  have hb : 0 < b := mul_pos hk (lt_of_le_of_ne hD (Ne.symm hD0))
  have ht : 0 ≤ t := mul_nonneg hk.le (circumradius_nonneg A)
  have htb : t ≤ b := mul_le_mul_of_nonneg_left hR hk.le
  have hbB : b ≤ B := mul_le_mul_of_nonneg_left hAd hk.le
  have hbκ : b ≤ π / 2 := hbB.trans hdκ
  have hRκ : circumradius A ≤ π / (2 * √κ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * √κ)).2
    dsimp [t] at htb
    nlinarith [htb.trans hbκ]
  have hJ := dekster_jung_pos_arcsin hκ hK hA hρ hRκ
  change 2 / √κ * arcsin (α * sin t) ≤ diam A at hJ
  rw [div_mul_eq_mul_div, div_le_iff₀ hk] at hJ
  have hangle : arcsin (α * sin t) ≤ b / 2 := by dsimp [b]; linarith
  have hsin : α * sin t ≤ sin (b / 2) := by
    have hα0 : 0 ≤ α := sqrt_nonneg _
    have hnonneg := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [htb.trans hbκ, pi_pos])
    have hA' := mul_nonneg hα0 hnonneg
    have hB' : α * sin t ≤ 1 :=
      (mul_le_mul_of_nonneg_right hα1 hnonneg).trans (by simpa using sin_le_one t)
    apply (arcsin_le_iff_le_sin
      ⟨by linarith, hB'⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1
    exact hangle
  have hc' : cos (B / 2) ≤ cos (b / 2) :=
    antitoneOn_cos ⟨by positivity, by linarith [hbκ, pi_pos]⟩
      ⟨by positivity, by linarith [show B ≤ π / 2 from hdκ, pi_pos]⟩ (by linarith)
  have hcomp : C * sin t ≤ sin b := by
    calc
      C * sin t = 2 * cos (B / 2) * (α * sin t) := by dsimp [C]; ring
      _ ≤ 2 * cos (B / 2) * sin (b / 2) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ 2 * cos (b / 2) * sin (b / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by norm_num))
          (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
      _ = sin (2 * (b / 2)) := by rw [sin_two_mul]; ring
      _ = sin b := by ring_nf
  have hsin' : sin t ≤ q * sin b := by
    dsimp [q]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hC0, mul_comm]
    exact hcomp
  have hfrac : t / b ≤ q :=
    (mul_le_mul_iff_left₀ (sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos]))).1
      ((div_mul_sin_le_sin ht htb hb (by linarith [pi_pos])).trans hsin')
  apply (mul_le_mul_iff_left₀ hk).1
  calc
    circumradius A * √κ = t := mul_comm _ _
    _ ≤ q * b := (div_le_iff₀ hb).1 hfrac
    _ = q * diam A * √κ := by dsimp [b]; ring

end MetricReconstruction
