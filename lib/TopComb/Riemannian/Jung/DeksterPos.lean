module

public import TopComb.Riemannian.Jung.DeksterModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dekster's Jung theorem on Riemannian manifolds, positive curvature bound, chord form

Theorem 7.1 of arXiv:2309.16648 for sectional curvature `K ≤ κ` with `κ > 0`, in its chord form

`2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²`, that is `diam A ≥ (2/√κ) √((n+1)/(2n)) sin(√κ R(A))`,

for compact `A` with `diam A < ρ(M)` and `R(A) ≤ π/(2√κ)`. The printed form
`diam A ≥ (2/√κ) arcsin(√((n+1)/(2n)) sin(√κ R(A)))` (`TopComb.Jung.dekster_jung_pos_arcsin`) is
stronger; the proof of Lemma 7.3 of the paper only uses the chord form, which it derives from the
printed one with `sin x ≤ x`, as here. In dimension `0` every curvature bound holds, and
`TopComb.Jung.dekster_jung_nonpos` gives `R(A) = 0`.

## Main results

* `TopComb.Jung.dekster_jung_pos`: the chord form of Theorem 7.1 for `κ > 0`.
-/

@[expose] public section

open Bundle Set Metric Module Real
open scoped ContDiff Manifold ENNReal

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

/-- **Dekster's Jung theorem, `κ > 0`, chord form** (Theorem 7.1 of arXiv:2309.16648 for `κ > 0`,
weakened by `sin x ≤ x` as in the proof of Lemma 7.3). Let `M` be a compact Riemannian manifold of
dimension `n` with sectional curvatures `≤ κ`, `κ > 0`, and `A ⊆ M` compact with `diam A < ρ(M)`
and `R(A) ≤ π/(2√κ)`. Then `2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²`. -/
theorem dekster_jung_pos [CompactSpace M] {κ : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : IsCompact A) (hdiam : ENNReal.ofReal (diam A) < convexityRadius M)
    (hR : circumradius A ≤ π / (2 * √κ)) :
    2 * (finrank ℝ E + 1) * sin (√κ * circumradius A) ^ 2 ≤ finrank ℝ E * κ * diam A ^ 2 := by
  set R := circumradius A
  have hk : 0 < √κ := sqrt_pos.2 hκ
  have hR0 : 0 ≤ R := circumradius_nonneg A
  have hRπ : √κ * R ≤ π / 2 := by
    calc √κ * R ≤ √κ * (π / (2 * √κ)) := mul_le_mul_of_nonneg_left hR hk.le
      _ = π / 2 := by field_simp
  have hs0 : 0 ≤ sin (√κ * R) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hn0
  · -- dimension `0`: the bound `K ≤ 0` holds as well, so `R = 0`
    have : Subsingleton E := Module.finrank_zero_iff.1 hn0
    have hK0 : SectionalCurvatureLE I M 0 := fun x u v huv ↦
      (huv.ne_zero 0 (Subsingleton.elim (α := E) u 0)).elim
    have h := dekster_jung_nonpos hK0 hA hdiam
    rw [hn0, Nat.cast_zero, zero_mul] at h ⊢
    have hR' : R = 0 := le_antisymm (by nlinarith [sq_nonneg R]) hR0
    rw [hR', mul_zero, sin_zero]
    norm_num
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 1 ≤ n := by simp only [n]; exact_mod_cast hn0
  set α := √((n + 1) / (2 * n))
  have hα : α ^ 2 = (n + 1) / (2 * n) := sq_sqrt (by positivity)
  have hα1 : α ≤ 1 := by
    rw [sqrt_le_one, div_le_one (by positivity)]; linarith
  have hx0 : 0 ≤ α * sin (√κ * R) := mul_nonneg (sqrt_nonneg _) hs0
  have hx1 : α * sin (√κ * R) ≤ 1 := by nlinarith [sin_le_one (√κ * R)]
  -- `α sin(√κ R) = sin(arcsin(α sin(√κ R))) ≤ arcsin(α sin(√κ R)) ≤ √κ diam(A) / 2`
  have h := dekster_jung_pos_arcsin hκ hK hA hdiam hR
  rw [div_mul_eq_mul_div, div_le_iff₀ hk] at h
  have hy : α * sin (√κ * R) ≤ √κ * diam A / 2 := by
    calc α * sin (√κ * R) = sin (arcsin (α * sin (√κ * R))) := (sin_arcsin (by linarith) hx1).symm
      _ ≤ arcsin (α * sin (√κ * R)) := sin_le (arcsin_nonneg.2 hx0)
      _ ≤ √κ * diam A / 2 := by linarith
  have h2 := pow_le_pow_left₀ hx0 hy 2
  rw [mul_pow, hα, div_pow, mul_pow, sq_sqrt hκ.le] at h2
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  nlinarith

end TopComb.Jung
