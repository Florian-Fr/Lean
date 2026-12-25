module

public import TopComb.HobbyRice.Measure
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

/-!
# Smooth phases with compact support that annihilate finitely many integrable functions

For integrable complex functions `f₁, …, fₙ` on the unit interval there is a real function `g`,
smooth with compact support in `(0, 1)`, such that `∫ fⱼ e^{ig} = 0` for all `j`
(`lazarev_lieb_compact_support`). The general form `exists_smooth_phase` concerns integrable
functions on any measure space `X`, a measurable `q : X → ℝ` with level sets of measure zero and an
open `U ⊆ ℝ` with `q x ∈ U` almost everywhere: the phase is `g ∘ q` with `g` smooth and compactly
supported in `U`. The cases `X = ℝᴺ`, `q x = x₁` and a successive choice of phases give
`exists_smooth_phase_euclidean` and `exists_smooth_phases_orthogonal`.

The proof uses a different reduction than the one of Lazarev and Lieb. Let `T w = ∫ w f` for bounded
measurable `w`, and let `T w₁, …, T wᵣ` be a basis of the range of `T`. The Hobby–Rice theorem gives
a measurable set `A` with `∫_A wᵢ f = ∫_{Aᶜ} wᵢ f = T wᵢ / 2`, and a sign `s` that annihilates `f`
on `A` and on `Aᶜ`. The multiplier `s (1_A + i 1_{Aᶜ})` annihilates `f`, and its phase can be moved
in all directions of the range. This survives the approximation by smooth functions, by Brouwer's
fixed point theorem.

Reference: O. Lazarev and E. H. Lieb, *A smooth, complex generalization of the Hobby–Rice theorem*,
Indiana Univ. Math. J. 62 (2013), 1133–1141, arXiv:1205.5059.
-/

noncomputable section

open Set MeasureTheory Function
open scoped BigOperators ContDiff

namespace TopComb

namespace SmoothPhase

/-- Stability of a zero: if `t` is linearly independent, then two continuous maps into the span of
`t` that are close to `(α, β) ↦ (∑ αᵢ tᵢ, ∑ βᵢ tᵢ)` near the origin have a common zero. The
parameters `ρ`, `ε` depend only on `t` and on the constant `K` of the quadratic term. -/
theorem exists_common_zero_of_close {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {t : ι → E} (ht : LinearIndependent ℝ t) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < ε ∧ ∀ Ψ₁ Ψ₂ : (ι → ℝ) × (ι → ℝ) → E,
      Continuous Ψ₁ → Continuous Ψ₂ →
      (∀ u, Ψ₁ u ∈ Submodule.span ℝ (range t)) → (∀ u, Ψ₂ u ∈ Submodule.span ℝ (range t)) →
      (∀ u, ‖u‖ ≤ ρ → ‖Ψ₁ u - ∑ i, u.1 i • t i‖ ≤ K * ρ ^ 2 + ε) →
      (∀ u, ‖u‖ ≤ ρ → ‖Ψ₂ u - ∑ i, u.2 i • t i‖ ≤ K * ρ ^ 2 + ε) →
      ∃ u, Ψ₁ u = 0 ∧ Ψ₂ u = 0 := by
  classical
  let e : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ t
  have he : ∀ a, e a = ∑ i, a i • t i := fun a => Fintype.linearCombination_apply ℝ t a
  have hinj : LinearMap.ker e = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact ht.fintypeLinearCombination_injective
  obtain ⟨Λ₀, hΛ₀⟩ := e.exists_leftInverse_of_injective hinj
  let Λ : E →L[ℝ] (ι → ℝ) := Λ₀.toContinuousLinearMap
  have hΛ : ∀ a, Λ (e a) = a := fun a => LinearMap.congr_fun hΛ₀ a
  have hΛz : ∀ x ∈ Submodule.span ℝ (range t), Λ x = 0 → x = 0 := by
    intro x hx h0
    rw [← Fintype.range_linearCombination ℝ] at hx
    obtain ⟨a, rfl⟩ := hx
    have : a = 0 := (hΛ a).symm.trans h0
    simp [this]
  let N : ℝ := ‖Λ‖ + 1
  have hN : 1 ≤ N := by simp [N]
  let ρ : ℝ := 1 / (2 * N * (K + 1))
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hρK : N * (K * ρ ^ 2) ≤ ρ / 2 := by
    have h2 : N * (K + 1) * ρ = 1 / 2 := by
      simp only [ρ]
      field_simp
    have : N * (K * ρ ^ 2) ≤ N * (K + 1) * ρ * ρ := by
      nlinarith [mul_pos (by linarith : 0 < N) (pow_pos hρ 2)]
    rw [h2] at this
    linarith
  refine ⟨ρ, ρ / (2 * N), hρ, hρ1, by positivity, ?_⟩
  intro Ψ₁ Ψ₂ hc₁ hc₂ hs₁ hs₂ hd₁ hd₂
  have key : ∀ (a : ι → ℝ) (y : E), ‖y - ∑ i, a i • t i‖ ≤ K * ρ ^ 2 + ρ / (2 * N) →
      ‖a - Λ y‖ ≤ ρ := by
    intro a y h
    have h1 : a - Λ y = Λ (e a - y) := by rw [map_sub, hΛ]
    rw [h1]
    calc ‖Λ (e a - y)‖ ≤ ‖Λ‖ * ‖e a - y‖ := Λ.le_opNorm _
      _ ≤ N * (K * ρ ^ 2 + ρ / (2 * N)) := by
          rw [norm_sub_rev, he]
          exact mul_le_mul (by simp [N]) h (norm_nonneg _) (by linarith)
      _ = N * (K * ρ ^ 2) + ρ / 2 := by field_simp
      _ ≤ ρ := by linarith
  let Φ : C(Metric.closedBall (0 : (ι → ℝ) × (ι → ℝ)) ρ,
      Metric.closedBall (0 : (ι → ℝ) × (ι → ℝ)) ρ) :=
    ⟨fun u => ⟨(u.1.1 - Λ (Ψ₁ u.1), u.1.2 - Λ (Ψ₂ u.1)), by
      have hu : ‖u.1‖ ≤ ρ := mem_closedBall_zero_iff.1 u.2
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (key _ _ (hd₁ _ hu)) (key _ _ (hd₂ _ hu))⟩, by fun_prop⟩
  obtain ⟨u, hu⟩ := TauCeti.brouwerFixedPoint_closedBall 0 hρ.le Φ
  have hu' : (u.1.1 - Λ (Ψ₁ u.1), u.1.2 - Λ (Ψ₂ u.1)) = u.1 := congrArg Subtype.val hu
  have h1 := congrArg Prod.fst hu'
  have h2 := congrArg Prod.snd hu'
  simp only [sub_eq_self] at h1 h2
  exact ⟨u.1, hΛz _ (hs₁ _) h1, hΛz _ (hs₂ _) h2⟩

/-- The Hobby–Rice theorem as the existence of a measurable sign, for a finite index type. -/
theorem exists_sign {κ : Type*} [Finite κ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    [NullSingletonClass ν] (G : κ → ℝ → ℝ) (hG : ∀ k, Integrable (G k) ν) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, h x = 1 ∨ h x = -1) ∧ ∀ k, ∫ x, G k x * h x ∂ν = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨g, hg, -, hz⟩ := hobby_rice_measure_line ν n (fun j => G (e.symm j)) fun j => hG _
  refine ⟨fun x => (-1 : ℝ) ^ g x,
    (measurable_of_countable (fun k : ℕ => (-1 : ℝ) ^ k)).comp hg.measurable,
    fun x => neg_one_pow_eq_or ℝ (g x), fun k => ?_⟩
  simpa using hz (e k)

theorem abs_sin_sub_le (z : ℝ) : |Real.sin z - z| ≤ 2 * z ^ 2 := by
  wlog hz : 0 ≤ z generalizing z
  · have := this (-z) (by linarith)
    rw [Real.sin_neg, neg_sq] at this
    rwa [← abs_neg, show -(Real.sin z - z) = -Real.sin z - -z by ring]
  rcases hz.eq_or_lt with rfl | hz
  · simp
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.sin_lt hz])]
  rcases le_or_gt z 1 with h1 | h1
  · have := Real.sin_gt_sub_cube hz
    nlinarith [pow_pos hz 2, pow_pos hz 3]
  · nlinarith [Real.neg_one_le_sin z]

theorem abs_one_sub_cos_le (z : ℝ) : |Real.cos z - 1| ≤ z ^ 2 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one z])]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := z), sq_nonneg z]

/-- Second order estimate for the sine at `x`, evaluated at a point `y` near `x + z`. -/
theorem abs_sin_remainder_le (x y z : ℝ) :
    |Real.sin y - Real.sin x - Real.cos x * z| ≤ |y - (x + z)| + 3 * z ^ 2 := by
  have h1 : |Real.sin y - Real.sin (x + z)| ≤ |y - (x + z)| := Real.abs_sin_sub_sin_le _ _
  have h2 : Real.sin y - Real.sin x - Real.cos x * z = (Real.sin y - Real.sin (x + z)) +
      Real.sin x * (Real.cos z - 1) + Real.cos x * (Real.sin z - z) := by
    rw [Real.sin_add]
    ring
  have h3 : |Real.sin x * (Real.cos z - 1)| ≤ z ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans
      (abs_one_sub_cos_le z)
  have h4 : |Real.cos x * (Real.sin z - z)| ≤ 2 * z ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans (abs_sin_sub_le z)
  rw [h2]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- Second order estimate for the negative of the cosine. -/
theorem abs_neg_cos_remainder_le (x y z : ℝ) :
    |-Real.cos y - -Real.cos x - Real.sin x * z| ≤ |y - (x + z)| + 3 * z ^ 2 := by
  have h := abs_sin_remainder_le (x - Real.pi / 2) (y - Real.pi / 2) z
  rw [Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two] at h
  rwa [show y - Real.pi / 2 - (x - Real.pi / 2 + z) = y - (x + z) by ring] at h

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem integrable_of_abs_le {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) :
    Integrable w ν :=
  Integrable.of_bound hw.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

/-- The first order expansion of `∫ F S(g)` at a bounded phase `g₀` in the directions `V k`, when
the phase and the directions are replaced by functions that are close in the mean. -/
theorem abs_integral_remainder_le {κ : Type*} [Fintype κ] {S S' : ℝ → ℝ} (hS : Continuous S)
    (hS' : Continuous S') (hS1 : ∀ x, |S x| ≤ 1) (hS1' : ∀ x, |S' x| ≤ 1)
    (hSS : ∀ x y z, |S y - S x - S' x * z| ≤ |y - (x + z)| + 3 * z ^ 2)
    {F : ℝ → ℝ} (hF : Measurable F) (hF1 : ∀ x, |F x| ≤ 1) {g₀ γ₀ : ℝ → ℝ} {V φ : κ → ℝ → ℝ}
    {B : ℝ} (hg₀ : Measurable g₀) (hg₀B : ∃ M, ∀ x, |g₀ x| ≤ M) (hV : ∀ k, Measurable (V k))
    (hVB : ∀ k x, |V k x| ≤ B) (hγ₀ : Measurable γ₀) (hφ : ∀ k, Measurable (φ k))
    (hγ₀i : Integrable γ₀ ν) (hφi : ∀ k, Integrable (φ k) ν) {ε : ℝ}
    (hγε : ∫ x, |g₀ x - γ₀ x| ∂ν ≤ ε) (hφε : ∀ k, ∫ x, |V k x - φ k x| ∂ν ≤ ε) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {c : κ → ℝ} (hc : ∀ k, |c k| ≤ ρ) :
    |(∫ x, F x * S (γ₀ x + ∑ k, c k * φ k x) ∂ν) - (∫ x, F x * S (g₀ x) ∂ν) -
        ∑ k, c k * ∫ x, F x * (S' (g₀ x) * V k x) ∂ν| ≤
      3 * (Fintype.card κ * B) ^ 2 * ν.real univ * ρ ^ 2 + ε * (1 + Fintype.card κ) := by
  obtain ⟨M, hM⟩ := hg₀B
  have hmul : ∀ {a b : ℝ} {C : ℝ}, |a| ≤ 1 → |b| ≤ C → |a * b| ≤ C := by
    intro a b C ha hb
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  have hg₀i : Integrable g₀ ν := integrable_of_abs_le hg₀ hM
  have hVi : ∀ k, Integrable (V k) ν := fun k => integrable_of_abs_le (hV k) (hVB k)
  have hm : Measurable fun x => γ₀ x + ∑ k, c k * φ k x :=
    hγ₀.add (Finset.measurable_fun_sum _ fun k _ => (hφ k).const_mul _)
  have i1 : Integrable (fun x => F x * S (γ₀ x + ∑ k, c k * φ k x)) ν :=
    integrable_of_abs_le (hF.mul (hS.measurable.comp hm)) fun x => hmul (hF1 x) (hS1 _)
  have i2 : Integrable (fun x => F x * S (g₀ x)) ν :=
    integrable_of_abs_le (hF.mul (hS.measurable.comp hg₀)) fun x => hmul (hF1 x) (hS1 _)
  have i3 : ∀ k, Integrable (fun x => c k * (F x * (S' (g₀ x) * V k x))) ν := fun k =>
    (integrable_of_abs_le (hF.mul ((hS'.measurable.comp hg₀).mul (hV k)))
      fun x => hmul (hF1 x) (hmul (hS1' _) (hVB k x))).const_mul _
  have e1 : (∫ x, F x * S (γ₀ x + ∑ k, c k * φ k x) ∂ν) - (∫ x, F x * S (g₀ x) ∂ν) -
      ∑ k, c k * ∫ x, F x * (S' (g₀ x) * V k x) ∂ν =
      ∫ x, F x * (S (γ₀ x + ∑ k, c k * φ k x) - S (g₀ x) - S' (g₀ x) * ∑ k, c k * V k x) ∂ν := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => i3 k, ← integral_sub i1 i2]
    refine (integral_sub (i1.sub i2) (integrable_finsetSum _ fun k _ => i3 k)).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [mul_sub, Finset.mul_sum, Pi.sub_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  have hpt : ∀ x, |F x * (S (γ₀ x + ∑ k, c k * φ k x) - S (g₀ x) -
      S' (g₀ x) * ∑ k, c k * V k x)| ≤ (|g₀ x - γ₀ x| + ∑ k, |V k x - φ k x|) +
        3 * (Fintype.card κ * B) ^ 2 * ρ ^ 2 := by
    intro x
    refine (hmul (hF1 x) (hSS _ _ _)).trans (add_le_add ?_ ?_)
    · have : γ₀ x + ∑ k, c k * φ k x - (g₀ x + ∑ k, c k * V k x) =
          -((g₀ x - γ₀ x) + ∑ k, c k * (V k x - φ k x)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [this, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      exact Finset.sum_le_sum fun k _ => hmul ((hc k).trans hρ1) le_rfl
    · have h1 : |∑ k, c k * V k x| ≤ Fintype.card κ * B * ρ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |c k * V k x| ≤ ∑ _k : κ, ρ * B := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hc k) (hVB k x) (abs_nonneg _) ((abs_nonneg _).trans (hc k))
          _ = Fintype.card κ * B * ρ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have h2 := sq_le_sq' (by linarith [neg_abs_le (∑ k, c k * V k x)])
        ((le_abs_self _).trans h1)
      calc 3 * (∑ k, c k * V k x) ^ 2 ≤ 3 * (Fintype.card κ * B * ρ) ^ 2 := by linarith
        _ = _ := by ring
  have j1 : Integrable (fun x => |g₀ x - γ₀ x|) ν := (hg₀i.sub hγ₀i).abs
  have j2 : ∀ k, Integrable (fun x => |V k x - φ k x|) ν := fun k => ((hVi k).sub (hφi k)).abs
  have j3 : Integrable (fun x => |g₀ x - γ₀ x| + ∑ k, |V k x - φ k x|) ν :=
    j1.add (integrable_finsetSum _ fun k _ => j2 k)
  calc |∫ x, F x * (S (γ₀ x + ∑ k, c k * φ k x) - S (g₀ x) - S' (g₀ x) * ∑ k, c k * V k x) ∂ν|
      ≤ ∫ x, ((|g₀ x - γ₀ x| + ∑ k, |V k x - φ k x|) +
        3 * (Fintype.card κ * B) ^ 2 * ρ ^ 2) ∂ν := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall hpt)
        exact j3.add (integrable_const _)
    _ = (∫ x, |g₀ x - γ₀ x| ∂ν) + (∑ k, ∫ x, |V k x - φ k x| ∂ν) +
        3 * (Fintype.card κ * B) ^ 2 * ν.real univ * ρ ^ 2 := by
        rw [integral_add j3 (integrable_const _),
          integral_add j1 (integrable_finsetSum _ fun k _ => j2 k),
          integral_finsetSum _ fun k _ => j2 k, integral_const, smul_eq_mul]
        ring
    _ ≤ ε + (∑ _k : κ, ε) + 3 * (Fintype.card κ * B) ^ 2 * ν.real univ * ρ ^ 2 := by
        gcongr with k
        exact hφε k
    _ = 3 * (Fintype.card κ * B) ^ 2 * ν.real univ * ρ ^ 2 + ε * (1 + Fintype.card κ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Annihilation by phases from a dense space.** Let `ν` be a finite measure on `ℝ` without atoms,
`F₁, …, Fₙ` measurable functions with `|Fⱼ| ≤ 1` and `D` a linear space of integrable functions that
approximates all bounded measurable functions in the mean. Then some `g ∈ D` satisfies
`∫ Fⱼ e^{ig} dν = 0` for all `j`. -/
theorem exists_phase_of_dense [NullSingletonClass ν] {n : ℕ} {F : Fin n → ℝ → ℝ}
    (hF : ∀ j, Measurable (F j)) (hF1 : ∀ j x, |F j x| ≤ 1) (D : Submodule ℝ (ℝ → ℝ))
    (hD : ∀ φ ∈ D, Measurable φ ∧ Integrable φ ν)
    (hdense : ∀ w : ℝ → ℝ, Measurable w → (∃ M, ∀ x, |w x| ≤ M) → ∀ ε > 0, ∃ φ ∈ D,
      ∫ x, |w x - φ x| ∂ν ≤ ε) :
    ∃ g ∈ D, ∀ j, ∫ x, F j x * Real.cos (g x) ∂ν = 0 ∧ ∫ x, F j x * Real.sin (g x) ∂ν = 0 := by
  classical
  have hmul : ∀ {a b : ℝ} {C : ℝ}, |a| ≤ 1 → |b| ≤ C → |a * b| ≤ C := by
    intro a b C ha hb
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  let T : (ℝ → ℝ) → Fin n → ℝ := fun w j => ∫ x, F j x * w x ∂ν
  let R : Set (Fin n → ℝ) := {y | ∃ w : ℝ → ℝ, Measurable w ∧ (∃ M, ∀ x, |w x| ≤ M) ∧ T w = y}
  obtain ⟨b, hbR, hbspan, hbli⟩ := exists_linearIndependent ℝ R
  have hbfin : Finite b := hbli.setFinite
  have := Fintype.ofFinite b
  choose w hwm hwB hwT using fun i : b => hbR i.2
  choose M hM using hwB
  have hTli : LinearIndependent ℝ fun i => T (w i) := by
    simp only [hwT]
    exact hbli
  have hTspan : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      T f ∈ Submodule.span ℝ (range fun i => T (w i)) := by
    intro f hf hfB
    simp only [hwT, Subtype.range_coe_subtype, ofPred_mem_eq]
    rw [hbspan]
    exact Submodule.subset_span ⟨f, hf, hfB, rfl⟩
  -- the two signs
  have hFw : ∀ k : Fin n × b, Integrable (fun x => F k.1 x * w k.2 x) ν := fun k =>
    integrable_of_abs_le ((hF _).mul (hwm _)) fun x => hmul (hF1 _ x) (hM _ x)
  obtain ⟨h, hhm, hh1, hhz⟩ := exists_sign ν _ hFw
  have hhalf : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ x, |(1 + σ * h x) / 2| ≤ 1 := by
    intro σ hσ x
    rcases hσ with rfl | rfl <;> rcases hh1 x with hx | hx <;> rw [hx] <;> norm_num
  have hhalfm : ∀ σ : ℝ, Measurable fun x => (1 + σ * h x) / 2 := fun σ =>
    ((hhm.const_mul σ).const_add 1).div_const 2
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b = 1 ∨ sg b = -1 := by
    intro b
    cases b <;> simp [sg]
  obtain ⟨s, hsm, hs1, hsz⟩ := exists_sign ν
    (fun (k : Fin n × Bool) x => F k.1 x * ((1 + sg k.2 * h x) / 2)) fun k =>
      integrable_of_abs_le ((hF _).mul (hhalfm _)) fun x => hmul (hF1 _ x) (hhalf _ (hsg _) x)
  let g₀ : ℝ → ℝ := fun x => (1 + h x) / 2 * ((1 - s x) * (Real.pi / 2)) +
    (1 - h x) / 2 * (s x * (Real.pi / 2))
  have hg₀m : Measurable g₀ := by fun_prop
  have hcos : ∀ x, Real.cos (g₀ x) = s x * ((1 + h x) / 2) := by
    intro x
    simp only [g₀]
    rcases hh1 x with h1 | h1 <;> rcases hs1 x with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hsin : ∀ x, Real.sin (g₀ x) = s x * ((1 - h x) / 2) := by
    intro x
    simp only [g₀]
    rcases hh1 x with h1 | h1 <;> rcases hs1 x with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hg₀B : ∃ M, ∀ x, |g₀ x| ≤ M := by
    refine ⟨Real.pi, fun x => ?_⟩
    simp only [g₀]
    rcases hh1 x with h1 | h1 <;> rcases hs1 x with h2 | h2 <;> rw [h1, h2] <;>
      rw [abs_le] <;> constructor <;> linarith [Real.pi_pos]
  -- the directions in which the phase is moved
  let B : ℝ := ∑ i, |M i|
  have hwB : ∀ i x, |w i x| ≤ B := fun i x => (hM i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  let V : b ⊕ b → ℝ → ℝ := Sum.elim (fun i x => s x * ((1 + h x) * w i x))
    (fun i x => s x * ((1 - h x) * w i x))
  have hVm : ∀ k, Measurable (V k) := by
    rintro (i | i)
    · exact hsm.mul ((hhm.const_add 1).mul (hwm i))
    · exact hsm.mul ((hhm.const_sub 1).mul (hwm i))
  have hVB : ∀ k x, |V k x| ≤ 2 * B := by
    rintro (i | i) x
    all_goals
      have h0 := hwB i x
      have h1 := (abs_nonneg _).trans h0
      simp only [V, Sum.elim_inl, Sum.elim_inr, abs_mul]
      rcases hh1 x with h2 | h2 <;> rcases hs1 x with h3 | h3 <;> rw [h2, h3] <;> norm_num <;>
        linarith
  have hTw : ∀ (i : b) (j : Fin n) (σ : ℝ),
      ∫ x, F j x * ((1 + σ * h x) * w i x) ∂ν = T (w i) j := by
    intro i j σ
    have e : ∀ x, F j x * ((1 + σ * h x) * w i x) = F j x * w i x + σ * (F j x * w i x * h x) :=
      fun x => by ring
    simp_rw [e]
    have i2 : Integrable (fun x => F j x * w i x * h x) ν :=
      integrable_of_abs_le (((hF j).mul (hwm i)).mul hhm) (M := B) fun x => by
        rw [mul_comm]
        exact hmul (by rcases hh1 x with h2 | h2 <;> rw [h2] <;> norm_num)
          (hmul (hF1 j x) (hwB i x))
    rw [integral_add (hFw (j, i)) (i2.const_mul σ), integral_const_mul, hhz (j, i), mul_zero,
      add_zero]
  have hs2 : ∀ x, s x * s x = 1 := fun x => by rcases hs1 x with h3 | h3 <;> rw [h3] <;> norm_num
  have hh2 : ∀ x, h x * h x = 1 := fun x => by rcases hh1 x with h3 | h3 <;> rw [h3] <;> norm_num
  have hcl : ∀ i j, ∫ x, F j x * (Real.cos (g₀ x) * V (.inl i) x) ∂ν = T (w i) j := by
    intro i j
    rw [← hTw i j 1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hcos, V, Sum.elim_inl]
    linear_combination (F j x * w i x * (1 + h x) ^ 2 / 2) * hs2 x + (F j x * w i x / 2) * hh2 x
  have hcr : ∀ i j, ∫ x, F j x * (Real.cos (g₀ x) * V (.inr i) x) ∂ν = 0 := by
    intro i j
    rw [← integral_zero ℝ ℝ (μ := ν)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hcos, V, Sum.elim_inr]
    linear_combination (F j x * w i x * (1 - h x ^ 2) / 2) * hs2 x - (F j x * w i x / 2) * hh2 x
  have hsl : ∀ i j, ∫ x, F j x * (Real.sin (g₀ x) * V (.inl i) x) ∂ν = 0 := by
    intro i j
    rw [← integral_zero ℝ ℝ (μ := ν)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hsin, V, Sum.elim_inl]
    linear_combination (F j x * w i x * (1 - h x ^ 2) / 2) * hs2 x - (F j x * w i x / 2) * hh2 x
  have hsr : ∀ i j, ∫ x, F j x * (Real.sin (g₀ x) * V (.inr i) x) ∂ν = T (w i) j := by
    intro i j
    rw [← hTw i j (-1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hsin, V, Sum.elim_inr]
    linear_combination (F j x * w i x * (1 - h x) ^ 2 / 2) * hs2 x + (F j x * w i x / 2) * hh2 x
  have hs0 : ∀ j, ∫ x, F j x * Real.sin (g₀ x) ∂ν = 0 := by
    intro j
    rw [← hsz (j, false)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hsin, sg, Bool.false_eq_true, ite_false]
    ring
  have hc0 : ∀ j, ∫ x, F j x * -Real.cos (g₀ x) ∂ν = 0 := by
    intro j
    rw [← neg_zero, ← hsz (j, true), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hcos, sg, ite_true]
    ring
  -- the approximation
  let K : ℝ := 3 * (Fintype.card (b ⊕ b) * (2 * B)) ^ 2 * ν.real univ
  obtain ⟨ρ, ε, hρ, hρ1, hε, hzero⟩ := exists_common_zero_of_close hTli (K := K) (by positivity)
  let ε' : ℝ := ε / (1 + Fintype.card (b ⊕ b))
  have hε' : 0 < ε' := by positivity
  have hεε' : ε' * (1 + Fintype.card (b ⊕ b)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨γ₀, hγD, hγε⟩ := hdense g₀ hg₀m hg₀B ε' hε'
  choose φ hφD hφε using fun k => hdense (V k) (hVm k) ⟨2 * B, hVB k⟩ ε' hε'
  let c : (b → ℝ) × (b → ℝ) → b ⊕ b → ℝ := fun u => Sum.elim u.1 u.2
  let G : (b → ℝ) × (b → ℝ) → ℝ → ℝ := fun u x => γ₀ x + ∑ k, c u k * φ k x
  have hGm : ∀ u, Measurable (G u) := fun u =>
    (hD _ hγD).1.add (Finset.measurable_fun_sum _ fun k _ => (hD _ (hφD k)).1.const_mul _)
  have hGc : ∀ x, Continuous fun u => G u x := by
    intro x
    refine continuous_const.add (continuous_finsetSum _ fun k _ => Continuous.mul ?_
      continuous_const)
    rcases k with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have hcρ : ∀ u, ‖u‖ ≤ ρ → ∀ k, |c u k| ≤ ρ := by
    rintro u hu (i | i)
    · exact ((norm_le_pi_norm u.1 i).trans (norm_fst_le u)).trans hu
    · exact ((norm_le_pi_norm u.2 i).trans (norm_snd_le u)).trans hu
  have hcont : ∀ S : ℝ → ℝ, Continuous S → (∀ x, |S x| ≤ 1) →
      Continuous fun u => T fun x => S (G u x) := by
    intro S hS hS1
    refine continuous_pi fun j => ?_
    refine continuous_of_dominated (bound := fun _ => 1)
      (fun u => ((hF j).mul (hS.measurable.comp (hGm u))).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall fun x => hmul (hF1 j x) (hS1 _)) (integrable_const _)
      (Filter.Eventually.of_forall fun x => continuous_const.mul (hS.comp (hGc x)))
  have hcos1 : ∀ x, |-Real.cos x| ≤ 1 := fun x => by
    rw [abs_neg]
    exact Real.abs_cos_le_one x
  have hd₁ : ∀ u, ‖u‖ ≤ ρ →
      ‖(T fun x => Real.sin (G u x)) - ∑ i, u.1 i • T (w i)‖ ≤ K * ρ ^ 2 + ε := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := abs_integral_remainder_le Real.continuous_sin Real.continuous_cos
      Real.abs_sin_le_one Real.abs_cos_le_one abs_sin_remainder_le (hF j) (hF1 j) hg₀m hg₀B hVm
      hVB (hD _ hγD).1 (fun k => (hD _ (hφD k)).1) (hD _ hγD).2 (fun k => (hD _ (hφD k)).2) hγε
      hφε hρ1 (hcρ u hu)
    rw [hs0, Fintype.sum_sum_type, hεε'] at this
    simp only [hcl, hcr, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at this
    rw [Real.norm_eq_abs, Pi.sub_apply, Finset.sum_apply]
    exact this
  have hd₂ : ∀ u, ‖u‖ ≤ ρ →
      ‖(T fun x => -Real.cos (G u x)) - ∑ i, u.2 i • T (w i)‖ ≤ K * ρ ^ 2 + ε := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := abs_integral_remainder_le (S := fun x => -Real.cos x) Real.continuous_cos.neg
      Real.continuous_sin hcos1 Real.abs_sin_le_one abs_neg_cos_remainder_le (hF j) (hF1 j) hg₀m
      hg₀B hVm hVB (hD _ hγD).1 (fun k => (hD _ (hφD k)).1) (hD _ hγD).2
      (fun k => (hD _ (hφD k)).2) hγε hφε hρ1 (hcρ u hu)
    rw [hc0, Fintype.sum_sum_type, hεε'] at this
    simp only [hsl, hsr, mul_zero, Finset.sum_const_zero, zero_add, sub_zero] at this
    rw [Real.norm_eq_abs, Pi.sub_apply, Finset.sum_apply]
    exact this
  obtain ⟨u, hu1, hu2⟩ := hzero (fun u => T fun x => Real.sin (G u x))
    (fun u => T fun x => -Real.cos (G u x)) (hcont _ Real.continuous_sin Real.abs_sin_le_one)
    (hcont _ Real.continuous_cos.neg hcos1)
    (fun u => hTspan _ (Real.measurable_sin.comp (hGm u)) ⟨1, fun x => Real.abs_sin_le_one _⟩)
    (fun u => hTspan _ (Real.measurable_cos.comp (hGm u)).neg ⟨1, fun x => hcos1 _⟩) hd₁ hd₂
  refine ⟨G u, ?_, fun j => ⟨?_, ?_⟩⟩
  · have : G u = γ₀ + ∑ k, c u k • φ k := by
      ext x
      simp [G]
    rw [this]
    exact D.add_mem hγD (D.sum_mem fun k _ => D.smul_mem _ (hφD k))
  · have := congrFun hu2 j
    simpa [T, integral_neg] using this
  · exact congrFun hu1 j

/-- The smooth real functions with compact support in `U`, as a linear space. -/
def smoothCompactlySupported (U : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    tsupport_add _ _ |>.trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' := fun c _ ha => ⟨contDiff_const.mul ha.1, ha.2.1.mul_left,
    (tsupport_mul_subset_right (f := fun _ => c)).trans ha.2.2⟩

theorem mem_smoothCompactlySupported {U : Set ℝ} {φ : ℝ → ℝ} :
    φ ∈ smoothCompactlySupported U ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U :=
  Iff.rfl

/-- Smooth functions with compact support in an open set `U` of full measure approximate bounded
measurable functions in the mean. -/
theorem exists_smooth_approx {U : Set ℝ} (hU : IsOpen U) (hνU : ν Uᶜ = 0) {w : ℝ → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ smoothCompactlySupported U, ∫ x, |w x - φ x| ∂ν ≤ ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hwi : Integrable w ν := integrable_of_abs_le hw hM
  obtain ⟨g, hgc, hgs, hg⟩ := (memLp_one_iff_integrable.2 hwi).exist_eLpNorm_sub_le
    ENNReal.one_ne_top le_rfl (half_pos hε)
  have hgi : Integrable g ν := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hg' : ∫ x, |w x - g x| ∂ν ≤ ε / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    rwa [ENNReal.toReal_ofReal (half_pos hε).le,
      eLpNorm_one_eq_lintegral_eNorm (hwi.sub hgi).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hwi.sub hgi).aestronglyMeasurable] at this
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hKU, hK, hKδ⟩ := hU.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top ν U)
    (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (isOpen_interior (s := K')).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKK')
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hsupp : tsupport (χ : ℝ → ℝ) ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'.isClosed
    by_contra h
    exact hx (hχ0 fun h' => h (interior_subset h'))
  have hχc : HasCompactSupport (χ : ℝ → ℝ) :=
    hK'.of_isClosed_subset (isClosed_tsupport _) hsupp
  refine ⟨fun x => χ x * g x, ⟨hχs.mul hgs, hχc.mul_right,
    (tsupport_mul_subset_left).trans (hsupp.trans hK'U)⟩, ?_⟩
  have hpt : ∀ᵐ x ∂ν, |w x - χ x * g x| ≤ |w x - g x| + (U \ K).indicator (fun _ => M) x := by
    have : ∀ᵐ x ∂ν, x ∈ U := mem_ae_iff.2 hνU
    filter_upwards [this] with x hxU
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (fun h : x ∈ U \ K => h.2 hx), show χ x = 1 from hχ1 hx]
      simp
    · rw [indicator_of_mem (show x ∈ U \ K from ⟨hxU, hx⟩)]
      obtain ⟨h0, h1⟩ := hχ x
      calc |w x - χ x * g x| = |χ x * (w x - g x) + (1 - χ x) * w x| := by ring_nf
        _ ≤ |χ x * (w x - g x)| + |(1 - χ x) * w x| := abs_add_le _ _
        _ ≤ |w x - g x| + M := by
            rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
            exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1)
              ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hM x))
  have hm : MeasurableSet (U \ K) := hU.measurableSet.diff hK.measurableSet
  have hwg : Integrable (fun x => |w x - g x|) ν := (hwi.sub hgi).abs
  have hi : Integrable ((U \ K).indicator fun _ => M) ν := (integrable_const M).indicator hm
  calc ∫ x, |w x - χ x * g x| ∂ν
      ≤ ∫ x, (|w x - g x| + (U \ K).indicator (fun _ => M) x) ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hwg.add hi) hpt
    _ = (∫ x, |w x - g x| ∂ν) + ν.real (U \ K) * M := by
        rw [integral_add hwg hi, integral_indicator_const _ hm, smul_eq_mul]
    _ ≤ ε / 2 + δ * M := by
        refine add_le_add hg' (mul_le_mul_of_nonneg_right ?_ hM0)
        exact ENNReal.toReal_le_of_le_ofReal hδ.le hKδ.le
    _ ≤ ε := by
        have : δ * (M + 1) = ε / 2 := by
          simp only [δ]
          field_simp
        nlinarith

/-- Finitely many integrable functions on a measure space `X` and a measurable `q : X → ℝ` have
densities `|Fⱼ| ≤ 1` with respect to one finite measure `ν` on the line: the integrals of
`fⱼ · (φ ∘ q)` are the integrals of `Fⱼ φ` with respect to `ν`. -/
theorem exists_pushforward_density {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    {q : X → ℝ} (hq : Measurable q) {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      (∀ s, MeasurableSet s → μ (q ⁻¹' s) = 0 → ν s = 0) ∧
      ∃ F : Fin n → ℝ → ℝ, (∀ j, Measurable (F j)) ∧ (∀ j x, |F j x| ≤ 1) ∧
        ∀ j (φ : ℝ → ℝ), Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
          ∫ x, f j x * φ (q x) ∂μ = ∫ t, F j t * φ t ∂ν := by
  let W : X → ℝ := fun x => ∑ j, |f j x|
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hWf : ∀ j x, |f j x| ≤ W x := fun j x =>
    Finset.single_le_sum (f := fun j => |f j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hW : Integrable W μ := integrable_finsetSum _ fun j _ => (hf j).abs
  let κ : Measure X := μ.withDensity fun x => ENNReal.ofReal (W x)
  have hκ : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal hW.2
  have hκμ : κ ≪ μ := withDensity_absolutelyContinuous _ _
  let θ : Fin n → X → ℝ := fun j x => f j x / W x
  have hθ1 : ∀ j x, |θ j x| ≤ 1 := fun j x => by
    rw [abs_div, abs_of_nonneg (hW0 x)]
    exact div_le_one_of_le₀ (hWf j x) (hW0 x)
  have hθm : ∀ j, AEStronglyMeasurable (θ j) κ := fun j =>
    ((hf j).aemeasurable.div hW.aemeasurable).aestronglyMeasurable.mono_ac hκμ
  have hθi : ∀ j, Integrable (θ j) κ := fun j =>
    Integrable.of_bound (hθm j) 1 (Filter.Eventually.of_forall (hθ1 j))
  have hκint : ∀ j (φ : ℝ → ℝ), ∫ x, f j x * φ (q x) ∂μ = ∫ x, θ j x * φ (q x) ∂κ := by
    intro j φ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hW.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hW0 x), smul_eq_mul, θ]
    rcases (hW0 x).eq_or_lt with h | h
    · have : f j x = 0 := abs_nonpos_iff.1 ((hWf j x).trans h.symm.le)
      simp [this]
    · field_simp
  have hmap0 : ∀ s, MeasurableSet s → μ (q ⁻¹' s) = 0 → (κ.map q) s = 0 := by
    intro s hs h0
    rw [Measure.map_apply hq hs]
    exact hκμ h0
  have hmapi : ∀ G : ℝ → ℝ, Measurable G → ∫ t, G t ∂(κ.map q) = ∫ x, G (q x) ∂κ := fun G hG =>
    integral_map hq.aemeasurable hG.aestronglyMeasurable
  have hfin : IsFiniteMeasure (κ.map q) := inferInstance
  have hφi : ∀ j (φ : ℝ → ℝ), Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Integrable (θ j * fun x => φ (q x)) κ := by
    intro j φ hφ ⟨M, hM⟩
    refine Integrable.of_bound ((hθm j).mul (hφ.comp hq).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hθ1 j x)).trans (hM _)
  have hm' : Real.measurableSpace.comap q ≤ mX := hq.comap_le
  choose h hhm hh using fun j => (stronglyMeasurable_condExp (μ := κ)
    (m := Real.measurableSpace.comap q) (f := θ j)).exists_eq_measurable_comp
  refine ⟨κ.map q, hfin, hmap0, fun j t => max (-1) (min 1 (h j t)), fun j =>
    measurable_const.max (measurable_const.min (hhm j).measurable), fun j t => ?_, ?_⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro j φ hφ hφB
    have hφm : StronglyMeasurable[Real.measurableSpace.comap q] fun x => φ (q x) :=
      (hφ.comp (comap_measurable q)).stronglyMeasurable
    have hae : ∀ᵐ x ∂κ, |(κ[θ j|Real.measurableSpace.comap q]) x| ≤ 1 :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (R := (1 : ℝ)) (Filter.Eventually.of_forall fun x => hθ1 j x)
    refine (hκint j φ).trans (Eq.trans ?_ (hmapi (fun t => max (-1) (min 1 (h j t)) * φ t)
      ((measurable_const.max (measurable_const.min (hhm j).measurable)).mul hφ)).symm)
    calc ∫ x, θ j x * φ (q x) ∂κ
        = ∫ x, (κ[θ j * fun x => φ (q x)|Real.measurableSpace.comap q]) x ∂κ :=
          (integral_condExp hm').symm
      _ = ∫ x, (κ[θ j|Real.measurableSpace.comap q]) x * φ (q x) ∂κ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hφm (hφi j φ hφ hφB) (hθi j))
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          have : (κ[θ j|Real.measurableSpace.comap q]) x = h j (q x) := congrFun (hh j) x
          rw [this] at hx ⊢
          rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

/-- The annihilation theorem for real functions, in terms of cosine and sine. -/
theorem exists_smooth_phase_real {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    {q : X → ℝ} (hq : Measurable q) (hq0 : ∀ t, μ (q ⁻¹' {t}) = 0) {U : Set ℝ} (hU : IsOpen U)
    (hqU : ∀ᵐ x ∂μ, q x ∈ U) {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    ∃ g ∈ smoothCompactlySupported U, ∀ j, ∫ x, f j x * Real.cos (g (q x)) ∂μ = 0 ∧
      ∫ x, f j x * Real.sin (g (q x)) ∂μ = 0 := by
  obtain ⟨ν, hν, hν0, F, hFm, hF1, hF⟩ := exists_pushforward_density μ hq hf
  have hna : NullSingletonClass ν := ⟨fun t => hν0 _ (measurableSet_singleton t) (hq0 t)⟩
  have hνU : ν Uᶜ = 0 := hν0 _ hU.measurableSet.compl hqU
  obtain ⟨g, hg, hz⟩ := exists_phase_of_dense hFm hF1 (smoothCompactlySupported U)
    (fun φ hφ => ⟨hφ.1.continuous.measurable,
      hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1⟩)
    fun w hw ⟨M, hM⟩ ε hε => exists_smooth_approx hU hνU hw hM hε
  have hgm := hg.1.continuous.measurable
  refine ⟨g, hg, fun j => ⟨?_, ?_⟩⟩
  · rw [hF j (fun t => Real.cos (g t)) (Real.measurable_cos.comp hgm)
      ⟨1, fun x => Real.abs_cos_le_one _⟩]
    exact (hz j).1
  · rw [hF j (fun t => Real.sin (g t)) (Real.measurable_sin.comp hgm)
      ⟨1, fun x => Real.abs_sin_le_one _⟩]
    exact (hz j).2

end SmoothPhase

open SmoothPhase

/-- **Smooth phases that annihilate finitely many integrable functions.** Let `f₁, …, fₙ` be
integrable complex functions on a measure space `X`, let `q : X → ℝ` be measurable with level sets
of measure zero, and let `U ⊆ ℝ` be open with `q x ∈ U` for almost all `x`. Then there is a real
function `g`, smooth and with compact support in `U`, such that `∫ fⱼ(x) e^{i g(q x)} dμ(x) = 0` for
all `j`. -/
theorem exists_smooth_phase {X : Type*} {mX : MeasurableSpace X} (μ : Measure X) {q : X → ℝ}
    (hq : Measurable q) (hq0 : ∀ t, μ (q ⁻¹' {t}) = 0) {U : Set ℝ} (hU : IsOpen U)
    (hqU : ∀ᵐ x ∂μ, q x ∈ U) {n : ℕ} {f : Fin n → X → ℂ} (hf : ∀ j, Integrable (f j) μ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ j, ∫ x, f j x * Complex.exp (g (q x) * Complex.I) ∂μ = 0 := by
  let f' : Fin n × Bool → X → ℝ := fun k x => if k.2 then (f k.1 x).re else (f k.1 x).im
  have hf' : ∀ k, Integrable (f' k) μ := by
    rintro ⟨j, b⟩
    cases b
    · exact (hf j).im
    · exact (hf j).re
  let e := Fintype.equivFin (Fin n × Bool)
  obtain ⟨g, hg, hz⟩ := exists_smooth_phase_real μ hq hq0 hU hqU fun k => hf' (e.symm k)
  have hz' : ∀ k, ∫ x, f' k x * Real.cos (g (q x)) ∂μ = 0 ∧
      ∫ x, f' k x * Real.sin (g (q x)) ∂μ = 0 := fun k => by simpa using hz (e k)
  have hgm := hg.1.continuous.measurable.comp hq
  have hi : ∀ k (S : ℝ → ℝ), Measurable S → (∀ x, |S x| ≤ 1) →
      Integrable (fun x => f' k x * S (g (q x))) μ := fun k S hS hS1 =>
    (hf' k).mul_bdd (c := 1) (hS.comp hgm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hS1 _)
  refine ⟨g, hg.1, hg.2.1, hg.2.2, fun j => ?_⟩
  have hrc := hi (j, true) _ Real.measurable_cos Real.abs_cos_le_one
  have hrs := hi (j, true) _ Real.measurable_sin Real.abs_sin_le_one
  have hic := hi (j, false) _ Real.measurable_cos Real.abs_cos_le_one
  have his := hi (j, false) _ Real.measurable_sin Real.abs_sin_le_one
  have hpt : ∀ x, f j x * Complex.exp (g (q x) * Complex.I) =
      ((f' (j, true) x * Real.cos (g (q x)) - f' (j, false) x * Real.sin (g (q x)) : ℝ) : ℂ) +
      ((f' (j, true) x * Real.sin (g (q x)) + f' (j, false) x * Real.cos (g (q x)) : ℝ) : ℂ) *
        Complex.I := by
    intro x
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [f']
  simp_rw [hpt]
  rw [integral_add (hrc.sub his).ofReal ((hrs.add hic).ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, integral_sub hrc his, integral_add hrs hic,
    (hz' _).1, (hz' _).1, (hz' _).2, (hz' _).2]
  simp

/-- **The smooth Hobby–Rice theorem of Lazarev and Lieb** (Theorem 1.1 of O. Lazarev and E. H. Lieb,
arXiv:1205.5059, for complex functions): for `f₁, …, fₙ ∈ L¹([0, 1])` there is a real
`g ∈ C_c^∞(0, 1)` with `∫₀¹ fⱼ(x) e^{i g(x)} dx = 0` for all `j`. -/
theorem lazarev_lieb_compact_support {n : ℕ} {f : Fin n → ℝ → ℂ}
    (hf : ∀ j, IntegrableOn (f j) (Icc 0 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 1 ∧
      ∀ j, ∫ x in (0 : ℝ)..1, f j x * Complex.exp (g x * Complex.I) = 0 := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_smooth_phase (volume.restrict (Ioo (0 : ℝ) 1))
    measurable_id (fun t => by simp) isOpen_Ioo (ae_restrict_mem measurableSet_Ioo)
    fun j => (hf j).mono_set Ioo_subset_Icc_self
  refine ⟨g, h1, h2, h3, fun j => ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact h4 j

/-- The hyperplanes `x₁ = t` of `ℝᴺ` have measure zero. -/
theorem volume_coordinate_preimage_singleton {N : ℕ} (i : Fin N) (t : ℝ) :
    volume ((fun x : EuclideanSpace ℝ (Fin N) => x i) ⁻¹' {t}) = 0 := by
  have h : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :=
    PiLp.volume_preserving_ofLp (Fin N)
  have : (fun x : EuclideanSpace ℝ (Fin N) => x i) ⁻¹' {t} =
      WithLp.ofLp ⁻¹' ((fun y : Fin N → ℝ => y i) ⁻¹' {t}) := rfl
  rw [this, h.measure_preimage
    ((measurable_pi_apply i) (measurableSet_singleton t)).nullMeasurableSet]
  exact Measure.pi_hyperplane (fun _ : Fin N => (volume : Measure ℝ)) i t

/-- Corollary 1.2 of O. Lazarev and E. H. Lieb, arXiv:1205.5059: for `f₁, …, fₙ ∈ L¹(ℝᴺ)`, `N ≥ 1`,
there is a real `g ∈ C_c^∞(ℝ)` with `∫ fⱼ(x) e^{i g(x₁)} dx = 0` for all `j`. -/
theorem exists_smooth_phase_euclidean {N n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin (N + 1)) → ℂ}
    (hf : ∀ j, Integrable (f j)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j, ∫ x, f j x * Complex.exp (g (x 0) * Complex.I) = 0 := by
  obtain ⟨g, h1, h2, -, h4⟩ := exists_smooth_phase volume
    (q := fun x : EuclideanSpace ℝ (Fin (N + 1)) => x 0) (by fun_prop)
    (volume_coordinate_preimage_singleton 0) isOpen_univ (by simp) hf
  exact ⟨g, h1, h2, h4⟩

/-- Orthogonalization by phases: square integrable functions `f₁, …, fₙ` on `X` become pairwise
orthogonal after multiplication with phases `e^{i gⱼ(q x)}`, `gⱼ ∈ C_c^∞(U)`. -/
theorem exists_smooth_phases_orthogonal {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    {q : X → ℝ} (hq : Measurable q) (hq0 : ∀ t, μ (q ⁻¹' {t}) = 0) {U : Set ℝ} (hU : IsOpen U)
    (hqU : ∀ᵐ x ∂μ, q x ∈ U) :
    ∀ (n : ℕ) (f : Fin n → X → ℂ), (∀ j, MemLp (f j) 2 μ) →
      ∃ g : Fin n → ℝ → ℝ,
        (∀ j, ContDiff ℝ ∞ (g j) ∧ HasCompactSupport (g j) ∧ tsupport (g j) ⊆ U) ∧
        Pairwise fun j k => ∫ x, starRingEnd ℂ (f j x * Complex.exp (g j (q x) * Complex.I)) *
          (f k x * Complex.exp (g k (q x) * Complex.I)) ∂μ = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ n ih =>
    intro f hf
    obtain ⟨g, hg, hgo⟩ := ih (fun j => f j.succ) fun j => hf _
    have hphase : ∀ j, MemLp (fun x => f j.succ x * Complex.exp (g j (q x) * Complex.I)) 2 μ := by
      intro j
      refine (hf j.succ).of_le ((hf _).aestronglyMeasurable.mul ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · have := (hg j).1.continuous.measurable.comp hq
        exact (Complex.measurable_exp.comp
          ((Complex.measurable_ofReal.comp this).mul_const _)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨g₀, h1, h2, h3, h4⟩ := exists_smooth_phase μ hq hq0 hU hqU
      (f := fun j x => starRingEnd ℂ (f j.succ x * Complex.exp (g j (q x) * Complex.I)) * f 0 x)
      fun j => (hphase j).star.integrable_mul (hf 0)
    have h5 : ∀ j, ∫ x, starRingEnd ℂ (f j.succ x * Complex.exp (g j (q x) * Complex.I)) *
        (f 0 x * Complex.exp (g₀ (q x) * Complex.I)) ∂μ = 0 := fun j => by
      rw [← h4 j]
      simp only [mul_assoc]
    refine ⟨Fin.cons g₀ g, ?_, ?_⟩
    · exact Fin.cases ⟨h1, h2, h3⟩ hg
    · intro j k hjk
      induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => exact absurd rfl hjk
        | succ k =>
          have := congrArg (starRingEnd ℂ) (h5 k)
          rw [← integral_conj, map_zero] at this
          rw [← this]
          simp only [Fin.cons_zero, Fin.cons_succ, map_mul, Complex.conj_conj]
          congr 1
          ext x
          ring
      | succ j =>
        induction k using Fin.cases with
        | zero => simpa using h5 j
        | succ k => simpa using hgo fun h => hjk (congrArg Fin.succ h)

/-- Corollary 1.3 of O. Lazarev and E. H. Lieb, arXiv:1205.5059: for `f₁, …, fₙ ∈ L²(ℝᴺ)`, `N ≥ 1`,
there are real `g₁, …, gₙ ∈ C_c^∞(ℝ)` such that the functions `fⱼ(x) e^{i gⱼ(x₁)}` are pairwise
orthogonal. -/
theorem exists_smooth_phases_orthogonal_euclidean {N n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin (N + 1)) → ℂ} (hf : ∀ j, MemLp (f j) 2) :
    ∃ g : Fin n → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j) ∧ HasCompactSupport (g j)) ∧
      Pairwise fun j k => ∫ x, starRingEnd ℂ (f j x * Complex.exp (g j (x 0) * Complex.I)) *
        (f k x * Complex.exp (g k (x 0) * Complex.I)) = 0 := by
  obtain ⟨g, h1, h2⟩ := exists_smooth_phases_orthogonal volume
    (q := fun x : EuclideanSpace ℝ (Fin (N + 1)) => x 0) (by fun_prop)
    (volume_coordinate_preimage_singleton 0) isOpen_univ (by simp) n f hf
  exact ⟨g, fun j => ⟨(h1 j).1, (h1 j).2.1⟩, h2⟩

end TopComb
