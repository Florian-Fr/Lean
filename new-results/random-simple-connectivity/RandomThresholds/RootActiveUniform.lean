import RandomThresholds.RootActiveLimit

open Finset Filter Topology Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators
noncomputable section

namespace RandomThresholds.RootActiveUniform
open ActualWitnessPaths WitnessCounting WitnessTransport CanonicalWitnessTypes RootActiveLimit RootRelabel RootAggregate

/-- A vanishing probability parameter and a positive limiting scaled
    population force the integer population to diverge. -/
theorem population_tendsto {N : ℕ → ℕ} {q : ℕ → ℝ} {y : ℝ}
    (hy : 0<y) (hq0 : ∀ n, 0≤q n) (hq : Tendsto q atTop (𝓝 0))
    (hN : Tendsto (fun n => (N n:ℝ)*q n) atTop (𝓝 y)) :
    Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hlarge : ∀ᶠ n in atTop, y/2 < (N n:ℝ)*q n :=
    hN.eventually_const_lt (by linarith)
  have hsmall : ∀ᶠ n in atTop, q n < y/(2*(b+1)) :=
    hq.eventually_lt_const (by positivity)
  filter_upwards [hlarge,hsmall] with n hlarge hsmall
  by_contra hn
  have hNb : (N n:ℝ) ≤ b+1 := by exact_mod_cast (show N n≤b+1 by omega)
  have he := mul_le_mul_of_nonneg_right hNb (hq0 n)
  have hs := mul_lt_mul_of_pos_left hsmall (show (0:ℝ)<b+1 by positivity)
  have hh : (b+1:ℝ)*(y/(2*(b+1)))=y/2 := by field_simp
  rw [hh] at hs
  linarith

theorem limit_of_abs_error {f e : ℕ → ℝ} {y : ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |f n-y|≤e n) : Tendsto f atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  exact (h n).trans_lt hn

variable {K : Type*} [Fintype K] (typ : K → DiskType) (T : ∀ h, BalancedTemplate (typ h))

def activeFailure (k m A B D : ℕ) (p : unitInterval) (θ : ℝ) : ℝ :=
    (setBernoulli Set.univ p).real {ω : Set (Sym2 (FullPool (m+1) A B D)) |
      ((Finset.univ.filter fun r : Fin (m+2) => 0<rootCount typ (Tp typ T) (k:=k) r ω).card : ℝ) <
        θ*(m+2)}

def sizesGood (p : unitInterval) (e y : ℝ) (m A B D : ℕ) : Prop :=
  |(m:ℝ)*(p:ℝ)-y|≤e ∧ |(A:ℝ)*(p:ℝ)^2-y|≤e ∧ |(B:ℝ)*(p:ℝ)^2-y|≤e ∧ |(D:ℝ)*(p:ℝ)^3-y|≤e

/-- Uniform form of the active fraction theorem over all pool sizes in
    any shrinking window of the four correctly scaled means.  A bad-size
    subsequence would satisfy the deterministic sequence theorem, giving
    the contradiction.  No independence of these four pool sizes is
    assumed. -/
theorem active_fraction_uniform (hc : CanonicalTypes typ T) (k : ℕ)
    (p : ℕ → unitInterval) (e : ℕ → ℝ) (y δ : ℝ)
    (hy : 0<y) (hlam : 1<lambda typ y) (hδ : 0<δ)
    (hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m A B D : ℕ, sizesGood (p n) (e n) y m A B D →
      activeFailure typ T k m A B D (p n) (δ*(1-(lambda typ y)⁻¹)/16) ≤ δ := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ m A B D : ℕ, sizesGood (p n) (e n) y m A B D ∧
      δ < activeFailure typ T k m A B D (p n) (δ*(1-(lambda typ y)⁻¹)/16) := by
    rw [not_eventually] at hn
    push Not at hn
    exact hn
  obtain ⟨s,hs,hbad⟩ := extraction_of_frequently_atTop hf
  choose M A B D hgood hfail using hbad
  have hst : Tendsto s atTop atTop := hs.tendsto_atTop
  let q := fun n => p (s n)
  let en := fun n => e (s n)
  have hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 0) := hp.comp hst
  have hen : Tendsto en atTop (𝓝 0) := he.comp hst
  have hM := limit_of_abs_error hen (fun n => (hgood n).1)
  have hA := limit_of_abs_error hen (fun n => (hgood n).2.1)
  have hB := limit_of_abs_error hen (fun n => (hgood n).2.2.1)
  have hD := limit_of_abs_error hen (fun n => (hgood n).2.2.2)
  have hq2 : Tendsto (fun n => (q n:ℝ)^2) atTop (𝓝 0) := by simpa using hq.pow 2
  have hq3 : Tendsto (fun n => (q n:ℝ)^3) atTop (𝓝 0) := by simpa using hq.pow 3
  have hMt := population_tendsto hy (fun n => (q n).property.1) hq hM
  have hAt := population_tendsto hy (fun n => pow_nonneg (q n).property.1 2) hq2 hA
  have hBt := population_tendsto hy (fun n => pow_nonneg (q n).property.1 2) hq2 hB
  have hDt := population_tendsto hy (fun n => pow_nonneg (q n).property.1 3) hq3 hD
  have h := active_fraction_eventually typ T k M A B D q y hMt hAt hBt hDt hq hM hA hB hD hc hy.le hlam δ hδ
  obtain ⟨n,hn⟩ := h.exists
  exact (not_lt_of_ge hn) (hfail n)

end RandomThresholds.RootActiveUniform
