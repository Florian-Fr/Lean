module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# The measure of the set where a function with zero mean over a finite group is nonnegative

Let finitely many transformations `φ i`, `i ∈ ι`, of a measure space `X` preserve the measure `μ`,
and let `f : X → ℝ` satisfy `∑ i, f (φ i x) = 0`. For every `x` one of the numbers `f (φ i x)` is
nonnegative, so that `{f ≥ 0}` has measure at least `μ X / |ι|`
(`measure_univ_le_card_mul_measure_nonneg_of_sum`). For the action of a finite group `G` this is
`measure_univ_le_card_mul_measure_nonneg`; the bound `μ X / |G|` is attained
(`exists_sum_smul_eq_zero_card_nonneg`).

For the rotations of a circle by multiples of `T / m` this applies to trigonometric polynomials
without frequencies divisible by `m` (`le_measure_nonneg_trigPoly`), in particular to those of
degree at most `d` with mean zero, `m = d + 1`. Among the latter the least measure of `{f ≥ 0}` is
exactly `T / (d + 1)` (`isLeast_measure_nonneg_trigPoly`); an extremal polynomial is
`∑ k ∈ [1, d], sin (k α) cos (k θ)`, `α = π / (d + 1)`, whose product with `2 (cos θ - cos α)` is
`sin α (1 + cos ((d + 1) θ))`. The lower bound also holds for the functions with mean zero in a
space of continuous functions that is invariant under the rotation by `T / (d + 1)` and in which
every nonconstant function has at most `2d` zeros (`le_measure_nonneg_of_chebyshev`).

References: S. Tabachnikov, *On functions with zero mean over a finite group*, Funct. Anal. Appl. 31
(1997), 73–74; A. G. Babenko, *An extremal problem for polynomials*, Math. Notes 35 (1984), 181–186.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace TopComb

section FiniteFamily

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If the maps `φ i` preserve `μ` and the sum of `f` over the points `φ i x` is nonnegative for
almost all `x`, then `μ X ≤ |ι| μ {f ≥ 0}`. -/
theorem measure_univ_le_card_mul_measure_nonneg_of_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → X → X} (hφ : ∀ i (s : Set X), μ (φ i ⁻¹' s) = μ s) {f : X → ℝ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ ∑ i, f (φ i x)) :
    μ univ ≤ Fintype.card ι * μ {x | 0 ≤ f x} := by
  have h1 : (univ : Set X) ≤ᵐ[μ] ⋃ i, φ i ⁻¹' {x | 0 ≤ f x} := by
    filter_upwards [hf] with x hx _
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (f := fun _ : ι => (0 : ℝ))
      (g := fun i => f (φ i x)) Finset.univ_nonempty (by simpa using hx)
    exact mem_iUnion.2 ⟨i, hi⟩
  calc μ univ ≤ μ (⋃ i, φ i ⁻¹' {x | 0 ≤ f x}) := measure_mono_ae h1
    _ ≤ ∑ i, μ (φ i ⁻¹' {x | 0 ≤ f x}) := measure_iUnion_fintype_le _ _
    _ = Fintype.card ι * μ {x | 0 ≤ f x} := by
      rw [Finset.sum_congr rfl fun i _ => hφ i _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [SMulInvariantMeasure G X μ]

/-- If the sum of `f` over the orbit points `g • x` vanishes for almost all `x`, then the set where
`f` is nonnegative has measure at least `μ X / |G|`. -/
theorem measure_univ_le_card_mul_measure_nonneg {f : X → ℝ} (hf : ∀ᵐ x ∂μ, ∑ g : G, f (g • x) = 0) :
    μ univ ≤ Fintype.card G * μ {x | 0 ≤ f x} :=
  measure_univ_le_card_mul_measure_nonneg_of_sum (φ := fun (g : G) x => g • x)
    (fun g s => measure_preimage_smul μ g s) (hf.mono fun _ h => h.ge)

/-- If the sum of `f` over the orbit points `g • x` vanishes for almost all `x`, then the set where
`f` is nonpositive has measure at least `μ X / |G|`. -/
theorem measure_univ_le_card_mul_measure_nonpos {f : X → ℝ} (hf : ∀ᵐ x ∂μ, ∑ g : G, f (g • x) = 0) :
    μ univ ≤ Fintype.card G * μ {x | f x ≤ 0} := by
  have h := measure_univ_le_card_mul_measure_nonneg (G := G) (μ := μ) (f := fun x => -f x)
    (hf.mono fun x h => by rw [Finset.sum_neg_distrib, h, neg_zero])
  simpa using h

/-- The upper bound for the set where `f` is negative: its measure is at most
`(1 - 1 / |G|) μ X`. -/
theorem measureReal_neg_le [IsFiniteMeasure μ] {f : X → ℝ} (hfm : AEMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, ∑ g : G, f (g • x) = 0) :
    μ.real {x | f x < 0} ≤ (1 - 1 / Fintype.card G) * μ.real univ := by
  have h1 : μ.real univ ≤ Fintype.card G * μ.real {x | 0 ≤ f x} := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
      (measure_univ_le_card_mul_measure_nonneg (G := G) (μ := μ) hf)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have h2 : μ.real {x | 0 ≤ f x} = μ.real univ - μ.real {x | f x < 0} := by
    rw [← measureReal_compl₀ (nullMeasurableSet_lt hfm aemeasurable_const)]
    congr 1
    ext x
    simp
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [h2] at h1
  have h3 : μ.real univ / Fintype.card G ≤ μ.real univ - μ.real {x | f x < 0} := by
    rwa [div_le_iff₀' hG]
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith

/-- The bound `|G|⁻¹` is attained for the translations of `G`: the function that is `|G| - 1` at the
unit element and `-1` elsewhere has zero mean and is nonnegative at one element. -/
theorem exists_sum_smul_eq_zero_card_nonneg :
    ∃ f : G → ℝ, (∀ x, ∑ g : G, f (g • x) = 0) ∧ {x | 0 ≤ f x}.ncard ≤ 1 := by
  classical
  by_cases hG : Fintype.card G = 1
  · refine ⟨fun _ => 0, by simp, ?_⟩
    rw [← hG, ← Nat.card_eq_fintype_card]
    exact ncard_le_card _
  refine ⟨fun x => (if x = 1 then (Fintype.card G : ℝ) else 0) - 1, fun x => ?_, ?_⟩
  · refine (Equiv.sum_comp (Equiv.mulRight x) fun y : G =>
      (if y = 1 then (Fintype.card G : ℝ) else 0) - 1).trans ?_
    simp
  · rw [ncard_le_one]
    intro x hx y hy
    have h1 : ∀ z : G, 0 ≤ (if z = 1 then (Fintype.card G : ℝ) else 0) - 1 → z = 1 := by
      intro z hz
      by_contra h
      rw [ite_eq_right h] at hz
      linarith
    rw [h1 x hx, h1 y hy]

end FiniteFamily

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The sum of a character `fourier k` over the vertices of a regular `m`-gon vanishes if `m` does
not divide `k`. -/
theorem sum_fourier_add_eq_zero {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : ¬ (m : ℤ) ∣ k)
    (x : AddCircle T) :
    ∑ j : Fin m, fourier k (x + ((j * (T / m) : ℝ) : AddCircle T)) = 0 := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.out.ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (k / m))
  have h1 : ∀ j : Fin m, fourier k (x + ((j * (T / m) : ℝ) : AddCircle T)) =
      fourier k x * ζ ^ (j : ℕ) := fun j => by
    rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply,
      ← fourier_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  have hζm : ζ ^ m = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by field_simp⟩
  have hζ : ζ ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    refine hk ⟨n, ?_⟩
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [mul_comm (n : ℂ)] at hn
    have h3 := mul_left_cancel₀ h2 hn
    rw [div_eq_iff hm0] at h3
    rw [mul_comm]
    exact_mod_cast h3
  simp_rw [h1]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ζ ^ j), geom_sum_eq hζ, hζm, sub_self,
    zero_div, mul_zero]

/-- A lower bound for the measure of `{f ≥ 0}` if the values of `f` at the vertices of every regular
`m`-gon have nonnegative sum. -/
theorem le_measure_nonneg_of_sum_translates {m : ℕ} (hm : 0 < m) {f : AddCircle T → ℝ}
    (hf : ∀ x, 0 ≤ ∑ j : Fin m, f (x + ((j * (T / m) : ℝ) : AddCircle T))) :
    ENNReal.ofReal (T / m) ≤ volume {x | 0 ≤ f x} := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := measure_univ_le_card_mul_measure_nonneg_of_sum (μ := (volume : Measure (AddCircle T)))
    (φ := fun (j : Fin m) x => x + ((j * (T / m) : ℝ) : AddCircle T))
    (fun j s => measure_preimage_add_right volume _ s) (Filter.Eventually.of_forall hf)
  rw [AddCircle.measure_univ, Fintype.card_fin] at h
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hm), ENNReal.ofReal_natCast]
  exact ENNReal.div_le_of_le_mul' h

/-- A real trigonometric polynomial without frequencies divisible by `m` is nonnegative on a set of
measure at least `T / m` of the circle of length `T`. -/
theorem le_measure_nonneg_trigPoly {m : ℕ} (hm : 0 < m) {S : Finset ℤ}
    (hS : ∀ k ∈ S, ¬ (m : ℤ) ∣ k) (c : ℤ → ℂ) :
    ENNReal.ofReal (T / m) ≤
      volume {x : AddCircle T | 0 ≤ (∑ k ∈ S, c k * fourier k x).re} := by
  refine le_measure_nonneg_of_sum_translates hm fun x => le_of_eq ?_
  rw [← Complex.re_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_zero fun k hk => by rw [sum_fourier_add_eq_zero hm (hS k hk), mul_zero],
    Complex.zero_re]

/-- The identity for the extremal polynomial `∑ sin (k α) cos (k θ)`. -/
theorem two_mul_cos_sub_cos_mul_sum (α θ : ℝ) (d : ℕ) :
    2 * (cos θ - cos α) * ∑ k ∈ Finset.Icc 1 d, sin (k * α) * cos (k * θ) =
      sin (d * α) * cos ((d + 1) * θ) - sin ((d + 1) * α) * cos (d * θ) + sin α := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    have h1 : cos ((d + 1 + 1) * θ) = 2 * cos θ * cos ((d + 1) * θ) - cos (d * θ) := by
      have h : (d + 1 + 1) * θ = (d + 1) * θ + θ := by ring
      have h' : d * θ = (d + 1) * θ - θ := by ring
      rw [h, h', cos_add, cos_sub]
      ring
    have h2 : sin ((d + 1 + 1) * α) = 2 * cos α * sin ((d + 1) * α) - sin (d * α) := by
      have h : (d + 1 + 1) * α = (d + 1) * α + α := by ring
      have h' : d * α = (d + 1) * α - α := by ring
      rw [h, h', sin_add, sin_sub]
      ring
    rw [h1, h2]
    ring

/-- The extremal polynomial is nonnegative only on the arc of length `T / (d + 1)` around `0` and at
finitely many points. -/
theorem measure_nonneg_extremal_le {d : ℕ} (hd : 0 < d) :
    volume {x : AddCircle T | 0 ≤ (∑ k ∈ Finset.Icc (1 : ℤ) d,
      (sin (k * (π / (d + 1))) : ℂ) * fourier k x).re} ≤ ENNReal.ofReal (T / (d + 1)) := by
  have hT0 : 0 < T := hT.out
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  let α : ℝ := π / (d + 1)
  have hα : (d + 1) * α = π := mul_div_cancel₀ _ hd1.ne'
  have hα0 : 0 < α := div_pos pi_pos hd1
  have hαπ : α < π := div_lt_self pi_pos (by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith)
  have hsub : {x : AddCircle T | 0 ≤ (∑ k ∈ Finset.Icc (1 : ℤ) d,
      (sin (k * (π / (d + 1))) : ℂ) * fourier k x).re} ⊆
      Metric.closedBall 0 (T / (2 * (d + 1))) ∪ {x | (2 * (d + 1)) • x = 0} := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioc (-(T / 2)) (-(T / 2) + T), (r : AddCircle T) = x := by
      have : x ∈ ((↑) : ℝ → AddCircle T) '' Ioc (-(T / 2)) (-(T / 2) + T) := by
        rw [AddCircle.coe_image_Ioc_eq]
        exact mem_univ x
      exact this
    have hrT : |r| ≤ T / 2 := abs_le.2 ⟨hr.1.le, by linarith [hr.2]⟩
    let θ : ℝ := 2 * π * r / T
    have hsum : (∑ k ∈ Finset.Icc (1 : ℤ) d, (sin (k * (π / (d + 1))) : ℂ) *
        fourier k (r : AddCircle T)).re =
        ∑ k ∈ Finset.Icc 1 d, sin (k * α) * cos (k * θ) := by
      rw [Complex.re_sum]
      refine Finset.sum_nbij' Int.toNat Nat.cast (fun k hk => ?_) (fun k hk => ?_)
        (fun k hk => ?_) (fun k _ => rfl) (fun k hk => ?_)
      · rw [Finset.mem_Icc] at hk ⊢
        omega
      · rw [Finset.mem_Icc] at hk ⊢
        omega
      · rw [Finset.mem_Icc] at hk
        exact Int.toNat_of_nonneg (by omega)
      · rw [Finset.mem_Icc] at hk
        have h1 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)
        have h2 : (2 * π * Complex.I * k * r / T : ℂ) = ((k * θ : ℝ) : ℂ) * Complex.I := by
          simp only [θ]
          push_cast
          ring
        rw [Complex.re_ofReal_mul, fourier_coe_apply, h2, Complex.exp_ofReal_mul_I_re, h1]
    rw [mem_ofPred_eq, hsum] at hx
    have hid := two_mul_cos_sub_cos_mul_sum α θ d
    have hs1 : sin (d * α) = sin α := by
      rw [show d * α = π - α by linear_combination hα, sin_pi_sub]
    rw [hα, sin_pi, zero_mul, sub_zero, hs1] at hid
    have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 hαπ
    by_cases hc : cos α ≤ cos θ
    · left
      have hθ : |θ| ≤ α := by
        by_contra! h
        have hθπ : |θ| ≤ π := by
          simp only [θ]
          rw [abs_div, abs_mul, abs_of_pos two_pi_pos, abs_of_pos hT0, div_le_iff₀ hT0]
          nlinarith [pi_pos]
        have := strictAntiOn_cos ⟨hα0.le, hαπ.le⟩ ⟨abs_nonneg θ, hθπ⟩ h
        rw [cos_abs] at this
        linarith
      rw [mem_closedBall_zero_iff]
      have h3 : ‖(r : AddCircle T)‖ = |r| := (AddCircle.norm_coe_eq_abs_iff T hT0.ne').2 (by
        rwa [abs_of_pos hT0])
      rw [h3, le_div_iff₀ (by positivity)]
      simp only [θ, α] at hθ
      rw [abs_div, abs_mul, abs_of_pos two_pi_pos, abs_of_pos hT0,
        div_le_div_iff₀ hT0 hd1] at hθ
      have h4 : π * (|r| * (2 * (d + 1))) ≤ π * T := by linarith
      exact le_of_mul_le_mul_left h4 pi_pos
    · right
      push Not at hc
      have h5 : sin α * (1 + cos ((d + 1) * θ)) ≤ 0 := by
        have : 2 * (cos θ - cos α) * ∑ k ∈ Finset.Icc 1 d, sin (k * α) * cos (k * θ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
        linarith
      have h6 : cos ((d + 1) * θ) = -1 := by
        have h7 : 1 + cos ((d + 1) * θ) ≤ 0 := nonpos_of_mul_nonpos_right h5 hsα
        linarith [neg_one_le_cos ((d + 1) * θ)]
      obtain ⟨n, hn⟩ := cos_eq_neg_one_iff.1 h6
      have h8 : (2 * (d + 1) : ℕ) • r = (2 * n + 1) • T := by
        simp only [θ] at hn
        rw [nsmul_eq_mul, zsmul_eq_mul]
        push_cast
        field_simp at hn
        linear_combination -hn
      change (2 * (d + 1)) • (r : AddCircle T) = 0
      rw [← AddCircle.coe_nsmul, h8, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hfin : {x : AddCircle T | (2 * (d + 1)) • x = 0}.Finite :=
    AddCircle.finite_torsion T (by omega)
  calc _ ≤ volume (Metric.closedBall (0 : AddCircle T) (T / (2 * (d + 1))) ∪
        {x | (2 * (d + 1)) • x = 0}) := measure_mono hsub
    _ ≤ volume (Metric.closedBall (0 : AddCircle T) (T / (2 * (d + 1)))) + 0 := by
      rw [← hfin.measure_zero volume]
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (T / (d + 1)) := by
      rw [add_zero, AddCircle.volume_closedBall]
      refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans_eq ?_)
      field_simp

/-- **Babenko's theorem** for trigonometric polynomials: the least measure of the set `{f ≥ 0}`, for
the real trigonometric polynomials `f` of degree at most `d` with mean zero on the circle of length
`T`, is `T / (d + 1)`. -/
theorem isLeast_measure_nonneg_trigPoly (d : ℕ) :
    IsLeast {v : ℝ≥0∞ | ∃ c : ℤ → ℂ, v = volume {x : AddCircle T |
      0 ≤ (∑ k ∈ Finset.Icc (1 : ℤ) d, c k * fourier k x).re}} (ENNReal.ofReal (T / (d + 1))) := by
  have hlow : ∀ c : ℤ → ℂ, ENNReal.ofReal (T / (d + 1)) ≤ volume {x : AddCircle T |
      0 ≤ (∑ k ∈ Finset.Icc (1 : ℤ) d, c k * fourier k x).re} := fun c => by
    have h := le_measure_nonneg_trigPoly (T := T) (m := d + 1) (by omega)
      (S := Finset.Icc (1 : ℤ) d) (fun k hk hdvd => by
        rw [Finset.mem_Icc] at hk
        have := Int.le_of_dvd (by omega) hdvd
        push_cast at this
        omega) c
    push_cast at h
    exact h
  refine ⟨?_, fun v ⟨c, hc⟩ => hc ▸ hlow c⟩
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · exact ⟨0, by simp [AddCircle.measure_univ]⟩
  · exact ⟨_, le_antisymm (hlow _) (measure_nonneg_extremal_le hd)⟩

/-- **Babenko's lower bound** for spaces of Chebyshev type: let `W` be a space of continuous
functions on the circle of length `T` that is invariant under the rotation by `T / (d + 1)` and in
which every nonconstant function takes every value at most `2d` times. Then the functions `f ∈ W`
with mean zero satisfy `f ≥ 0` on a set of measure at least `T / (d + 1)`. -/
theorem le_measure_nonneg_of_chebyshev {d : ℕ} (W : Submodule ℝ C(AddCircle T, ℝ))
    (hinv : ∀ f ∈ W, f.comp (ContinuousMap.addRight ((T / (d + 1) : ℝ) : AddCircle T)) ∈ W)
    (hcheb : ∀ f ∈ W, (∃ x y, f x ≠ f y) → ∀ b, {x | f x = b}.encard ≤ 2 * d)
    {f : C(AddCircle T, ℝ)} (hf : f ∈ W) (hmean : ∫ x, f x = 0) :
    ENNReal.ofReal (T / (d + 1)) ≤ volume {x | 0 ≤ f x} := by
  have hT0 : 0 < T := hT.out
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  let P : ℝ := T / (d + 1)
  have hP : 0 < P := div_pos hT0 hd1
  have hPT : (d + 1) * P = T := mul_div_cancel₀ _ hd1.ne'
  let F : ℕ → C(AddCircle T, ℝ) := fun j =>
    f.comp (ContinuousMap.addRight ((j * P : ℝ) : AddCircle T))
  have hF : ∀ j, F j ∈ W := by
    intro j
    induction j with
    | zero =>
      convert hf
      ext x
      simp [F]
    | succ j ih =>
      convert hinv _ ih using 1
      ext x
      simp only [F, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
      rw [add_assoc, ← AddCircle.coe_add]
      congr 3
      push_cast
      ring
  let g : C(AddCircle T, ℝ) := ∑ j ∈ Finset.range (d + 1), F j
  have hg : g ∈ W := W.sum_mem fun j _ => hF j
  have hgx : ∀ x, g x = ∑ j ∈ Finset.range (d + 1), f (x + ((j * P : ℝ) : AddCircle T)) := by
    simp [g, F]
  have hper : ∀ x, g (x + (P : AddCircle T)) = g x := fun x => by
    rw [hgx, hgx]
    have h1 : ∀ j : ℕ, f (x + (P : AddCircle T) + ((j * P : ℝ) : AddCircle T)) =
        f (x + (((j + 1 : ℕ) * P : ℝ) : AddCircle T)) := fun j => by
      rw [add_assoc, ← AddCircle.coe_add]
      congr 3
      push_cast
      ring
    simp_rw [h1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ d]
    congr 2
    push_cast
    rw [hPT, AddCircle.coe_period, zero_mul]
    simp
  let G : ℝ → ℝ := fun r => g (r : AddCircle T)
  have hGc : Continuous G := g.continuous.comp (AddCircle.continuous_mk' T)
  have hGP : Function.Periodic G P := fun r => by
    simp only [G, AddCircle.coe_add]
    exact hper _
  have hconst : ∀ x y, g x = g y := by
    by_contra! hne
    have hb := hcheb g hg hne
    obtain ⟨x, y, hxy⟩ := hne
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨w, hw, hwv⟩ := hGP.exists_mem_Ico hP v u
    have hGw : G u ≠ G w := fun h => hxy (h.trans hwv.symm)
    obtain ⟨b, hb1⟩ := exists_between (inf_lt_sup.2 hGw)
    have hbI : b ∈ uIoo (G u) (G w) := hb1
    have huw : u ≤ w := hw.1
    have ivt : ∀ {p q : ℝ}, p ≤ q → b ∈ uIoo (G p) (G q) → ∃ s ∈ Ioo p q, G s = b := by
      intro p q hpq hb
      obtain ⟨s, hs, hsb⟩ := intermediate_value_uIcc hGc.continuousOn (Ioo_subset_Icc_self hb)
      rw [uIcc_of_le hpq] at hs
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hsb⟩
      · rintro rfl
        exact left_notMem_uIoo (hsb ▸ hb)
      · rintro rfl
        exact right_notMem_uIoo (hsb ▸ hb)
    obtain ⟨s, hs, hsb⟩ := ivt huw hbI
    obtain ⟨t, ht, htb⟩ := ivt hw.2.le (show b ∈ uIoo (G w) (G (u + P)) by
      rw [hGP u, uIoo_comm]
      exact hbI)
    let q : Bool → ℝ := fun ε => if ε then s else t
    have hq : ∀ ε, u < q ε ∧ q ε < u + P ∧ G (q ε) = b := fun ε => by
      cases ε
      · exact ⟨huw.trans_lt ht.1, ht.2, htb⟩
      · exact ⟨hs.1, hs.2.trans hw.2, hsb⟩
    let e : Fin (d + 1) × Bool → AddCircle T := fun p => ((q p.2 + (p.1 : ℕ) * P : ℝ) : AddCircle T)
    have he : Function.Injective e := by
      rintro ⟨i, ε⟩ ⟨j, δ⟩ h
      have hmem : ∀ (i : Fin (d + 1)) ε, q ε + (i : ℕ) * P ∈ Ico u (u + T) := fun i ε => by
        have h1 : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 i.2
        have h2 := hq ε
        have h3 := mul_le_mul_of_nonneg_right h1 hP.le
        have h4 : 0 ≤ ((i : ℕ) : ℝ) * P := by positivity
        constructor <;> linarith
      have h1 : q ε + (i : ℕ) * P = q δ + (j : ℕ) * P :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem i ε) (hmem j δ)).1 h
      have hij : (i : ℕ) = j := by
        have h2 := hq ε
        have h3 := hq δ
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h4 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
          have h5 := mul_le_mul_of_nonneg_right h4 hP.le
          linarith
        · have h4 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
          have h5 := mul_le_mul_of_nonneg_right h4 hP.le
          linarith
      rw [hij] at h1
      have h6 : q ε = q δ := add_right_cancel h1
      have hst : s ≠ t := (hs.2.trans ht.1).ne
      have h7 : ε = δ := by
        cases ε <;> cases δ
        · rfl
        · exact absurd h6.symm hst
        · exact absurd h6 hst
        · rfl
      rw [h7, Fin.ext hij]
    have hrange : range e ⊆ {x | g x = b} := by
      rintro _ ⟨⟨i, ε⟩, rfl⟩
      change G (q ε + (i : ℕ) * P) = b
      rw [hGP.nat_mul (i : ℕ)]
      exact (hq ε).2.2
    have h1 := (encard_le_encard hrange).trans (hb b)
    rw [← image_univ, he.encard_image, encard_univ, ENat.card_eq_coe_fintype_card] at h1
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    have h2 : (d + 1) * 2 ≤ 2 * d := by exact_mod_cast h1
    omega
  have hg0 : ∀ x, g x = 0 := by
    have h1 : ∫ x, g x = 0 := by
      have h2 : ∀ x, g x = ∑ j ∈ Finset.range (d + 1), F j x := hgx
      simp_rw [h2]
      rw [integral_finsetSum _ fun j _ => (F j).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
      simp [F, integral_add_right_eq_self, hmean]
    intro x
    have h2 : ∀ y, g y = g x := fun y => hconst y x
    simp_rw [h2] at h1
    rw [integral_const, smul_eq_zero] at h1
    refine h1.resolve_left ?_
    rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hT0.le]
    exact hT0.ne'
  have h := le_measure_nonneg_of_sum_translates (T := T) (m := d + 1) (by omega) (f := f)
    fun x => by
    have h1 := (hgx x).symm.trans (hg0 x)
    rw [Finset.sum_range] at h1
    push_cast
    exact h1.ge
  push_cast at h
  exact h

end Circle

end TopComb
