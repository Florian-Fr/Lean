module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# Logarithms of small orthogonal automorphisms

Let `F` be a finite-dimensional real inner product space. An orthogonal operator `A` near `1` has a
small logarithm `D`, a skew operator, and it commutes with every orthogonal operator that commutes
with `A` (`exists_small_log`). If `A` preserves a bilinear map `β`, then `D` is a derivation of `β`
(`exists_forall_derivation_of_exp`). Here "near `1`" and "small" depend only on `F`.

If `β` is the bracket of a Lie algebra with an invariant inner product, a skew derivation that
vanishes on the centre is inner (`exists_eq_of_skew_derivation`). Together these give
`exists_commuting_generators`: two commuting orthogonal automorphisms near `1` that fix the centre
are `exp (β x)` and `exp (β y)` with `β x y = 0`. This is the infinitesimal input for the form of
Jordan's theorem on finite subgroups with a bound that depends only on the dimension and the number
of components of a compact Lie group.
-/

@[expose] public section

open NormedSpace Filter Topology Metric

namespace TopComb

/-! ### Fixed vectors of one-parameter groups near the identity -/

section Halving

/-- If `f` is differentiable at `0` and constant along the sequence `2⁻ⁿ`, with value `f 0`, then
its derivative at `0` is zero. -/
theorem hasDerivAt_eq_zero_of_halving {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {f' : Y} (hf : HasDerivAt f f' 0) (h : ∀ n : ℕ, f ((1 / 2) ^ n) = f 0) :
    f' = 0 := by
  have hs : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    exact Eventually.of_forall fun n => pow_ne_zero n (by norm_num)
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).comp hs
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, h n, sub_self, smul_zero]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The exponentials along the sequence `2⁻ⁿ D` are successive square roots. -/
theorem exp_halving_mul_self {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (D : R) (n : ℕ) :
    exp (((1 / 2 : ℝ) ^ (n + 1)) • D) * exp (((1 / 2 : ℝ) ^ (n + 1)) • D) =
      exp (((1 / 2 : ℝ) ^ n) • D) := by
  rw [← exp_add_of_commute (Commute.refl _), ← add_smul]
  congr 2
  rw [pow_succ]
  ring

/-- For every `δ > 0`, all exponentials `exp (2⁻ⁿ D)` of a small `D` are `δ`-close to `1`. -/
theorem exists_forall_norm_exp_halving_sub_one_lt (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ D : R, ‖D‖ < η → ∀ n : ℕ, ‖exp (((1 / 2 : ℝ) ^ n) • D) - 1‖ < δ := by
  have hc : ContinuousAt (exp : R → R) 0 := exp_continuous.continuousAt
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨η, hη, fun D hD n => ?_⟩
  have h1 : dist (((1 / 2 : ℝ) ^ n) • D) 0 < η := by
    rw [dist_zero_right, norm_smul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) hD
    rw [norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  simpa [dist_eq_norm] using h h1

/-- **Fixed vectors of the exponential of a small operator.** On a Banach space `X`, an operator
`T` of small norm annihilates every vector that is fixed by `exp T`. -/
theorem exists_forall_apply_eq_zero_of_exp_apply_eq (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    ∃ η > 0, ∀ T : X →L[ℝ] X, ‖T‖ < η → ∀ x, exp T x = x → T x = 0 := by
  obtain ⟨η, hη, h⟩ := exists_forall_norm_exp_halving_sub_one_lt (X →L[ℝ] X) (δ := 1) one_pos
  refine ⟨η, hη, fun T hT x hx => ?_⟩
  have key : ∀ n : ℕ, exp (((1 / 2 : ℝ) ^ n) • T) x = x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      set S := exp (((1 / 2 : ℝ) ^ (n + 1)) • T) with hS
      have hSS : S (S x) = x := by
        have := exp_halving_mul_self T n
        rw [← hS] at this
        rw [← mul_apply_eq_comp, this, ih]
      have hneg : (S - 1) (S x - x) = -((2 : ℝ) • (S x - x)) := by
        simp only [sub_apply, one_apply_eq_self, map_sub, hSS,
          two_smul]
        abel
      have hle := (S - 1).le_opNorm (S x - x)
      rw [hneg, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
      have hlt := h T hT (n + 1)
      rw [← hS] at hlt
      have h0 : ‖S x - x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖S x - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hd : HasDerivAt (fun t : ℝ => exp (t • T) x) (T x) 0 := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) T (0 : ℝ))
    simp only [zero_smul, exp_zero, one_mul] at h1
    exact ((ContinuousLinearMap.apply ℝ X x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  exact hasDerivAt_eq_zero_of_halving hd fun n => by simpa using key n

end Halving

/-! ### Small logarithms of orthogonal operators -/

section Log

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Small logarithms.** For every `η > 0` there is `ε > 0` such that every orthogonal operator
`A` with `‖A - 1‖ < ε` is `exp D` for a skew operator `D` with `‖D‖ < η`, and `D` commutes with
every orthogonal operator that commutes with `A`. -/
theorem exists_small_log {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ A ∈ unitary (F →L[ℝ] F), ‖A - 1‖ < ε → ∃ D : F →L[ℝ] F, ‖D‖ < η ∧ exp D = A ∧
      star D = -D ∧ ∀ B ∈ unitary (F →L[ℝ] F), Commute B A → Commute B D := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hd : HasStrictFDerivAt (exp : (F →L[ℝ] F) → (F →L[ℝ] F))
      ((ContinuousLinearEquiv.refl ℝ (F →L[ℝ] F) : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F))) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  let e := hd.toOpenPartialHomeomorph exp
  have h0 : (0 : F →L[ℝ] F) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hee : ∀ x, e x = exp x := fun x => rfl
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 e.open_source 0 h0
  have hinj : ∀ D D' : F →L[ℝ] F, ‖D‖ < min r η → ‖D'‖ < min r η → exp D = exp D' → D = D' := by
    intro D D' hD hD' h
    refine e.injOn (hrs ?_) (hrs ?_) (by rw [hee, hee, h])
    · simpa using hD.trans_le (min_le_left _ _)
    · simpa using hD'.trans_le (min_le_left _ _)
  have hnh : exp '' ball (0 : F →L[ℝ] F) (min r η) ∈ 𝓝 (1 : F →L[ℝ] F) := by
    have h := hd.map_nhds_eq_of_equiv
    rw [exp_zero] at h
    rw [← h]
    exact image_mem_map (ball_mem_nhds _ (lt_min hr hη))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hnh
  refine ⟨ε, hε, fun A hA hAε => ?_⟩
  obtain ⟨D, hD, rfl⟩ := hεs (by simpa [dist_eq_norm] using hAε : A ∈ ball 1 ε)
  have hD' : ‖D‖ < min r η := by simpa using hD
  refine ⟨D, hD'.trans_le (min_le_right _ _), rfl, ?_, fun B hB hBA => ?_⟩
  · have h1 : exp (-star D) = exp D := by
      have h2 : star (exp D) * exp D = 1 := (Unitary.mem_iff.1 hA).1
      have h3 : exp (-star D) * exp (star D) = 1 := by
        rw [← exp_add_of_commute (Commute.refl (star D)).neg_left, neg_add_cancel, exp_zero]
      calc exp (-star D) = exp (-star D) * (star (exp D) * exp D) := by rw [h2, mul_one]
        _ = exp D := by rw [star_exp, ← mul_assoc, h3, one_mul]
    have h4 := hinj (-star D) D (by
      rwa [norm_neg, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]) hD' h1
    rw [← h4, neg_neg, h4]
  · have hB1 : star B * B = 1 := (Unitary.mem_iff.1 hB).1
    have hB2 : B * star B = 1 := (Unitary.mem_iff.1 hB).2
    let u : (F →L[ℝ] F)ˣ := ⟨B, star B, hB2, hB1⟩
    have h1 : exp (B * D * star B) = exp D := by
      have h2 : exp ((u : F →L[ℝ] F) * D * ((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F)) =
          u * exp D * ((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) := exp_units_conj u D
      change exp (B * D * star B) = B * exp D * star B at h2
      rw [h2, hBA.eq, mul_assoc, hB2, mul_one]
    have hn : ‖B * D * star B‖ = ‖D‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
        CStarRing.norm_mem_unitary_mul _ hB]
    have h3 := hinj _ D (by rwa [hn]) hD' h1
    change B * D = D * B
    calc B * D = B * D * star B * B := by rw [mul_assoc (B * D), hB1, mul_one]
      _ = D * B := by rw [h3]

/-- **Small logarithms of commuting operators commute.** For small skew operators, `D` commutes
with `E` as soon as it commutes with `exp E`. -/
theorem exists_forall_commute_of_commute_exp :
    ∃ η > 0, ∀ D E : F →L[ℝ] F, ‖E‖ < η → Commute (exp E) D → Commute E D := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨η, hη, h⟩ := exists_forall_apply_eq_zero_of_exp_apply_eq (F →L[ℝ] F)
  let C := TauCeti.Lie.continuousCommutator ℝ (R := F →L[ℝ] F)
  have hc : ContinuousAt C 0 := C.continuous.continuousAt
  obtain ⟨η', hη', h'⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨η', hη', fun D E hE hcomm => ?_⟩
  have h1 : ‖C E‖ < η := by simpa using h' (x := E) (by simpa using hE)
  have h2 := h (C E) h1 D (by
    rw [TauCeti.Lie.exp_continuousCommutator_apply, hcomm.eq, mul_assoc,
      ← exp_add_of_commute (Commute.refl E).neg_right, add_neg_cancel, exp_zero, mul_one])
  rw [TauCeti.Lie.continuousCommutator_apply] at h2
  exact sub_eq_zero.1 h2

variable {F}

/-- The operator `exp D` of a small `D` that preserves a bilinear map `β` has the same property for
its square roots `exp (2⁻ⁿ D)`. -/
private theorem halving_automorphism (β : F →L[ℝ] F →L[ℝ] F) {D : F →L[ℝ] F}
    (hD : ∀ n : ℕ, ‖exp (((1 / 2 : ℝ) ^ n) • D) - 1‖ < 1 / 4)
    (h : ∀ x y, exp D (β x y) = β (exp D x) (exp D y)) (n : ℕ) :
    ∀ x y, exp (((1 / 2 : ℝ) ^ n) • D) (β x y) =
      β (exp (((1 / 2 : ℝ) ^ n) • D) x) (exp (((1 / 2 : ℝ) ^ n) • D) y) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  induction n with
  | zero => simpa using h
  | succ n ih =>
    set S := exp (((1 / 2 : ℝ) ^ (n + 1)) • D) with hS
    set A := exp (((1 / 2 : ℝ) ^ n) • D) with hA
    have hSA : ∀ x, S (S x) = A x := fun x => by
      have := exp_halving_mul_self D n
      rw [← hS, ← hA] at this
      rw [← mul_apply_eq_comp, this]
    have hlt : ‖S - 1‖ < 1 / 4 := hD (n + 1)
    -- `z` measures the failure of `S` to preserve `β`; it changes sign under `S`.
    let z : F →L[ℝ] F →L[ℝ] F :=
      (ContinuousLinearMap.compL ℝ F F F S).comp β - β.bilinearComp S S
    have hz : ∀ x y, z x y = S (β x y) - β (S x) (S y) := fun x y => rfl
    have hzS : ∀ x y, S (z x y) = -z (S x) (S y) := fun x y => by
      rw [hz, hz, map_sub, hSA, ih, hSA, hSA, neg_sub]
    have hSn : ∀ v, ‖S v - v‖ ≤ 1 / 4 * ‖v‖ := fun v => by
      have := (S - 1).le_opNorm v
      rw [sub_apply, one_apply_eq_self] at this
      exact this.trans (by gcongr)
    have hSn' : ∀ v, ‖S v‖ ≤ 5 / 4 * ‖v‖ := fun v => by
      have h1 : S v = (S v - v) + v := by abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      linarith [hSn v]
    have hzn : ‖z‖ ≤ 13 / 32 * ‖z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have h2 : (2 : ℝ) • z x y =
          -(S (z x y) - z x y) - (z (S x - x) (S y) + z x (S y - y)) := by
        rw [hzS]
        simp only [map_sub, sub_apply, two_smul]
        abel
      have h3 : ‖S (z x y) - z x y‖ ≤ 1 / 4 * (‖z‖ * ‖x‖ * ‖y‖) :=
        (hSn _).trans (by gcongr; exact z.le_opNorm₂ x y)
      have h4 : ‖z (S x - x) (S y)‖ ≤ ‖z‖ * (1 / 4 * ‖x‖) * (5 / 4 * ‖y‖) :=
        (z.le_opNorm₂ _ _).trans (by gcongr; exacts [hSn x, hSn' y])
      have h5 : ‖z x (S y - y)‖ ≤ ‖z‖ * ‖x‖ * (1 / 4 * ‖y‖) :=
        (z.le_opNorm₂ _ _).trans (by gcongr; exact hSn y)
      have h6 : 2 * ‖z x y‖ ≤ ‖S (z x y) - z x y‖ + (‖z (S x - x) (S y)‖ + ‖z x (S y - y)‖) := by
        calc 2 * ‖z x y‖ = ‖(2 : ℝ) • z x y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ _ := by
              rw [h2]
              refine (norm_sub_le _ _).trans ?_
              rw [norm_neg]
              gcongr
              exact norm_add_le _ _
      nlinarith
    have hz0 : ‖z‖ = 0 := by linarith [norm_nonneg z]
    intro x y
    have h7 : z = 0 := z.opNorm_zero_iff.1 hz0
    have := hz x y
    rw [h7] at this
    exact (sub_eq_zero.1 this.symm)

variable (F) in
/-- **Logarithms of automorphisms are derivations.** If `D` is small and `exp D` preserves a
bilinear map `β`, then `D` is a derivation of `β`. -/
theorem exists_forall_derivation_of_exp :
    ∃ η > 0, ∀ D : F →L[ℝ] F, ‖D‖ < η → ∀ β : F →L[ℝ] F →L[ℝ] F,
      (∀ x y, exp D (β x y) = β (exp D x) (exp D y)) →
        ∀ x y, D (β x y) = β (D x) y + β x (D y) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨η, hη, h⟩ :=
    exists_forall_norm_exp_halving_sub_one_lt (F →L[ℝ] F) (δ := 1 / 4) (by norm_num)
  refine ⟨η, hη, fun D hD β hβ x y => ?_⟩
  have key := halving_automorphism β (h D hD) hβ
  have hv : ∀ v : F, HasDerivAt (fun t : ℝ => exp (t • D) v) (D v) 0 := fun v => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ))
    simp only [zero_smul, exp_zero, one_mul] at h1
    exact ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  have h2 : HasDerivAt (fun t : ℝ => exp (t • D) (β x y) - β (exp (t • D) x) (exp (t • D) y))
      (D (β x y) - (β (D x) y + β x (D y))) 0 := by
    refine (hv _).sub ?_
    have h3 : HasDerivAt (fun t : ℝ => β (exp (t • D) x)) (β (D x)) 0 :=
      β.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv x)
    have h3 := h3.clm_apply (hv y)
    simpa [zero_smul, exp_zero] using h3
  refine sub_eq_zero.1 (hasDerivAt_eq_zero_of_halving h2 fun n => ?_)
  simp only [zero_smul, exp_zero, one_apply_eq_self, sub_self]
  rw [key n x y, sub_self]

end Log

/-! ### Skew derivations of a Lie algebra with an invariant inner product -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- A skew operator whose square has trace zero vanishes. -/
theorem eq_zero_of_skew_of_trace_sq {S : F →ₗ[ℝ] F} (hS : ∀ x y, ⟪S x, y⟫ = -⟪x, S y⟫)
    (h : LinearMap.trace ℝ F (S ∘ₗ S) = 0) : S = 0 := by
  let b := stdOrthonormalBasis ℝ F
  rw [LinearMap.trace_eq_sum_inner _ b] at h
  have h1 : ∀ i, ⟪b i, (S ∘ₗ S) (b i)⟫ = -(‖S (b i)‖ ^ 2) := fun i => by
    rw [LinearMap.comp_apply, ← real_inner_self_eq_norm_sq, hS, neg_neg]
  simp only [h1, Finset.sum_neg_distrib, neg_eq_zero] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖S (b i)‖).1 h
  refine b.toBasis.ext fun i => ?_
  have := h2 i (Finset.mem_univ i)
  simpa using this

/-- **Skew derivations that vanish on the centre are inner.** Let `β` be the bracket of a Lie
algebra structure on the finite-dimensional real inner product space `F` for which the inner
product is invariant. A skew operator `D` that is a derivation of `β` and vanishes on the centre is
`β x` for some `x`. -/
theorem exists_eq_of_skew_derivation (β : F →ₗ[ℝ] F →ₗ[ℝ] F) (hskew : ∀ x y, β x y = -β y x)
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (hinv : ∀ x y z, ⟪β x y, z⟫ = -⟪y, β x z⟫) {D : F →ₗ[ℝ] F}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫) (hder : ∀ x y, D (β x y) = β (D x) y + β x (D y))
    (hz : ∀ z, β z = 0 → D z = 0) : ∃ x, D = β x := by
  -- The Killing form of `β`.
  let κ : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => LinearMap.trace ℝ F (β x ∘ₗ β y))
    (fun x x' y => by rw [map_add, LinearMap.add_comp, map_add])
    (fun c x y => by rw [map_smul, LinearMap.smul_comp, map_smul])
    (fun x y y' => by rw [map_add, LinearMap.comp_add, map_add])
    (fun c x y => by rw [map_smul, LinearMap.comp_smul, map_smul])
  have hκ : ∀ x y, κ x y = LinearMap.trace ℝ F (β x ∘ₗ β y) := fun x y => rfl
  have hκs : ∀ x y, κ x y = κ y x := fun x y => by
    rw [hκ, hκ]; exact LinearMap.trace_mul_comm ℝ (β x) (β y)
  have hκ0 : ∀ x, κ x x = 0 → β x = 0 := fun x hx =>
    eq_zero_of_skew_of_trace_sq (hinv x) hx
  -- A linear form that vanishes on the centre is `κ x` for some `x`.
  have hrep : ∀ ℓ : Module.Dual ℝ F, (∀ z, β z = 0 → ℓ z = 0) → ∃ x, ∀ y, κ x y = ℓ y := by
    intro ℓ hℓ
    have h1 : ℓ ∈ (LinearMap.ker κ).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro z hzκ
      exact hℓ z (hκ0 z (by rw [LinearMap.mem_ker.1 hzκ]; rfl))
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
    obtain ⟨φ, hφ⟩ := h1
    obtain ⟨x, rfl⟩ := (Module.evalEquiv ℝ F).surjective φ
    refine ⟨x, fun y => ?_⟩
    rw [← hφ, hκs]
    rfl
  obtain ⟨x, hx⟩ := hrep
    { toFun := fun y => LinearMap.trace ℝ F (D ∘ₗ β y)
      map_add' := fun y y' => by rw [map_add, LinearMap.comp_add, map_add]
      map_smul' := fun c y => by rw [map_smul, LinearMap.comp_smul, map_smul]; rfl }
    (fun z hz' => by
      change LinearMap.trace ℝ F (D ∘ₗ β z) = 0
      rw [hz', LinearMap.comp_zero, map_zero])
  refine ⟨x, ?_⟩
  -- The difference `P = D - β x` is orthogonal to all `β y` for the trace form.
  set P := D - β x with hP
  have hPtr : ∀ y, LinearMap.trace ℝ F (P ∘ₗ β y) = 0 := fun y => by
    rw [hP, LinearMap.sub_comp, map_sub, ← hκ, hx y]
    exact sub_self _
  have hPder : ∀ u y, P (β u y) = β (P u) y + β u (P y) := fun u y => by
    simp only [hP, LinearMap.sub_apply, map_sub, hder, hjac x u y]
    abel
  have hPskew : ∀ u v, ⟪P u, v⟫ = -⟪u, P v⟫ := fun u v => by
    simp only [hP, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hD, hinv]
    ring
  have hPz : ∀ z, β z = 0 → P z = 0 := fun z hz' => by
    rw [hP, LinearMap.sub_apply, hz z hz', hskew, hz', LinearMap.zero_apply, neg_zero, sub_zero]
  have hPc : ∀ u, β (P u) = 0 := fun u => by
    refine hκ0 _ ?_
    set w := P u with hw
    have h1 : β w = P ∘ₗ β u - β u ∘ₗ P := by
      ext y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hPder, ← hw]
      abel
    have h2 : β (β u w) = β u ∘ₗ β w - β w ∘ₗ β u := by
      ext y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hjac u w y]
      abel
    have h3 := hPtr (β u w)
    rw [h2, LinearMap.comp_sub, map_sub] at h3
    have h5 : β w ∘ₗ β w = P ∘ₗ β u ∘ₗ β w - (β u ∘ₗ P) ∘ₗ β w := by
      rw [← LinearMap.comp_assoc, ← LinearMap.sub_comp, ← h1]
    rw [hκ, h5, map_sub]
    have h4 : LinearMap.trace ℝ F ((β u ∘ₗ P) ∘ₗ β w) =
        LinearMap.trace ℝ F (P ∘ₗ β w ∘ₗ β u) := by
      rw [LinearMap.comp_assoc]
      exact (LinearMap.trace_mul_comm ℝ (β u) (P ∘ₗ β w)).trans
        (by rw [Module.End.mul_eq_comp, LinearMap.comp_assoc])
    rw [h4]
    exact h3
  have hP0 : P = 0 := by
    ext u
    have h1 : ⟪P u, P u⟫ = 0 := by rw [hPskew, hPz _ (hPc u), inner_zero_right, neg_zero]
    rw [LinearMap.zero_apply]
    exact inner_self_eq_zero.1 h1
  exact sub_eq_zero.1 hP0

end Inner

/-! ### Commuting automorphisms near the identity -/

section Generators

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- **Commuting automorphisms near the identity have commuting generators.** Let `F` be a
finite-dimensional real inner product space. There is `ε > 0`, which depends only on `F`, such that
for every Lie algebra structure `β` on `F` with invariant inner product, two commuting orthogonal
automorphisms `A` and `B` of `β` that are `ε`-close to `1` and fix the centre of `β` have the form
`A = exp (β x)` and `B = exp (β y)` with `β x y = 0`. -/
theorem exists_forall_commuting_generators (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ ε > 0, ∀ β : F →L[ℝ] F →L[ℝ] F, (∀ x y, β x y = -β y x) →
      (∀ x y z, β x (β y z) = β (β x y) z + β y (β x z)) →
      (∀ x y z, inner ℝ (β x y) z = -inner ℝ y (β x z)) →
      ∀ A ∈ unitary (F →L[ℝ] F), ∀ B ∈ unitary (F →L[ℝ] F), ‖A - 1‖ < ε → ‖B - 1‖ < ε →
        (∀ x y, A (β x y) = β (A x) (A y)) → (∀ x y, B (β x y) = β (B x) (B y)) →
        (∀ z, β z = 0 → A z = z) → (∀ z, β z = 0 → B z = z) → Commute A B →
          ∃ x y, exp (β x) = A ∧ exp (β y) = B ∧ β x y = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨η₁, hη₁, h₁⟩ := exists_forall_apply_eq_zero_of_exp_apply_eq F
  obtain ⟨η₂, hη₂, h₂⟩ := exists_forall_derivation_of_exp F
  obtain ⟨η₃, hη₃, h₃⟩ := exists_forall_commute_of_commute_exp F
  obtain ⟨ε, hε, h⟩ := exists_small_log F (lt_min hη₁ (lt_min hη₂ hη₃))
  refine ⟨ε, hε, fun β hskew hjac hinv A hA B hB hAε hBε hAβ hBβ hAz hBz hAB => ?_⟩
  -- a small logarithm of such an automorphism is inner
  have inner_log : ∀ D : F →L[ℝ] F, ‖D‖ < min η₁ (min η₂ η₃) → star D = -D →
      (∀ x y, exp D (β x y) = β (exp D x) (exp D y)) → (∀ z, β z = 0 → exp D z = z) →
        ∃ x, D = β x := by
    intro D hD hDs hDβ hDz
    let β' : F →ₗ[ℝ] F →ₗ[ℝ] F := (ContinuousLinearMap.coeLM ℝ) ∘ₗ β.toLinearMap
    have hβ' : ∀ x y, β' x y = β x y := fun x y => rfl
    have hz0 : ∀ z, β' z = 0 → β z = 0 := fun z hz => by
      ext y
      rw [← hβ', hz]
      rfl
    obtain ⟨x, hx⟩ := exists_eq_of_skew_derivation β' hskew hjac hinv (D := D.toLinearMap)
      (fun x y => by
        change inner ℝ (D x) y = -inner ℝ x (D y)
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hDs,
          neg_apply, inner_neg_right])
      (h₂ D (hD.trans_le ((min_le_right _ _).trans (min_le_left _ _))) β hDβ)
      (fun z hz => h₁ D (hD.trans_le (min_le_left _ _)) z (hDz z (hz0 z hz)))
    exact ⟨x, ContinuousLinearMap.ext fun y => LinearMap.congr_fun hx y⟩
  obtain ⟨D, hD, rfl, hDs, hDc⟩ := h A hA hAε
  obtain ⟨E, hE, rfl, hEs, -⟩ := h B hB hBε
  have hED : Commute E D :=
    h₃ D E (hE.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (hDc _ hB hAB.symm)
  obtain ⟨x, rfl⟩ := inner_log D hD hDs hAβ hAz
  obtain ⟨y, rfl⟩ := inner_log E hE hEs hBβ hBz
  refine ⟨x, y, rfl, rfl, ?_⟩
  have hc : ∀ u, β (β x y) u = 0 := fun u => by
    have h4 := hjac x y u
    have h5 : β y (β x u) = β x (β y u) := congrArg (fun S : F →L[ℝ] F => S u) hED.eq
    rw [h5] at h4
    exact left_eq_add.1 (by rwa [add_comm] at h4)
  have h6 : inner ℝ (β x y) (β x y) = (0 : ℝ) := by
    rw [hinv, hskew x (β x y), hc, neg_zero, inner_zero_right, neg_zero]
  exact inner_self_eq_zero.1 h6

end Generators

end TopComb
