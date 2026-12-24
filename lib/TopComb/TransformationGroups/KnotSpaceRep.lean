module

public import TopComb.TransformationGroups.KnotSpaceGram
public import TopComb.TransformationGroups.HalfTurnExhaust
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Representations of `O(n)` with the isotropy groups of pairs of vectors

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.10.
Let `n ≥ 2` and let `ρ` be an orthogonal representation of `O(n)` on `V` such that every isotropy
group of `V` is the isotropy group of a pair of vectors of `ℝⁿ`, that is, conjugate to `O(n)`,
`O(n - 1)` or `O(n - 2)`. Let `V^G` be the space of fixed vectors and let `F` be the space of the
vectors fixed by `O(n - 1)` on which the rotation `R(π)` of the plane of `e₀, e₁` is `-1`.

* `TopComb.IsPairRep.rotation`: `ρ(R(t)) v = cos t v + sin t ρ(R(π/2)) v` for `v ∈ F`. The Fourier
  coefficients of `t ↦ ρ(R(t)) v` other than those of index `±1` are fixed by a nontrivial rotation
  of the plane of `e₀, e₁`, so they vanish.
* `TopComb.IsPairRep.exists_map`: for `v ∈ F` there is an equivariant linear map `ℝⁿ → V` with
  `e₀ ↦ v`.
* `TopComb.IsPairRep.exists_equiv`: if `dim F = 2`, then `V` is equivariantly isomorphic to
  `V^G × (ℝⁿ × ℝⁿ)`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Module Topology MeasureTheory

open scoped RealInnerProductSpace

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- A vector equal to its negative is zero. -/
theorem eq_zero_of_eq_neg_self {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (h : v = -v) :
    v = 0 := by
  have h₁ : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel v
  exact (smul_eq_zero.1 h₁).resolve_left two_ne_zero

/-! ### Functions with one frequency -/

/-- **A continuous function of period `2π` whose Fourier coefficients vanish except at `±1`** is
`g(0) cos t + g(π/2) sin t`. -/
theorem eq_cos_add_sin_of_fourier {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g (2 * Real.pi))
    (h : ∀ k : ℤ, k ≠ 1 → k ≠ -1 → ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (k * t) * g t = 0 ∧
      ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (k * t) * g t = 0) (t : ℝ) :
    g t = Real.cos t * g 0 + Real.sin t * g (Real.pi / 2) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hgc : Function.Periodic (fun t => (g t : ℂ)) (2 * Real.pi) := fun t => by simp [hp t]
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hgc.lift, continuous_coinduced_dom.2 (Complex.continuous_ofReal.comp hg)⟩
  have hf (t : ℝ) : f (t : AddCircle (2 * Real.pi)) = g t := hgc.lift_coe t
  have hexp (k : ℤ) (t : ℝ) : fourier k (t : AddCircle (2 * Real.pi)) =
      (Real.cos (k * t) : ℂ) + (Real.sin (k * t) : ℂ) * Complex.I := by
    rw [fourier_coe_apply, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have h0 (k : ℤ) (h₁ : k ≠ 1) (h₂ : k ≠ -1) : fourierCoeff f k = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have e : (fun t : ℝ => fourier (-k) (t : AddCircle (2 * Real.pi)) • f t) = fun t =>
        ((Real.cos ((-k : ℤ) * t) * g t : ℝ) : ℂ) +
          ((Real.sin ((-k : ℤ) * t) * g t : ℝ) : ℂ) * Complex.I := by
      funext t
      rw [hf, hexp, smul_eq_mul]
      push_cast
      ring
    obtain ⟨h₃, h₄⟩ := h (-k) (fun h => h₂ (by omega)) fun h => h₁ (by omega)
    have hi₁ : Continuous fun t : ℝ => ((Real.cos ((-k : ℤ) * t) * g t : ℝ) : ℂ) := by fun_prop
    have hi₂ : Continuous fun t : ℝ => ((Real.sin ((-k : ℤ) * t) * g t : ℝ) : ℂ) * Complex.I := by
      fun_prop
    rw [e, intervalIntegral.integral_add (hi₁.intervalIntegrable _ _)
      (hi₂.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, h₃, h₄]
    simp
  have hsupp : ∀ k ∉ ({1, -1} : Finset ℤ), fourierCoeff f k = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h0 k hk.1 hk.2
  have hval (t : ℝ) : (g t : ℂ) = fourierCoeff f 1 * fourier 1 (t : AddCircle (2 * Real.pi)) +
      fourierCoeff f (-1) * fourier (-1) (t : AddCircle (2 * Real.pi)) := by
    have h₁ := has_pointwise_sum_fourier_series_of_summable
      (summable_of_ne_finset_zero hsupp) (t : AddCircle (2 * Real.pi))
    have h₂ := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := ({1, -1} : Finset ℤ))
      (f := fun i => fourierCoeff f i • fourier i (t : AddCircle (2 * Real.pi)))
      fun k hk => by rw [hsupp k hk, zero_smul]
    rw [← hf, h₁.unique h₂, Finset.sum_pair (by decide)]
    rfl
  have key : (g t : ℂ) = Real.cos t * g 0 + Real.sin t * g (Real.pi / 2) := by
    rw [hval t, hval 0, hval (Real.pi / 2)]
    simp only [hexp]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg,
      Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    linear_combination (- (fourierCoeff f 1 + fourierCoeff f (-1)) * 0 : ℂ) * Complex.I_sq
  exact_mod_cast key

/-! ### Isotropy groups of pairs of vectors -/

section Rep

variable {n : ℕ} (hn : 2 ≤ n) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V))

/-- **The isotropy groups of `V` are those of pairs of vectors of `ℝⁿ`**, that is, they are
conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`. -/
def IsPairRep : Prop :=
  ∀ v, ∃ M : FramePair n, ∀ g, ρ g v = v ↔ g • M = M

variable {ρ} (hV : IsPairRep ρ)

include hV in
/-- **A vector fixed by `O(n - 2)` and by a nontrivial rotation is fixed by `O(n)`.** -/
theorem IsPairRep.fixed_of_rotation {v : V} (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v)
    {α : ℝ} (hα : Real.cos α ≠ 1) (hv : ρ (planeRotation hn α) v = v)
    (g : orthogonalGroup (Fin n) ℝ) : ρ g v = v := by
  obtain ⟨M, hM⟩ := hV v
  have key (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ A ∈ orthogonalStabilizer n 2, A • x = x)
      (hx' : planeRotation hn α • x = x) : x = 0 := by
    have h₁ := eq_of_forall_orthogonalStabilizer_two hn hx
    rw [planeRotation_smul] at hx'
    have h₂ := inner_sigmaE0_planeRotFun hn α x
    have h₃ := inner_sigmaE1_planeRotFun hn α x
    rw [hx'] at h₂ h₃
    set a := ⟪sigmaE0 hn, x⟫
    set b := ⟪sigmaE1 hn, x⟫
    have h₄ : (2 - 2 * Real.cos α) * (a ^ 2 + b ^ 2) = 0 := by
      linear_combination 2 * a * h₂ + 2 * b * h₃
    have h₅ := (mul_eq_zero.1 h₄).resolve_left fun h => hα (by linarith)
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [h₁, ha, hb, zero_smul, zero_smul, add_zero]
  have h₀ := (hM _).1 hv
  have : M = 0 := Prod.ext
    (key _ (fun A hA => congrArg Prod.fst ((hM A).1 (h A hA))) (congrArg Prod.fst h₀))
    (key _ (fun A hA => congrArg Prod.snd ((hM A).1 (h A hA))) (congrArg Prod.snd h₀))
  rw [hM, this, smul_zero]

include hV in
/-- **A vector fixed by `O(n - 2)` and by the reflection `e₁ ↦ -e₁` is fixed by `O(n - 1)`.** -/
theorem IsPairRep.fixed_of_flip {v : V} (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v)
    (hv : ρ (planeFlip hn) v = v) {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n 1) : ρ A v = v := by
  obtain ⟨M, hM⟩ := hV v
  have key (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ A ∈ orthogonalStabilizer n 2, A • x = x)
      (hx' : planeFlip hn • x = x) : A • x = x := by
    have h₁ := eq_of_forall_orthogonalStabilizer_two hn hx
    have h₂ : ⟪sigmaE1 hn, x⟫ = 0 := by
      have h₃ := inner_orthogonalGroup_smul (planeFlip hn) (sigmaE1 hn) x
      rw [planeFlip_smul_sigmaE1, hx', inner_neg_left] at h₃
      linarith
    rw [h₁, h₂, zero_smul, add_zero, smul_comm, (mem_orthogonalStabilizer_one_iff hn).1 hA]
  have h₀ := (hM _).1 hv
  exact (hM A).2 (Prod.ext
    (key _ (fun A hA => congrArg Prod.fst ((hM A).1 (h A hA))) (congrArg Prod.fst h₀))
    (key _ (fun A hA => congrArg Prod.snd ((hM A).1 (h A hA))) (congrArg Prod.snd h₀)))

variable [FiniteDimensional ℝ V] (hρ : ∀ v, Continuous fun g => ρ g v)

include hV hρ in
/-- **Rotations act with one frequency**: `ρ(R(t)) v = cos t v + sin t ρ(R(π/2)) v` when `v` is
fixed by `O(n - 2)` and `ρ(R(π)) v = -v`. -/
theorem IsPairRep.rotation {v : V} (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v)
    (hv : ρ (planeRotation hn Real.pi) v = -v) (t : ℝ) :
    ρ (planeRotation hn t) v =
      Real.cos t • v + Real.sin t • ρ (planeRotation hn (Real.pi / 2)) v := by
  let u : ℝ → V := fun t => ρ (planeRotation hn t) v
  have hu : Continuous u := (hρ v).comp (continuous_planeRotation hn)
  have hadd (s t : ℝ) : ρ (planeRotation hn s) (u t) = u (t + s) := by
    change _ = ρ _ v
    rw [add_comm, planeRotation_add, map_mul]
    rfl
  have hper : Function.Periodic u (2 * Real.pi) := fun t => by
    rw [two_mul, ← add_assoc, ← hadd, ← hadd]
    have h₁ (t : ℝ) : ρ (planeRotation hn Real.pi) (u t) = -u t := by
      rw [hadd, add_comm, ← hadd]
      change ρ _ (ρ _ v) = _
      rw [hv, map_neg]
    rw [h₁, map_neg, h₁, neg_neg]
  -- the coefficients of index different from `±1` vanish
  have hz (c : ℝ → ℝ) (hc : Continuous c) (s : ℝ) (hs : Real.cos s ≠ 1)
      (hcs : ∀ t, c (t + s) = c t) (hcp : Function.Periodic c (2 * Real.pi)) :
      ∫ t in (0 : ℝ)..2 * Real.pi, c t • u t = 0 := by
    have hi : IntervalIntegrable (fun t => c t • u t) volume 0 (2 * Real.pi) :=
      (hc.smul hu).intervalIntegrable _ _
    have hcomm (g : orthogonalGroup (Fin n) ℝ) :
        ρ g (∫ t in (0 : ℝ)..2 * Real.pi, c t • u t) =
          ∫ t in (0 : ℝ)..2 * Real.pi, c t • ρ g (u t) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
      exact intervalIntegral.integral_congr fun t _ => map_smul _ _ _
    have h₁ : ∀ A ∈ orthogonalStabilizer n 2, ρ A (∫ t in (0 : ℝ)..2 * Real.pi, c t • u t) =
        ∫ t in (0 : ℝ)..2 * Real.pi, c t • u t := fun A hA => by
      rw [hcomm]
      refine intervalIntegral.integral_congr fun t _ => congrArg (c t • ·) ?_
      change (ρ A * ρ (planeRotation hn t)) v = ρ (planeRotation hn t) v
      rw [← map_mul, planeRotation_commute hn hA, map_mul]
      exact congrArg _ (h A hA)
    have h₂ : ρ (planeRotation hn s) (∫ t in (0 : ℝ)..2 * Real.pi, c t • u t) =
        ∫ t in (0 : ℝ)..2 * Real.pi, c t • u t := by
      rw [hcomm]
      have h₃ : ∀ t, c t • ρ (planeRotation hn s) (u t) = c (t + s) • u (t + s) := fun t => by
        rw [hadd, hcs]
      have h₄ : Function.Periodic (fun t => c t • u t) (2 * Real.pi) := fun t => by
        change c _ • u _ = _
        rw [hcp, hper]
      rw [intervalIntegral.integral_congr fun t _ => h₃ t,
        intervalIntegral.integral_comp_add_right (fun t => c t • u t) s, zero_add,
        add_comm (2 * Real.pi) s, h₄.intervalIntegral_add_eq s 0, zero_add]
    have h₅ := hV.fixed_of_rotation hn h₁ hs h₂ (planeRotation hn Real.pi)
    have h₆ : ρ (planeRotation hn Real.pi) (∫ t in (0 : ℝ)..2 * Real.pi, c t • u t) =
        -∫ t in (0 : ℝ)..2 * Real.pi, c t • u t := by
      rw [hcomm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hadd, add_comm, ← hadd]
      change c t • ρ _ (ρ _ v) = _
      rw [hv, map_neg, smul_neg]
    rw [h₅] at h₆
    exact eq_zero_of_eq_neg_self h₆
  have hk (k : ℤ) (h₁ : k ≠ 1) (h₂ : k ≠ -1) :
      ∃ s : ℝ, Real.cos s ≠ 1 ∧ ∃ m : ℤ, (k : ℝ) * s = m * (2 * Real.pi) := by
    by_cases h₀ : k = 0
    · exact ⟨Real.pi, by rw [Real.cos_pi]; norm_num, 0, by simp [h₀]⟩
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast h₀
      refine ⟨2 * Real.pi / k, fun h => ?_, 1, by field_simp; simp⟩
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h
      have h₃ : (m * k : ℤ) = 1 := by
        have : ((m * k : ℤ) : ℝ) = 1 := by
          push_cast
          have hπ := Real.pi_ne_zero
          field_simp at hm
          linarith
        exact_mod_cast this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h₃ with h | h
      · exact h₁ h.2
      · exact h₂ h.2
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  have h₁ := eq_cos_add_sin_of_fourier (g := fun t => ℓ (u t)) (ℓ.continuous.comp hu)
    (fun t => congrArg ℓ (hper t)) (fun k h₁ h₂ => ?_) t
  · refine h₁.trans ?_
    have h₂ : u 0 = v := by
      change ρ _ v = v
      rw [planeRotation_zero, map_one]
      rfl
    rw [map_add, map_smul, map_smul, h₂]
    rfl
  · obtain ⟨s, hs, m, hm⟩ := hk k h₁ h₂
    have key (c : ℝ → ℝ) (hc : Continuous c) (h : ∫ t in (0 : ℝ)..2 * Real.pi, c t • u t = 0) :
        ∫ t in (0 : ℝ)..2 * Real.pi, c t * ℓ (u t) = 0 := by
      have h₃ : ∫ t in (0 : ℝ)..2 * Real.pi, ℓ (c t • u t) =
          ℓ (∫ t in (0 : ℝ)..2 * Real.pi, c t • u t) :=
        ContinuousLinearMap.intervalIntegral_comp_comm ℓ
          ((hc.smul hu).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      rw [h, map_zero] at h₃
      refine Eq.trans ?_ h₃
      exact intervalIntegral.integral_congr fun t _ => (map_smul ℓ _ _).symm
    constructor
    · refine key _ (by fun_prop) (hz _ (by fun_prop) s hs (fun t => ?_) fun t => ?_)
      · rw [mul_add, hm, Real.cos_add_int_mul_two_pi]
      · rw [mul_add, Real.cos_add_int_mul_two_pi]
    · refine key _ (by fun_prop) (hz _ (by fun_prop) s hs (fun t => ?_) fun t => ?_)
      · rw [mul_add, hm, Real.sin_add_int_mul_two_pi]
      · rw [mul_add, Real.sin_add_int_mul_two_pi]

/-! ### Fixed vectors -/

variable (ρ) in
/-- The space `V^G` of the fixed vectors. -/
def fixedVectors : Submodule ℝ V where
  carrier := {v | ∀ g, ρ g v = v}
  add_mem' hv hw g := by rw [map_add, hv, hw]
  zero_mem' g := map_zero _
  smul_mem' c v hv g := by rw [map_smul, hv]

variable (ρ) in
/-- The space `F` of the vectors fixed by `O(n - 1)` on which `R(π)` is `-1`. -/
def oddVectors : Submodule ℝ V where
  carrier := {v | (∀ A ∈ orthogonalStabilizer n 1, ρ A v = v) ∧
    ρ (planeRotation hn Real.pi) v = -v}
  add_mem' hv hw := ⟨fun A hA => by rw [map_add, hv.1 A hA, hw.1 A hA], by
    rw [map_add, hv.2, hw.2, neg_add]⟩
  zero_mem' := ⟨fun A _ => map_zero _, by rw [map_zero, neg_zero]⟩
  smul_mem' c v hv := ⟨fun A hA => by rw [map_smul, hv.1 A hA], by rw [map_smul, hv.2, smul_neg]⟩

omit [FiniteDimensional ℝ V] in
theorem mem_fixedVectors {v : V} : v ∈ fixedVectors ρ ↔ ∀ g, ρ g v = v :=
  Iff.rfl

omit [FiniteDimensional ℝ V] in
theorem mem_oddVectors {v : V} : v ∈ oddVectors hn ρ ↔
    (∀ A ∈ orthogonalStabilizer n 1, ρ A v = v) ∧ ρ (planeRotation hn Real.pi) v = -v :=
  Iff.rfl

omit [FiniteDimensional ℝ V] in
theorem oddVectors_fixed_two {v : V} (hv : v ∈ oddVectors hn ρ) :
    ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v :=
  fun A hA => hv.1 A (orthogonalStabilizer_two_le_one hn hA)

/-- `R(π)² = 1`. -/
theorem planeRotation_pi_mul_self : planeRotation hn Real.pi * planeRotation hn Real.pi = 1 := by
  refine orthogonalGroup_ext fun v => ?_
  rw [← planeRotation_add, planeRotation_smul, one_smul, planeRotFun, ← two_mul, Real.cos_two_pi,
    Real.sin_two_pi]
  module

omit [FiniteDimensional ℝ V] in
include hV in
/-- `v + ρ(R(π)) v` is fixed by `O(n)` when `v` is fixed by `O(n - 2)`. -/
theorem IsPairRep.add_rotation_mem {v : V} (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v) :
    v + ρ (planeRotation hn Real.pi) v ∈ fixedVectors ρ := by
  refine fun g => hV.fixed_of_rotation hn (fun A hA => ?_) (α := Real.pi)
    (by rw [Real.cos_pi]; norm_num) ?_ g
  · have h₁ : ρ A (ρ (planeRotation hn Real.pi) v) = ρ (planeRotation hn Real.pi) (ρ A v) := by
      change (ρ A * ρ _) v = (ρ _ * ρ A) v
      rw [← map_mul, ← map_mul, planeRotation_commute hn hA]
    rw [map_add, h₁, h A hA]
  · have h₁ : ρ (planeRotation hn Real.pi) (ρ (planeRotation hn Real.pi) v) = v := by
      change (ρ _ * ρ _) v = v
      rw [← map_mul, planeRotation_pi_mul_self, map_one]
      rfl
    rw [map_add, h₁, add_comm]

omit [FiniteDimensional ℝ V] in
include hV in
/-- **The vectors fixed by `O(n - 1)`** are the sums of fixed vectors and vectors of `F`. -/
theorem IsPairRep.sub_rotation_mem {v : V} (h : ∀ A ∈ orthogonalStabilizer n 1, ρ A v = v) :
    v - (1 / 2 : ℝ) • (v + ρ (planeRotation hn Real.pi) v) ∈ oddVectors hn ρ := by
  have h₀ := hV.add_rotation_mem hn (v := v)
    fun A hA => h A (orthogonalStabilizer_two_le_one hn hA)
  have h₁ : ρ (planeRotation hn Real.pi) (ρ (planeRotation hn Real.pi) v) = v := by
    change (ρ _ * ρ _) v = v
    rw [← map_mul, planeRotation_pi_mul_self, map_one]
    rfl
  refine ⟨fun A hA => by rw [map_sub, map_smul, h₀, h A hA], ?_⟩
  rw [map_sub, map_smul, h₀]
  module

/-! ### The equivariant map of a vector of `F` -/

/-- Pairs of vectors are carried to the plane of `e₀, e₁`. -/
theorem exists_smul_mem_plane (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ (g : orthogonalGroup (Fin n) ℝ) (a b c d : ℝ),
      g • x = a • sigmaE0 hn + b • sigmaE1 hn ∧ g • y = c • sigmaE0 hn + d • sigmaE1 hn := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := (x, y))
    (M' := gramSection hn (pairGram (x, y))) (pairGram_gramSection hn (pairGram_mem _)).symm
  exact ⟨g, _, _, _, _, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

/-- Each vector is a nonnegative multiple of `g e₀` for some `g ∈ O(n)`. -/
theorem exists_eq_smul_sigmaE0 (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (g : orthogonalGroup (Fin n) ℝ) (r : ℝ), 0 ≤ r ∧ x = r • g • sigmaE0 hn := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hx : x = 0
  · exact ⟨1, 0, le_rfl, by rw [hx, zero_smul]⟩
  · have hx' := norm_ne_zero_iff.2 hx
    obtain ⟨g, hg⟩ := exists_orthogonalGroup_smul_eq_of_norm (v := sigmaE0 hn) (w := ‖x‖⁻¹ • x)
      (norm_sigmaE0 hn) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'])
    exact ⟨g, ‖x‖, norm_nonneg x, by rw [hg, smul_inv_smul₀ hx']⟩

include hV hρ in
/-- **The equivariant linear map of `v ∈ F`**: `ℝⁿ → V` with `e₀ ↦ v`. -/
theorem IsPairRep.exists_map {v : V} (hv : v ∈ oddVectors hn ρ) :
    ∃ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V, f (sigmaE0 hn) = v ∧
      ∀ (g : orthogonalGroup (Fin n) ℝ) x, f (g • x) = ρ g (f x) := by
  choose γ r hr hγ using exists_eq_smul_sigmaE0 hn
  let φ : EuclideanSpace ℝ (Fin n) → V := fun x => r x • ρ (γ x) v
  -- `φ(s g e₀) = s ρ(g) v` for `s ≥ 0`
  have h₁ (s : ℝ) (hs : 0 ≤ s) (g : orthogonalGroup (Fin n) ℝ) :
      φ (s • g • sigmaE0 hn) = s • ρ g v := by
    set x := s • g • sigmaE0 hn with hx
    have h₂ : r x = s := by
      have h₃ := congrArg norm (hγ x)
      have h₄ : ‖x‖ = s := by
        rw [hx, norm_smul, norm_orthogonalGroup_smul, norm_sigmaE0, mul_one, Real.norm_of_nonneg hs]
      rw [h₄, norm_smul, norm_orthogonalGroup_smul, norm_sigmaE0, mul_one,
        Real.norm_of_nonneg (hr x)] at h₃
      exact h₃.symm
    change r x • ρ (γ x) v = _
    rw [h₂]
    rcases hs.eq_or_lt with h | h
    · rw [← h, zero_smul, zero_smul]
    · congr 1
      have h₃ := hγ x
      rw [h₂] at h₃
      have h₄ : g • sigmaE0 hn = γ x • sigmaE0 hn := smul_right_injective _ h.ne' h₃
      have h₅ : g⁻¹ * γ x ∈ orthogonalStabilizer n 1 := (mem_orthogonalStabilizer_one_iff hn).2 (by
        rw [mul_smul, ← h₄, inv_smul_smul])
      have h₆ := hv.1 _ h₅
      rw [← h₆]
      change ρ (γ x) (ρ _ v) = (ρ g * ρ _) v
      rw [h₆, ← map_mul, mul_inv_cancel_left]
  have h₂ (g : orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      φ (g • x) = ρ g (φ x) := by
    have e : g • x = r x • (g * γ x) • sigmaE0 hn := by
      conv_lhs => rw [hγ x]
      rw [smul_comm, mul_smul]
    rw [e, h₁ _ (hr x), map_mul]
    exact (map_smul (ρ g) _ _).symm
  set J := ρ (planeRotation hn (Real.pi / 2)) v
  have h₃ (a b : ℝ) : φ (a • sigmaE0 hn + b • sigmaE1 hn) = a • v + b • J := by
    let z : ℂ := ⟨a, b⟩
    have ha : a = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have hb : b = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
    have e : a • sigmaE0 hn + b • sigmaE1 hn = ‖z‖ • planeRotation hn z.arg • sigmaE0 hn := by
      rw [planeRotation_smul_sigmaE0, smul_add, smul_smul, smul_smul, ← ha, ← hb]
    rw [e, h₁ _ (norm_nonneg z), hV.rotation hn hρ (oddVectors_fixed_two hn hv) hv.2, smul_add,
      smul_smul, smul_smul, ← ha, ← hb]
  have hinj (g : orthogonalGroup (Fin n) ℝ) : Function.Injective (ρ g) := fun x y h => by
    have := congrArg (ρ g⁻¹) h
    change (ρ g⁻¹ * ρ g) x = (ρ g⁻¹ * ρ g) y at this
    rwa [← map_mul, inv_mul_cancel, map_one] at this
  refine ⟨{ toFun := φ, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, ?_, h₂⟩
  · obtain ⟨g, a, b, c, d, hx, hy⟩ := exists_smul_mem_plane hn x y
    refine hinj g ?_
    rw [map_add, ← h₂, ← h₂, ← h₂, smul_add, hx, hy, h₃, h₃]
    have : a • sigmaE0 hn + b • sigmaE1 hn + (c • sigmaE0 hn + d • sigmaE1 hn) =
        (a + c) • sigmaE0 hn + (b + d) • sigmaE1 hn := by module
    rw [this, h₃]
    module
  · obtain ⟨g, a, b, -, -, hx, -⟩ := exists_smul_mem_plane hn x 0
    refine hinj g ?_
    change ρ g (φ (c • x)) = ρ g (c • φ x)
    rw [← h₂, map_smul, ← h₂, smul_comm g, hx, h₃, smul_add, smul_smul, smul_smul, h₃]
    module
  · change φ (sigmaE0 hn) = v
    have := h₃ 1 0
    rwa [one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero] at this

end Rep

/-! ### The structure of the representation -/

section Structure

/-- **The reflection in the hyperplane orthogonal to a unit vector `e`.** -/
theorem exists_smul_reflection {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ s : orthogonalGroup (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      x - s • x = (2 * ⟪e, x⟫) • e := by
  obtain ⟨s, hs⟩ := exists_orthogonalGroup_smul_eq
    (Submodule.reflection (Submodule.span ℝ {e})ᗮ)
  refine ⟨s, fun x => ?_⟩
  rw [hs, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
  module

variable {n : ℕ} (hn : 2 ≤ n) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V)} (hV : IsPairRep ρ)
  (hρ : ∀ v, Continuous fun g => ρ g v) (hi : ∀ g v w, ⟪ρ g v, ρ g w⟫ = ⟪v, w⟫)

include hV hi in
/-- **`V^G` and `F` generate `V`**: an invariant subspace containing them is `V`. -/
theorem IsPairRep.eq_top {R : Submodule ℝ V} (hR : ∀ g, ∀ v ∈ R, ρ g v ∈ R)
    (h₁ : fixedVectors ρ ≤ R) (h₂ : oddVectors hn ρ ≤ R) : R = ⊤ := by
  have hinv (g : orthogonalGroup (Fin n) ℝ) (v : V) : ρ g (ρ g⁻¹ v) = v := by
    change (ρ g * ρ g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hU (g : orthogonalGroup (Fin n) ℝ) {v : V} (hv : v ∈ Rᗮ) : ρ g v ∈ Rᗮ := fun w hw => by
    rw [← hinv g w, hi]
    exact hv _ (hR _ w hw)
  have h0 {v : V} (hv : v ∈ R) (hv' : v ∈ Rᗮ) : v = 0 := inner_self_eq_zero.1 (hv' v hv)
  -- a vector of the complement fixed by `O(n - 2)` vanishes
  have key {v : V} (hv : v ∈ Rᗮ) (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v) : v = 0 := by
    have hπ {v : V} (hv : v ∈ Rᗮ) (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v) :
        ρ (planeRotation hn Real.pi) v = -v :=
      (neg_eq_of_add_eq_zero_right (h0 (h₁ (hV.add_rotation_mem hn h))
        (Rᗮ.add_mem hv (hU _ hv)))).symm
    have hτ₂ : ∀ A ∈ orthogonalStabilizer n 2, A * planeFlip hn = planeFlip hn * A := by
      intro A hA
      obtain ⟨hA₀, hA₁⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hA
      refine orthogonalGroup_ext fun x => ?_
      have h₃ : ⟪sigmaE1 hn, A • x⟫ = ⟪sigmaE1 hn, x⟫ := by
        conv_lhs => rw [← hA₁]
        exact inner_orthogonalGroup_smul A _ _
      rw [mul_smul, mul_smul, planeFlip_smul, planeFlip_smul, planeFlipFun, planeFlipFun, smul_sub,
        smul_comm A, hA₁, h₃]
    have hττ : planeFlip hn * planeFlip hn = 1 := planeFlip_mul_self hn
    -- the reflection `e₁ ↦ -e₁` is `-1`
    have hτ {v : V} (hv : v ∈ Rᗮ) (h : ∀ A ∈ orthogonalStabilizer n 2, ρ A v = v) :
        ρ (planeFlip hn) v = -v := by
      have h₃ : ∀ A ∈ orthogonalStabilizer n 2, ρ A (ρ (planeFlip hn) v) = ρ (planeFlip hn) v :=
        fun A hA => by
          change (ρ A * ρ _) v = _
          rw [← map_mul, hτ₂ A hA, map_mul]
          exact congrArg _ (h A hA)
      have h₄ : v + ρ (planeFlip hn) v ∈ Rᗮ := Rᗮ.add_mem hv (hU _ hv)
      have h₅ : ∀ A ∈ orthogonalStabilizer n 2,
          ρ A (v + ρ (planeFlip hn) v) = v + ρ (planeFlip hn) v := fun A hA => by
        rw [map_add, h A hA, h₃ A hA]
      have h₆ : ρ (planeFlip hn) (v + ρ (planeFlip hn) v) = v + ρ (planeFlip hn) v := by
        have : ρ (planeFlip hn) (ρ (planeFlip hn) v) = v := by
          change (ρ _ * ρ _) v = v
          rw [← map_mul, hττ, map_one]
          rfl
        rw [map_add, this, add_comm]
      exact (neg_eq_of_add_eq_zero_right (h0 (h₂ ⟨fun A hA => hV.fixed_of_flip hn h₅ h₆ hA,
        hπ h₄ h₅⟩) h₄)).symm
    -- so `R(π/2) v` is fixed by the reflection
    let w := ρ (planeRotation hn (Real.pi / 2)) v
    have hw : w ∈ Rᗮ := hU _ hv
    have hw₂ : ∀ A ∈ orthogonalStabilizer n 2, ρ A w = w := fun A hA => by
      change (ρ A * ρ _) v = _
      rw [← map_mul, planeRotation_commute hn hA, map_mul]
      exact congrArg _ (h A hA)
    have h₃ : ρ (planeFlip hn) w = w := by
      have e : planeFlip hn * planeRotation hn (Real.pi / 2) =
          planeRotation hn (Real.pi / 2) * (planeRotation hn Real.pi * planeFlip hn) := by
        rw [planeFlip_mul_planeRotation, ← mul_assoc, ← planeRotation_add]
        have : planeRotation hn (Real.pi / 2 + Real.pi) = planeRotation hn (-(Real.pi / 2)) := by
          have h₄ := planeRotation_pi_mul_self hn
          rw [← planeRotation_add] at h₄
          rw [show Real.pi / 2 + Real.pi = -(Real.pi / 2) + (Real.pi + Real.pi) by ring,
            planeRotation_add, h₄, mul_one]
        rw [this]
      change (ρ _ * ρ _) v = _
      rw [← map_mul, e, map_mul, map_mul]
      change ρ _ (ρ _ (ρ _ v)) = _
      rw [hτ hv h, map_neg, hπ hv h, neg_neg]
    have h₄ : w = 0 := eq_zero_of_eq_neg_self (h₃.symm.trans (hτ hw hw₂))
    have h₅ : ⟪w, w⟫ = ⟪v, v⟫ := hi _ v v
    rw [h₄, inner_zero_left] at h₅
    exact inner_self_eq_zero.1 h₅.symm
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨M, hM⟩ := hV v
  obtain ⟨g, a, b, c, d, hx, hy⟩ := exists_smul_mem_plane hn M.1 M.2
  have h₃ : ρ g v = 0 := key (hU g hv) fun A hA => by
    obtain ⟨hA₀, hA₁⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hA
    have h₄ : A • g • M = g • M := Prod.ext
      (by rw [Prod.smul_fst, Prod.smul_fst, hx, smul_add, smul_comm A, smul_comm A, hA₀, hA₁])
      (by rw [Prod.smul_snd, Prod.smul_snd, hy, smul_add, smul_comm A, smul_comm A, hA₀, hA₁])
    have h₅ : ρ (g⁻¹ * A * g) v = v := (hM _).2 (by
      rw [mul_smul, mul_smul, h₄, inv_smul_smul])
    have h₆ : A * g = g * (g⁻¹ * A * g) := by group
    change (ρ A * ρ g) v = _
    rw [← map_mul, h₆, map_mul]
    exact congrArg _ h₅
  have h₄ : ⟪ρ g v, ρ g v⟫ = ⟪v, v⟫ := hi _ v v
  rw [h₃, inner_zero_left] at h₄
  exact inner_self_eq_zero.1 h₄.symm

include hV hρ hi in
/-- **The representation is `V^G × (ℝⁿ × ℝⁿ)` when `dim F = 2`.** -/
theorem IsPairRep.exists_equiv (hF : finrank ℝ (oddVectors hn ρ) = 2) :
    ∃ Φ : (fixedVectors ρ × FramePair n) ≃ₗ[ℝ] V, (∀ u, Φ (u, 0) = u) ∧
      ∀ (g : orthogonalGroup (Fin n) ℝ) u M, Φ (u, g • M) = ρ g (Φ (u, M)) := by
  let b := finBasisOfFinrankEq ℝ (oddVectors hn ρ) hF
  obtain ⟨f₀, h₀, h₀'⟩ := hV.exists_map hn hρ (b 0).2
  obtain ⟨f₁, h₁, h₁'⟩ := hV.exists_map hn hρ (b 1).2
  let L : (fixedVectors ρ × FramePair n) →ₗ[ℝ] V :=
    (fixedVectors ρ).subtype.coprod (f₀.coprod f₁)
  have hL (u : fixedVectors ρ) (M : FramePair n) : L (u, M) = u + (f₀ M.1 + f₁ M.2) := rfl
  have hLg (g : orthogonalGroup (Fin n) ℝ) (u : fixedVectors ρ) (M : FramePair n) :
      L (u, g • M) = ρ g (L (u, M)) := by
    rw [hL, hL, map_add, map_add, u.2 g, Prod.smul_fst, Prod.smul_snd, h₀', h₁']
  have hsurj : LinearMap.range L = ⊤ := by
    refine hV.eq_top hn hi ?_ (fun u hu => ⟨(⟨u, hu⟩, 0), by rw [hL]; simp⟩) fun v hv => ?_
    · rintro g _ ⟨⟨u, M⟩, rfl⟩
      exact ⟨(u, g • M), hLg g u M⟩
    · have h₂ := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      rw [Fin.sum_univ_two] at h₂
      refine ⟨(0, (b.repr ⟨v, hv⟩ 0 • sigmaE0 hn, b.repr ⟨v, hv⟩ 1 • sigmaE0 hn)), ?_⟩
      rw [hL, map_smul, map_smul, h₀, h₁, ZeroMemClass.coe_zero, zero_add]
      exact h₂
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨u, M⟩ h => ?_
    -- the central element `-1`
    obtain ⟨m, hm⟩ := exists_orthogonalGroup_smul_eq (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin n)))
    have h₂ : L (u, m • M) = 0 := by rw [hLg, h, map_zero]
    rw [hL] at h h₂
    rw [Prod.smul_fst, Prod.smul_snd, hm, hm] at h₂
    change (u : V) + (f₀ (-M.1) + f₁ (-M.2)) = 0 at h₂
    rw [map_neg, map_neg] at h₂
    have hu : (u : V) = 0 := by
      have : (2 : ℝ) • (u : V) = 0 := by
        rw [two_smul]
        calc (u : V) + u = (u + (f₀ M.1 + f₁ M.2)) + (u + (-f₀ M.1 + -f₁ M.2)) := by abel
          _ = 0 := by rw [h, h₂, add_zero]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [hu, zero_add] at h
    -- the components in the direction of a unit vector `g e₀`
    have key (g : orthogonalGroup (Fin n) ℝ) :
        ⟪g • sigmaE0 hn, M.1⟫ = 0 ∧ ⟪g • sigmaE0 hn, M.2⟫ = 0 := by
      set e := g • sigmaE0 hn with he
      have he₁ : ‖e‖ = 1 := by rw [he, norm_orthogonalGroup_smul, norm_sigmaE0]
      obtain ⟨s, hs'⟩ := exists_smul_reflection he₁
      have h₃ : f₀ (M.1 - s • M.1) + f₁ (M.2 - s • M.2) = 0 := by
        rw [f₀.map_sub, f₁.map_sub, h₀', h₁']
        have : ρ s (f₀ M.1 + f₁ M.2) = 0 := by rw [h]; exact (ρ s).map_zero
        rw [(ρ s).map_add] at this
        calc _ = (f₀ M.1 + f₁ M.2) - (ρ s (f₀ M.1) + ρ s (f₁ M.2)) := by abel
          _ = 0 := by rw [h, this, sub_zero]
      rw [hs', hs', f₀.map_smul, f₁.map_smul, he, h₀', h₁', h₀, h₁, ← (ρ g).map_smul,
        ← (ρ g).map_smul, ← (ρ g).map_add] at h₃
      have h₄ : (2 * ⟪e, M.1⟫) • ((b 0 : oddVectors hn ρ) : V) +
          (2 * ⟪e, M.2⟫) • ((b 1 : oddVectors hn ρ) : V) = 0 := by
        have h₅ := hi g ((2 * ⟪e, M.1⟫) • ((b 0 : oddVectors hn ρ) : V) +
          (2 * ⟪e, M.2⟫) • ((b 1 : oddVectors hn ρ) : V)) ((2 * ⟪e, M.1⟫) •
            ((b 0 : oddVectors hn ρ) : V) + (2 * ⟪e, M.2⟫) • ((b 1 : oddVectors hn ρ) : V))
        rw [h₃, inner_zero_left] at h₅
        exact inner_self_eq_zero.1 h₅.symm
      have h₅ := (Fintype.linearIndependent_iff.1 b.linearIndependent)
        ![2 * ⟪e, M.1⟫, 2 * ⟪e, M.2⟫] (by
          rw [Fin.sum_univ_two]
          exact Subtype.ext h₄)
      exact ⟨(mul_eq_zero.1 (h₅ 0)).resolve_left two_ne_zero,
        (mul_eq_zero.1 (h₅ 1)).resolve_left two_ne_zero⟩
    have hz (x : EuclideanSpace ℝ (Fin n))
        (hx : ∀ g : orthogonalGroup (Fin n) ℝ, ⟪g • sigmaE0 hn, x⟫ = 0) : x = 0 := by
      obtain ⟨g, r, -, hr⟩ := exists_eq_smul_sigmaE0 hn x
      have h₃ : ⟪x, x⟫ = 0 := by
        nth_rewrite 1 [hr]
        rw [real_inner_smul_left, hx, mul_zero]
      exact inner_self_eq_zero.1 h₃
    exact Prod.ext (Subtype.ext hu) (Prod.ext (hz _ fun g => (key g).1) (hz _ fun g => (key g).2))
  refine ⟨LinearEquiv.ofBijective L ⟨hinj, LinearMap.range_eq_top.1 hsurj⟩, fun u => ?_, hLg⟩
  change L (u, 0) = u
  rw [hL]
  simp

end Structure

end TopComb
