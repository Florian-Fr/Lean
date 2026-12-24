module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Conformal.Liouville
public import TauCeti.Analysis.Complex.Conformal.EntireInjection

/-!
# Injective conformal maps of Euclidean spaces are similarities

Let `E` and `F` be Euclidean spaces of the same dimension `n ≥ 2`, and let `g : E → F` be an
injective map of class `C³` which is conformal at each point. Then `g x = r A x + a` for a number
`r > 0`, a linear isometry `A` and a vector `a`
(`TopComb.exists_eq_smul_add_of_injective_of_conformalAt`).

For `n ≥ 3` this is Liouville's theorem, and injectivity is not needed. For `n = 2` the map is
holomorphic or antiholomorphic on the plane
(`TopComb.differentiable_or_comp_conj_of_conformalAt`), and an injective entire function is affine.
-/

@[expose] public section

noncomputable section

open Module Complex ComplexConjugate

namespace TopComb

/-- **A `C¹` map of the plane which is conformal at each point is holomorphic or
antiholomorphic.** -/
theorem differentiable_or_comp_conj_of_conformalAt {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h)
    (hc : ∀ z, ConformalAt h z) :
    Differentiable ℂ h ∨ Differentiable ℂ (h ∘ conj) := by
  have hd : ∀ z, DifferentiableAt ℝ h z := fun z => hh.contDiffAt.differentiableAt one_ne_zero
  have hD := hh.continuous_fderiv one_ne_zero
  have ha : ∀ v, Continuous fun z => fderiv ℝ h z v := fun v => hD.clm_apply continuous_const
  let S : Set ℂ := {z | fderiv ℝ h z I = I * fderiv ℝ h z 1}
  let T : Set ℂ := {z | fderiv ℝ h z I = -(I * fderiv ℝ h z 1)}
  have hS : IsClosed S := isClosed_eq (ha I) (continuous_const.mul (ha 1))
  have hT : IsClosed T := isClosed_eq (ha I) (continuous_const.mul (ha 1)).neg
  have hST : Sᶜ = T := by
    ext z
    have hi := conformalAt_iff_isConformalMap_fderiv.1 (hc z)
    have h0 : fderiv ℝ h z 1 ≠ 0 := fun h0 =>
      one_ne_zero (hi.injective (h0.trans (map_zero _).symm))
    constructor
    · intro hz
      rcases hi.is_complex_or_conj_linear with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine absurd ?_ hz
        change fderiv ℝ h z I = I * fderiv ℝ h z 1
        rw [← hm]
        change m I = I * m 1
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      · have h1 : ∀ v, m v = fderiv ℝ h z (conj v) := fun v => DFunLike.congr_fun hm v
        change fderiv ℝ h z I = -(I * fderiv ℝ h z 1)
        have h2 := h1 (conj I)
        have h3 := h1 (conj 1)
        rw [conj_conj] at h2 h3
        rw [← h2, ← h3, conj_I, map_neg, map_one, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    · intro hz hz'
      have h1 : I * fderiv ℝ h z 1 = -(I * fderiv ℝ h z 1) := hz'.symm.trans hz
      exact mul_ne_zero I_ne_zero h0 (self_eq_neg.1 h1)
  have hcl : IsClopen S := ⟨hS, by rw [← isClosed_compl_iff, hST]; exact hT⟩
  rcases isClopen_iff.1 hcl with h0 | h0
  · refine .inr fun z => differentiableAt_complex_iff_differentiableAt_real.2 ?_
    have hz : conj z ∈ T := by rw [← hST, h0, Set.compl_empty]; trivial
    have hg : HasFDerivAt (h ∘ conj) ((fderiv ℝ h (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ)) z :=
      (hd (conj z)).hasFDerivAt.comp z conjCLE.hasFDerivAt
    refine ⟨hg.differentiableAt, ?_⟩
    rw [hg.fderiv]
    change fderiv ℝ h (conj z) (conj I) = I • fderiv ℝ h (conj z) (conj 1)
    rw [conj_I, map_one, map_neg, smul_eq_mul, neg_eq_iff_eq_neg]
    exact hz
  · refine .inl fun z => differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd z, ?_⟩
    have hz : z ∈ S := h0 ▸ Set.mem_univ z
    exact hz

/-- The map `z ↦ a z + b` of the plane with `a ≠ 0` is a similarity. -/
theorem exists_smul_linearIsometry_eq_mul {a : ℂ} (ha : a ≠ 0) :
    ∃ (r : ℝ) (A : ℂ →ₗᵢ[ℝ] ℂ), 0 < r ∧ ∀ z, a * z = r • A z := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  refine ⟨‖a‖, ⟨((‖a‖ : ℂ)⁻¹ * a) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ), fun z => ?_⟩,
    norm_pos_iff.2 ha, fun z => ?_⟩
  · change ‖((‖a‖ : ℂ)⁻¹ * a) * z‖ = ‖z‖
    rw [norm_mul, norm_mul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hn, one_mul]
  · change a * z = ‖a‖ • (((‖a‖ : ℂ)⁻¹ * a) * z)
    rw [real_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 hn), one_mul]

/-- An injective conformal map of the plane is a similarity. -/
theorem exists_eq_smul_add_of_injective_complex {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h)
    (hi : Function.Injective h) (hc : ∀ z, ConformalAt h z) :
    ∃ (r : ℝ) (A : ℂ →ₗᵢ[ℝ] ℂ) (b : ℂ), 0 < r ∧ ∀ z, h z = r • A z + b := by
  rcases differentiable_or_comp_conj_of_conformalAt hh hc with hd | hd
  · obtain ⟨a, b, ha, hab⟩ := hd.exists_eq_mul_add_of_injective hi
    obtain ⟨r, A, hr, hA⟩ := exists_smul_linearIsometry_eq_mul ha
    exact ⟨r, A, b, hr, fun z => by rw [hab, hA]⟩
  · obtain ⟨a, b, ha, hab⟩ :=
      hd.exists_eq_mul_add_of_injective (hi.comp (starRingEnd ℂ).injective)
    obtain ⟨r, A, hr, hA⟩ := exists_smul_linearIsometry_eq_mul ha
    refine ⟨r, A.comp conjLIE.toLinearIsometry, b, hr, fun z => ?_⟩
    have h1 := hab (conj z)
    rw [Function.comp_apply, conj_conj, hA] at h1
    exact h1

/-- A linear isometry is conformal at each point. -/
theorem conformalAt_linearIsometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →ₗᵢ[ℝ] W) (x : V) : ConformalAt L x :=
  ⟨L.toContinuousLinearMap, L.toContinuousLinearMap.hasFDerivAt, L.isConformalMap⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **An injective conformal map of class `C³` between Euclidean spaces of the same dimension
`n ≥ 2` is a similarity.** -/
theorem exists_eq_smul_add_of_injective_of_conformalAt (hE : 2 ≤ finrank ℝ E)
    (hEF : finrank ℝ E = finrank ℝ F) {g : E → F} (hg : ContDiff ℝ 3 g)
    (hi : Function.Injective g) (hc : ∀ x, ConformalAt g x) :
    ∃ (r : ℝ) (A : E →ₗᵢ[ℝ] F) (a : F), 0 < r ∧ ∀ x, g x = r • A x + a := by
  rcases hE.eq_or_lt with h2 | h3
  · let e : ℂ ≃ₗᵢ[ℝ] E := Complex.orthonormalBasisOneI.equiv (stdOrthonormalBasis ℝ E)
      (finCongr h2)
    let e' : ℂ ≃ₗᵢ[ℝ] F := Complex.orthonormalBasisOneI.equiv (stdOrthonormalBasis ℝ F)
      (finCongr (h2.trans hEF))
    obtain ⟨r, A, b, hr, hA⟩ := exists_eq_smul_add_of_injective_complex
      (h := e'.symm ∘ g ∘ e)
      ((e'.symm.contDiff.comp (hg.comp e.contDiff)).of_le (by norm_num))
      (e'.symm.injective.comp (hi.comp e.injective))
      (fun z => (conformalAt_linearIsometry e'.symm.toLinearIsometry _).comp z
        ((hc (e z)).comp z (conformalAt_linearIsometry e.toLinearIsometry z)))
    refine ⟨r, (e'.toLinearIsometry.comp A).comp e.symm.toLinearIsometry, e' b, hr, fun x => ?_⟩
    have h1 := congrArg e' (hA (e.symm x))
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply, e'.apply_symm_apply,
      map_add, map_smul] at h1
    exact h1
  · have : Nonempty E := ⟨0⟩
    obtain ⟨r, A, a, hr, h | ⟨b, hb, _⟩⟩ :=
      TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt h3 hEF
        hg.contDiffOn isOpen_univ isConnected_univ fun x _ => hc x
    · exact ⟨r, A, a, hr, fun x => h x trivial⟩
    · exact absurd trivial hb

end TopComb
