module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TopComb.KTheory.EquivariantThom.UnitSphere

/-!
# The unit sphere as a quantized space

Let `W` be a hermitian space of dimension `d ≥ 1`. The space `TopComb.UnitSphere.ProjSpace W` of the
lines in `W` is the quotient of the unit sphere by the scalars of norm one. The kernels
`Kₙ(s, t) = C(n + d - 1, d - 1) ⟪s, t⟫ⁿ` define a quantization of the unit sphere over this space:
their `L¹`-norms are at most `2 ^ (d - 1)`, and they are concentrated on the pairs of unit vectors
on the same line. The quantization is invariant under unitary actions of groups.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter
open scoped ComplexConjugate InnerProductSpace

namespace TopComb.UnitSphere

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### The space of the lines -/

/-- The operator `u ↦ ⟪s, u⟫ s`, the projection onto the line of the unit vector `s`. -/
def lineProjection (s : UnitSphere W) : W →L[ℂ] W := (innerSL ℂ (s : W)).smulRight (s : W)

theorem lineProjection_apply (s : UnitSphere W) (u : W) :
    lineProjection s u = ⟪(s : W), u⟫_ℂ • (s : W) := rfl

theorem inner_coe_self (s : UnitSphere W) : ⟪(s : W), (s : W)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_coe]
  simp

theorem lineProjection_eq_iff_smul {s t : UnitSphere W} :
    lineProjection s = lineProjection t ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ (s : W) = c • (t : W) := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (s : W)
    rw [lineProjection_apply, lineProjection_apply, inner_coe_self, one_smul] at h1
    refine ⟨_, ?_, h1⟩
    have h2 := congrArg norm h1
    rw [norm_smul, norm_coe, norm_coe, mul_one] at h2
    exact h2.symm
  · rintro ⟨c, hc, h⟩
    ext u
    have h1 : conj c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
      simp
    rw [lineProjection_apply, lineProjection_apply, h, inner_smul_left, smul_smul, mul_right_comm,
      h1, one_mul]

theorem norm_inner_le (s t : UnitSphere W) : ‖⟪(s : W), (t : W)⟫_ℂ‖ ≤ 1 := by
  have := norm_inner_le_norm (𝕜 := ℂ) (s : W) (t : W)
  rwa [norm_coe, norm_coe, one_mul] at this

theorem lineProjection_eq_iff_inner {s t : UnitSphere W} :
    lineProjection s = lineProjection t ↔ ‖⟪(s : W), (t : W)⟫_ℂ‖ = 1 := by
  rw [lineProjection_eq_iff_smul]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [h, inner_smul_left, inner_coe_self, mul_one, RCLike.norm_conj, hc]
  · intro h
    have h1 := (norm_inner_eq_norm_iff (𝕜 := ℂ) (x := (t : W)) (y := (s : W))
      (norm_ne_zero_iff.1 (by rw [norm_coe]; exact one_ne_zero))
      (norm_ne_zero_iff.1 (by rw [norm_coe]; exact one_ne_zero))).1
      (by rw [norm_coe, norm_coe, one_mul, ← norm_inner_symm]; exact h)
    obtain ⟨c, -, hc⟩ := h1
    refine ⟨c, ?_, hc⟩
    have h2 := congrArg norm hc
    rw [norm_smul, norm_coe, norm_coe, mul_one] at h2
    exact h2.symm

theorem continuous_lineProjection : Continuous (lineProjection : UnitSphere W → W →L[ℂ] W) :=
  ((ContinuousLinearMap.smulRightL ℂ W W).continuous₂).comp
    (((innerSL ℂ).continuous.comp continuous_coe).prodMk continuous_coe)

variable (W) in
/-- The space of the lines in `W`, as a quotient of the unit sphere. -/
def ProjSpace : Type := Quotient (Setoid.ker (lineProjection : UnitSphere W → W →L[ℂ] W))

namespace ProjSpace

instance : TopologicalSpace (ProjSpace W) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (lineProjection (W := W)))))

/-- The line of a unit vector. -/
def mk (s : UnitSphere W) : ProjSpace W := Quotient.mk _ s

theorem mk_eq_iff {s t : UnitSphere W} : mk s = mk t ↔ lineProjection s = lineProjection t :=
  Quotient.eq

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk : UnitSphere W → ProjSpace W) :=
  isQuotientMap_quot_mk

theorem continuous_mk : Continuous (mk : UnitSphere W → ProjSpace W) := isQuotientMap_mk.continuous

theorem mk_surjective : Function.Surjective (mk : UnitSphere W → ProjSpace W) :=
  isQuotientMap_mk.surjective

/-- The projection onto a line. -/
def toOperator : ProjSpace W → W →L[ℂ] W := Quotient.lift lineProjection fun _ _ h ↦ h

theorem continuous_toOperator : Continuous (toOperator : ProjSpace W → W →L[ℂ] W) :=
  continuous_lineProjection.quotient_lift _

theorem toOperator_injective : Function.Injective (toOperator : ProjSpace W → W →L[ℂ] W) := by
  intro x y h
  obtain ⟨s, rfl⟩ := mk_surjective x
  obtain ⟨t, rfl⟩ := mk_surjective y
  exact mk_eq_iff.2 h

instance : T2Space (ProjSpace W) := .of_injective_continuous toOperator_injective
  continuous_toOperator

instance [FiniteDimensional ℂ W] : CompactSpace (ProjSpace W) :=
  inferInstanceAs (CompactSpace (Quotient (Setoid.ker (lineProjection (W := W)))))

end ProjSpace

/-! ### The estimates of the kernels -/

variable (W) in
theorem polyDim_le (n : ℕ) : (polyDim W n : ℝ) ≤ 2 ^ projDim W * polyDim W (n / 2) := by
  have key (N : ℕ) : (n + N).choose N ≤ 2 ^ N * (n / 2 + N).choose N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := Nat.add_one_mul_choose_eq (n + N) N
      have h2 := Nat.add_one_mul_choose_eq (n / 2 + N) N
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos N)
      calc (n + (N + 1)).choose (N + 1) * (N + 1) = (n + N + 1) * (n + N).choose N := h1.symm
        _ ≤ (2 * (n / 2 + N + 1)) * (2 ^ N * (n / 2 + N).choose N) := by
            gcongr
            omega
        _ = 2 ^ (N + 1) * ((n / 2 + N + 1) * (n / 2 + N).choose N) := by ring
        _ = 2 ^ (N + 1) * (n / 2 + (N + 1)).choose (N + 1) * (N + 1) := by
            rw [h2]
            exact (mul_assoc _ _ _).symm
  exact_mod_cast key (projDim W)

variable (W) in
/-- The dimensions grow slower than any exponential function. -/
theorem tendsto_polyDim_mul_pow {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun n ↦ (polyDim W n : ℝ) * r ^ n) atTop (nhds 0) := by
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (projDim W)
    (abs_lt.2 ⟨by linarith, h1⟩)).const_mul (((projDim W + 1) ^ projDim W : ℕ) : ℝ)
  rw [mul_zero] at h2
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← mul_assoc]
  gcongr
  have h3 : polyDim W n ≤ (projDim W + 1) ^ projDim W * n ^ projDim W := by
    rw [← mul_pow]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    nlinarith
  exact_mod_cast h3

variable [FiniteDimensional ℂ W] [Nontrivial W]

theorem integral_inner_mul_inner (n : ℕ) (s : UnitSphere W) :
    ∫ t : UnitSphere W,
      (polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n) * ⟪(t : W), (s : W)⟫_ℂ ^ n = 1 := by
  classical
  let b := stdOrthonormalBasis ℂ W
  have hD : (polyDim W n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (polyDim_pos n).ne'
  let I := Finset.univ.piAntidiag (ι := Fin (Module.finrank ℂ W)) n
  have h (t : UnitSphere W) : (polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n) * ⟪(t : W), (s : W)⟫_ℂ ^ n =
      ∑ α ∈ I, ∑ β ∈ I, (conj (coordMonomial b α s) *
        (polyDim W n * Nat.multinomial Finset.univ α) *
          (Nat.multinomial Finset.univ β * coordMonomial b β s)) *
          (conj (coordMonomial b β t) * coordMonomial b α t) := by
    have h2 : ⟪(t : W), (s : W)⟫_ℂ ^ n = ∑ β ∈ I, conj (coordMonomial b β t) *
        (Nat.multinomial Finset.univ β * coordMonomial b β s) := by
      refine mul_left_cancel₀ hD ((sum_monomials b n t s).symm.trans ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← sum_monomials b n s t, h2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hi (c : ℂ) (α β : Fin (Module.finrank ℂ W) → ℕ) :
      Integrable fun t ↦ c * (conj (coordMonomial b β t) * coordMonomial b α t) :=
    Quantization.integrable_of_continuous (continuous_const.mul
      ((Complex.continuous_conj.comp (continuous_coordMonomial b β)).mul
        (continuous_coordMonomial b α)))
  simp only [h]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hi _ α β]
  have h3 : ∀ α ∈ I, ∫ t : UnitSphere W, ∑ β ∈ I, (conj (coordMonomial b α s) *
      (polyDim W n * Nat.multinomial Finset.univ α) *
        (Nat.multinomial Finset.univ β * coordMonomial b β s)) *
          (conj (coordMonomial b β t) * coordMonomial b α t) =
      (polyDim W n : ℂ)⁻¹ * (conj (coordMonomial b α s) *
        ((polyDim W n * Nat.multinomial Finset.univ α) * coordMonomial b α s)) := by
    intro α hα
    rw [integral_finsetSum _ fun β _ ↦ hi _ α β]
    have hm : (Nat.multinomial Finset.univ α : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
    rw [Finset.sum_eq_single_of_mem α hα]
    · rw [integral_const_mul, integral_conj_monomial_mul b (Finset.mem_piAntidiag.1 hα).1
        (Finset.mem_piAntidiag.1 hα).1, ite_eq_left rfl]
      field_simp
    · intro β hβ h4
      rw [integral_const_mul, integral_conj_monomial_mul b (Finset.mem_piAntidiag.1 hβ).1
        (Finset.mem_piAntidiag.1 hα).1, ite_eq_right h4, mul_zero]
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, sum_monomials, inner_coe_self, one_pow, mul_one,
    inv_mul_cancel₀ hD]

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem continuous_inner_right (s : UnitSphere W) :
    Continuous fun t : UnitSphere W ↦ ⟪(s : W), (t : W)⟫_ℂ :=
  continuous_const.inner continuous_coe

theorem integral_norm_inner_pow (n : ℕ) (s : UnitSphere W) :
    ∫ t : UnitSphere W, ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * n) = (polyDim W n : ℝ)⁻¹ := by
  have hD : (polyDim W n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (polyDim_pos n).ne'
  have h := integral_inner_mul_inner n s
  have h1 (t : UnitSphere W) : (polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n) * ⟪(t : W), (s : W)⟫_ℂ ^ n =
      polyDim W n * ((‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [mul_assoc, ← mul_pow, ← inner_conj_symm (t : W) (s : W), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, pow_mul]
  simp only [h1] at h
  rw [integral_const_mul, integral_complex_ofReal] at h
  refine Complex.ofReal_injective ((eq_inv_of_mul_eq_one_right h).trans ?_)
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The kernels have bounded `L¹`-norms. -/
theorem integral_norm_kernel_le (n : ℕ) (s : UnitSphere W) :
    ∫ t : UnitSphere W, ‖(polyDim W n : ℂ) * ⟪(s : W), (t : W)⟫_ℂ ^ n‖ ≤ 2 ^ projDim W := by
  have hc := (continuous_inner_right s).norm
  calc ∫ t : UnitSphere W, ‖(polyDim W n : ℂ) * ⟪(s : W), (t : W)⟫_ℂ ^ n‖
      ≤ ∫ t : UnitSphere W, (polyDim W n : ℝ) * ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * (n / 2)) := by
        refine integral_mono (Quantization.integrable_of_continuous (continuous_const.mul
            ((continuous_inner_right s).pow n)).norm)
          (Quantization.integrable_of_continuous (continuous_const.mul (hc.pow _))) fun t ↦ ?_
        change ‖(polyDim W n : ℂ) * _‖ ≤ _
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one (norm_nonneg _) (norm_inner_le s t) (Nat.mul_div_le n 2)
    _ = polyDim W n * (polyDim W (n / 2) : ℝ)⁻¹ := by
        rw [integral_const_mul, integral_norm_inner_pow]
    _ ≤ 2 ^ projDim W := by
        have : (0 : ℝ) < polyDim W (n / 2) := Nat.cast_pos.2 (polyDim_pos _)
        rw [← div_eq_mul_inv, div_le_iff₀ this]
        exact polyDim_le W n

/-! ### The quantization -/

variable (W) in
/-- The exponents of the monomials of degree `n` in the coordinates of `W`. -/
def Exponents (n : ℕ) : Type :=
  Finset.univ.piAntidiag (ι := Fin (Module.finrank ℂ W)) n

instance (n : ℕ) : Fintype (Exponents W n) := inferInstanceAs
  (Fintype (Finset.univ.piAntidiag (ι := Fin (Module.finrank ℂ W)) n))

/-- The antiholomorphic monomials of degree `n`. -/
def antiMonomial (n : ℕ) (α : Exponents W n) (s : UnitSphere W) : ℂ :=
  conj (coordMonomial (stdOrthonormalBasis ℂ W) α.1 s)

/-- The dual functions of the antiholomorphic monomials. -/
def dualMonomial (n : ℕ) (α : Exponents W n) (s : UnitSphere W) : ℂ :=
  (polyDim W n * Nat.multinomial Finset.univ α.1 : ℂ) *
    coordMonomial (stdOrthonormalBasis ℂ W) α.1 s

omit [Nontrivial W] in
theorem sum_antiMonomial (n : ℕ) (s t : UnitSphere W) :
    ∑ α, antiMonomial n α s * dualMonomial n α t = polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n :=
  (Finset.sum_coe_sort (Finset.univ.piAntidiag (ι := Fin (Module.finrank ℂ W)) n) fun α ↦
    conj (coordMonomial (stdOrthonormalBasis ℂ W) α s) *
      ((polyDim W n * Nat.multinomial Finset.univ α : ℂ) *
        coordMonomial (stdOrthonormalBasis ℂ W) α t)).trans (sum_monomials _ n s t)

/-- **The quantization of the unit sphere** by the homogeneous polynomials. -/
instance quantization : Quantization (UnitSphere W) (ProjSpace W) where
  Idx := Exponents W
  mon := antiMonomial
  dual := dualMonomial
  continuous_mon _ _ := Complex.continuous_conj.comp (continuous_coordMonomial _ _)
  continuous_dual _ _ := continuous_const.mul (continuous_coordMonomial _ _)
  integral_dual_mul_mon n α β := by
    classical
    have h1 (s : UnitSphere W) : dualMonomial n α s * antiMonomial n β s =
        (polyDim W n * Nat.multinomial Finset.univ α.1 : ℂ) *
          (conj (coordMonomial (stdOrthonormalBasis ℂ W) β.1 s) *
            coordMonomial (stdOrthonormalBasis ℂ W) α.1 s) := by
      rw [dualMonomial, antiMonomial]
      ring
    simp only [h1]
    rw [integral_const_mul, integral_conj_monomial_mul _ (Finset.mem_piAntidiag.1 β.2).1
      (Finset.mem_piAntidiag.1 α.2).1]
    have hD : (polyDim W n : ℂ) * Nat.multinomial Finset.univ α.1 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (polyDim_pos n).ne')
        (Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne')
    by_cases h : α = β
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel₀ hD]
    · rw [ite_eq_right h, ite_eq_right fun h2 ↦ h (Subtype.ext h2.symm), mul_zero]
  proj := ProjSpace.mk
  continuous_proj := ProjSpace.continuous_mk
  gap s t := ‖⟪(s : W), (t : W)⟫_ℂ‖
  continuous_gap := ((continuous_coe.comp continuous_fst).inner
    (continuous_coe.comp continuous_snd)).norm
  gap_le_one := norm_inner_le
  proj_eq_of_gap _ _ h := ProjSpace.mk_eq_iff.2 (lineProjection_eq_iff_inner.2 h)
  bound := 2 ^ projDim W
  integral_norm_sum_le n s := by
    simp only [sum_antiMonomial]
    exact integral_norm_kernel_le n s
  eventually_norm_sum_le ρ hρ ε hε := by
    have h1 : max ρ 0 < 1 := max_lt hρ one_pos
    filter_upwards [(tendsto_polyDim_mul_pow W (le_max_right ρ 0) h1).eventually_le_const hε]
      with n hn s t hst
    rw [sum_antiMonomial, norm_mul, norm_pow, Complex.norm_natCast]
    refine le_trans ?_ hn
    gcongr
    exact hst.trans (le_max_left _ _)

theorem kernel_eq (n : ℕ) (s t : UnitSphere W) :
    Quantization.kernel n s t = polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n := sum_antiMonomial n s t

/-! ### Unitary actions -/

section Action

variable {G : Type*} [Group G] [DistribMulAction G W] [SMulCommClass G ℂ W] [IsIsometricSMul G W]

omit [InnerProductSpace ℂ W] [SMulCommClass G ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] in
theorem norm_smul_eq (g : G) (w : W) : ‖g • w‖ = ‖w‖ := by
  have := dist_smul g w 0
  rwa [smul_zero, dist_zero_right, dist_zero_right] at this

variable (W) in
/-- The unitary map given by an element of the group. -/
def unitary (g : G) : W ≃ₗᵢ[ℂ] W where
  toLinearEquiv := DistribMulAction.toLinearEquiv ℂ W g
  norm_map' := norm_smul_eq g

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem inner_smul_smul (g : G) (v w : W) : ⟪g • v, g • w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (unitary W g).inner_map_map v w

instance : MulAction G (UnitSphere W) where
  smul g := mapSphere (unitary W g)
  one_smul s := ext (one_smul G (s : W))
  mul_smul g h s := ext (mul_smul g h (s : W))

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem coe_smul (g : G) (s : UnitSphere W) : ((g • s : UnitSphere W) : W) = g • (s : W) := rfl

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem ProjSpace.mk_smul_congr (g : G) {s t : UnitSphere W} (h : mk s = mk t) :
    mk (g • s) = mk (g • t) := by
  rw [mk_eq_iff, lineProjection_eq_iff_inner] at h ⊢
  rwa [coe_smul, coe_smul, inner_smul_smul]

instance : SMul G (ProjSpace W) where
  smul g := Quotient.lift (fun s ↦ ProjSpace.mk (g • s)) fun _ _ h ↦
    ProjSpace.mk_smul_congr g (Quotient.sound h)

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem ProjSpace.smul_mk (g : G) (s : UnitSphere W) : g • mk s = mk (g • s) := rfl

instance : MulAction G (ProjSpace W) where
  one_smul x := by
    obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
    rw [ProjSpace.smul_mk, one_smul]
  mul_smul g h x := by
    obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
    rw [ProjSpace.smul_mk, ProjSpace.smul_mk, ProjSpace.smul_mk, mul_smul]

instance : ContinuousConstSMul G (ProjSpace W) where
  continuous_const_smul g := (ProjSpace.isQuotientMap_mk.continuous_iff).2
    (ProjSpace.continuous_mk.comp (continuous_mapSphere (unitary W g)))

/-- **The quantization of the unit sphere is invariant** under unitary actions. -/
instance : Quantization.Invariant G (UnitSphere W) where
  continuous_const_smul g := continuous_mapSphere (unitary W g)
  proj_smul _ _ := rfl
  kernel_smul n g s t := by
    rw [kernel_eq, kernel_eq, coe_smul, coe_smul, inner_smul_smul]
  measurePreserving_smul g := measurePreserving_mapSphere (unitary W g)

end Action

end TopComb.UnitSphere
