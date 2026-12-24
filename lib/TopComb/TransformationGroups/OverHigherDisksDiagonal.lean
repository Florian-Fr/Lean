module

public import TopComb.TransformationGroups.OverHigherDisksUnitary
public import TopComb.TransformationGroups.SelfEquivalenceBasic

/-!
# The diagonal action of `U(n)` on `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`

Used for Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 295. A point `(z, w)` of `S^{4n-1}` is the `n × 2` matrix `A` with columns `z` and
`w` (`TopComb.DiagonalSphere`), and `g ∈ U(n)` acts by `A ↦ g A`. The orbit of `A` is determined by
the hermitian matrix `Aᴴ A = ½ (1 + x·σ)`, of trace `1`, and `A ↦ x` identifies the orbit space with
`D³` for `n ≥ 2` (`TopComb.diagonalSpaceOver`).

A self-map `f` of `S^{4n-1}` over `D³` corresponds to the map `M : D³ → M₂(ℂ)` with
`f(R(x) ⊕ 0) = M(x) ⊕ 0`, where `R(x)` is the positive square root of `½ (1 + x·σ)`: the maps `M`
with `Mᴴ M = ½ (1 + x·σ)` which on `S²` are multiples of `½ (1 + x·σ)`
(`TopComb.IsFrameMap`, `TopComb.exists_frameMap`, `TopComb.frameHomotopy`).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology unitInterval

namespace TopComb

/-! ### Matrices with the same `Mᴴ M` -/

section Gram

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- The matrix of a linear isometry of `ℂ^N` is unitary. -/
theorem exists_unitaryGroup_mulVec_eq
    (L : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    ∃ g : unitaryGroup (Fin N) ℂ, ∀ v, WithLp.toLp 2 (g.1 *ᵥ v.ofLp) = L v := by
  let T : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => L (EuclideanSpace.single j 1) i
  have hT : ∀ v : EuclideanSpace ℂ (Fin N), WithLp.toLp 2 (T *ᵥ v.ofLp) = L v := fun v => by
    have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
      apply PiLp.ext
      intro i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    conv_rhs => rw [hv, map_sum]
    apply PiLp.ext
    intro i
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    change ∑ j, T i j * v j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨⟨T, ?_⟩, hT⟩
  rw [mem_unitaryGroup_iff']
  ext i j
  have h := L.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.one_apply]
  have h2 : (star T * T) i j = (L (EuclideanSpace.single j 1)).ofLp ⬝ᵥ
      star (L (EuclideanSpace.single i 1)).ofLp := by
    rw [Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h2, h]
  simp [Pi.single_apply]

/-- **Two `N × r` matrices with `Mᴴ M = M'ᴴ M'` differ by an element of `U(N)`.** -/
theorem exists_unitaryGroup_mul_eq {M M' : Matrix (Fin N) ι ℂ} (h : Mᴴ * M = M'ᴴ * M') :
    ∃ g : unitaryGroup (Fin N) ℂ, g.1 * M = M' := by
  classical
  let e := (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm
  let φ : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := e.toLinearMap ∘ₗ M.mulVecLin
  let φ' : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := e.toLinearMap ∘ₗ M'.mulVecLin
  have hsq : ∀ (L : Matrix (Fin N) ι ℂ) c,
      ((‖(WithLp.toLp 2 (L *ᵥ c) : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
        star c ⬝ᵥ ((Lᴴ * L) *ᵥ c) := fun L c => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
        EuclideanSpace.norm_sq_eq, dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
  have hn : ∀ c, ‖φ' c‖ = ‖φ c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact Complex.ofReal_injective ((hsq M' c).trans ((hsq M c).trans (by rw [h])).symm)
  have hker : LinearMap.ker φ ≤ LinearMap.ker φ' := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hn, hc, norm_zero]
  let L₀ : LinearMap.range φ →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    (LinearMap.ker φ).liftQ φ' hker ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ c (h : φ c ∈ LinearMap.range φ), L₀ ⟨φ c, h⟩ = φ' c := fun c h => by
    simp only [L₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L₁ : LinearMap.range φ →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    { L₀ with
      norm_map' := fun s => by
        obtain ⟨c, hc⟩ := s.2
        have : s = ⟨φ c, LinearMap.mem_range_self φ c⟩ := Subtype.ext hc.symm
        rw [this]
        change ‖L₀ _‖ = ‖φ c‖
        rw [hL₀, hn] }
  obtain ⟨g, hg⟩ := exists_unitaryGroup_mulVec_eq L₁.extend
  have hgφ : ∀ c, WithLp.toLp 2 (g.1 *ᵥ (M *ᵥ c)) = φ' c := fun c => by
    refine (hg (φ c)).trans ?_
    change L₁.extend ((⟨φ c, LinearMap.mem_range_self φ c⟩ : LinearMap.range φ) : _) = φ' c
    rw [LinearIsometry.extend_apply]
    exact hL₀ c _
  refine ⟨g, Matrix.ext_of_mulVec_single fun i => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  exact congrArg WithLp.ofLp (hgφ (Pi.single i 1))

theorem unitaryGroup_conjTranspose_mul (g : unitaryGroup (Fin N) ℂ) : g.1ᴴ * g.1 = 1 :=
  mem_unitaryGroup_iff'.1 g.2

theorem unitaryGroup_mul_conjTranspose (g : unitaryGroup (Fin N) ℂ) : g.1 * g.1ᴴ = 1 :=
  mem_unitaryGroup_iff.1 g.2

omit [Fintype ι] in
theorem conjTranspose_mul_self_smul {κ : Type*} (g : unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) ι ℂ) (M' : Matrix (Fin N) κ ℂ) :
    (g.1 * M)ᴴ * (g.1 * M') = Mᴴ * M' := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.1ᴴ,
    unitaryGroup_conjTranspose_mul, Matrix.one_mul]

end Gram

/-! ### `½ (1 + x·σ)` and its square root -/

section Density

/-- **The matrix `½ (1 + x·σ)`** of `x ∈ ℝ³`. -/
def density (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + pauli x)

theorem density_apply_zero_zero (x : EuclideanSpace ℝ (Fin 3)) :
    density x 0 0 = (1 + x 2) / 2 := by
  simp [density, pauli]
  ring

theorem density_apply_one_one (x : EuclideanSpace ℝ (Fin 3)) :
    density x 1 1 = (1 - x 2) / 2 := by
  simp [density, pauli]
  ring

theorem density_apply_zero_one (x : EuclideanSpace ℝ (Fin 3)) :
    density x 0 1 = (x 0 - x 1 * Complex.I) / 2 := by
  simp [density, pauli]
  ring

theorem density_apply_one_zero (x : EuclideanSpace ℝ (Fin 3)) :
    density x 1 0 = (x 0 + x 1 * Complex.I) / 2 := by
  simp [density, pauli]
  ring

theorem density_injective : Injective density := fun x x' h => by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  rw [density_apply_zero_zero, density_apply_zero_zero] at h0
  rw [density_apply_one_zero, density_apply_one_zero] at h1
  have e2 := congrArg Complex.re h0
  have e0 := congrArg Complex.re h1
  have e1 := congrArg Complex.im h1
  simp at e2 e0 e1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem trace_density (x : EuclideanSpace ℝ (Fin 3)) : (density x).trace = 1 := by
  rw [Matrix.trace_fin_two, density_apply_zero_zero, density_apply_one_one]
  ring

theorem det_density (x : EuclideanSpace ℝ (Fin 3)) :
    (density x).det = (((1 - ‖x‖ ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, density_apply_zero_zero, density_apply_one_one, density_apply_zero_one,
    density_apply_one_zero, ← norm_sq_fin_three]
  push_cast
  linear_combination (x 1 ^ 2 / 4 : ℂ) * Complex.I_sq

theorem conjTranspose_density (x : EuclideanSpace ℝ (Fin 3)) : (density x)ᴴ = density x := by
  rw [density, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_pauli]
  simp

theorem continuous_density : Continuous density :=
  (continuous_const.add continuous_pauli).const_smul (1 / 2 : ℂ)

/-- `√(1 + √(1 - |x|²))`. -/
def rootTrace (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(1 + √(1 - ‖x‖ ^ 2))

theorem rootTrace_sq (x : EuclideanSpace ℝ (Fin 3)) :
    rootTrace x ^ 2 = 1 + √(1 - ‖x‖ ^ 2) :=
  Real.sq_sqrt (by positivity)

theorem rootTrace_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < rootTrace x :=
  Real.sqrt_pos.2 (by positivity)

theorem continuous_rootTrace : Continuous rootTrace := by
  unfold rootTrace
  fun_prop

/-- **The positive square root of `½ (1 + x·σ)`**, `½ (t + t⁻¹ x·σ)` with
`t = √(1 + √(1 - |x|²))`. -/
def densityRoot (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rootTrace x / 2 : ℝ) : ℂ) • 1 + (((rootTrace x)⁻¹ / 2 : ℝ) : ℂ) • pauli x

theorem continuous_densityRoot : Continuous densityRoot :=
  ((Complex.continuous_ofReal.comp (continuous_rootTrace.div_const 2)).smul continuous_const).add
    ((Complex.continuous_ofReal.comp ((continuous_rootTrace.inv₀ fun x =>
      (rootTrace_pos x).ne').div_const 2)).smul continuous_pauli)

theorem conjTranspose_densityRoot (x : EuclideanSpace ℝ (Fin 3)) :
    (densityRoot x)ᴴ = densityRoot x := by
  rw [densityRoot, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    conjTranspose_pauli]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Products of matrices `a + b x·σ`. -/
theorem add_pauli_mul (a b c d : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    (a • 1 + b • pauli x) * (c • 1 + d • pauli x) =
      (a * c + b * d * ((‖x‖ ^ 2 : ℝ) : ℂ)) • 1 + (a * d + b * c) • pauli x := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, pauli_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  module

theorem densityRoot_mul_self {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    densityRoot x * densityRoot x = density x := by
  have ht := rootTrace_pos x
  have ht2 := rootTrace_sq x
  have hw := Real.sq_sqrt (show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith [norm_nonneg x])
  rw [densityRoot, add_pauli_mul, density, smul_add]
  congr 2
  · have h : rootTrace x / 2 * (rootTrace x / 2) +
        (rootTrace x)⁻¹ / 2 * ((rootTrace x)⁻¹ / 2) * ‖x‖ ^ 2 = 1 / 2 := by
      field_simp
      have h4 : rootTrace x ^ 4 = (rootTrace x ^ 2) ^ 2 := by ring
      rw [h4, ht2]
      linarith
    have h' := congrArg Complex.ofReal h
    push_cast at h' ⊢
    exact h'
  · have h : rootTrace x / 2 * ((rootTrace x)⁻¹ / 2) + (rootTrace x)⁻¹ / 2 * (rootTrace x / 2) =
        1 / 2 := by
      field_simp
      norm_num
    have h' := congrArg Complex.ofReal h
    push_cast at h' ⊢
    exact h'

theorem densityRoot_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    densityRoot x = density x := by
  have h : rootTrace x = 1 := by
    rw [rootTrace, hx]
    norm_num
  rw [densityRoot, density, h, smul_add]
  norm_num

theorem det_densityRoot {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    (densityRoot x).det = ((√(1 - ‖x‖ ^ 2) / 2 : ℝ) : ℂ) := by
  have ht := rootTrace_pos x
  have ht2 := rootTrace_sq x
  have hw := Real.sq_sqrt (show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith [norm_nonneg x])
  have h : rootTrace x / 2 * (rootTrace x / 2) -
      (rootTrace x)⁻¹ / 2 * ((rootTrace x)⁻¹ / 2) * ‖x‖ ^ 2 = √(1 - ‖x‖ ^ 2) / 2 := by
    field_simp
    have h4 : rootTrace x ^ 4 = (rootTrace x ^ 2) ^ 2 := by ring
    rw [h4, ht2]
    nlinarith
  rw [← h, ← norm_sq_fin_three, densityRoot, Matrix.det_fin_two]
  simp only [pauli, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
  push_cast
  linear_combination (x 1 ^ 2 * ((rootTrace x : ℂ)⁻¹ / 2) ^ 2 : ℂ) * Complex.I_sq

end Density

/-! ### The sphere `S^{4n-1}` and its orbit map -/

section Sphere

variable {n : ℕ}

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable (n) in
/-- **The sphere `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`**, the pairs `(z, w)` with `|z|² + |w|² = 1`, as `n × 2`
matrices with columns `z` and `w`. -/
def DiagonalSphere : Type :=
  {A : Matrix (Fin n) (Fin 2) ℂ // ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1}

namespace DiagonalSphere

instance : TopologicalSpace (DiagonalSphere n) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (DiagonalSphere n) :=
  inferInstanceAs (T2Space (Subtype _))

theorem trace_eq (A : Matrix (Fin n) (Fin 2) ℂ) :
    (Aᴴ * A).trace = ((∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  push_cast
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _

theorem mem_iff (A : Matrix (Fin n) (Fin 2) ℂ) :
    ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1 ↔ (Aᴴ * A).trace = 1 := by
  rw [trace_eq]
  exact ⟨fun h => by rw [h, Complex.ofReal_one], fun h => Complex.ofReal_injective h⟩

instance : CompactSpace (DiagonalSphere n) := by
  refine isCompact_iff_compactSpace.1 (?_ : IsCompact
    {A : Fin n → Fin 2 → ℂ | ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1})
  refine IsCompact.of_isClosed_subset (s := pi univ fun _ => pi univ fun _ => closedBall (0 : ℂ) 1)
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
    (isClosed_eq (by fun_prop) continuous_const) fun A hA i _ j _ => ?_
  rw [mem_closedBall_zero_iff]
  have h0 := Finset.single_le_sum (f := fun i => ‖A i 0‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)
  have h1 := Finset.single_le_sum (f := fun i => ‖A i 1‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)
  have h0' : 0 ≤ ∑ i, ‖A i 0‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1' : 0 ≤ ∑ i, ‖A i 1‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA' : ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1 := hA
  have h : ‖A i j‖ ^ 2 ≤ 1 := by
    fin_cases j
    · change ‖A i 0‖ ^ 2 ≤ 1
      linarith
    · change ‖A i 1‖ ^ 2 ≤ 1
      linarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- **The diagonal action of `U(n)`** on `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`: `g (z, w) = (g z, g w)`. -/
instance : MulAction (unitaryGroup (Fin n) ℂ) (DiagonalSphere n) where
  smul g A := ⟨g.1 * A.1, (mem_iff _).2 (by
    rw [conjTranspose_mul_self_smul]
    exact (mem_iff _).1 A.2)⟩
  one_smul A := Subtype.ext (Matrix.one_mul A.1)
  mul_smul g h A := Subtype.ext (Matrix.mul_assoc g.1 h.1 A.1)

theorem coe_smul (g : unitaryGroup (Fin n) ℂ) (A : DiagonalSphere n) : (g • A).1 = g.1 * A.1 :=
  rfl

instance : ContinuousSMul (unitaryGroup (Fin n) ℂ) (DiagonalSphere n) :=
  ⟨((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The vector `x ∈ ℝ³` with `P = ½ (1 + x·σ)` for a hermitian matrix `P` of trace `1`. -/
def bloch (P : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (P 0 1).re, -2 * (P 0 1).im, (P 0 0).re - (P 1 1).re]

theorem continuous_bloch : Continuous bloch := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem density_bloch {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : Pᴴ = P) (ht : P.trace = 1) :
    density (bloch P) = P := by
  have h00 := congrFun (congrFun hP 0) 0
  have h11 := congrFun (congrFun hP 1) 1
  have h10 := congrFun (congrFun hP 1) 0
  rw [conjTranspose_apply] at h00 h11 h10
  rw [Matrix.trace_fin_two] at ht
  have i00 : (P 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have i11 : (P 1 1).im = 0 := by
    have := congrArg Complex.im h11
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have ht' : (P 0 0).re + (P 1 1).re = 1 := by simpa using congrArg Complex.re ht
  have b0 : bloch P 0 = 2 * (P 0 1).re := rfl
  have b1 : bloch P 1 = -2 * (P 0 1).im := rfl
  have b2 : bloch P 2 = (P 0 0).re - (P 1 1).re := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · refine (density_apply_zero_zero _).trans ?_
    rw [b2]
    apply Complex.ext
    · simp
      linarith
    · simp [i00]
  · refine (density_apply_zero_one _).trans ?_
    rw [b0, b1]
    apply Complex.ext <;> simp
  · refine (density_apply_one_zero _).trans ?_
    rw [b0, b1]
    change _ = P 1 0
    rw [← h10]
    apply Complex.ext <;> simp
    ring
  · refine (density_apply_one_one _).trans ?_
    rw [b2]
    apply Complex.ext
    · simp
      linarith
    · simp [i11]

theorem gram_eq (A : DiagonalSphere n) : A.1ᴴ * A.1 = density (bloch (A.1ᴴ * A.1)) :=
  (density_bloch (by rw [conjTranspose_mul, conjTranspose_conjTranspose])
    ((mem_iff _).1 A.2)).symm

open scoped ComplexOrder in
theorem norm_bloch_le (A : DiagonalSphere n) : ‖bloch (A.1ᴴ * A.1)‖ ≤ 1 := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self A.1).det_nonneg
  rw [gram_eq, det_density] at h
  have h1 : 0 ≤ (1 - ‖bloch (A.1ᴴ * A.1)‖ ^ 2) / 4 := by exact_mod_cast h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

/-- **The orbit map `S^{4n-1} → D³`**, `A ↦ x` with `Aᴴ A = ½ (1 + x·σ)`. In the coordinates
`(z, w)`, `x = (2 Re ⟨z, w⟩, -2 Im ⟨z, w⟩, |z|² - |w|²)`. -/
def base (A : DiagonalSphere n) : 𝔻³ :=
  ⟨bloch (A.1ᴴ * A.1), mem_closedBall_zero_iff.2 (norm_bloch_le A)⟩

theorem density_base (A : DiagonalSphere n) : A.1ᴴ * A.1 = density (base A).1 :=
  gram_eq A

theorem base_eq_iff {A : DiagonalSphere n} {x : 𝔻³} : base A = x ↔ A.1ᴴ * A.1 = density x.1 := by
  rw [density_base, density_injective.eq_iff, Subtype.ext_iff]

theorem continuous_base : Continuous (base (n := n)) :=
  (continuous_bloch.comp ((continuous_subtype_val.matrix_conjTranspose).matrix_mul
    continuous_subtype_val)).subtype_mk _

theorem base_smul (g : unitaryGroup (Fin n) ℂ) (A : DiagonalSphere n) : base (g • A) = base A := by
  rw [base_eq_iff, coe_smul, conjTranspose_mul_self_smul, density_base]

theorem exists_smul_eq {A B : DiagonalSphere n} (h : base A = base B) :
    ∃ g : unitaryGroup (Fin n) ℂ, g • A = B := by
  obtain ⟨g, hg⟩ := exists_unitaryGroup_mul_eq (M := A.1) (M' := B.1)
    (by rw [density_base, density_base, h])
  exact ⟨g, Subtype.ext hg⟩

variable (n) in
/-- The `n × 2` matrix `(e₀, e₁)`. -/
def twoFrame : Matrix (Fin n) (Fin 2) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem conjTranspose_twoFrame_mul (hn : 2 ≤ n) : (twoFrame n)ᴴ * twoFrame n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, by omega⟩]
  · simp [twoFrame, Matrix.one_apply, Fin.ext_iff]
  · intro a _ ha
    have : ¬ (a : ℕ) = i := fun h => ha (Fin.ext h)
    simp [twoFrame, this]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Products `(E M)ᴴ (E M') = Mᴴ M'` for `E = (e₀, e₁)`. -/
theorem conjTranspose_twoFrame_mul_mul (hn : 2 ≤ n) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoFrame n * M)ᴴ * (twoFrame n * M') = Mᴴ * M' := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (twoFrame n)ᴴ,
    conjTranspose_twoFrame_mul hn, Matrix.one_mul]

/-- The point `M ⊕ 0` of `S^{4n-1}` for a `2 × 2` matrix `M` with `Mᴴ M = ½ (1 + x·σ)`. -/
def ofFrame (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (h : Mᴴ * M = density x) : DiagonalSphere n :=
  ⟨twoFrame n * M, (mem_iff _).2 (by
    rw [conjTranspose_twoFrame_mul_mul hn, h, trace_density])⟩

theorem coe_ofFrame (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (h : Mᴴ * M = density x) : (ofFrame hn M x h).1 = twoFrame n * M :=
  rfl

theorem conjTranspose_densityRoot_mul (x : 𝔻³) :
    (densityRoot x.1)ᴴ * densityRoot x.1 = density x.1 := by
  rw [conjTranspose_densityRoot, densityRoot_mul_self (mem_closedBall_zero_iff.1 x.2)]

/-- **The section `x ↦ R(x) ⊕ 0`** of the orbit map. -/
def sect (hn : 2 ≤ n) : C(𝔻³, DiagonalSphere n) :=
  ⟨fun x => ofFrame hn (densityRoot x.1) x.1 (conjTranspose_densityRoot_mul x),
    (continuous_const.matrix_mul (continuous_densityRoot.comp
      continuous_subtype_val)).subtype_mk _⟩

theorem coe_sect (hn : 2 ≤ n) (x : 𝔻³) : (sect hn x).1 = twoFrame n * densityRoot x.1 :=
  rfl

theorem base_sect (hn : 2 ≤ n) (x : 𝔻³) : base (sect hn x) = x := by
  rw [base_eq_iff, coe_sect, conjTranspose_twoFrame_mul_mul hn, conjTranspose_densityRoot_mul]

/-- Every point of `S^{4n-1}` is `g (R(x) ⊕ 0)`. -/
theorem exists_eq_smul_sect (hn : 2 ≤ n) (A : DiagonalSphere n) :
    ∃ g : unitaryGroup (Fin n) ℂ, A = g • sect hn (base A) := by
  obtain ⟨g, hg⟩ := exists_smul_eq (base_sect hn (base A))
  exact ⟨g, hg.symm⟩

end DiagonalSphere

/-- The orbit structure `D³ → {orbit types of U(n)}` of `S^{4n-1}` with the diagonal action: the
type of the orbit over `x`. -/
def diagonalStructure (hn : 2 ≤ n) (x : 𝔻³) : OrbitType (unitaryGroup (Fin n) ℂ) :=
  orbitTypeOf (unitaryGroup (Fin n) ℂ) (DiagonalSphere.sect hn x)

/-- **`S^{4n-1}` with the diagonal action of `U(n)`, `n ≥ 2`, is a `U(n)`-space over `D³`** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise V.9 (p. 295)). -/
def diagonalSpaceOver (hn : 2 ≤ n) : SpaceOver (diagonalStructure hn) (DiagonalSphere n) where
  homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (DiagonalSphere.base (n := n)) fun A B hAB => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hAB)
        exact DiagonalSphere.base_smul g B)
      ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h A =>
        induction b using Quotient.inductionOn with
        | h B =>
        obtain ⟨g, hg⟩ := DiagonalSphere.exists_smul_eq (A := B) (B := A) hab.symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun x => ⟨Quotient.mk _ (DiagonalSphere.sect hn x), DiagonalSphere.base_sect hn x⟩⟩)
    (DiagonalSphere.continuous_base.quotient_lift _)
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h A =>
    obtain ⟨g, hg⟩ := DiagonalSphere.exists_eq_smul_sect hn A
    change orbitTypeOf _ (DiagonalSphere.sect hn (DiagonalSphere.base A)) = orbitTypeOf _ A
    conv_rhs => rw [hg]
    exact (orbitTypeOf_smul _ g _).symm

theorem diagonalSpaceOver_proj (hn : 2 ≤ n) (A : DiagonalSphere n) :
    (diagonalSpaceOver hn).proj A = A.base :=
  rfl

end Sphere

end TopComb
