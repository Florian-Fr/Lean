module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The matrix exponential and the classical groups

Section 0.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972). The exponential `e^A` of a matrix is Mathlib's `NormedSpace.exp` (for `K = ℝ, ℂ`; the
norm used in proofs is the operator norm `Matrix.Norms.Operator`, which induces the topology of
`M_n(K)`).

* `deriv_exp_smul_mulVec_eq_zero_iff`: the tangent vector to `t ↦ e^{tA} v` at `0` vanishes iff
  `e^{tA} v = v` for all `t` (Proposition 0.2.2).
* `complexOrthogonalGroup`, `complexSpecialOrthogonalGroup`: `O(n, ℂ)` and `SO(n, ℂ)`, defined by
  `Aᵀ A = 1` (Mathlib's `Matrix.orthogonalGroup m ℂ` uses the conjugation of `ℂ`).
* `exp_map_conj_eq_self`, `exp_mem_complexOrthogonalGroup`, `exp_mem_unitaryGroup`,
  `det_exp_eq_one`: the four implications of Theorem 0.2.3, and `exists_isOpen_exp_iff`: one open
  neighbourhood of `0` on which all four are equivalences.
* `expPartialHomeomorph`: `exp` as a local homeomorphism at `0` (inverse function theorem).
* `finrank_ker_traceLinearMap`, `finrank_skewSymmetricSubmodule`,
  `finrank_skewHermitianSubmodule`, `finrank_skewHermitianTraceZeroSubmodule`: the dimensions of
  the trace-zero, skew symmetric and skew Hermitian matrices.
* `IsExpChart T G`: `exp` maps a neighbourhood of `0` in the real subspace `T` homeomorphically
  onto a neighbourhood of `1` in `G`; `exists_isExpChart_generalLinear_complex`, …,
  `exists_isExpChart_specialOrthogonal_real`: the ten cases of Corollary 0.2.4, with the
  dimensions of `T` as printed.
-/

@[expose] public section

open NormedSpace Matrix Module Topology

namespace TopComb

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Proposition 0.2.2: fixed vectors of one-parameter groups -/

section OneParameter

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **Derivative of `t ↦ e^{tA} v`**: the curve `t ↦ e^{tA} v` in `Kⁿ` has derivative
`e^{tA} (A v)` at every real `t`. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix m m 𝕂) (v : m → 𝕂) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ v) (exp (t • A) *ᵥ (A *ᵥ v)) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix m m 𝕂 →ₗ[ℝ] (m → 𝕂) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  open scoped Matrix.Norms.Operator in
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
  have h' : HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ v) ((exp (t • A) * A) *ᵥ v) t := h
  rwa [← Matrix.mulVec_mulVec] at h'

/-- **Tangent vector of `t ↦ e^{tA} v` at `0`**: it is `A v`. -/
theorem deriv_exp_smul_mulVec_zero (A : Matrix m m 𝕂) (v : m → 𝕂) :
    deriv (fun s : ℝ => exp (s • A) *ᵥ v) 0 = A *ᵥ v := by
  simpa using (hasDerivAt_exp_smul_mulVec A v 0).deriv

/-- **Fixed vectors of a one-parameter group** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition 0.2.2 (p. 8)): the tangent vector to `t ↦ e^{tA} v` at `t = 0` vanishes iff
`e^{tA} v = v` for all real `t`. -/
theorem deriv_exp_smul_mulVec_eq_zero_iff (A : Matrix m m 𝕂) (v : m → 𝕂) :
    deriv (fun s : ℝ => exp (s • A) *ᵥ v) 0 = 0 ↔ ∀ t : ℝ, exp (t • A) *ᵥ v = v := by
  rw [deriv_exp_smul_mulVec_zero]
  constructor
  · intro hA t
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ v) 0 s := fun s => by
      simpa [hA] using hasDerivAt_exp_smul_mulVec A v s
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    simpa using this
  · intro h
    have hf : (fun s : ℝ => exp (s • A) *ᵥ v) = fun _ => v := funext h
    have := deriv_exp_smul_mulVec_zero A v
    rw [hf, deriv_const] at this
    exact this.symm

end OneParameter

/-! ### The exponential near `0` -/

open scoped Matrix.Norms.Operator in
/-- **The exponential as a local homeomorphism at `0`**: the inverse function theorem applied to
`exp : M_n(ℂ) → M_n(ℂ)`, whose derivative at `0` is the identity. -/
noncomputable def expPartialHomeomorph (m : Type*) [Fintype m] [DecidableEq m] :
    OpenPartialHomeomorph (Matrix m m ℂ) (Matrix m m ℂ) :=
  (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix m m ℂ)).toOpenPartialHomeomorph exp
    (f' := ContinuousLinearEquiv.refl ℂ _)

/-- **The local homeomorphism is `exp`.** -/
theorem coe_expPartialHomeomorph : ⇑(expPartialHomeomorph m) = exp := by
  open scoped Matrix.Norms.Operator in
  exact HasStrictFDerivAt.toOpenPartialHomeomorph_coe _

/-- **`0` lies in the source of the local homeomorphism `exp`.** -/
theorem zero_mem_expPartialHomeomorph_source :
    (0 : Matrix m m ℂ) ∈ (expPartialHomeomorph m).source := by
  open scoped Matrix.Norms.Operator in
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- **`exp` is one-one near `0`**: it is injective on the source of `expPartialHomeomorph`. -/
theorem injOn_exp_source :
    Set.InjOn (exp : Matrix m m ℂ → Matrix m m ℂ) (expPartialHomeomorph m).source := by
  rw [← coe_expPartialHomeomorph]
  exact (expPartialHomeomorph m).injOn

/-! ### The complex orthogonal groups -/

variable (m) in
/-- **The complex orthogonal group** `O(n, ℂ)`: the complex matrices `A` with `Aᵀ A = 1` (Bredon,
p. 5; Mathlib's `Matrix.orthogonalGroup m ℂ` uses the conjugation of `ℂ` instead). -/
def complexOrthogonalGroup : Submonoid (Matrix m m ℂ) where
  carrier := {A | Aᵀ * A = 1}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, hB]
  one_mem' := by simp

variable (m) in
/-- **The complex special orthogonal group** `SO(n, ℂ) = O(n, ℂ) ∩ Sl(n, ℂ)`. -/
def complexSpecialOrthogonalGroup : Submonoid (Matrix m m ℂ) where
  carrier := {A | Aᵀ * A = 1 ∧ A.det = 1}
  mul_mem' {A B} hA hB :=
    ⟨(complexOrthogonalGroup m).mul_mem hA.1 hB.1, by rw [det_mul, hA.2, hB.2, mul_one]⟩
  one_mem' := by simp

/-- **Membership in `O(n, ℂ)`**: `Aᵀ A = 1`. -/
theorem mem_complexOrthogonalGroup_iff {A : Matrix m m ℂ} :
    A ∈ complexOrthogonalGroup m ↔ Aᵀ * A = 1 := Iff.rfl

/-- **Membership in `O(n, ℂ)`, the book's form**: `A Aᵀ = 1` (p. 5). -/
theorem mem_complexOrthogonalGroup_iff' {A : Matrix m m ℂ} :
    A ∈ complexOrthogonalGroup m ↔ A * Aᵀ = 1 :=
  _root_.mul_eq_one_comm

/-- **Membership in `SO(n, ℂ)`**: `A ∈ O(n, ℂ)` and `det A = 1`. -/
theorem mem_complexSpecialOrthogonalGroup_iff {A : Matrix m m ℂ} :
    A ∈ complexSpecialOrthogonalGroup m ↔ A ∈ complexOrthogonalGroup m ∧ A.det = 1 := Iff.rfl

/-! ### Theorem 0.2.3: exponentials of real, skew symmetric, skew Hermitian and trace-zero
matrices -/

/-- **Conjugation and `exp`**: entrywise complex conjugation commutes with the exponential. -/
theorem exp_map_conj (A : Matrix m m ℂ) :
    exp (A.map (starRingEnd ℂ)) = (exp A).map (starRingEnd ℂ) := by
  have hc : Continuous fun A : Matrix m m ℂ => A.map (starRingEnd ℂ) :=
    continuous_id.matrix_map Complex.continuous_conj
  open scoped Matrix.Norms.Operator in
  exact (map_exp ((starRingEnd ℂ).mapMatrix (m := m)) hc A).symm

/-- **`exp` over `ℝ` is the restriction of `exp` over `ℂ`** (p. 6): the inclusion
`M_n(ℝ) → M_n(ℂ)` commutes with the exponential. -/
theorem exp_map_ofReal (B : Matrix m m ℝ) :
    exp (B.map (algebraMap ℝ ℂ)) = (exp B).map (algebraMap ℝ ℂ) := by
  have hc : Continuous fun B : Matrix m m ℝ => B.map (algebraMap ℝ ℂ) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  open scoped Matrix.Norms.Operator in
  exact (map_exp ((algebraMap ℝ ℂ).mapMatrix (m := m)) hc B).symm

omit [Fintype m] [DecidableEq m] in
/-- **Real matrices as fixed points of conjugation**: a complex matrix is real iff it is fixed by
the entrywise conjugation. -/
theorem map_conj_eq_self_iff {A : Matrix m m ℂ} :
    A.map (starRingEnd ℂ) = A ↔ ∀ i j, (A i j).im = 0 := by
  simp only [← Matrix.ext_iff, map_apply, Complex.conj_eq_iff_im]

omit [Fintype m] [DecidableEq m] in
/-- **Real matrices as images of `M_n(ℝ)`**: a complex matrix is fixed by the entrywise
conjugation iff it is the image of a real one. -/
theorem map_conj_eq_self_iff_exists {A : Matrix m m ℂ} :
    A.map (starRingEnd ℂ) = A ↔ ∃ B : Matrix m m ℝ, B.map (algebraMap ℝ ℂ) = A := by
  rw [map_conj_eq_self_iff]
  constructor
  · intro h
    refine ⟨A.map Complex.re, ?_⟩
    ext i j
    apply Complex.ext <;> simp [h i j]
  · rintro ⟨B, rfl⟩ i j
    simp

/-- **Exponential of a real matrix** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.2.3 (1) (p. 8)): if `A` is real (fixed by the entrywise conjugation), so is `e^A`. -/
theorem exp_map_conj_eq_self {A : Matrix m m ℂ} (h : A.map (starRingEnd ℂ) = A) :
    (exp A).map (starRingEnd ℂ) = exp A := by
  rw [← exp_map_conj, h]

/-- **Exponential of a skew symmetric matrix** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem 0.2.3 (2) (p. 8)): it lies in `O(n, ℂ)`. -/
theorem exp_mem_complexOrthogonalGroup {A : Matrix m m ℂ} (h : Aᵀ = -A) :
    exp A ∈ complexOrthogonalGroup m := by
  rw [mem_complexOrthogonalGroup_iff, ← exp_transpose, h, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_exp A))

/-- **Exponential of a skew Hermitian matrix** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem 0.2.3 (3) (p. 8)): it lies in `U(n)`. -/
theorem exp_mem_unitaryGroup {A : Matrix m m ℂ} (h : Aᴴ = -A) :
    exp A ∈ unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← exp_conjTranspose, h, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_exp A))

/-- **`det e^A = e^{trace A}`** (p. 7), with the exponential `Complex.exp` of `ℂ`. -/
theorem det_exp_eq_complexExp_trace (A : Matrix m m ℂ) :
    (exp A).det = Complex.exp A.trace := by
  rw [Matrix.det_exp, Complex.exp_eq_exp_ℂ]

/-- **Exponential of a trace-zero matrix** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.2.3 (4) (p. 8)): it lies in `Sl(n, ℂ)`. -/
theorem det_exp_eq_one {A : Matrix m m ℂ} (h : A.trace = 0) : (exp A).det = 1 := by
  rw [det_exp_eq_complexExp_trace, h, Complex.exp_zero]

/-- **`e^z = 1` near `0`**: a complex number of absolute value `< 2π` with `e^z = 1` is `0`. -/
theorem eq_zero_of_exp_eq_one_of_norm_lt {z : ℂ} (h : Complex.exp z = 1)
    (hz : ‖z‖ < 2 * Real.pi) : z = 0 := by
  obtain ⟨k, rfl⟩ := Complex.exp_eq_one_iff.mp h
  have hk : |(k : ℝ)| < 1 := by
    have h2 : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    rw [h2] at hz
    nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
  have : k = 0 := by
    rw [← Int.cast_abs] at hk
    have : |k| < 1 := by exact_mod_cast hk
    rw [abs_lt] at this
    omega
  simp [this]

/-- **Converses of Theorem 0.2.3 near `0`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem 0.2.3 (p. 8)): there is an open neighbourhood `W` of `0` in `M_n(ℂ)`, inside the
source of `expPartialHomeomorph`, on which `A` is real, skew symmetric, skew Hermitian or of trace
`0` iff `e^A` is real, in `O(n, ℂ)`, in `U(n)` or in `Sl(n, ℂ)`, respectively. -/
theorem exists_isOpen_exp_iff :
    ∃ W : Set (Matrix m m ℂ), IsOpen W ∧ (0 : Matrix m m ℂ) ∈ W ∧
      W ⊆ (expPartialHomeomorph m).source ∧ ∀ A ∈ W,
        (A.map (starRingEnd ℂ) = A ↔ (exp A).map (starRingEnd ℂ) = exp A) ∧
        (Aᵀ = -A ↔ exp A ∈ complexOrthogonalGroup m) ∧
        (Aᴴ = -A ↔ exp A ∈ unitaryGroup m ℂ) ∧
        (A.trace = 0 ↔ (exp A).det = 1) := by
  set S := (expPartialHomeomorph m).source with hS_def
  have hS : IsOpen S := (expPartialHomeomorph m).open_source
  have hconj : Continuous fun A : Matrix m m ℂ => A.map (starRingEnd ℂ) :=
    continuous_id.matrix_map Complex.continuous_conj
  have htr : Continuous fun A : Matrix m m ℂ => ‖A.trace‖ :=
    (continuous_id.matrix_trace).norm
  refine ⟨S ∩ (fun A => A.map (starRingEnd ℂ)) ⁻¹' S ∩ transpose ⁻¹' S ∩
      (fun A => -A) ⁻¹' S ∩ conjTranspose ⁻¹' S ∩ {A | ‖A.trace‖ < 2 * Real.pi}, ?_, ?_, ?_, ?_⟩
  · exact ((((hS.inter (hS.preimage hconj)).inter
      (hS.preimage continuous_id.matrix_transpose)).inter (hS.preimage continuous_neg)).inter
      (hS.preimage continuous_id.matrix_conjTranspose)).inter (isOpen_lt htr continuous_const)
  · have h0 : (0 : Matrix m m ℂ) ∈ S := zero_mem_expPartialHomeomorph_source
    refine ⟨⟨⟨⟨⟨h0, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [Set.mem_preimage] using h0
    · simpa [Set.mem_preimage] using h0
    · simpa [Set.mem_preimage] using h0
    · simpa [Set.mem_preimage] using h0
    · simp [Real.pi_pos]
  · exact fun A hA => hA.1.1.1.1.1
  · rintro A ⟨⟨⟨⟨⟨hA, hAc⟩, hAt⟩, hAn⟩, hAh⟩, hAtr⟩
    have hinj := injOn_exp_source (m := m)
    refine ⟨⟨exp_map_conj_eq_self, fun h => hinj hAc hA ?_⟩,
      ⟨exp_mem_complexOrthogonalGroup, fun h => hinj hAt hAn ?_⟩,
      ⟨exp_mem_unitaryGroup, fun h => hinj hAh hAn ?_⟩,
      ⟨det_exp_eq_one, fun h => ?_⟩⟩
    · rw [exp_map_conj, h]
    · rw [mem_complexOrthogonalGroup_iff] at h
      rw [exp_transpose, Matrix.exp_neg, Matrix.inv_eq_left_inv h]
    · rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
      rw [exp_conjTranspose, Matrix.exp_neg, Matrix.inv_eq_left_inv h]
    · rw [det_exp_eq_complexExp_trace] at h
      exact eq_zero_of_exp_eq_one_of_norm_lt h hAtr

/-! ### Local charts of the classical groups -/

/-- **`exp` as a chart of `G` at `1`**: if on an open neighbourhood `W` of `0` inside the source of
`expPartialHomeomorph` a matrix lies in the real subspace `T` iff its exponential lies in `G`, then
`exp` maps the neighbourhood `W ∩ T` of `0` in `T` homeomorphically onto a neighbourhood of `1`
in `G` (both with the subspace topology of `M_n(ℂ)`). -/
theorem exists_homeomorph_exp_of_iff (T : Submodule ℝ (Matrix m m ℂ)) (G : Set (Matrix m m ℂ))
    {W : Set (Matrix m m ℂ)} (hW : IsOpen W) (hW0 : (0 : Matrix m m ℂ) ∈ W)
    (hWS : W ⊆ (expPartialHomeomorph m).source) (hiff : ∀ A ∈ W, A ∈ T ↔ exp A ∈ G) :
    ∃ U V : Set (Matrix m m ℂ), U ⊆ T ∧ V ⊆ G ∧ (0 : Matrix m m ℂ) ∈ U ∧ 1 ∈ V ∧
      IsOpen (((↑) : T → Matrix m m ℂ) ⁻¹' U) ∧ IsOpen (((↑) : G → Matrix m m ℂ) ⁻¹' V) ∧
      ∃ e : U ≃ₜ V, ∀ A : U, (e A : Matrix m m ℂ) = exp (A : Matrix m m ℂ) := by
  set Φ := expPartialHomeomorph m
  have hΦ : ⇑Φ = exp := coe_expPartialHomeomorph
  have hWT : Φ '' (W ∩ T) = Φ '' W ∩ G := by
    ext y
    constructor
    · rintro ⟨A, ⟨hAW, hAT⟩, rfl⟩
      exact ⟨⟨A, hAW, rfl⟩, by rw [hΦ]; exact (hiff A hAW).mp hAT⟩
    · rintro ⟨⟨A, hAW, rfl⟩, hG⟩
      rw [hΦ] at hG
      exact ⟨A, ⟨hAW, (hiff A hAW).mpr hG⟩, rfl⟩
  have hsrc : W ∩ T ⊆ Φ.source := fun A hA => hWS hA.1
  refine ⟨W ∩ T, Φ '' (W ∩ T), Set.inter_subset_right, ?_, ⟨hW0, T.zero_mem⟩, ?_, ?_, ?_, ?_⟩
  · rw [hWT]; exact Set.inter_subset_right
  · refine ⟨0, ⟨hW0, T.zero_mem⟩, ?_⟩
    rw [hΦ, exp_zero]
  · have : ((↑) : T → Matrix m m ℂ) ⁻¹' (W ∩ T) = ((↑) : T → Matrix m m ℂ) ⁻¹' W := by
      ext A; simp
    rw [this]
    exact hW.preimage continuous_subtype_val
  · rw [hWT, Set.preimage_inter]
    have : ((↑) : G → Matrix m m ℂ) ⁻¹' G = Set.univ := by ext A; simp
    rw [this, Set.inter_univ]
    exact (Φ.isOpen_image_of_subset_source hW hWS).preimage continuous_subtype_val
  · refine ⟨{ toFun := fun A => ⟨Φ A, A, A.2, rfl⟩
              invFun := fun B => ⟨Φ.symm B, ?_⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun A => by simp [hΦ]⟩
    · obtain ⟨A, hA, hAB⟩ := B.2
      rw [← hAB, Φ.left_inv (hsrc hA)]
      exact hA
    · intro A
      exact Subtype.ext (Φ.left_inv (hsrc A.2))
    · intro B
      apply Subtype.ext
      obtain ⟨A, hA, hAB⟩ := B.2
      change Φ (Φ.symm B) = B
      rw [← hAB, Φ.left_inv (hsrc hA)]
    · refine Continuous.subtype_mk ?_ _
      exact Φ.continuousOn.comp_continuous continuous_subtype_val fun A => hsrc A.2
    · refine Continuous.subtype_mk ?_ _
      refine Φ.continuousOn_symm.comp_continuous continuous_subtype_val fun B => ?_
      obtain ⟨A, hA, hAB⟩ := B.2
      rw [← hAB]
      exact Φ.map_source (hsrc hA)

/-! ### Dimension counts -/

section Dimension

variable (S : Type*) {α : Type*} [Field S] [AddCommGroup α] [Module S α] [Module.Finite S α]

/-- **Dimension of the trace-zero matrices**: `n² d − d` over `S`, for entries in an
`S`-vector space of dimension `d`. -/
theorem finrank_ker_traceLinearMap :
    finrank S (LinearMap.ker (traceLinearMap m S α)) =
      Fintype.card m * Fintype.card m * finrank S α - finrank S α := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
  · have : Subsingleton (LinearMap.ker (traceLinearMap m S α)) := inferInstance
    rw [Fintype.card_eq_zero, finrank_zero_of_subsingleton]
    simp
  · have hsurj : LinearMap.range (traceLinearMap m S α) = ⊤ :=
      LinearMap.range_eq_top.mpr fun a => ⟨single i i a, trace_single_eq_same i a⟩
    have h := LinearMap.finrank_range_add_finrank_ker (traceLinearMap m S α)
    rw [hsurj, finrank_top, finrank_matrix] at h
    omega

variable (m α) in
/-- **The skew symmetric matrices** `Aᵀ = -A`, as an `S`-subspace of `M_n(α)`. -/
def skewSymmetricSubmodule : Submodule S (Matrix m m α) where
  carrier := {A | Aᵀ = -A}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c A hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [transpose_smul, hA, smul_neg]

omit [Fintype m] [DecidableEq m] [Module.Finite S α] in
/-- **Membership in the skew symmetric matrices**: `Aᵀ = -A`. -/
theorem mem_skewSymmetricSubmodule_iff {A : Matrix m m α} :
    A ∈ skewSymmetricSubmodule m S α ↔ Aᵀ = -A := Iff.rfl

omit [Fintype m] [DecidableEq m] in
/-- **Dimension of the skew symmetric matrices**: the entries above the diagonal are free
coordinates (`2 ≠ 0` in `S`). -/
theorem finrank_skewSymmetricSubmodule [Fintype m] [LinearOrder m] [CharZero S] :
    finrank S (skewSymmetricSubmodule m S α) =
      Fintype.card {p : m × m // p.1 < p.2} * finrank S α := by
  have hdiag : ∀ a : α, a = -a → a = 0 := by
    intro a ha
    have h2 : (2 : S) • a = 0 := by rw [two_smul]; nth_rw 1 [ha]; exact neg_add_cancel a
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  let L : skewSymmetricSubmodule m S α →ₗ[S] ({p : m × m // p.1 < p.2} → α) :=
    { toFun := fun A p => (A : Matrix m m α) p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective L := by
    constructor
    · intro A B hAB
      have hA := (mem_skewSymmetricSubmodule_iff S).mp A.2
      have hB := (mem_skewSymmetricSubmodule_iff S).mp B.2
      apply Subtype.ext
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact congrFun hAB ⟨(i, j), h⟩
      · have hA' := congrFun (congrFun hA i) i
        have hB' := congrFun (congrFun hB i) i
        simp only [transpose_apply] at hA' hB'
        rw [hdiag _ hA', hdiag _ hB']
      · have hA' : (A : Matrix m m α) j i = -(A : Matrix m m α) i j := by
          simpa using congrFun (congrFun hA i) j
        have hB' : (B : Matrix m m α) j i = -(B : Matrix m m α) i j := by
          simpa using congrFun (congrFun hB i) j
        have h1 := congrFun hAB ⟨(j, i), h⟩
        change (A : Matrix m m α) j i = (B : Matrix m m α) j i at h1
        rw [hA', hB'] at h1
        exact neg_inj.mp h1
    · intro f
      let g : m → m → α := fun i j =>
        if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0
      have hg : ∀ i j, g j i = -g i j := by
        intro i j
        rcases lt_trichotomy i j with h | rfl | h
        · simp [g, h, not_lt.mpr h.le]
        · simp [g]
        · simp [g, h, not_lt.mpr h.le]
      refine ⟨⟨Matrix.of g, ?_⟩, ?_⟩
      · ext i j
        exact hg i j
      · funext p
        change g p.1.1 p.1.2 = f p
        simp [g, p.2]
  rw [(LinearEquiv.ofBijective L hbij).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

end Dimension

/-- **Entries above the diagonal**: an `n × n` matrix has `n(n - 1)/2` of them. -/
theorem card_fin_lt (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let e : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ j : Fin n, {i : Fin n // i < j} :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_range_id,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_subtype, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-! ### Skew Hermitian matrices -/

variable (m) in
/-- **The skew Hermitian matrices** `Aᴴ = -A`, as a real subspace of `M_n(ℂ)`. -/
noncomputable def skewHermitianSubmodule : Submodule ℝ (Matrix m m ℂ) where
  carrier := {A | Aᴴ = -A}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c A hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [conjTranspose_smul, hA, star_trivial, smul_neg]

omit [Fintype m] [DecidableEq m] in
/-- **Membership in the skew Hermitian matrices**: `Aᴴ = -A`. -/
theorem mem_skewHermitianSubmodule_iff {A : Matrix m m ℂ} :
    A ∈ skewHermitianSubmodule m ↔ Aᴴ = -A := Iff.rfl

omit [DecidableEq m] in
/-- **Dimension of the skew Hermitian matrices**: `n²` over `ℝ`; multiplication by `i` maps the
Hermitian matrices onto them, and the Hermitian matrices have real dimension `n²`. -/
theorem finrank_skewHermitianSubmodule :
    finrank ℝ (skewHermitianSubmodule m) = Fintype.card m * Fintype.card m := by
  let f : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ :=
    { toFun := fun A => Complex.I • A
      map_add' := smul_add _
      map_smul' := fun c A => smul_comm _ _ _ }
  have hf : Function.Injective f := smul_right_injective _ Complex.I_ne_zero
  have hmap : (selfAdjoint.submodule ℝ (Matrix m m ℂ)).map f = skewHermitianSubmodule m := by
    ext A
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : star x = x := hx
      change (Complex.I • x)ᴴ = -(Complex.I • x)
      rw [conjTranspose_smul, ← star_eq_conjTranspose, hx', Complex.star_def, Complex.conj_I,
        neg_smul]
    · intro hA
      refine ⟨(-Complex.I) • A, ?_, ?_⟩
      · change star ((-Complex.I) • A) = (-Complex.I) • A
        rw [star_smul, star_eq_conjTranspose, (mem_skewHermitianSubmodule_iff).mp hA,
          Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_neg, neg_smul]
      · change Complex.I • (-Complex.I) • A = A
        rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [← hmap, ← (Submodule.equivMapOfInjective f hf _).finrank_eq,
    TauCeti.finrank_selfAdjoint_submodule, finrank_matrix, finrank_self, mul_one]

variable (m) in
/-- **The skew Hermitian matrices of trace `0`**, a real subspace of `M_n(ℂ)`. -/
noncomputable def skewHermitianTraceZeroSubmodule : Submodule ℝ (Matrix m m ℂ) :=
  skewHermitianSubmodule m ⊓ LinearMap.ker (traceLinearMap m ℝ ℂ)

omit [DecidableEq m] in
/-- **Membership in the skew Hermitian matrices of trace `0`.** -/
theorem mem_skewHermitianTraceZeroSubmodule_iff {A : Matrix m m ℂ} :
    A ∈ skewHermitianTraceZeroSubmodule m ↔ Aᴴ = -A ∧ A.trace = 0 := Iff.rfl

omit [DecidableEq m] in
/-- **Trace of a skew Hermitian matrix**: it is purely imaginary. -/
theorem re_trace_eq_zero {A : Matrix m m ℂ} (hA : Aᴴ = -A) : A.trace.re = 0 := by
  have h := congrArg trace hA
  rw [trace_conjTranspose, trace_neg, Complex.star_def] at h
  have h' := congrArg Complex.re h
  rw [Complex.conj_re, Complex.neg_re] at h'
  linarith

/-- **Dimension of the skew Hermitian matrices of trace `0`**: `n² - 1` over `ℝ`. -/
theorem finrank_skewHermitianTraceZeroSubmodule :
    finrank ℝ (skewHermitianTraceZeroSubmodule m) = Fintype.card m * Fintype.card m - 1 := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
  · have : Subsingleton (skewHermitianTraceZeroSubmodule m) := inferInstance
    rw [Fintype.card_eq_zero, finrank_zero_of_subsingleton]
  let φ : skewHermitianSubmodule m →ₗ[ℝ] ℝ :=
    Complex.imLm ∘ₗ traceLinearMap m ℝ ℂ ∘ₗ (skewHermitianSubmodule m).subtype
  have hsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun t => ⟨⟨single i i (t * Complex.I), ?_⟩, ?_⟩
    · rw [mem_skewHermitianSubmodule_iff, conjTranspose_single, single_neg]
      congr 1
      simp
    · simp [φ]
  have hmap : (LinearMap.ker φ).map (skewHermitianSubmodule m).subtype =
      skewHermitianTraceZeroSubmodule m := by
    ext A
    rw [mem_skewHermitianTraceZeroSubmodule_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x.1.trace.im = 0 := hx
      refine ⟨x.2, Complex.ext (re_trace_eq_zero x.2) hx'⟩
    · rintro ⟨hA, htr⟩
      refine ⟨⟨A, hA⟩, ?_, rfl⟩
      change (A.trace).im = 0
      rw [htr, Complex.zero_im]
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, finrank_self, finrank_skewHermitianSubmodule] at h
  rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-! ### Real matrices inside `M_n(ℂ)` -/

variable (m) in
/-- **The inclusion `M_n(ℝ) → M_n(ℂ)`** as a real linear map. -/
noncomputable def ofRealLinearMap : Matrix m m ℝ →ₗ[ℝ] Matrix m m ℂ :=
  (Algebra.linearMap ℝ ℂ).mapMatrix

omit [Fintype m] [DecidableEq m] in
/-- **The inclusion `M_n(ℝ) → M_n(ℂ)` is the entrywise inclusion.** -/
theorem ofRealLinearMap_apply (B : Matrix m m ℝ) :
    ofRealLinearMap m B = B.map (algebraMap ℝ ℂ) := rfl

omit [Fintype m] [DecidableEq m] in
/-- **The inclusion `M_n(ℝ) → M_n(ℂ)` is injective.** -/
theorem ofRealLinearMap_injective : Function.Injective (ofRealLinearMap m) := fun B C h => by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [ofRealLinearMap_apply] using this

omit [Fintype m] [DecidableEq m] in
/-- **Images of sets of real matrices**: a complex matrix is the image of a real matrix of a set
`P` iff it is real and satisfies a condition `Q` that characterizes `P` on real matrices. -/
theorem mem_image_ofReal_iff {P : Set (Matrix m m ℝ)} {Q : Set (Matrix m m ℂ)}
    (h : ∀ B : Matrix m m ℝ, B.map (algebraMap ℝ ℂ) ∈ Q ↔ B ∈ P) {A : Matrix m m ℂ} :
    A ∈ (fun B : Matrix m m ℝ => B.map (algebraMap ℝ ℂ)) '' P ↔
      A.map (starRingEnd ℂ) = A ∧ A ∈ Q := by
  rw [map_conj_eq_self_iff_exists]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨⟨B, rfl⟩, (h B).mpr hB⟩
  · rintro ⟨⟨B, rfl⟩, hQ⟩
    exact ⟨B, (h B).mp hQ, rfl⟩

omit [Fintype m] [DecidableEq m] in
/-- **Images of real subspaces**: the subspace version of `mem_image_ofReal_iff`. -/
theorem mem_map_ofRealLinearMap_iff {P : Submodule ℝ (Matrix m m ℝ)} {Q : Set (Matrix m m ℂ)}
    (h : ∀ B : Matrix m m ℝ, B.map (algebraMap ℝ ℂ) ∈ Q ↔ B ∈ P) {A : Matrix m m ℂ} :
    A ∈ P.map (ofRealLinearMap m) ↔ A.map (starRingEnd ℂ) = A ∧ A ∈ Q := by
  rw [← mem_image_ofReal_iff h]
  rfl

omit [Fintype m] [DecidableEq m] in
/-- **Real subspaces keep their dimension in `M_n(ℂ)`.** -/
theorem finrank_map_ofRealLinearMap (P : Submodule ℝ (Matrix m m ℝ)) :
    finrank ℝ (P.map (ofRealLinearMap m)) = finrank ℝ P :=
  (Submodule.equivMapOfInjective _ ofRealLinearMap_injective P).finrank_eq.symm

omit [DecidableEq m] in
/-- **Trace `0` of a real matrix in `M_n(ℂ)`.** -/
theorem ofReal_mem_ker_trace_iff (B : Matrix m m ℝ) :
    B.map (algebraMap ℝ ℂ) ∈ {A : Matrix m m ℂ | A.trace = 0} ↔
      B ∈ LinearMap.ker (traceLinearMap m ℝ ℝ) := by
  change (B.map (algebraMap ℝ ℂ)).trace = 0 ↔ B.trace = 0
  have h : (B.map (algebraMap ℝ ℂ)).trace = ((B.trace : ℝ) : ℂ) := by
    simp [Matrix.trace, Complex.ofReal_sum]
  rw [h, Complex.ofReal_eq_zero]

omit [Fintype m] [DecidableEq m] in
/-- **Skew symmetry of a real matrix in `M_n(ℂ)`.** -/
theorem ofReal_mem_skew_iff (B : Matrix m m ℝ) :
    B.map (algebraMap ℝ ℂ) ∈ {A : Matrix m m ℂ | Aᵀ = -A} ↔
      B ∈ skewSymmetricSubmodule m ℝ ℝ := by
  change (B.map (algebraMap ℝ ℂ))ᵀ = -B.map (algebraMap ℝ ℂ) ↔ Bᵀ = -B
  rw [← transpose_map, ← Matrix.map_neg _ (map_neg (algebraMap ℝ ℂ))]
  exact (Matrix.map_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)).eq_iff

/-- **`O(n, ℝ) = O(n, ℂ) ∩ M_n(ℝ)`.** -/
theorem ofReal_mem_complexOrthogonalGroup_iff (B : Matrix m m ℝ) :
    B.map (algebraMap ℝ ℂ) ∈ (complexOrthogonalGroup m : Set (Matrix m m ℂ)) ↔
      B ∈ orthogonalGroup m ℝ := by
  rw [SetLike.mem_coe, mem_complexOrthogonalGroup_iff, mem_orthogonalGroup_iff', ← transpose_map]
  change (algebraMap ℝ ℂ).mapMatrix Bᵀ * (algebraMap ℝ ℂ).mapMatrix B = 1 ↔ _
  rw [← map_mul, ← map_one ((algebraMap ℝ ℂ).mapMatrix (m := m))]
  exact (Matrix.map_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)).eq_iff

/-- **`Sl(n, ℝ) = Sl(n, ℂ) ∩ M_n(ℝ)`.** -/
theorem ofReal_det_eq_one_iff (B : Matrix m m ℝ) :
    (B.map (algebraMap ℝ ℂ)).det = 1 ↔ B.det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp

/-- **`Gl(n, ℝ) = Gl(n, ℂ) ∩ M_n(ℝ)`.** -/
theorem ofReal_isUnit_iff (B : Matrix m m ℝ) :
    IsUnit (B.map (algebraMap ℝ ℂ)) ↔ IsUnit B := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  simp

/-- **`SO(n, ℝ) = SO(n, ℂ) ∩ M_n(ℝ)`.** -/
theorem ofReal_mem_complexSpecialOrthogonalGroup_iff (B : Matrix m m ℝ) :
    B.map (algebraMap ℝ ℂ) ∈ (complexSpecialOrthogonalGroup m : Set (Matrix m m ℂ)) ↔
      B ∈ specialOrthogonalGroup m ℝ := by
  rw [SetLike.mem_coe, mem_complexSpecialOrthogonalGroup_iff, mem_specialOrthogonalGroup_iff,
    ← SetLike.mem_coe, ofReal_mem_complexOrthogonalGroup_iff, ofReal_det_eq_one_iff]

omit [DecidableEq m] in
/-- **Trace of a skew symmetric matrix**: it is `0`. -/
theorem trace_eq_zero_of_transpose_eq_neg {A : Matrix m m ℂ} (h : Aᵀ = -A) : A.trace = 0 := by
  have h' := congrArg trace h
  rw [trace_transpose, trace_neg] at h'
  exact CharZero.eq_neg_self_iff.mp h'

/-! ### Corollary 0.2.4 -/

/-- **`exp` is a chart of `G` at `1` on the subspace `T`**: there are a neighbourhood `U` of `0` in
`T` and a neighbourhood `V` of `1` in `G` (both with the subspace topology of `M_n(ℂ)`) such that
`exp` maps `U` homeomorphically onto `V`. -/
def IsExpChart (T : Submodule ℝ (Matrix m m ℂ)) (G : Set (Matrix m m ℂ)) : Prop :=
  ∃ U V : Set (Matrix m m ℂ), U ⊆ T ∧ V ⊆ G ∧ (0 : Matrix m m ℂ) ∈ U ∧ 1 ∈ V ∧
    IsOpen (((↑) : T → Matrix m m ℂ) ⁻¹' U) ∧ IsOpen (((↑) : G → Matrix m m ℂ) ⁻¹' V) ∧
    ∃ e : U ≃ₜ V, ∀ A : U, (e A : Matrix m m ℂ) = exp (A : Matrix m m ℂ)

/-- **Charts from Theorem 0.2.3**: if membership of `A` in `T` and of `e^A`
in `G` are equivalent whenever the four conditions of Theorem 0.2.3 are equivalences for `A`,
then `exp` is a chart of `G` on `T`. -/
theorem isExpChart_of_forall (T : Submodule ℝ (Matrix m m ℂ)) (G : Set (Matrix m m ℂ))
    (h : ∀ A : Matrix m m ℂ,
      (A.map (starRingEnd ℂ) = A ↔ (exp A).map (starRingEnd ℂ) = exp A) →
      (Aᵀ = -A ↔ exp A ∈ complexOrthogonalGroup m) →
      (Aᴴ = -A ↔ exp A ∈ unitaryGroup m ℂ) →
      (A.trace = 0 ↔ (exp A).det = 1) → (A ∈ T ↔ exp A ∈ G)) :
    IsExpChart T G := by
  obtain ⟨W, hW, hW0, hWS, hiff⟩ := exists_isOpen_exp_iff (m := m)
  exact exists_homeomorph_exp_of_iff T G hW hW0 hWS fun A hA =>
    let ⟨h1, h2, h3, h4⟩ := hiff A hA
    h A h1 h2 h3 h4

/-- **The image of a set of real matrices in `M_n(ℂ)`**, under the entrywise inclusion. -/
noncomputable abbrev realImage (P : Set (Matrix m m ℝ)) : Set (Matrix m m ℂ) :=
  (fun B : Matrix m m ℝ => B.map (algebraMap ℝ ℂ)) '' P

variable (n : ℕ)

/-- **A chart of `Gl(n, ℂ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T = M_n(ℂ)`, of real dimension `2n²`. -/
theorem exists_isExpChart_generalLinear_complex :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = 2 * n ^ 2 ∧
      IsExpChart T {A | IsUnit A} := by
  refine ⟨⊤, ?_, isExpChart_of_forall _ _ fun A _ _ _ _ =>
    ⟨fun _ => isUnit_exp A, fun _ => Submodule.mem_top⟩⟩
  rw [finrank_top, finrank_matrix, Complex.finrank_real_complex, Fintype.card_fin]
  ring

/-- **A chart of `Gl(n, ℝ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T = M_n(ℝ)`, of real dimension `n²`. -/
theorem exists_isExpChart_generalLinear_real :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 ∧
      IsExpChart T (realImage {B | IsUnit B}) := by
  refine ⟨(⊤ : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).map (ofRealLinearMap _), ?_,
    isExpChart_of_forall _ _ fun A hR _ _ _ => ?_⟩
  · rw [finrank_map_ofRealLinearMap, finrank_top, finrank_matrix, finrank_self, Fintype.card_fin]
    ring
  · rw [mem_map_ofRealLinearMap_iff (Q := Set.univ) (fun B => by simp),
      mem_image_ofReal_iff (Q := {A | IsUnit A}) ofReal_isUnit_iff, hR]
    simp [Matrix.isUnit_exp]

/-- **A chart of `Sl(n, ℂ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the matrices of trace `0`, of real dimension `2n² - 2`. -/
theorem exists_isExpChart_specialLinear_complex :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = 2 * n ^ 2 - 2 ∧
      IsExpChart T {A | A.det = 1} := by
  refine ⟨LinearMap.ker (traceLinearMap _ ℝ ℂ), ?_,
    isExpChart_of_forall _ _ fun A _ _ _ hT => hT⟩
  rw [finrank_ker_traceLinearMap, Complex.finrank_real_complex, Fintype.card_fin]
  congr 1
  ring

/-- **A chart of `Sl(n, ℝ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the real matrices of trace `0`, of real dimension `n² - 1`. -/
theorem exists_isExpChart_specialLinear_real :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 - 1 ∧
      IsExpChart T (realImage {B | B.det = 1}) := by
  refine ⟨(LinearMap.ker (traceLinearMap _ ℝ ℝ)).map (ofRealLinearMap _), ?_,
    isExpChart_of_forall _ _ fun A hR _ _ hT => ?_⟩
  · rw [finrank_map_ofRealLinearMap, finrank_ker_traceLinearMap, finrank_self, Fintype.card_fin]
    congr 1
    ring
  · rw [mem_map_ofRealLinearMap_iff ofReal_mem_ker_trace_iff,
      mem_image_ofReal_iff (Q := {A | A.det = 1}) ofReal_det_eq_one_iff]
    exact and_congr hR hT

/-- **A chart of `U(n)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*, Corollary
0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically onto a
neighbourhood of `1`; `T` the skew Hermitian matrices, of real dimension `n²`. -/
theorem exists_isExpChart_unitary :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 ∧
      IsExpChart T (unitaryGroup (Fin n) ℂ) := by
  refine ⟨skewHermitianSubmodule _, ?_, isExpChart_of_forall _ _ fun A _ _ hU _ => hU⟩
  rw [finrank_skewHermitianSubmodule, Fintype.card_fin]
  ring

/-- **A chart of `SU(n)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the skew Hermitian matrices of trace `0`, of real dimension `n² -
1`. -/
theorem exists_isExpChart_specialUnitary :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 - 1 ∧
      IsExpChart T (specialUnitaryGroup (Fin n) ℂ) := by
  refine ⟨skewHermitianTraceZeroSubmodule _, ?_, isExpChart_of_forall _ _ fun A _ _ hU hT => ?_⟩
  · rw [finrank_skewHermitianTraceZeroSubmodule, Fintype.card_fin]
    congr 1
    ring
  · rw [mem_skewHermitianTraceZeroSubmodule_iff, SetLike.mem_coe, mem_specialUnitaryGroup_iff]
    exact and_congr hU hT

/-- **Dimension of the complex skew symmetric matrices**: `n(n - 1)` over `ℝ`. -/
theorem finrank_skewSymmetricSubmodule_complex :
    finrank ℝ (skewSymmetricSubmodule (Fin n) ℝ ℂ) = n * (n - 1) := by
  rw [finrank_skewSymmetricSubmodule, card_fin_lt, Complex.finrank_real_complex,
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

/-- **A chart of `O(n, ℂ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the skew symmetric matrices, of real dimension `n(n - 1)`. -/
theorem exists_isExpChart_orthogonal_complex :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) ∧
      IsExpChart T (complexOrthogonalGroup (Fin n)) :=
  ⟨skewSymmetricSubmodule _ ℝ ℂ, finrank_skewSymmetricSubmodule_complex n,
    isExpChart_of_forall _ _ fun _ _ hO _ _ => hO⟩

/-- **A chart of `SO(n, ℂ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the skew symmetric matrices, of real dimension `n(n - 1)`. -/
theorem exists_isExpChart_specialOrthogonal_complex :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) ∧
      IsExpChart T (complexSpecialOrthogonalGroup (Fin n)) := by
  refine ⟨skewSymmetricSubmodule _ ℝ ℂ, finrank_skewSymmetricSubmodule_complex n,
    isExpChart_of_forall _ _ fun A _ hO _ hT => ?_⟩
  rw [mem_skewSymmetricSubmodule_iff, SetLike.mem_coe, mem_complexSpecialOrthogonalGroup_iff, ← hO,
    ← hT]
  exact ⟨fun h => ⟨h, trace_eq_zero_of_transpose_eq_neg h⟩, And.left⟩

/-- **A chart of `O(n, ℝ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the real skew symmetric matrices, of real dimension `n(n - 1)/2`.
-/
theorem exists_isExpChart_orthogonal_real :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) / 2 ∧
      IsExpChart T (realImage (orthogonalGroup (Fin n) ℝ)) := by
  refine ⟨(skewSymmetricSubmodule _ ℝ ℝ).map (ofRealLinearMap _), ?_,
    isExpChart_of_forall _ _ fun A hR hO _ _ => ?_⟩
  · rw [finrank_map_ofRealLinearMap, finrank_skewSymmetricSubmodule, card_fin_lt, finrank_self,
      mul_one]
  · rw [mem_map_ofRealLinearMap_iff ofReal_mem_skew_iff,
      mem_image_ofReal_iff ofReal_mem_complexOrthogonalGroup_iff]
    exact and_congr hR hO

/-- **A chart of `SO(n, ℝ)` at `1`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary 0.2.4 (p. 9)): `exp` maps a neighbourhood of `0` in a real subspace `T` homeomorphically
onto a neighbourhood of `1`; `T` the real skew symmetric matrices, of real dimension `n(n - 1)/2`.
-/
theorem exists_isExpChart_specialOrthogonal_real :
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) / 2 ∧
      IsExpChart T (realImage (specialOrthogonalGroup (Fin n) ℝ)) := by
  refine ⟨(skewSymmetricSubmodule _ ℝ ℝ).map (ofRealLinearMap _), ?_,
    isExpChart_of_forall _ _ fun A hR hO _ hT => ?_⟩
  · rw [finrank_map_ofRealLinearMap, finrank_skewSymmetricSubmodule, card_fin_lt, finrank_self,
      mul_one]
  · rw [mem_map_ofRealLinearMap_iff ofReal_mem_skew_iff,
      mem_image_ofReal_iff ofReal_mem_complexSpecialOrthogonalGroup_iff, SetLike.mem_coe,
      mem_complexSpecialOrthogonalGroup_iff, ← hR, ← hO, ← hT]
    exact and_congr_right fun _ => ⟨fun h => ⟨h, trace_eq_zero_of_transpose_eq_neg h⟩, And.left⟩

end TopComb
