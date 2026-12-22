module

public import TopComb.TransformationGroups.SphereHomogeneous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The orbits of `O(n)` on `ℂⁿ`

Lemma V.9.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 273. The orthogonal group `O(n)` acts on `ℂⁿ = ℝⁿ × ℝⁿ` as a subgroup of `U(n)`,
`A (x + i y) = A x + i A y`. For `n ≥ 2` its orbit map is identified with the map
`z ↦ (∑ |zⱼ|², ∑ zⱼ²)` onto `V = {(r, μ) ∈ ℝ × ℂ | |μ| ≤ r}`.

* `TopComb.exists_linearIsometryEquiv_of_norm_inner_eq`: two pairs of vectors of a
  finite-dimensional real inner product space with the same lengths and inner product differ by
  a linear isometry.
* `TopComb.orthogonalGroup_smul_apply`: `(A z)ᵢ = ∑ⱼ Aᵢⱼ zⱼ`.
* `TopComb.orthogonalOrbitHomeomorph`: the homeomorphism `ℂⁿ/O(n) ≅ V`, sending the orbit of `z`
  to `(∑ |zⱼ|², ∑ zⱼ²)` (`TopComb.orthogonalOrbitHomeomorph_mk`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Module Complex

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Pairs of vectors with the same Gram matrix -/

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_sq_smul_add_smul (x y : V) (a b : ℝ) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

variable [FiniteDimensional ℝ V]

/-- **Two pairs of vectors with the same lengths and inner product differ by a linear
isometry** (the "elementary linear algebra" of Bredon's proof of Lemma V.9.1, p. 274). -/
theorem exists_linearIsometryEquiv_of_norm_inner_eq {x y x' y' : V} (hx : ‖x'‖ = ‖x‖)
    (hy : ‖y'‖ = ‖y‖) (hxy : ⟪x', y'⟫ = ⟪x, y⟫) :
    ∃ L : V ≃ₗᵢ[ℝ] V, L x = x' ∧ L y = y' := by
  let φ : ℝ × ℝ →ₗ[ℝ] V := (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  let φ' : ℝ × ℝ →ₗ[ℝ] V :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x' + (LinearMap.snd ℝ ℝ ℝ).smulRight y'
  have hφ : ∀ c : ℝ × ℝ, φ c = c.1 • x + c.2 • y := fun _ => rfl
  have hφ' : ∀ c : ℝ × ℝ, φ' c = c.1 • x' + c.2 • y' := fun _ => rfl
  have hn : ∀ c, ‖φ' c‖ = ‖φ c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hφ, hφ', norm_sq_smul_add_smul,
      norm_sq_smul_add_smul, hx, hy, hxy]
  have hker : LinearMap.ker φ ≤ LinearMap.ker φ' := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hn, hc, norm_zero]
  let L₀ : LinearMap.range φ →ₗ[ℝ] V :=
    (LinearMap.ker φ).liftQ φ' hker ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ c (h : φ c ∈ LinearMap.range φ), L₀ ⟨φ c, h⟩ = φ' c := fun c h => by
    simp only [L₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L₁ : LinearMap.range φ →ₗᵢ[ℝ] V :=
    { L₀ with
      norm_map' := fun s => by
        obtain ⟨c, hc⟩ := s.2
        have : s = ⟨φ c, LinearMap.mem_range_self φ c⟩ := Subtype.ext hc.symm
        rw [this]
        change ‖L₀ _‖ = ‖φ c‖
        rw [hL₀, hn] }
  let L := (L₁.extend).toLinearIsometryEquiv rfl
  have hL : ∀ c, L (φ c) = φ' c := fun c => by
    change L₁.extend ((⟨φ c, LinearMap.mem_range_self φ c⟩ : LinearMap.range φ) : V) = φ' c
    rw [LinearIsometry.extend_apply]
    exact hL₀ c _
  refine ⟨L, ?_, ?_⟩
  · have := hL (1, 0)
    rwa [hφ, hφ', one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero] at this
  · have := hL (0, 1)
    rwa [hφ, hφ', one_smul, zero_smul, zero_add, one_smul, zero_smul, zero_add] at this

/-- **A linear isometry of `ℝⁿ` is given by an orthogonal matrix.** -/
theorem exists_orthogonalGroup_smul_eq {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin n)) : ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, A • v = L v := by
  let U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearEquiv
  have hU : U ∈ unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Unitary.linearIsometryEquiv.symm L).2
  refine ⟨⟨(toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm U,
    Unitary.map_mem (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm hU⟩, fun v => ?_⟩
  have h := toEuclideanCLM_toLp ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm U) v.ofLp
  rw [StarAlgEquiv.apply_symm_apply] at h
  change WithLp.toLp 2 _ = U v
  exact h.symm

end Gram

/-! ### The action of `O(n)` on `ℂⁿ` -/

section ComplexAction

variable {n : ℕ}

/-- The real part `x` of `z = x + i y ∈ ℂⁿ`. -/
def reVec (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => (z j).re

/-- The imaginary part `y` of `z = x + i y ∈ ℂⁿ`. -/
def imVec (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => (z j).im

/-- The point `x + i y ∈ ℂⁿ`. -/
def ofReIm (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j => ⟨x j, y j⟩

@[simp]
theorem reVec_ofReIm (x y : EuclideanSpace ℝ (Fin n)) : reVec (ofReIm x y) = x :=
  rfl

@[simp]
theorem imVec_ofReIm (x y : EuclideanSpace ℝ (Fin n)) : imVec (ofReIm x y) = y :=
  rfl

@[simp]
theorem ofReIm_reVec_imVec (z : EuclideanSpace ℂ (Fin n)) : ofReIm (reVec z) (imVec z) = z := by
  ext j
  rfl

theorem continuous_reVec : Continuous (reVec (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    Complex.continuous_re.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))

theorem continuous_imVec : Continuous (imVec (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    Complex.continuous_im.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))

theorem continuous_ofReIm :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ofReIm p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.2 j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
  convert (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul (continuous_const :
      Continuous fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => I)) using 1
  funext p
  apply Complex.ext <;> simp

/-- **The action of `O(n)` on `ℂⁿ` as a subgroup of `U(n)`** (Bredon, p. 273):
`A (x + i y) = A x + i A y`. A scoped instance of `TopComb.OrthogonalComplex`. -/
@[instance_reducible] def orthogonalGroupComplexMulAction :
    MulAction (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℂ (Fin n)) where
  smul A z := ofReIm (A • reVec z) (A • imVec z)
  one_smul z := by
    change ofReIm ((1 : orthogonalGroup (Fin n) ℝ) • reVec z) (_ • imVec z) = z
    rw [one_smul, one_smul, ofReIm_reVec_imVec]
  mul_smul A B z := by
    change ofReIm ((A * B) • reVec z) ((A * B) • imVec z) =
      ofReIm (A • reVec (ofReIm (B • reVec z) (B • imVec z)))
        (A • imVec (ofReIm (B • reVec z) (B • imVec z)))
    rw [reVec_ofReIm, imVec_ofReIm, mul_smul, mul_smul]

namespace OrthogonalComplex

attribute [scoped instance] orthogonalGroupComplexMulAction

end OrthogonalComplex

open scoped OrthogonalComplex

theorem reVec_smul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    reVec (A • z) = A • reVec z :=
  rfl

theorem imVec_smul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    imVec (A • z) = A • imVec z :=
  rfl

/-- **The action is by the matrix**: `(A z)ᵢ = ∑ⱼ Aᵢⱼ zⱼ`. -/
theorem orthogonalGroup_smul_apply (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n))
    (i : Fin n) : (A • z) i = ∑ j, ((A : Matrix (Fin n) (Fin n) ℝ) i j : ℂ) * z j := by
  apply Complex.ext
  · change ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (reVec z).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, reVec]
  · change ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (imVec z).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, imVec]

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℂ (Fin n)) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have hs : Continuous fun p : orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2 :=
    continuous_smul
  refine ⟨?_⟩
  exact (continuous_ofReIm.comp
    ((hs.comp (continuous_fst.prodMk (continuous_reVec.comp continuous_snd))).prodMk
      (hs.comp (continuous_fst.prodMk (continuous_imVec.comp continuous_snd)))) :)

theorem inner_orthogonalGroup_smul (A : orthogonalGroup (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ⟪A • u, A • v⟫ = ⟪u, v⟫ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (orthogonalOp_mem_unitary (MonoidHom.id _) A) u v

end ComplexAction

open scoped OrthogonalComplex

/-! ### The invariants `(∑ |zⱼ|², ∑ zⱼ²)` -/

section Invariants

variable {n : ℕ}

/-- **The invariants** `(∑ |zⱼ|², ∑ zⱼ²)` of `z ∈ ℂⁿ` (Bredon, Lemma V.9.1, p. 273). -/
def orthInvariant (z : EuclideanSpace ℂ (Fin n)) : ℝ × ℂ :=
  (∑ j, ‖z j‖ ^ 2, ∑ j, z j ^ 2)

/-- **The region** `V = {(r, μ) ∈ ℝ × ℂ | |μ| ≤ r}`. -/
def orthInvariantSet : Set (ℝ × ℂ) := {p | ‖p.2‖ ≤ p.1}

theorem orthInvariant_eq (z : EuclideanSpace ℂ (Fin n)) :
    orthInvariant z = (‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2,
      ((‖reVec z‖ ^ 2 - ‖imVec z‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪reVec z, imVec z⟫ : ℝ) : ℂ) * I) := by
  simp only [orthInvariant, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  refine Prod.ext ?_ ?_
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [reVec, imVec, sq]
  · push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply Complex.ext
    · simp [reVec, imVec, sq]
    · simp [reVec, imVec, sq]
      ring

theorem orthInvariant_mem (z : EuclideanSpace ℂ (Fin n)) : orthInvariant z ∈ orthInvariantSet := by
  change ‖∑ j, z j ^ 2‖ ≤ ∑ j, ‖z j‖ ^ 2
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_pow]

theorem orthInvariant_smul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    orthInvariant (A • z) = orthInvariant z := by
  rw [orthInvariant_eq, orthInvariant_eq, reVec_smul, imVec_smul, norm_orthogonalGroup_smul,
    norm_orthogonalGroup_smul, inner_orthogonalGroup_smul]

theorem continuous_orthInvariant : Continuous (orthInvariant (n := n)) := by
  unfold orthInvariant
  fun_prop

/-- **Points with the same invariants lie in the same orbit** (Bredon, p. 274). -/
theorem exists_smul_eq_of_orthInvariant_eq {z w : EuclideanSpace ℂ (Fin n)}
    (h : orthInvariant z = orthInvariant w) : ∃ A : orthogonalGroup (Fin n) ℝ, A • z = w := by
  rw [orthInvariant_eq, orthInvariant_eq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  have h3 := congrArg (fun p : ℝ × ℂ => p.2.im) h
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add] at h1 h2 h3
  have hx : ‖reVec w‖ = ‖reVec z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hy : ‖imVec w‖ = ‖imVec z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  obtain ⟨L, hLx, hLy⟩ := exists_linearIsometryEquiv_of_norm_inner_eq hx hy (by linarith)
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
  refine ⟨A, ?_⟩
  rw [← ofReIm_reVec_imVec (A • z), reVec_smul, imVec_smul, hA, hA, hLx, hLy,
    ofReIm_reVec_imVec]

/-- **Every point of `V` is the invariant of a point of `ℂⁿ`**, `n ≥ 2` (Bredon, p. 274). -/
theorem exists_orthInvariant_eq (hn : 2 ≤ n) {p : ℝ × ℂ} (hp : p ∈ orthInvariantSet) :
    ∃ z : EuclideanSpace ℂ (Fin n), orthInvariant z = p := by
  obtain ⟨r, μ⟩ := p
  have hp : ‖μ‖ ≤ r := hp
  have hr : 0 ≤ r := (norm_nonneg _).trans hp
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨0, ?_⟩
    have : μ = 0 := norm_le_zero_iff.1 hp
    simp [orthInvariant, this]
  set σ := Real.sqrt (r ^ 2 - ‖μ‖ ^ 2)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ : σ ^ 2 = r ^ 2 - ‖μ‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg μ])
  set t := r + σ
  have ht : 0 < t := by positivity
  set d := Real.sqrt t
  have hd : 0 < d := Real.sqrt_pos.2 ht
  have hd2 : d ^ 2 = t := Real.sq_sqrt ht.le
  set z₀ : ℂ := ((t : ℂ) + μ) / (2 * d)
  set z₁ : ℂ := I * ((t : ℂ) - μ) / (2 * d)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun j => if j = i₀ then z₀ else if j = i₁ then z₁ else 0
  have hz : ∀ j, j ≠ i₀ ∧ j ≠ i₁ → z j = 0 := fun j hj => by
    simp [z, hj.1, hj.2]
  have hz₀ : z i₀ = z₀ := by simp [z]
  have hz₁ : z i₁ = z₁ := by simp [z, h01.symm]
  have hdC : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have hd2C : (d : ℂ) ^ 2 = t := by exact_mod_cast hd2
  refine ⟨z, Prod.ext ?_ ?_⟩
  · change ∑ j, ‖z j‖ ^ 2 = r
    rw [Fintype.sum_eq_add i₀ i₁ h01 fun j hj => by rw [hz j hj, norm_zero, sq, mul_zero], hz₀, hz₁]
    have hpar := parallelogram_law_with_norm ℝ (t : ℂ) μ
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have h2d : ‖(2 : ℂ) * d‖ = 2 * d := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      simp
    simp only [z₀, z₁, norm_div, norm_mul, norm_I, one_mul, h2d, div_pow, mul_pow, hd2]
    rw [← add_div, div_eq_iff (by positivity)]
    have : ‖(t : ℂ) + μ‖ ^ 2 + ‖(t : ℂ) - μ‖ ^ 2 = 2 * (t ^ 2 + ‖μ‖ ^ 2) := by
      rw [hpar, hnt]
    have ht_def : t = r + σ := rfl
    rw [this, ht_def]
    linear_combination 2 * hσ
  · change ∑ j, z j ^ 2 = μ
    rw [Fintype.sum_eq_add i₀ i₁ h01 fun j hj => by rw [hz j hj, sq, mul_zero], hz₀, hz₁]
    simp only [z₀, z₁]
    field_simp
    linear_combination ((t : ℂ) ^ 2 + μ ^ 2 - 2 * (t : ℂ) * μ) * I_sq + (-4 * μ) * hd2C

/-! ### The orbit space -/

variable (n) in
/-- The map `ℂⁿ → V`, `z ↦ (∑ |zⱼ|², ∑ zⱼ²)`. -/
def orthInvariantMap (z : EuclideanSpace ℂ (Fin n)) : orthInvariantSet :=
  ⟨orthInvariant z, orthInvariant_mem z⟩

theorem continuous_orthInvariantMap : Continuous (orthInvariantMap n) :=
  continuous_orthInvariant.subtype_mk _

/-- **The map `ℂⁿ → V` is proper**: `∑ |zⱼ|² = ‖z‖²` bounds the preimage of a compact set. -/
theorem isProperMap_orthInvariantMap : IsProperMap (orthInvariantMap n) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_orthInvariantMap, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (hK.image (continuous_fst.comp continuous_subtype_val)).bddAbove
  refine (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (Real.sqrt R)).of_isClosed_subset
    (hK.isClosed.preimage continuous_orthInvariantMap) fun z hz => ?_
  have h1 : ∑ j, ‖z j‖ ^ 2 ≤ R := hR ⟨_, hz, rfl⟩
  rw [← EuclideanSpace.norm_sq_eq] at h1
  rw [mem_closedBall_zero_iff]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h1)).2 h1

end Invariants

variable {n : ℕ}

/-- **Lemma V.9.1** (Bredon, *Introduction to Compact Transformation Groups*, Lemma V.9.1,
p. 273): for the action of `O(n)` on `ℂⁿ` as a subgroup of `U(n)`, `n ≥ 2`, the orbit space is
homeomorphic to `V = {(r, μ) ∈ ℝ × ℂ | |μ| ≤ r}` by the map induced by
`z ↦ (∑ |zⱼ|², ∑ zⱼ²)`. -/
def orthogonalOrbitHomeomorph (hn : 2 ≤ n) :
    orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℂ (Fin n)) ≃ₜ
      orthInvariantSet := by
  let f : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℂ (Fin n)) →
      orthInvariantSet :=
    Quotient.lift (orthInvariantMap n) fun z w h => by
      obtain ⟨A, rfl⟩ := h
      exact Subtype.ext (orthInvariant_smul A w)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · induction x using Quotient.inductionOn with | h z => ?_
      induction y using Quotient.inductionOn with | h w => ?_
      obtain ⟨A, hA⟩ := exists_smul_eq_of_orthInvariant_eq (congrArg Subtype.val hxy).symm
      exact Quotient.sound ⟨A, hA⟩
    · obtain ⟨z, hz⟩ := exists_orthInvariant_eq hn p.2
      exact ⟨Quotient.mk _ z, Subtype.ext hz⟩
  have hc : Continuous f := continuous_orthInvariantMap.quotient_lift _
  have hcl : IsClosedMap f := fun C hC => by
    have : f '' C = orthInvariantMap n '' (Quotient.mk _ ⁻¹' C) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with | h z => exact ⟨z, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨Quotient.mk _ z, hz, rfl⟩
    rw [this]
    exact isProperMap_orthInvariantMap.isClosedMap _ (hC.preimage continuous_quotient_mk')
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hc hcl

theorem orthogonalOrbitHomeomorph_mk (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    (orthogonalOrbitHomeomorph hn (Quotient.mk _ z) : ℝ × ℂ) = (∑ j, ‖z j‖ ^ 2, ∑ j, z j ^ 2) :=
  rfl

end TopComb
