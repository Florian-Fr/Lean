module

public import TopComb.BrieskornFibres.SublevelMaps
public import TopComb.TransformationGroups.BrieskornManifolds.SmoothStructure
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

@[expose] public section

/-!
# The compact fibre of a Brieskorn polynomial

Let `f(x) = ∑ xᵢ^{aᵢ}` on `ℂ^ι`, let the exponents be positive, and let `m` be the
maximum of `2` and the exponents.

* `TopComb.BrieskornFibres.OpenFibre a = {x | f(x) = 1 - |x|^{2m}}` is a closed smooth submanifold
  of `ℂ^ι` of real dimension `2 |ι| - 2`: the equation is regular
  (`TopComb.BrieskornFibres.isRegularLevel_fibreFun`), since the weighted Euler field `(xᵢ/aᵢ)` and
  its product with the imaginary unit have linearly independent images where `f(x) ≠ 0`.
* `TopComb.BrieskornFibres.Fibre a`, the part `|x|² ≤ 1` of it, is a compact smooth manifold with
  boundary. No small number is chosen.
* The boundary is the Brieskorn manifold `W_a = {f = 0, |x| = 1}`: the inclusion
  `TopComb.BrieskornFibres.boundaryIncl` is a smooth embedding onto the boundary
  (`TopComb.BrieskornFibres.isSmoothEmbedding_boundaryIncl`,
  `TopComb.BrieskornFibres.range_boundaryIncl`).

The interior of the compact fibre is the affine hypersurface `{f = 1}` up to a diffeomorphism, so
the compact fibre is the Milnor fibre of `f`; this is not used here.
-/

noncomputable section

open Set Function Module Filter Topology TauCeti Manifold

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.BrieskornFibres

open Brieskorn

variable {ι : Type} [Fintype ι] (a : ι → ℕ)

/-- **The Brieskorn polynomial** `f(x) = ∑ xᵢ^{aᵢ}`. -/
def poly (x : EuclideanSpace ℂ ι) : ℂ := ∑ i, x i ^ a i

/-- **The number `m`**, the maximum of `2` and the exponents. It does not change if exponents `2`
are added. -/
def topExp : ℕ := max 2 (Finset.univ.sup a)

/-- **The defining function** `f(x) + |x|^{2m}` of the fibre. -/
def fibreFun (x : EuclideanSpace ℂ ι) : ℂ := poly a x + ((‖x‖ ^ 2) ^ topExp a : ℝ)

/-- **The open fibre** `{x | f(x) + |x|^{2m} = 1}`. -/
def openFibre : Set (EuclideanSpace ℂ ι) := {x | fibreFun a x = 1}

/-- The open fibre as a type. -/
abbrev OpenFibre : Type := ↥(openFibre a)

/-- **The compact fibre** `V = {x | f(x) + |x|^{2m} = 1, |x| ≤ 1}`. -/
abbrev Fibre : Type := ↥{x : OpenFibre a | ‖x.1‖ ^ 2 ≤ 1}

variable {a}

/-- The point of `ℂ^ι` of a point of the fibre. -/
def Fibre.val (x : Fibre a) : EuclideanSpace ℂ ι := x.1.1

theorem Fibre.ext {x y : Fibre a} (h : x.val = y.val) : x = y := Subtype.ext (Subtype.ext h)

theorem Fibre.continuous_val : Continuous (Fibre.val : Fibre a → _) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem Fibre.isEmbedding_val : IsEmbedding (Fibre.val : Fibre a → _) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem mem_openFibre {x : EuclideanSpace ℂ ι} :
    x ∈ openFibre a ↔ poly a x = ((1 - (‖x‖ ^ 2) ^ topExp a : ℝ) : ℂ) := by
  change poly a x + _ = 1 ↔ _
  rw [Complex.ofReal_sub, Complex.ofReal_one, eq_sub_iff_add_eq]

theorem Fibre.poly_eq (x : Fibre a) :
    poly a x.val = ((1 - (‖x.val‖ ^ 2) ^ topExp a : ℝ) : ℂ) := mem_openFibre.1 x.1.2

theorem Fibre.norm_sq_le (x : Fibre a) : ‖x.val‖ ^ 2 ≤ 1 := x.2

theorem Fibre.norm_le (x : Fibre a) : ‖x.val‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 x.norm_sq_le

/-- The point of the fibre with given coordinates. -/
def Fibre.mk (x : EuclideanSpace ℂ ι) (h : x ∈ openFibre a) (h' : ‖x‖ ^ 2 ≤ 1) : Fibre a :=
  ⟨⟨x, h⟩, h'⟩

@[simp]
theorem Fibre.val_mk {x : EuclideanSpace ℂ ι} (h : x ∈ openFibre a) (h' : ‖x‖ ^ 2 ≤ 1) :
    (Fibre.mk x h h').val = x := rfl

theorem continuous_poly : Continuous (poly a) :=
  continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.pow _

theorem isClosed_openFibre : IsClosed (openFibre a) :=
  isClosed_eq (continuous_poly.add (Complex.continuous_ofReal.comp
    ((continuous_norm.pow 2).pow _))) continuous_const

instance : CompactSpace (Fibre a) := by
  have h : IsCompact (Fibre.val '' (univ : Set (Fibre a))) := by
    refine (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℂ ι) 1).of_isClosed_subset ?_ ?_
    · have h' : Fibre.val '' (univ : Set (Fibre a)) = openFibre a ∩ {x | ‖x‖ ^ 2 ≤ 1} := by
        ext x
        exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ⟨y.1.2, y.2⟩, fun h => ⟨.mk x h.1 h.2, mem_univ _, rfl⟩⟩
      rw [h']
      exact isClosed_openFibre.inter (isClosed_le (continuous_norm.pow 2) continuous_const)
    · rintro _ ⟨x, -, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact x.norm_le
  exact isCompact_univ_iff.1 (Fibre.isEmbedding_val.isCompact_iff.2 h)

/-! ### Regularity -/

variable (a) in
/-- The complex derivative of `f`. -/
def polyDeriv (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℂ] ℂ :=
  ∑ i, ((a i : ℂ) * x i ^ (a i - 1)) • (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ)

theorem polyDeriv_apply (x v : EuclideanSpace ℂ ι) :
    polyDeriv a x v = ∑ i, (a i : ℂ) * x i ^ (a i - 1) * v i := by
  simp [polyDeriv]

theorem hasFDerivAt_poly (x : EuclideanSpace ℂ ι) : HasFDerivAt (poly a) (polyDeriv a x) x := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  rw [← nsmul_eq_mul]
  exact ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).hasFDerivAt (x := x)).pow (a i)

variable (a) in
/-- The real number `m |x|^{2(m-1)}`. -/
def radFactor (x : EuclideanSpace ℂ ι) : ℝ := topExp a * (‖x‖ ^ 2) ^ (topExp a - 1)

variable (a) in
/-- The derivative of `|x|^{2m}`, `v ↦ 2 m |x|^{2(m-1)} Re ⟨x, v⟩`. -/
def radDeriv (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] ℝ :=
  (2 * radFactor a x) • innerSL ℝ x

theorem radDeriv_apply (x v : EuclideanSpace ℂ ι) :
    radDeriv a x v = 2 * radFactor a x * ∑ i, (conj (x i) * v i).re := by
  have h : inner ℝ x v = ∑ i, (conj (x i) * v i).re :=
    (PiLp.inner_apply x v).trans (Finset.sum_congr rfl fun i _ =>
      (Complex.inner _ _).trans (congrArg Complex.re (mul_comm _ _)))
  rw [← h]
  rfl

variable (a) in
/-- The derivative of the defining function. -/
def fibreDeriv (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
  (polyDeriv a x).restrictScalars ℝ + Complex.ofRealCLM.comp (radDeriv a x)

theorem fibreDeriv_apply (x v : EuclideanSpace ℂ ι) :
    fibreDeriv a x v = polyDeriv a x v + (radDeriv a x v : ℂ) := rfl

theorem hasFDerivAt_fibreFun (x : EuclideanSpace ℂ ι) :
    HasFDerivAt (fibreFun a) (fibreDeriv a x) x := by
  refine ((hasFDerivAt_poly x).restrictScalars ℝ).add ?_
  have h₁ := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).pow (topExp a)
  have h₂ : HasFDerivAt (fun x : EuclideanSpace ℂ ι => (‖x‖ ^ 2) ^ topExp a) (radDeriv a x) x := by
    refine h₁.congr_fderiv ?_
    ext v
    simp only [radDeriv, radFactor, _root_.smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  exact Complex.ofRealCLM.hasFDerivAt.comp x h₂

theorem contDiff_poly : ContDiff ℝ ∞ (poly a) :=
  ContDiff.sum fun i _ =>
    (((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).contDiff).pow _

theorem contDiff_fibreFun : ContDiff ℝ ∞ (fibreFun a) :=
  contDiff_poly.add (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).pow _))

variable (a) in
/-- **The weighted Euler field** `(xᵢ/aᵢ)`. -/
def euler (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (a i : ℂ)⁻¹ * x i

theorem polyDeriv_euler (ha : ∀ i, a i ≠ 0) (x : EuclideanSpace ℂ ι) :
    polyDeriv a x (euler a x) = poly a x := by
  rw [polyDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a i : ℂ) * x i ^ (a i - 1) * ((a i : ℂ)⁻¹ * x i) = _
  have : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ha i)
  field_simp
  exact pow_sub_one_mul (ha i) _

theorem topExp_pos : 0 < topExp a := two_pos.trans_le (le_max_left _ _)

theorem le_topExp (i : ι) : a i ≤ topExp a :=
  (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (le_max_right _ _)

theorem one_le_topExp_mul (ha : ∀ i, a i ≠ 0) (i : ι) : 1 ≤ (topExp a : ℝ) * (a i : ℝ)⁻¹ := by
  have h : (0 : ℝ) < a i := Nat.cast_pos.2 (Nat.pos_of_ne_zero (ha i))
  rw [← div_eq_mul_inv, le_div_iff₀ h, one_mul, Nat.cast_le]
  exact le_topExp i

/-- **The derivative of `|x|^{2m}` in the direction of the Euler field** is at least
`2 |x|^{2m}`. -/
theorem le_radDeriv_euler (ha : ∀ i, a i ≠ 0) (x : EuclideanSpace ℂ ι) :
    2 * (‖x‖ ^ 2) ^ topExp a ≤ radDeriv a x (euler a x) := by
  have h (i) : (conj (x i) * euler a x i).re = (a i : ℝ)⁻¹ * ‖x i‖ ^ 2 := by
    change (conj (x i) * ((a i : ℂ)⁻¹ * x i)).re = _
    rw [mul_left_comm, mul_comm (conj (x i)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h0 : 0 < topExp a := topExp_pos
  rw [radDeriv_apply, radFactor, mul_assoc, mul_right_comm]
  simp_rw [h]
  have h₁ : ‖x‖ ^ 2 ≤ topExp a * ∑ i, (a i : ℝ)⁻¹ * ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_topExp_mul ha i)
  have h₂ : (‖x‖ ^ 2) ^ topExp a = (‖x‖ ^ 2) ^ (topExp a - 1) * ‖x‖ ^ 2 :=
    (pow_sub_one_mul h0.ne' _).symm
  rw [h₂]
  have := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (sq_nonneg ‖x‖) (topExp a - 1))
  linarith

/-- The derivative of `f` is onto at the points `x ≠ 0`. -/
theorem surjective_polyDeriv (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    Surjective (polyDeriv a x) := by
  classical
  obtain ⟨i, hi⟩ := exists_ne_zero_apply hx
  intro w
  refine ⟨EuclideanSpace.single i (((a i : ℂ) * x i ^ (a i - 1))⁻¹ * w), ?_⟩
  rw [polyDeriv_apply, Finset.sum_eq_single i]
  · rw [EuclideanSpace.single, PiLp.single_apply, ite_eq_left rfl, mul_inv_cancel_left₀]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (ha _)) (pow_ne_zero _ hi)
  · intro j _ hj
    rw [EuclideanSpace.single, PiLp.single_apply, ite_eq_right hj, mul_zero]
  · simp

theorem ne_zero_of_mem_openFibre (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ openFibre a) : x ≠ 0 := by
  rintro rfl
  have h0 : topExp a ≠ 0 := topExp_pos.ne'
  have h : poly a (0 : EuclideanSpace ℂ ι) = 0 :=
    Finset.sum_eq_zero fun i _ => zero_pow (ha i)
  rw [mem_openFibre, h, norm_zero, zero_pow two_ne_zero, zero_pow h0, sub_zero,
    Complex.ofReal_one] at hx
  exact zero_ne_one hx

/-- **Regularity**: the derivative of the defining function is onto at the points of the open
fibre. It is positive on the Euler field, and it is `i + r`, `r` real, on a vector on which the
derivative of `f` is `i`. -/
theorem surjective_fibreDeriv (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ openFibre a) : Surjective (fibreDeriv a x) := by
  have hx0 := ne_zero_of_mem_openFibre ha hx
  obtain ⟨v, hv⟩ := surjective_polyDeriv ha hx0 Complex.I
  let r := 1 - (‖x‖ ^ 2) ^ topExp a + radDeriv a x (euler a x)
  have hr : 0 < r := by
    have h₁ := le_radDeriv_euler ha x
    have h₂ : 0 ≤ (‖x‖ ^ 2) ^ topExp a := by positivity
    simp only [r]
    linarith
  have hE : fibreDeriv a x (euler a x) = (r : ℂ) := by
    rw [fibreDeriv_apply, polyDeriv_euler ha, mem_openFibre.1 hx, ← Complex.ofReal_add]
  intro w
  refine ⟨w.im • v + ((w.re - w.im * radDeriv a x v) / r) • euler a x, ?_⟩
  rw [map_add, map_smul, map_smul, hE, fibreDeriv_apply, hv, Complex.real_smul, Complex.real_smul,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']
  apply Complex.ext <;> simp

/-- **`1` is a regular value** of the defining function, for positive exponents. -/
theorem isRegularLevel_fibreFun (ha : ∀ i, a i ≠ 0) :
    TopComb.Manifold.IsRegularLevel (fibreFun a) (1 : ℂ) where
  contDiff := contDiff_fibreFun
  surjective x hx := by
    rw [(hasFDerivAt_fibreFun x).fderiv]
    exact surjective_fibreDeriv ha hx

section Smooth

variable {n : ℕ} [ha : ∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]

include hn in
theorem finrank_sub_finrank_complex :
    finrank ℝ (EuclideanSpace ℂ ι) - finrank ℝ ℂ = n + 1 := by
  rw [finrank_euclideanSpace_complex, Complex.finrank_real_complex, hn.out]
  rfl

omit hn in
include ha in
theorem isRegularLevel : TopComb.Manifold.IsRegularLevel (fibreFun a) (1 : ℂ) :=
  isRegularLevel_fibreFun fun i => (ha i).ne

/-- **The open fibre** as a manifold modelled on `ℝⁿ⁺¹`, `n + 1 = 2 |ι| - 2`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (OpenFibre a) :=
  isRegularLevel.euclideanCharts (n + 1) finrank_sub_finrank_complex rfl

/-- **The open fibre is a smooth manifold.** -/
instance : IsManifold (𝓡 (n + 1)) ∞ (OpenFibre a) :=
  isRegularLevel.isManifold_euclideanCharts (n + 1) finrank_sub_finrank_complex rfl

instance : IsManifold (𝓡 (n + 1)) 1 (OpenFibre a) := .of_le (n := ∞) (by simp)

/-- The inclusion of the open fibre in `ℂ^ι` is smooth. -/
theorem contMDiff_coe_openFibre :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ (Subtype.val : OpenFibre a → _) :=
  isRegularLevel.contMDiff_coe_euclideanCharts (n + 1) finrank_sub_finrank_complex rfl

/-- **Maps into the open fibre** are smooth if and only if they are smooth as maps into `ℂ^ι`. -/
theorem contMDiff_openFibre_iff {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → OpenFibre a} :
    ContMDiff I (𝓡 (n + 1)) ∞ f ↔ ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ fun x => (f x).1 :=
  ⟨fun h => contMDiff_coe_openFibre.comp h, fun h =>
    isRegularLevel.contMDiff_mk_euclideanCharts (n + 1) finrank_sub_finrank_complex
      rfl h fun x => (f x).2⟩

/-- **The tangent space of the open fibre** at `x`: the differential of the inclusion is injective
with the range `{v | dF(v) = 0}`. -/
theorem injective_mfderiv_coe_and_range (x : OpenFibre a) :
    Injective (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι) (Subtype.val : OpenFibre a → _) x) ∧
      ∀ v : EuclideanSpace ℂ ι, (∃ b, (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι)
        (Subtype.val : OpenFibre a → _) x b : EuclideanSpace ℂ ι) = v) ↔
          fibreDeriv a x.1 v = 0 := by
  rw [← (hasFDerivAt_fibreFun x.1).fderiv]
  exact isRegularLevel.injective_and_mem_range_euclideanCharts (n + 1)
    finrank_sub_finrank_complex rfl x

/-- The function `|x|²` on the open fibre. -/
def normSq (x : OpenFibre a) : ℝ := ‖x.1‖ ^ 2

theorem contMDiff_normSq : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ (normSq : OpenFibre a → ℝ) :=
  (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_coe_openFibre

theorem mfderiv_normSq (x : OpenFibre a) (b : EuclideanSpace ℝ (Fin (n + 1))) :
    (mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (normSq : OpenFibre a → ℝ) x b : ℝ) =
      2 * inner ℝ x.1 (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι)
        (Subtype.val : OpenFibre a → _) x b : EuclideanSpace ℂ ι) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ) (fun y : EuclideanSpace ℂ ι => ‖y‖ ^ 2) x.1
      (2 • innerSL ℝ x.1) := (hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.hasMFDerivAt
  have h₂ := ((contMDiff_coe_openFibre (n := n) x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (h₁.comp x h₂).mfderiv
  have key (v : EuclideanSpace ℂ ι) : (2 • innerSL ℝ x.1) v = 2 * inner ℝ x.1 v := by
    rw [_root_.smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  exact (congrArg (fun L => (L b : ℝ)) h).trans (key _)

theorem surjective_of_apply_eq_one {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    (L : A →L[ℝ] ℝ) {b : A} (h : L b = 1) : Surjective L := fun r =>
  ⟨r • b, by rw [map_smul, h, smul_eq_mul, mul_one]⟩

/-- **`1` is a regular value of `|x|²`** on the open fibre: at such a point the Euler field is
tangent to `{f = 0}` and transverse to the sphere, and `f` has a derivative that is onto. -/
theorem isRegularValue_normSq :
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) (normSq : OpenFibre a → ℝ) 1 := by
  classical
  refine isRegularValue_iff.2 fun x hx => isRegularPoint_iff.2 ?_
  have hx' : ‖x.1‖ ^ 2 = 1 := hx
  have hz : x.1 ∈ brieskornSet a := by
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hx', ?_⟩
    have h := mem_openFibre.1 x.2
    rwa [hx', one_pow, sub_self, Complex.ofReal_zero] at h
  obtain ⟨v, hv⟩ := surjective_defDeriv (fun i => (ha i).ne) hz (-(radFactor a x.1 : ℂ), 1)
  have hv₁ : polyDeriv a x.1 v = -(radFactor a x.1 : ℂ) := by
    rw [polyDeriv_apply, ← defDeriv_fst, hv]
  have hv₂ : 2 * ∑ i, (conj (x.1 i) * v i).re = 1 := by
    rw [← defDeriv_snd a, hv]
  obtain ⟨b, hb⟩ := ((injective_mfderiv_coe_and_range (n := n) x).2 v).2 (by
    rw [fibreDeriv_apply, hv₁, radDeriv_apply, mul_comm 2, mul_assoc, hv₂, mul_one,
      neg_add_cancel])
  have h₁ : (mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (normSq : OpenFibre a → ℝ) x b : ℝ) = 1 := by
    refine (mfderiv_normSq x b).trans (Eq.trans ?_ hv₂)
    rw [hb]
    exact congrArg (2 * ·) ((PiLp.inner_apply x.1 v).trans (Finset.sum_congr rfl fun i _ =>
      (Complex.inner _ _).trans (congrArg Complex.re (mul_comm _ _))))
  exact surjective_of_apply_eq_one _ h₁

/-- **The compact fibre is a manifold with boundary**, modelled on the half space of dimension
`n + 1 = 2 |ι| - 2`. -/
instance : ChartedSpace (EuclideanHalfSpace (n + 1)) (Fibre a) :=
  scalarRegularSublevelChartedSpace (contMDiff_normSq.of_le (by simp)) isRegularValue_normSq
    finrank_euclideanSpace_fin

/-- **The compact fibre is a smooth manifold with boundary.** -/
instance : IsManifold (𝓡∂ (n + 1)) ∞ (Fibre a) :=
  isManifold_scalarRegularSublevel isRegularValue_normSq finrank_euclideanSpace_fin (by simp)
    contMDiff_normSq

/-- The inclusion of the compact fibre in the open fibre is smooth. -/
theorem contMDiff_toOpenFibre :
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : Fibre a → OpenFibre a) :=
  contMDiff_subtypeVal_scalarRegularSublevel isRegularValue_normSq finrank_euclideanSpace_fin
    (by simp) contMDiff_normSq

theorem Fibre.contMDiff_val :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ (Fibre.val : Fibre a → _) :=
  contMDiff_coe_openFibre.comp contMDiff_toOpenFibre

/-- **The inclusion of the compact fibre in `ℂ^ι` is an immersion.** -/
theorem Fibre.injective_mfderiv_val (x : Fibre a) : Injective
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι) (Fibre.val : Fibre a → _) x) := by
  have h := mfderiv_comp x ((contMDiff_coe_openFibre (n := n) x.1).mdifferentiableAt (by simp))
    ((contMDiff_toOpenFibre (n := n) x).mdifferentiableAt (by simp))
  change Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι)
    ((Subtype.val : OpenFibre a → _) ∘ (Subtype.val : Fibre a → OpenFibre a)) x)
  have hi : (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (Subtype.val : Fibre a → OpenFibre a)
      x).IsInvertible :=
    isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (contMDiff_normSq.of_le (by simp))
      isRegularValue_normSq finrank_euclideanSpace_fin x
  obtain ⟨e, he⟩ := hi
  rw [h, ← he]
  exact (injective_mfderiv_coe_and_range (n := n) x.1).1.comp e.injective

/-- The tangent vectors of the compact fibre are in the kernel of the derivative of the defining
function. -/
theorem fibreDeriv_mfderiv_val (x : Fibre a) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    fibreDeriv a x.val (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι)
      (Fibre.val : Fibre a → _) x v) = 0 := by
  have h := mfderiv_comp x ((contMDiff_coe_openFibre (n := n) x.1).mdifferentiableAt (by simp))
    ((contMDiff_toOpenFibre (n := n) x).mdifferentiableAt (by simp))
  exact ((injective_mfderiv_coe_and_range (n := n) x.1).2 _).1
    ⟨_, (congrArg (fun L => L v) h).symm⟩

/-- **Maps into the compact fibre** are smooth if and only if they are smooth as maps into
`ℂ^ι`. -/
theorem contMDiff_fibre_iff {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Fibre a} :
    ContMDiff I (𝓡∂ (n + 1)) ∞ f ↔ ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ fun x => (f x).val :=
  (contMDiff_sublevel_iff contMDiff_normSq isRegularValue_normSq
    finrank_euclideanSpace_fin).trans
    contMDiff_openFibre_iff

/-- The boundary of the compact fibre is the part `|x| = 1`. -/
theorem boundary_fibre :
    (𝓡∂ (n + 1)).boundary (Fibre a) = {x : Fibre a | ‖x.val‖ ^ 2 = 1} :=
  boundary_scalarRegularSublevel isRegularValue_normSq finrank_euclideanSpace_fin (by simp)
    contMDiff_normSq

/-! ### The boundary -/

variable [DecidableEq ι]

omit ha hn [DecidableEq ι] in
theorem mem_openFibre_of_mem_brieskornSet {z : EuclideanSpace ℂ ι} (hz : z ∈ brieskornSet a) :
    z ∈ openFibre a := by
  rw [mem_openFibre, hz.1, one_pow, one_pow, sub_self, Complex.ofReal_zero]
  exact hz.2

/-- **The inclusion of the Brieskorn manifold** `W_a` in the compact fibre. -/
def boundaryIncl (z : Brieskorn a) : Fibre a :=
  .mk z.1 (mem_openFibre_of_mem_brieskornSet z.2) (by rw [norm_eq_one z, one_pow])

omit ha hn in
@[simp]
theorem val_boundaryIncl (z : Brieskorn a) : (boundaryIncl z).val = z.1 := rfl

omit ha hn [DecidableEq ι] in
theorem mem_brieskornSet_of_norm {x : Fibre a} (hx : ‖x.val‖ ^ 2 = 1) :
    x.val ∈ brieskornSet a := by
  refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hx, ?_⟩
  have h := x.poly_eq
  rwa [hx, one_pow, sub_self, Complex.ofReal_zero] at h

theorem contMDiff_boundaryIncl :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (boundaryIncl : Brieskorn a → Fibre a) :=
  contMDiff_fibre_iff.2 contMDiff_coe

omit [DecidableEq ι] in
theorem norm_sq_of_mem_boundary {x : Fibre a} (hx : x ∈ (𝓡∂ (n + 1)).boundary (Fibre a)) :
    ‖x.val‖ ^ 2 = 1 := by
  rwa [boundary_fibre] at hx

theorem boundaryIncl_mem_boundary (z : Brieskorn a) :
    boundaryIncl z ∈ (𝓡∂ (n + 1)).boundary (Fibre a) := by
  rw [boundary_fibre]
  exact (congrArg (· ^ 2) (norm_eq_one z)).trans (one_pow 2)

/-- The bijection of the Brieskorn manifold with the boundary. -/
def boundaryEquiv : Brieskorn a ≃ ↥((𝓡∂ (n + 1)).boundary (Fibre a)) where
  toFun z := ⟨boundaryIncl z, boundaryIncl_mem_boundary z⟩
  invFun x := ⟨x.1.val, mem_brieskornSet_of_norm (norm_sq_of_mem_boundary x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Brieskorn manifold is the boundary of the compact fibre**, as a smooth manifold. -/
def boundaryDiffeomorph : Brieskorn a ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary (Fibre a)) where
  toEquiv := boundaryEquiv
  contMDiff_toFun := (ContMDiff.iff_comp_isImmersion
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) (Fibre a)).isImmersion).2
      ⟨(contMDiff_boundaryIncl (n := n)).continuous.subtype_mk _, contMDiff_boundaryIncl⟩
  contMDiff_invFun := contMDiff_iff.2 (Fibre.contMDiff_val.comp
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) (Fibre a)).contMDiff)

/-- **The inclusion of the boundary is a smooth embedding.** -/
theorem isSmoothEmbedding_boundaryIncl :
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ (boundaryIncl : Brieskorn a → Fibre a) :=
  isSmoothEmbedding_comp_diffeomorph boundaryDiffeomorph
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) (Fibre a))

/-- **The image of the Brieskorn manifold** is the boundary of the compact fibre. -/
theorem range_boundaryIncl :
    range (boundaryIncl : Brieskorn a → Fibre a) = (𝓡∂ (n + 1)).boundary (Fibre a) := by
  ext x
  refine ⟨fun ⟨z, hz⟩ => hz ▸ boundaryIncl_mem_boundary z, fun hx => ?_⟩
  exact ⟨boundaryEquiv.symm ⟨x, hx⟩, rfl⟩

end Smooth

end TopComb.BrieskornFibres
